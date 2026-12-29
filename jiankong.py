"""Multi-service Supervisor & log monitor with Telegram HTML alerts.

Upgrades over legacy jiankong.py:
- Updated for the new server's 5 Supervisor services:
  SaaS_Main_Bot, Tron_Scanner, aaalis, kefubot (Bot1/Bot2/Bot3 unified), yiciyuan.
- Handles log rotation & truncation safely via (inode, offset) tracking (compatible with
  kefubot's TimedRotatingFileHandler midnight rotation).
- Parses kefubot's [bot1]/[bot2]/[bot3] tags and triggers immediate CRITICAL alerts if
  any single sub-bot is isolated (FAILED_FATAL / 409 Conflict) while the process stays up.
- Uses Telegram HTML parse_mode + html.escape() to prevent Markdown parse failures on
  underscores/backticks in Python tracebacks.
- Batches Supervisor checks into a single `supervisorctl status` call per cycle (no shell=True).
- Deduplicates alert storms with configurable per-signature cooldown and traceback context.
- Zero third-party dependency required (uses `requests` if installed, else stdlib `urllib`).
- Includes `--check` and `--test-alert` CLI flags for fast server verification.
"""

from __future__ import annotations

import argparse
import html
import json
import logging
import os
import re
import shutil
import signal
import subprocess
import sys
import time
import urllib.error
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Optional

# ================= ⚙️ 监控清单配置 =================
# 告警密钥与名称统一在同目录 .env 中配置（MONITOR_BOT_TOKEN / MONITOR_ADMIN_ID / MONITOR_SERVER_NAME）

# 1. 需要巡检的 Supervisor 进程（支持简名如 "kefubot" 或完整组名 "kefubot:kefubot_00"）
SERVICES: dict[str, str] = {
    "SaaS主机器人": "SaaS_Main_Bot",
    "Tron链扫描": "Tron_Scanner",
    "Aaalis机器人": "aaalis",
    "客服总进程(3合1)": "kefubot",
    "一元/二次元机器人": "yiciyuan",
}

# 1.5 子 Bot 别名映射（用于在告警标题中把 bot1/bot2/bot3 显示为更直观的业务名称）
BOT_ALIASES: dict[str, str] = {
    "bot1": "AWbot",
    "bot2": "Alin",
    "bot3": "Domo",
}

# 2. 需要实时追踪报错的日志文件（已按服务器真实路径配置，同时覆盖 stdout/stderr 与应用日志）
# 注：1Panel Supervisor 默认 2MB 自动轮转，本脚本已支持 (inode, offset) 轮转自动续读。
LOG_FILES: dict[str, str | list[str]] = {
    "kefubot-应用日志": "/kefubot/logs/keefufuboot.log",
    "kefubot-stderr": "/opt/1panel/tools/supervisord/log/kefubot.err.log",
    "SaaS主机器人-out": "/opt/1panel/tools/supervisord/log/SaaS_Main_Bot.out.log",
    "SaaS主机器人-err": "/opt/1panel/tools/supervisord/log/SaaS_Main_Bot.err.log",
    "Tron链扫描-out": "/opt/1panel/tools/supervisord/log/Tron_Scanner.out.log",
    "Tron链扫描-err": "/opt/1panel/tools/supervisord/log/Tron_Scanner.err.log",
    "Aaalis机器人-out": "/opt/1panel/tools/supervisord/log/aaalis.out.log",
    "Aaalis机器人-err": "/opt/1panel/tools/supervisord/log/aaalis.err.log",
    "yiciyuan-主机器人": "/yiciyuan/bot_run.log",
    "yiciyuan-商店机器人": "/yiciyuan/store_run.log",
    "yiciyuan-stderr": "/opt/1panel/tools/supervisord/log/yiciyuan.err.log",
}

# 3. 忽略的瞬时网络抖动白名单（不触发普通错误警报）
IGNORE_KEYWORDS: tuple[str, ...] = (
    "Bad Gateway",
    "Connection reset",
    "aiogram.event: Update id=",
    "Failed to fetch transfers:",
    "httpx.ReadError:",
    "TelegramRetryAfter",
    "ServerDisconnectedError",
    "TelegramNetworkError",
    "Telegram polling error (#1)",
    "Telegram polling error (#2)",
    "Telegram polling error (#3)",
    "Telegram polling error (#4)",
    "Telegram polling error (#5)",
)

# 4. 高危关键字（即使进程仍为 RUNNING，命中即发高优先级告警，适合多 Bot 单进程架构）
CRITICAL_KEYWORDS: tuple[str, ...] = (
    "Bot isolated permanently due to fatal error",
    "Persistent Telegram 409 Conflict",
    "Exceeded max consecutive restarts",
    "Fatal Telegram auth error",
    "tryings = 10",
    "tryings = 15",
)

# 5. 运行参数
POLL_INTERVAL_SECONDS = 3.0
SUPERVISOR_CHECK_INTERVAL_SECONDS = 10.0
DISK_CHECK_INTERVAL_SECONDS = 300.0
DISK_USAGE_ALERT_PERCENT = 90.0
ALERT_COOLDOWN_SECONDS = 300.0       # 同类报错冷却时间（秒），防止告警风暴
SERVICE_DOWN_REMIND_SECONDS = 1800.0 # 进程持续挂机每 30 分钟二次提醒
NOTIFY_ON_STARTUP = True             # 启动时发一条自检上线通知
# ==========================================

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] [jiankong] %(message)s",
)
log = logging.getLogger("jiankong")

_BOT_TAG_RE = re.compile(r"\[(bot\d+|system)\]")
_TIMESTAMP_PREFIX_RE = re.compile(r"^\d{4}-\d{2}-\d{2}[ T]\d{2}:\d{2}:\d{2}(?:[.,]\d+)?\s*")
_ERROR_TRIGGER_RE = re.compile(r"\b(ERROR|CRITICAL|Exception|Traceback \(most recent call last\))\b")
_TRACE_CONT_RE = re.compile(r'^(\s+File "|  |\w+Error:|\w+Exception:)')


@dataclass
class FileState:
    path: Optional[str] = None
    inode: Optional[int] = None
    offset: int = 0


def _load_dotenv_if_present() -> dict[str, str]:
    env_path = Path(__file__).resolve().parent / ".env"
    if not env_path.exists():
        return {}
    parsed: dict[str, str] = {}
    for raw in env_path.read_text(encoding="utf-8", errors="replace").splitlines():
        line = raw.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        k, v = line.split("=", 1)
        k = k.strip()
        v = v.strip().strip('"').strip("'")
        parsed[k] = v
    return parsed


def _resolve_runtime_creds() -> tuple[str, str, str]:
    file_env = _load_dotenv_if_present()
    token = (os.getenv("MONITOR_BOT_TOKEN") or file_env.get("MONITOR_BOT_TOKEN") or "").strip()
    admin_id = (os.getenv("MONITOR_ADMIN_ID") or file_env.get("MONITOR_ADMIN_ID") or "").strip()
    server_name = (
        os.getenv("MONITOR_SERVER_NAME")
        or file_env.get("MONITOR_SERVER_NAME")
        or "Bot监控"
    ).strip()
    return token, admin_id, server_name


def _get_env_float(name: str, default: float, file_env: dict[str, str]) -> float:
    raw = (os.getenv(name) or file_env.get(name) or "").strip()
    if not raw:
        return default
    try:
        return float(raw)
    except ValueError:
        return default


def _get_env_bool(name: str, default: bool, file_env: dict[str, str]) -> bool:
    raw = (os.getenv(name) or file_env.get(name) or "").strip().lower()
    if not raw:
        return default
    return raw in ("1", "true", "yes", "on")


def find_supervisorctl() -> Optional[str]:
    for candidate in (
        shutil.which("supervisorctl"),
        "/usr/bin/supervisorctl",
        "/usr/local/bin/supervisorctl",
        "/opt/1panel/apps/supervisor/bin/supervisorctl",
    ):
        if candidate and os.path.isfile(candidate) and os.access(candidate, os.X_OK):
            return candidate
    return None


def parse_supervisor_status_output(stdout: str) -> dict[str, tuple[str, str]]:
    """Parse `supervisorctl status` stdout into {process_name: (state, raw_line)}."""
    parsed: dict[str, tuple[str, str]] = {}
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        parts = line.split()
        if len(parts) < 2:
            continue
        proc_name, state = parts[0], parts[1].upper()
        parsed[proc_name] = (state, line)
        # Also index short prefix before ":" (e.g. "kefubot:kefubot_00" -> "kefubot")
        if ":" in proc_name:
            short = proc_name.split(":", 1)[0]
            parsed.setdefault(short, (state, line))
    return parsed


def fetch_all_supervisor_statuses(
    supervisorctl_bin: Optional[str],
) -> tuple[dict[str, tuple[str, str]], str]:
    if not supervisorctl_bin:
        return {}, "supervisorctl binary not found"
    try:
        res = subprocess.run(
            [supervisorctl_bin, "status"],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
        return parse_supervisor_status_output(res.stdout), res.stderr.strip()
    except Exception as exc:
        return {}, repr(exc)


def resolve_log_path(spec: str | list[str]) -> Optional[str]:
    candidates = [spec] if isinstance(spec, str) else list(spec)
    for path in candidates:
        if os.path.isfile(path):
            return path
    return None


def read_new_lines_rotation_safe(
    state: FileState,
    spec: str | list[str],
    *,
    seek_end_on_first_open: bool = False,
) -> list[str]:
    """Read appended log lines while safely handling daily rotation (inode change) and truncation."""
    active_path = resolve_log_path(spec)
    if not active_path:
        return []

    try:
        st = os.stat(active_path)
    except OSError:
        return []

    first_open = state.path is None
    rotated = (
        state.path != active_path
        or state.inode != st.st_ino
        or st.st_size < state.offset
    )

    if first_open and seek_end_on_first_open:
        state.path = active_path
        state.inode = st.st_ino
        state.offset = st.st_size
        return []

    if rotated:
        if not first_open:
            log.info("Detected log rotation/truncation for %s; resetting offset to 0", active_path)
        state.path = active_path
        state.inode = st.st_ino
        state.offset = 0

    if st.st_size == state.offset:
        return []

    try:
        with open(active_path, "r", encoding="utf-8", errors="replace") as fp:
            fp.seek(state.offset)
            lines = fp.readlines()
            state.offset = fp.tell()
            return lines
    except OSError as exc:
        log.warning("Failed reading log %s: %s", active_path, exc)
        return []


def extract_error_events(lines: list[str]) -> list[tuple[str, str, Optional[str]]]:
    """Group error lines with trailing traceback lines into (severity, message, sub_bot_tag)."""
    events: list[tuple[str, str, Optional[str]]] = []
    i = 0
    total = len(lines)

    while i < total:
        line = lines[i].rstrip("\r\n")
        i += 1
        if not line:
            continue

        is_critical = any(kw in line for kw in CRITICAL_KEYWORDS)
        is_error = is_critical or bool(_ERROR_TRIGGER_RE.search(line))
        if not is_error:
            continue

        if not is_critical and any(ign in line for ign in IGNORE_KEYWORDS):
            continue

        # Collect up to 8 trailing traceback context lines so alerts are actionable
        block = [line]
        while i < total and len(block) < 9:
            nxt = lines[i].rstrip("\r\n")
            if _TRACE_CONT_RE.match(nxt) or nxt.startswith("Traceback "):
                block.append(nxt)
                i += 1
            else:
                break

        match = _BOT_TAG_RE.search(line)
        sub_bot = match.group(1) if match else None
        severity = "CRITICAL" if is_critical else "ERROR"
        events.append((severity, "\n".join(block), sub_bot))

    return events


def format_log_target(display_name: str, sub_bot: Optional[str]) -> str:
    if not sub_bot:
        return display_name
    alias = BOT_ALIASES.get(sub_bot)
    if alias:
        return f"{display_name} ({alias}/{sub_bot})"
    return f"{display_name} ({sub_bot})"


def make_alert_signature(target: str, severity: str, text: str) -> str:
    first_line = text.splitlines()[0] if text else ""
    normalized = _TIMESTAMP_PREFIX_RE.sub("", first_line).strip()
    # Strip volatile digits (update IDs / timestamps) for effective deduplication
    normalized = re.sub(r"\b\d{4,}\b", "<N>", normalized)
    return f"{target}|{severity}|{normalized[:160]}"


class AlertCooldownTracker:
    """Suppresses duplicate alert storms while counting suppressed occurrences."""

    def __init__(self, cooldown_seconds: float = ALERT_COOLDOWN_SECONDS):
        self.cooldown_seconds = float(cooldown_seconds)
        self._last_sent: dict[str, float] = {}
        self._suppressed: dict[str, int] = {}

    def should_send(self, signature: str, now: Optional[float] = None) -> tuple[bool, int]:
        ts = now if now is not None else time.time()
        last = self._last_sent.get(signature)
        if last is not None and ts - last < self.cooldown_seconds:
            self._suppressed[signature] = self._suppressed.get(signature, 0) + 1
            return False, 0

        suppressed_count = self._suppressed.pop(signature, 0)
        self._last_sent[signature] = ts
        # Periodically prune stale entries
        if len(self._last_sent) > 512:
            cutoff = ts - self.cooldown_seconds * 2
            for k in [k for k, t in self._last_sent.items() if t < cutoff]:
                self._last_sent.pop(k, None)
                self._suppressed.pop(k, None)
        return True, suppressed_count


class TelegramAlerter:
    """HTML-safe Telegram alert sender with stdlib urllib fallback."""

    def __init__(self, bot_token: str, admin_id: str, server_name: str):
        self.bot_token = bot_token
        self.admin_id = admin_id
        self.server_name = server_name

    def format_html(
        self,
        *,
        target: str,
        body: str,
        severity: str = "ERROR",
        suppressed_count: int = 0,
    ) -> str:
        icon = "🚨" if severity == "CRITICAL" else ("✅" if severity == "INFO" else "⚠️")
        header = f"{icon} <b>[{html.escape(self.server_name)}] - {html.escape(target)}</b>"
        if suppressed_count > 0:
            header += f"\n<i>（此前冷却期内已合并同类告警 {suppressed_count} 条）</i>"
        safe_body = html.escape(body[:3400])
        return f"{header}\n\n<pre>{safe_body}</pre>"

    def send(
        self,
        *,
        target: str,
        body: str,
        severity: str = "ERROR",
        suppressed_count: int = 0,
    ) -> bool:
        if not self.bot_token or not self.admin_id or self.bot_token.endswith(":"):
            log.warning("Monitor BOT_TOKEN or ADMIN_ID not configured; alert skipped: [%s] %s", target, body[:120])
            return False

        url = f"https://api.telegram.org/bot{self.bot_token}/sendMessage"
        payload = {
            "chat_id": self.admin_id,
            "text": self.format_html(
                target=target,
                body=body,
                severity=severity,
                suppressed_count=suppressed_count,
            ),
            "parse_mode": "HTML",
            "disable_web_page_preview": True,
        }

        for attempt in range(2):
            try:
                data = json.dumps(payload).encode("utf-8")
                req = urllib.request.Request(
                    url,
                    data=data,
                    headers={"Content-Type": "application/json"},
                    method="POST",
                )
                with urllib.request.urlopen(req, timeout=8) as resp:
                    if 200 <= resp.status < 300:
                        return True
            except Exception as exc:
                log.error("Failed sending Telegram alert (attempt %d/2): %s", attempt + 1, exc)
                if attempt == 0:
                    time.sleep(1.0)
        return False


def run_preflight_check() -> int:
    token, admin_id, server_name = _resolve_runtime_creds()
    sup_bin = find_supervisorctl()
    print(f"=== jiankong.py 预检 ({server_name}) ===")
    print(f"BOT_TOKEN: {'已配置' if token and not token.endswith(':') else '⚠️ 未填写'}")
    print(f"ADMIN_ID : {'已配置 (' + admin_id + ')' if admin_id and admin_id != '123456' else '⚠️ 未填写'}")
    print(f"supervisorctl: {sup_bin or '⚠️ 未找到'}")

    print("\n[1] Supervisor 进程检查:")
    statuses, err = fetch_all_supervisor_statuses(sup_bin)
    if err:
        print(f"  ⚠️ supervisorctl stderr: {err}")
    for display_name, svc_name in SERVICES.items():
        info = statuses.get(svc_name)
        if info:
            print(f"  - {display_name} ({svc_name}): {info[0]} | {info[1]}")
        else:
            print(f"  - {display_name} ({svc_name}): ⚠️ 未在 supervisorctl status 中匹配到")

    print("\n[2] 日志文件路径检查:")
    for display_name, spec in LOG_FILES.items():
        resolved = resolve_log_path(spec)
        if resolved:
            size = os.path.getsize(resolved)
            print(f"  - {display_name}: ✅ {resolved} ({size} bytes)")
        else:
            print(f"  - {display_name}: ⚠️ 未找到任何候选文件 -> {spec}")

    usage = shutil.disk_usage("/")
    pct = usage.used / usage.total * 100.0
    print(f"\n[3] 根分区磁盘使用率: {pct:.1f}%")
    return 0


def monitor_forever() -> None:
    file_env = _load_dotenv_if_present()
    token, admin_id, server_name = _resolve_runtime_creds()
    cooldown_sec = _get_env_float("ALERT_COOLDOWN_SECONDS", ALERT_COOLDOWN_SECONDS, file_env)
    disk_alert_pct = _get_env_float("DISK_USAGE_ALERT_PERCENT", DISK_USAGE_ALERT_PERCENT, file_env)
    notify_startup = _get_env_bool("NOTIFY_ON_STARTUP", NOTIFY_ON_STARTUP, file_env)

    alerter = TelegramAlerter(token, admin_id, server_name)
    cooldown = AlertCooldownTracker(cooldown_sec)
    sup_bin = find_supervisorctl()

    stopping = False

    def _on_signal(signum: int, _frame: Any) -> None:
        nonlocal stopping
        log.info("Received signal %s; stopping monitor cleanly...", signum)
        stopping = True

    signal.signal(signal.SIGTERM, _on_signal)
    signal.signal(signal.SIGINT, _on_signal)

    # Initialize log states at current EOF so historic old errors do not trigger storm on boot
    file_states: dict[str, FileState] = {}
    found_logs = 0
    for name, spec in LOG_FILES.items():
        st = FileState()
        read_new_lines_rotation_safe(st, spec, seek_end_on_first_open=True)
        file_states[name] = st
        if st.path:
            found_logs += 1

    service_alive: dict[str, bool] = {name: True for name in SERVICES}
    service_down_since: dict[str, float] = {}
    last_sup_check = 0.0
    last_disk_check = 0.0

    log.info(
        "Monitor started: services=%d, active_logs=%d/%d, supervisorctl=%s",
        len(SERVICES),
        found_logs,
        len(LOG_FILES),
        sup_bin,
    )
    if notify_startup:
        alerter.send(
            target="监控系统上线",
            body=(
                f"已启动巡检：\n"
                f"- 监控进程数：{len(SERVICES)} ({', '.join(SERVICES.values())})\n"
                f"- 已定位日志：{found_logs}/{len(LOG_FILES)}"
            ),
            severity="INFO",
        )

    while not stopping:
        now = time.time()

        # 1. Batch-check all Supervisor services in ONE subprocess call
        if now - last_sup_check >= SUPERVISOR_CHECK_INTERVAL_SECONDS:
            last_sup_check = now
            statuses, stderr = fetch_all_supervisor_statuses(sup_bin)
            for display_name, svc_name in SERVICES.items():
                info = statuses.get(svc_name)
                is_running = info is not None and info[0] == "RUNNING"
                raw_out = info[1] if info else f"(未找到进程 {svc_name})"

                if not is_running:
                    if service_alive[display_name]:
                        service_alive[display_name] = False
                        service_down_since[display_name] = now
                        alerter.send(
                            target=display_name,
                            body=(
                                f"Supervisor 进程 [{svc_name}] 意外停止！\n"
                                f"状态输出: {raw_out}\n"
                                f"错误输出: {stderr or '无'}"
                            ),
                            severity="CRITICAL",
                        )
                    elif now - service_down_since.get(display_name, now) >= SERVICE_DOWN_REMIND_SECONDS:
                        service_down_since[display_name] = now
                        alerter.send(
                            target=display_name,
                            body=f"进程 [{svc_name}] 仍处于停止状态，请尽快排查！\n状态: {raw_out}",
                            severity="CRITICAL",
                        )
                elif not service_alive[display_name]:
                    service_alive[display_name] = True
                    service_down_since.pop(display_name, None)
                    alerter.send(
                        target=display_name,
                        body=f"进程 [{svc_name}] 已恢复运行。\n状态: {raw_out}",
                        severity="INFO",
                    )

        # 2. Rotation-safe log scanning
        for display_name, spec in LOG_FILES.items():
            new_lines = read_new_lines_rotation_safe(file_states[display_name], spec)
            if not new_lines:
                continue
            for severity, msg_block, sub_bot in extract_error_events(new_lines):
                target = format_log_target(display_name, sub_bot)
                sig = make_alert_signature(target, severity, msg_block)
                ok, suppressed = cooldown.should_send(sig, now=now)
                if ok:
                    alerter.send(
                        target=target,
                        body=msg_block,
                        severity=severity,
                        suppressed_count=suppressed,
                    )

        # 3. Periodic disk usage check (prevents SQLite disk-full outages)
        if now - last_disk_check >= DISK_CHECK_INTERVAL_SECONDS:
            last_disk_check = now
            try:
                usage = shutil.disk_usage("/")
                pct = usage.used / usage.total * 100.0
                if pct >= disk_alert_pct:
                    sig = "system|CRITICAL|disk_usage_high"
                    ok, suppressed = cooldown.should_send(sig, now=now)
                    if ok:
                        free_gb = usage.free / (1024 ** 3)
                        alerter.send(
                            target="服务器磁盘告警",
                            body=f"根分区使用率已达 {pct:.1f}%（剩余 {free_gb:.2f} GB），请及时清理日志或备份！",
                            severity="CRITICAL",
                            suppressed_count=suppressed,
                        )
            except OSError:
                pass

        time.sleep(POLL_INTERVAL_SECONDS)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Multi-bot Supervisor & log monitor")
    parser.add_argument("--check", action="store_true", help="Verify supervisor services and log paths")
    parser.add_argument("--test-alert", action="store_true", help="Send a test Telegram alert and exit")
    args = parser.parse_args(argv)

    if args.check:
        return run_preflight_check()

    if args.test_alert:
        token, admin_id, server_name = _resolve_runtime_creds()
        ok = TelegramAlerter(token, admin_id, server_name).send(
            target="测试通知",
            body="如果你收到这条消息，说明 jiankong.py 告警通道配置正确！",
            severity="INFO",
        )
        print("Test alert sent successfully." if ok else "Test alert FAILED.")
        return 0 if ok else 1

    monitor_forever()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
