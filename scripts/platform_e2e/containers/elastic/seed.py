"""Seed the data stream logs-e2e-default with ECS process events.

Run by start.sh; run it again to move the events back to "a few minutes ago"
(a rule's look-back and `opentide query --since 24h` only see recent events).
Reads E2E_ELASTIC_ES_URL, E2E_ELASTIC_USER and E2E_ELASTIC_PASSWORD (or
E2E_ELASTIC_API_KEY). Stdlib only.
"""

from __future__ import annotations

import base64
import json
import os
import sys
import urllib.request
from datetime import UTC, datetime, timedelta

STREAM = "logs-e2e-default"
BACKFILL_DAYS = 3

# (process.name, command line, user, host, minutes ago)
EVENTS = [
    ("powershell.exe", "powershell.exe -enc SQBFAFgA", "alice", "ws-01", 2),
    ("powershell.exe", "powershell.exe -nop -w hidden", "bob", "ws-02", 3),
    ("powershell.exe", "powershell.exe Get-Process", "alice", "ws-01", 6),
    ("cmd.exe", "cmd.exe /c whoami", "carol", "ws-03", 4),
    ("cmd.exe", "cmd.exe /c dir", "alice", "ws-01", 8),
    ("notepad.exe", "notepad.exe a.txt", "dave", "ws-04", 5),
]


def request(
    method: str, path: str, body: bytes | None = None, content_type: str = "application/json"
) -> dict:
    base = os.environ["E2E_ELASTIC_ES_URL"].rstrip("/")
    req = urllib.request.Request(base + path, data=body, method=method)
    req.add_header("Content-Type", content_type)
    key = os.environ.get("E2E_ELASTIC_API_KEY")
    if key:
        req.add_header("Authorization", f"ApiKey {key}")
    else:
        user = os.environ["E2E_ELASTIC_USER"]
        password = os.environ["E2E_ELASTIC_PASSWORD"]
        token = base64.b64encode(f"{user}:{password}".encode()).decode()
        req.add_header("Authorization", f"Basic {token}")
    with urllib.request.urlopen(req, timeout=60) as response:
        return json.load(response)


def main() -> int:
    now = datetime.now(UTC)
    # The recent events, and the same ones on each of the last BACKFILL_DAYS
    # whole UTC days: `opentide backtest` replays whole days that end at
    # today's midnight, so events from today alone would give it nothing.
    midnight = now.replace(hour=0, minute=0, second=0, microsecond=0)
    moments = [now - timedelta(minutes=minutes) for *_, minutes in EVENTS]
    for day in range(1, BACKFILL_DAYS + 1):
        moments += [
            midnight - timedelta(days=day) + timedelta(hours=10, minutes=minutes)
            for *_, minutes in EVENTS
        ]
    lines: list[str] = []
    for (name, command_line, user, host, _), moment in zip(
        EVENTS * (BACKFILL_DAYS + 1), moments, strict=True
    ):
        stamp = moment.strftime("%Y-%m-%dT%H:%M:%S.000Z")
        lines.append(json.dumps({"create": {}}))
        lines.append(
            json.dumps(
                {
                    "@timestamp": stamp,
                    "event": {
                        "category": ["process"],
                        "type": ["start"],
                        "action": "start",
                        "dataset": "e2e.process",
                    },
                    "process": {
                        "name": name,
                        "command_line": command_line,
                        "executable": f"C:\\Windows\\System32\\{name}",
                    },
                    "user": {"name": user},
                    "host": {"name": host},
                    "message": f"{name} started by {user} on {host}",
                }
            )
        )
    answer = request(
        "POST",
        f"/{STREAM}/_bulk?refresh=wait_for",
        ("\n".join(lines) + "\n").encode(),
        "application/x-ndjson",
    )
    if answer.get("errors"):
        print(json.dumps(answer)[:2000], file=sys.stderr)
        return 1
    print(f"seeded {len(moments)} events into {STREAM}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
