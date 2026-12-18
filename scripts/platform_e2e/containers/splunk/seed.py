"""Seed the Splunk index with Windows-style process events.

Run by start.sh; run it again to move the events back to "a few minutes ago"
(a saved search's look-back and `opentide query --since 24h` only see recent
events). Reads E2E_SPLUNK_BASE, E2E_SPLUNK_PASSWORD (admin) and E2E_SPLUNK_INDEX.
Each event goes through `services/receivers/simple`, one request each, as the
key=value text `search` extracts fields from. Stdlib only.

What the index holds is deterministic, so that `opentide backtest` can be held to exact counts
(``targets/_splunk_live.py`` does, and cross-checks each count against Splunk's own buckets):

* on each of the last ``BACKFILL_DAYS`` whole UTC days before the seeding day, the six EVENTS of the
  table below at 10:02, 10:03, 10:06 (powershell.exe), 10:04, 10:08 (cmd.exe) and 10:05
  (notepad.exe), to the minute, every day the same;
* on the seeding day itself, the same six a few minutes before the container started (the
  look-back of a saved search and `opentide query --since 24h` see these only).

A step that needs the days finds them in the index (the days before today holding exactly six
events, all at 10 o'clock), never from a clock, and keeps a window clear of the seeding day, which
is not a whole day of anything.
"""

from __future__ import annotations

import os
import sys
import time
import urllib.parse
from datetime import UTC, datetime, timedelta
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent))
from vendor import _http

SOURCETYPE = "e2e:process"
BACKFILL_DAYS = 3

# (process, command line, user, host, minutes ago)
EVENTS = [
    ("powershell.exe", "powershell.exe -enc SQBFAFgA", "alice", "ws-01", 2),
    ("powershell.exe", "powershell.exe -nop -w hidden", "bob", "ws-02", 3),
    ("powershell.exe", "powershell.exe Get-Process", "alice", "ws-01", 6),
    ("cmd.exe", "cmd.exe /c whoami", "carol", "ws-03", 4),
    ("cmd.exe", "cmd.exe /c dir", "alice", "ws-01", 8),
    ("notepad.exe", "notepad.exe a.txt", "dave", "ws-04", 5),
]


def main() -> int:
    import base64

    base = os.environ["E2E_SPLUNK_BASE"].rstrip("/")
    index = os.environ["E2E_SPLUNK_INDEX"]
    token = base64.b64encode(f"admin:{os.environ['E2E_SPLUNK_PASSWORD']}".encode()).decode()
    headers = {"Authorization": f"Basic {token}", "Content-Type": "text/plain"}
    ctx = _http.context(verify=False)
    now = datetime.now(UTC)
    # The recent events, and the same ones on each of the last BACKFILL_DAYS
    # whole UTC days, which `opentide backtest` replays (it ends at midnight).
    midnight = now.replace(hour=0, minute=0, second=0, microsecond=0)
    moments = [now - timedelta(minutes=m) for *_, m in EVENTS]
    for day in range(1, BACKFILL_DAYS + 1):
        moments += [
            midnight - timedelta(days=day) + timedelta(hours=10, minutes=m) for *_, m in EVENTS
        ]
    sent = 0
    for (process, command_line, user, host, _), moment in zip(
        EVENTS * (BACKFILL_DAYS + 1), moments, strict=True
    ):
        stamp = moment.strftime("%Y-%m-%dT%H:%M:%S.000+0000")
        event = (
            f'{stamp} EventCode=4688 NewProcessName={process} CommandLine="{command_line}" '
            f"SubjectUserName={user}"
        )
        query = urllib.parse.urlencode(
            {"index": index, "sourcetype": SOURCETYPE, "source": "e2e", "host": host}
        )
        _http.call(
            "POST",
            f"{base}/services/receivers/simple?{query}",
            headers=headers,
            body=event.encode(),
            ctx=ctx,
        )
        sent += 1
    print(
        f"sent {sent} events to index {index}; waiting for them to be searchable", file=sys.stderr
    )
    # Indexing lags the receiver by seconds: a smoke run that starts at once
    # would otherwise find an empty index.
    deadline = time.monotonic() + 180
    query = urllib.parse.urlencode(
        {
            "search": f"search index={index} | stats count",
            "output_mode": "csv",
            "earliest_time": f"-{BACKFILL_DAYS + 2}d",
        }
    )
    # The count must hold on two reads five seconds apart: right after the
    # receiver takes the events a search may see only some of them (4 of 24
    # on 9.4.18 and 10.6.1), and a count that reached the total once is not
    # yet the whole index.
    previous = None
    while time.monotonic() < deadline:
        _, data = _http.call(
            "POST",
            f"{base}/services/search/jobs/export",
            headers={**headers, "Content-Type": "application/x-www-form-urlencoded"},
            body=query.encode(),
            ctx=ctx,
        )
        rows = data.decode().split()
        count = int(rows[1].strip('"')) if len(rows) > 1 and rows[1].strip('"').isdigit() else None
        if count is not None and count >= sent and count == previous:
            print(f"{count} events searchable", file=sys.stderr)
            return 0
        previous = count
        time.sleep(5)
    print("the events did not become searchable in 180 s", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
