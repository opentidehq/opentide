"""Seed the events the Elastic target reads and replays.

Run by start.sh; run it again to move the recent events back to "a few minutes
ago" (a rule's look-back and `opentide query --since 24h` only see recent
events). Reads E2E_ELASTIC_ES_URL, E2E_ELASTIC_USER and E2E_ELASTIC_PASSWORD (or
E2E_ELASTIC_API_KEY), and E2E_ELASTIC_CA for an https Elasticsearch. Stdlib only.

Three data sets:

* `logs-e2e-default` (a data stream): ECS process events a few minutes old, and
  the same on each of the last three whole UTC days. `query`, `validate query
  --live` and the lifecycle's rules read it. Its counts move with the clock.
* `e2e-fixed` (an index with explicit ECS mappings): the events whose counts the
  target asserts EXACTLY, below. Fixed times of day on each of the three whole
  UTC days before the day of the seed, so a backtest of one of those days
  (`--from DAY --to DAY+1`) has the same answer whenever it runs.
* One event of the day before the first of those days (`anchor.exe`, user `anchor`) in each of
  the two, so that a backtest's window is not clipped to the age of the data (see `anchor`).
* `e2e-indicators`: the indicator index of the indicator match rule.

The fixed day (one day D; the same on each of the three days, 10:01:00 to
10:03:59 UTC, so one run of a 5 minute rule with a 1 minute look-back, the one
at 10:05:00, sees all of them and no other run sees any):

    time      category  process.name    user   host   destination.ip
    10:01:00  process   powershell.exe  alice  ws-01
    10:01:10  process   powershell.exe  bob    ws-02
    10:01:20  network                    alice  ws-01  10.0.0.5
    10:01:30  network                    bob    ws-02  10.0.0.5
    10:01:40  process   powershell.exe  alice  ws-01
    10:02:00  process   cmd.exe         carol  ws-03
    10:02:20  process   cmd.exe         alice  ws-01
    10:02:40  network                    carol  ws-03  10.0.0.5
    10:03:00  process   notepad.exe     dave   ws-04
    10:03:30  network                    dave   ws-04  10.0.0.9

What that implies, per day (`EXPECTED_PER_DAY` in the target has the same numbers):
`process.name: powershell.exe` is 3 documents; with `host.name` suppression 2
(ws-01's two are one); a threshold of 2 per `host.name` is 1 (ws-01); `cmd.exe`
is 2; `sequence by host.name` of a powershell start and a network event to
10.0.0.5 is 2 (ws-01, ws-02; ws-03 has no powershell); the indicator `10.0.0.5`
matches 3 network events; new `user.name` values in the first day are 4
(alice, bob, carol, dave), and none on the days after it.
"""

from __future__ import annotations

import base64
import json
import os
import ssl
import sys
import urllib.error
import urllib.request
from datetime import UTC, datetime, timedelta

STREAM = "logs-e2e-default"
FIXED = "e2e-fixed"
INDICATORS = "e2e-indicators"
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

# The fixed day, see the module's docstring:
# (seconds after 10:00:00 UTC, category, process.name, command line, user, host, destination.ip)
FIXED_EVENTS = [
    (60, "process", "powershell.exe", "powershell.exe -enc SQBFAFgA", "alice", "ws-01", None),
    (70, "process", "powershell.exe", "powershell.exe -nop -w hidden", "bob", "ws-02", None),
    (80, "network", None, None, "alice", "ws-01", "10.0.0.5"),
    (90, "network", None, None, "bob", "ws-02", "10.0.0.5"),
    (100, "process", "powershell.exe", "powershell.exe Get-Process", "alice", "ws-01", None),
    (120, "process", "cmd.exe", "cmd.exe /c whoami", "carol", "ws-03", None),
    (140, "process", "cmd.exe", "cmd.exe /c dir", "alice", "ws-01", None),
    (160, "network", None, None, "carol", "ws-03", "10.0.0.5"),
    (180, "process", "notepad.exe", "notepad.exe a.txt", "dave", "ws-04", None),
    (210, "network", None, None, "dave", "ws-04", "10.0.0.9"),
]

#: ECS mappings of the two plain indices (a data stream's template maps strings to keyword; a
#: plain index would map them to text, which `_field_caps` calls not aggregatable).
MAPPINGS = {
    "properties": {
        "@timestamp": {"type": "date"},
        "event": {
            "properties": {
                "category": {"type": "keyword"},
                "type": {"type": "keyword"},
                "action": {"type": "keyword"},
                "dataset": {"type": "keyword"},
                "ingested": {"type": "date"},
            }
        },
        "process": {
            "properties": {
                "name": {"type": "keyword"},
                "command_line": {"type": "wildcard"},
                "executable": {"type": "keyword"},
            }
        },
        "user": {"properties": {"name": {"type": "keyword"}}},
        "host": {"properties": {"name": {"type": "keyword"}}},
        "destination": {"properties": {"ip": {"type": "ip"}}},
        "message": {"type": "text"},
        "threat": {
            "properties": {
                "indicator": {
                    "properties": {
                        "type": {"type": "keyword"},
                        "ip": {"type": "ip"},
                        "description": {"type": "keyword"},
                    }
                }
            }
        },
    }
}


def _context() -> ssl.SSLContext | None:
    cafile = os.environ.get("E2E_ELASTIC_CA")
    return ssl.create_default_context(cafile=cafile) if cafile else None


def request(
    method: str,
    path: str,
    body: bytes | None = None,
    content_type: str = "application/json",
    ok: tuple[int, ...] = (),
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
    try:
        with urllib.request.urlopen(req, timeout=60, context=_context()) as response:
            return json.load(response)
    except urllib.error.HTTPError as error:
        if error.code in ok:
            return json.loads(error.read() or b"{}")
        raise


def stamp(moment: datetime) -> str:
    return moment.strftime("%Y-%m-%dT%H:%M:%S.000Z")


def bulk(index: str, documents: list[dict]) -> None:
    lines: list[str] = []
    for document in documents:
        lines.append(json.dumps({"create": {}}))
        lines.append(json.dumps(document))
    answer = request(
        "POST",
        f"/{index}/_bulk?refresh=wait_for",
        ("\n".join(lines) + "\n").encode(),
        "application/x-ndjson",
    )
    if answer.get("errors"):
        print(json.dumps(answer)[:2000], file=sys.stderr)
        raise SystemExit(1)


def anchor(midnight: datetime, dataset: str) -> dict:
    """One event on the day before the first whole day, 10:00:00.

    `opentide backtest` clips its window to the age of the oldest event of the tenant's data
    (rounded up to the hour), so a window that starts the day of the first fixed events would
    start within the hour before them, and Kibana's preview, which runs in chunks, loses the
    first day's alerts now and then. An older event makes the window the whole of the first day.
    It matches no rule of the target.
    """
    moment = midnight - timedelta(days=BACKFILL_DAYS + 1) + timedelta(hours=10)
    return {
        "@timestamp": stamp(moment),
        "event": {"category": ["process"], "type": ["start"], "dataset": dataset},
        "process": {"name": "anchor.exe", "command_line": "anchor.exe"},
        "user": {"name": "anchor"},
        "host": {"name": "ws-anchor"},
        "message": "the oldest event of the seed",
    }


def recent(now: datetime, midnight: datetime) -> int:
    """The data stream's events: a few minutes old, and the same on the last whole days."""
    # `opentide backtest` replays whole days that end at today's midnight, so events from today
    # alone would give it nothing.
    moments = [now - timedelta(minutes=minutes) for *_, minutes in EVENTS]
    for day in range(1, BACKFILL_DAYS + 1):
        moments += [
            midnight - timedelta(days=day) + timedelta(hours=10, minutes=minutes)
            for *_, minutes in EVENTS
        ]
    documents = []
    for (name, command_line, user, host, _), moment in zip(
        EVENTS * (BACKFILL_DAYS + 1), moments, strict=True
    ):
        documents.append(
            {
                "@timestamp": stamp(moment),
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
    documents.append(anchor(midnight, "e2e.process"))
    bulk(STREAM, documents)
    return len(documents)


def fixed(midnight: datetime) -> list[str]:
    """The deterministic index, on the three whole days before today; the days (UTC dates)."""
    request("DELETE", f"/{FIXED}", ok=(404,))
    request("PUT", f"/{FIXED}", json.dumps({"mappings": MAPPINGS}).encode())
    days = [midnight - timedelta(days=BACKFILL_DAYS - offset) for offset in range(BACKFILL_DAYS)]
    documents = []
    for day in days:
        base = day + timedelta(hours=10)
        for offset, category, name, command_line, user, host, destination in FIXED_EVENTS:
            document: dict = {
                "@timestamp": stamp(base + timedelta(seconds=offset)),
                "event": {
                    "category": [category],
                    "type": ["start" if category == "process" else "connection"],
                    "dataset": "e2e.fixed",
                },
                "user": {"name": user},
                "host": {"name": host},
                "message": f"{category} on {host}",
            }
            if name:
                document["process"] = {"name": name, "command_line": command_line}
            if destination:
                document["destination"] = {"ip": destination}
            documents.append(document)
    documents.append(anchor(midnight, "e2e.anchor"))
    bulk(FIXED, documents)
    return [day.strftime("%Y-%m-%d") for day in days]


def indicators(now: datetime) -> None:
    """The indicator match rule's indicators: one that the network events reach, one they do not."""
    request("DELETE", f"/{INDICATORS}", ok=(404,))
    request("PUT", f"/{INDICATORS}", json.dumps({"mappings": MAPPINGS}).encode())
    rows = [("10.0.0.5", "e2e known bad"), ("192.0.2.77", "e2e unseen")]
    bulk(
        INDICATORS,
        [
            {
                "@timestamp": stamp(now),
                "threat": {"indicator": {"type": "ipv4-addr", "ip": ip, "description": text}},
            }
            for ip, text in rows
        ],
    )


def main() -> int:
    now = datetime.now(UTC)
    midnight = now.replace(hour=0, minute=0, second=0, microsecond=0)
    count = recent(now, midnight)
    days = fixed(midnight)
    indicators(now)
    print(
        f"seeded {count} events into {STREAM}, {len(FIXED_EVENTS) * len(days)} into {FIXED} "
        f"(days {', '.join(days)}) and 2 indicators into {INDICATORS}",
        file=sys.stderr,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
