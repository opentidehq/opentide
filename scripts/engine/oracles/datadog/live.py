#!/usr/bin/env python3
"""Record a live Datadog organisation's verdicts for crates/testdata/oracles/datadog/*.datadog.

Each probe is a query. It is sent twice (issue #1918, docs/internal/rfc-datadog-cloud-siem.md §16):

- as the one query of a threshold rule to ``POST /api/v2/security_monitoring/rules/test``, with
  the probe's events from ``events.json``. ``rules`` is ``OK`` when Datadog takes the rule
  and ``ERR`` when it answers 400 (opentide deploy then fails). ``matched`` is one digit per
  event, ``1`` when the query matched it, ``-`` when the rule was refused. Each event is
  wrapped in the same envelope (``message: probe``, ``ddsource: otprobe``, ``ddtags:
  env:probe``, ``service: otprobe``, ``hostname: probe-host``);
- to Logs Search, ``POST /api/v2/logs/events/search`` over the last 15 minutes. ``logs`` is
  ``OK`` or ``ERR`` (a 400; ``opentide query`` then reports Datadog's error).

The organisation needs Cloud SIEM activated and an application key with
``security_monitoring_rules_read``, ``security_monitoring_rules_write`` and ``logs_read_data``.
``/rules/test`` evaluates the query only, not the case condition, and creates nothing.
Logs Search allows 10 requests in 10 seconds, so the run takes about two minutes.

``crates/opentide-datadog/tests/live_verdicts.rs`` holds the engine to ``expected.tsv``
without an organisation. Without ``--write`` the run compares the live verdicts with the file
and exits 1 on a difference. Standard library only.

Usage:
    DD_API_KEY=... DD_APP_KEY=... [DD_SITE=datadoghq.eu] \\
        python3 -I scripts/engine/oracles/datadog/live.py [--write]
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
PROBES = ROOT / "crates" / "testdata" / "oracles" / "datadog"
EXPECTED = PROBES / "expected.tsv"
HEADER = ("probe", "rules", "logs", "matched")
ENVELOPE = {
    "ddsource": "otprobe",
    "ddtags": "env:probe",
    "hostname": "probe-host",
    "message": "probe",
    "service": "otprobe",
}
#: Logs Search: 10 requests in 10 seconds.
SEARCH_PACE = 1.1


def post(site: str, path: str, body: dict) -> tuple[int, object]:
    request = urllib.request.Request(
        f"https://api.{site}{path}",
        data=json.dumps(body).encode(),
        headers={
            "DD-API-KEY": os.environ["DD_API_KEY"],
            "DD-APPLICATION-KEY": os.environ["DD_APP_KEY"],
            "Content-Type": "application/json",
        },
        method="POST",
    )
    for attempt in range(5):
        try:
            with urllib.request.urlopen(request, timeout=60) as answer:
                return answer.status, json.load(answer)
        except urllib.error.HTTPError as error:
            text = error.read().decode(errors="replace")
            if error.code == 429 and attempt < 4:
                time.sleep(float(error.headers.get("x-ratelimit-reset", "5")) + 0.5)
                continue
            if error.code >= 500 and attempt < 4:
                time.sleep(2 + attempt * 2)
                continue
            return error.code, text
    raise RuntimeError(path)


def rule(query: str) -> dict:
    return {
        "name": "opentide probe",
        "type": "log_detection",
        "isEnabled": True,
        "queries": [
            {
                "query": query,
                "aggregation": "count",
                "groupByFields": [],
                "distinctFields": [],
                "name": "a",
            }
        ],
        "cases": [{"name": "", "status": "info", "condition": "a > 0", "notifications": []}],
        "options": {
            "detectionMethod": "threshold",
            "evaluationWindow": 300,
            "keepAlive": 300,
            "maxSignalDuration": 900,
        },
        "message": "opentide probe",
        "tags": [],
    }


def rules_verdict(site: str, query: str, events: list[dict]) -> tuple[str, str]:
    payloads = [
        {"expectedResult": True, "index": 0, "payload": {**ENVELOPE, **event}} for event in events
    ]
    status, doc = post(
        site,
        "/api/v2/security_monitoring/rules/test",
        {"rule": rule(query), "ruleQueryPayloads": payloads},
    )
    if status == 400:
        return "ERR", "-" * len(events)
    if status != 200 or not isinstance(doc, dict):
        sys.exit(f"rules/test answered {status} for {query!r}: {doc}")
    return "OK", "".join("1" if hit else "0" for hit in doc["results"])


def logs_verdict(site: str, query: str) -> str:
    time.sleep(SEARCH_PACE)
    body = {"filter": {"query": query, "from": "now-15m", "to": "now"}, "page": {"limit": 1}}
    status, doc = post(site, "/api/v2/logs/events/search", body)
    if status == 400:
        return "ERR"
    if status != 200:
        sys.exit(f"logs search answered {status} for {query!r}: {doc}")
    return "OK"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--write", action="store_true", help="rewrite expected.tsv")
    args = parser.parse_args()
    site = os.environ.get("DD_SITE", "datadoghq.eu")
    events = json.loads((PROBES / "events.json").read_text(encoding="utf-8"))
    names = sorted(p.name for p in PROBES.glob("*.datadog"))
    if sorted(events) != names:
        sys.exit("events.json and the .datadog probes name different files")
    rows = []
    for name in names:
        query = (PROBES / name).read_text(encoding="utf-8").removesuffix("\n")
        verdict, matched = rules_verdict(site, query, events[name])
        rows.append((name, verdict, logs_verdict(site, query), matched))
        print("\t".join(rows[-1]), flush=True)
    text = "".join("\t".join(row) + "\n" for row in [HEADER, *rows])
    if args.write:
        EXPECTED.write_text(text, encoding="utf-8")
        return 0
    recorded = EXPECTED.read_text(encoding="utf-8") if EXPECTED.exists() else ""
    if recorded == text:
        return 0
    print("the live verdicts differ from expected.tsv; rerun with --write", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
