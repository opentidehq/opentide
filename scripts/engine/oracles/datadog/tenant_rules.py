#!/usr/bin/env python3
"""Download a Datadog organisation's detection rules, and check their queries on Logs Search.

Datadog's default rules (about 1,000 Cloud SIEM rules, the partner rules included) are
proprietary: like the Terraform cassettes (docs/internal/rfc-datadog-cloud-siem.md §10) they
are measured, never vendored. This script writes them to a file outside the repository;
``crates/opentide-datadog/tests/tenant_rules.rs`` (ignored) runs the engine over that file.

``fetch`` pages ``GET /api/v2/security_monitoring/rules`` into ``--out``; a rule there is one
Datadog took, so every engine error on its query is a false rejection.

``search`` sends every distinct query of the dump to ``POST /api/v2/logs/events/search`` over
the last 15 minutes and records the answer (``OK``, or Datadog's 400 text) in ``--out``: a
query a rule takes and Logs Search refuses is one ``opentide query`` cannot run. Logs Search
allows 10 requests in 10 seconds, so 1,500 queries take about 30 minutes; an interrupted run
resumes from ``--out``.

``enable`` turns on every disabled rule that opentide does not manage, and writes the ids it
changed to ``--out`` (``disable`` with ``--ids`` turns them back off).

Usage:
    DD_API_KEY=... DD_APP_KEY=... [DD_SITE=datadoghq.eu] python3 -I \\
        scripts/engine/oracles/datadog/tenant_rules.py fetch --out /tmp/dd/rules.json
    ... tenant_rules.py search --rules /tmp/dd/rules.json --out /tmp/dd/search.json
    ... tenant_rules.py enable --out /tmp/dd/enabled.json
    ... tenant_rules.py disable --ids /tmp/dd/enabled.json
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

#: Logs Search: 10 requests in 10 seconds.
SEARCH_PACE = 1.05
RULES = "/api/v2/security_monitoring/rules"
MANAGED = "managed-by:opentide"


def call(method: str, path: str, body: object = None) -> tuple[int, object]:
    site = os.environ.get("DD_SITE", "datadoghq.eu")
    request = urllib.request.Request(
        f"https://api.{site}{path}",
        data=None if body is None else json.dumps(body).encode(),
        headers={
            "DD-API-KEY": os.environ["DD_API_KEY"],
            "DD-APPLICATION-KEY": os.environ["DD_APP_KEY"],
            "Content-Type": "application/json",
        },
        method=method,
    )
    for attempt in range(6):
        try:
            with urllib.request.urlopen(request, timeout=60) as answer:
                text = answer.read().decode()
                return answer.status, json.loads(text) if text else None
        except urllib.error.HTTPError as error:
            text = error.read().decode(errors="replace")
            if error.code == 429 and attempt < 5:
                time.sleep(float(error.headers.get("x-ratelimit-reset", "5")) + 0.5)
                continue
            if error.code >= 500 and attempt < 5:
                time.sleep(2 + attempt * 2)
                continue
            return error.code, text
    raise RuntimeError(path)


def fetch() -> list[dict]:
    rules: list[dict] = []
    page = 0
    while True:
        status, doc = call("GET", f"{RULES}?page%5Bsize%5D=100&page%5Bnumber%5D={page}")
        if status != 200 or not isinstance(doc, dict):
            sys.exit(f"GET rules answered {status}: {doc}")
        rules += doc["data"]
        page += 1
        if len(doc["data"]) < 100:
            return rules


def queries(rules: list[dict]) -> list[str]:
    seen: dict[str, None] = {}
    for rule in rules:
        for query in rule.get("queries") or []:
            text = query.get("query")
            if text and query.get("dataSource", "logs") == "logs":
                seen.setdefault(text, None)
    return list(seen)


def search(rules: list[dict], out: Path) -> dict[str, str]:
    done: dict[str, str] = json.loads(out.read_text(encoding="utf-8")) if out.exists() else {}
    todo = [q for q in queries(rules) if q not in done]
    print(f"{len(done)} recorded, {len(todo)} to go", flush=True)
    for n, query in enumerate(todo, 1):
        time.sleep(SEARCH_PACE)
        body = {"filter": {"query": query, "from": "now-15m", "to": "now"}, "page": {"limit": 1}}
        status, doc = call("POST", "/api/v2/logs/events/search", body)
        if status == 200:
            done[query] = "OK"
        elif status == 400:
            done[query] = str(doc)
        else:
            sys.exit(f"logs search answered {status}: {doc}")
        if n % 50 == 0 or n == len(todo):
            out.write_text(json.dumps(done, indent=1, ensure_ascii=False), encoding="utf-8")
            refused = sum(v != "OK" for v in done.values())
            print(f"{len(done)} checked, {refused} refused", flush=True)
    return done


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("action", choices=["fetch", "search", "enable", "disable"])
    parser.add_argument("--out", type=Path)
    parser.add_argument("--rules", type=Path)
    parser.add_argument("--ids", type=Path)
    args = parser.parse_args()
    if args.action == "fetch":
        rules = fetch()
        args.out.write_text(json.dumps(rules, ensure_ascii=False), encoding="utf-8")
        print(f"{len(rules)} rules, {len(queries(rules))} distinct log queries")
    elif args.action == "search":
        search(json.loads(args.rules.read_text(encoding="utf-8")), args.out)
    elif args.action == "enable":
        changed = []
        for rule in fetch():
            if rule["isEnabled"] or MANAGED in (rule.get("tags") or []):
                continue
            status, doc = call("PUT", f"{RULES}/{rule['id']}", {"isEnabled": True})
            if status != 200:
                sys.exit(f"PUT {rule['id']} answered {status}: {doc}")
            changed.append(rule["id"])
        args.out.write_text(json.dumps(changed), encoding="utf-8")
        print(f"enabled {len(changed)} rules")
    else:
        ids = json.loads(args.ids.read_text(encoding="utf-8"))
        for rule_id in ids:
            status, doc = call("PUT", f"{RULES}/{rule_id}", {"isEnabled": False})
            if status != 200:
                sys.exit(f"PUT {rule_id} answered {status}: {doc}")
        print(f"disabled {len(ids)} rules")
    return 0


if __name__ == "__main__":
    sys.exit(main())
