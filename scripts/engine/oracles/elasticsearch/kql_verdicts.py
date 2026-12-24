#!/usr/bin/env python3
"""What Elasticsearch's own KQL parser answers, for `crates/opentide-kuery/src/elasticsearch.rs`.

Usage: python3 scripts/engine/oracles/elasticsearch/kql_verdicts.py --old URL --new URL [--update]

Sends every query of `crates/testdata/oracles/elasticsearch/kql-verdicts.tsv` to two clusters
as `FROM t | WHERE KQL(...)`, over eight documents whose keyword fields `a`, `b` and `c` hold
every combination of `0` and `1`, and compares the row counts with the recorded ones: 8.19's
(`--old`) and 9.2's or later (`--new`). `-1` is a query whose KQL Elasticsearch refuses. `--update`
records what the clusters answer. Each cluster's index `t` is replaced.
"""

import argparse
import json
import sys
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from itertools import repeat
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "scripts" / "ci"))
from compared import compared

VERDICTS = (
    Path(__file__).resolve().parents[4] / "crates/testdata/oracles/elasticsearch/kql-verdicts.tsv"
)
TIMEOUT = 30


def request(method: str, url: str, body: str, content_type: str = "application/json") -> dict:
    """The JSON answer of one request, an error's included."""
    req = urllib.request.Request(url, body.encode(), {"content-type": content_type}, method=method)
    try:
        with urllib.request.urlopen(req, timeout=TIMEOUT) as answer:
            return json.load(answer)
    except urllib.error.HTTPError as error:
        return json.load(error)


def create_index(url: str) -> None:
    """The eight documents, in a new index `t`."""
    request("DELETE", f"{url}/t", "")
    keyword = {"type": "keyword"}
    mapping = {"mappings": {"properties": {"a": keyword, "b": keyword, "c": keyword}}}
    request("PUT", f"{url}/t", json.dumps(mapping))
    lines = []
    for i in range(8):
        lines.append(json.dumps({"index": {"_id": str(i)}}))
        lines.append(json.dumps({"a": str(i & 1), "b": str(i >> 1 & 1), "c": str(i >> 2 & 1)}))
    bulk = "\n".join(lines) + "\n"
    answer = request("POST", f"{url}/t/_bulk?refresh=true", bulk, "application/x-ndjson")
    if answer.get("errors") is not False:
        sys.exit(f"{url}: the documents were not indexed: {answer}")


def rows(url: str, query: str) -> int:
    """How many documents the query selects, or -1 when Elasticsearch refuses its KQL."""
    esql = f"FROM t | WHERE KQL({json.dumps(query, ensure_ascii=False)}) | LIMIT 100"
    answer = request("POST", f"{url}/_query", json.dumps({"query": esql}))
    if "values" in answer:
        return len(answer["values"])
    # A bad `\\u` escape fails past the grammar, when the string is read.
    reason = json.dumps(answer)
    if "Failed to parse KQL query" in reason or "failed to create query" in reason:
        return -1
    sys.exit(f"{url}: {query!r}: {answer}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--old", required=True, help="an 8.19 cluster's URL")
    parser.add_argument("--new", required=True, help="a 9.2 or later cluster's URL")
    parser.add_argument("--update", action="store_true", help="record the answers")
    args = parser.parse_args()

    lines = VERDICTS.read_text(encoding="utf-8").splitlines()
    head = [line for line in lines if line.startswith("#")]
    recorded = [line for line in lines if not line.startswith("#")]
    queries = [json.loads(line.split("\t", 2)[2]) for line in recorded]
    for url in (args.old, args.new):
        create_index(url)
    with ThreadPoolExecutor(8) as pool:
        old = list(pool.map(rows, repeat(args.old), queries))
        new = list(pool.map(rows, repeat(args.new), queries))
    found = [
        f"{o}\t{n}\t{json.dumps(q, ensure_ascii=False)}"
        for o, n, q in zip(old, new, queries, strict=True)
    ]
    if args.update:
        VERDICTS.write_text("\n".join([*head, *found]) + "\n", encoding="utf-8")
        return 0
    differ = [(was, now) for was, now in zip(recorded, found, strict=True) if was != now]
    for was, now in differ:
        print(f"recorded {was}\n     now {now}")
    print(f"{len(found)} queries, {len(differ)} differ")
    compared("oracle.elasticsearch.kql-verdicts", len(found))
    return 1 if differ else 0


if __name__ == "__main__":
    sys.exit(main())
