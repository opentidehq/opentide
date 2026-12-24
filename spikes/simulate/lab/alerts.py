# ruff: noqa: T201 -- a script for the terminal
"""The spike's rules as real Elastic detection rules, each twice.

"plain" is the rule as written, "range" has the range's exclusion.

alerts.py create <workspace> <simulate binary>   replaces the rules
alerts.py read <since, epoch seconds>            prints the alerts by rule, version and host
"""

import base64
import collections
import glob
import json
import os
import pathlib
import re
import subprocess
import sys
import urllib.error
import urllib.request

import yaml

AUTH = "Basic " + base64.b64encode(f"elastic:{os.environ['LAB_ES_PASSWORD']}".encode()).decode()


def call(method, url, body=None):
    r = urllib.request.Request(
        url,
        method=method,
        data=None if body is None else json.dumps(body).encode(),
        headers={
            "Authorization": AUTH,
            "Content-Type": "application/json",
            "kbn-xsrf": "lab",
            "elastic-api-version": "2023-10-31",
        },
    )
    try:
        return json.load(
            urllib.request.build_opener(urllib.request.ProxyHandler({})).open(r, timeout=60)
        )
    except urllib.error.HTTPError as e:
        return {"error": e.code, "text": e.read().decode()[:400]}


KB, ES = "http://127.0.0.1:5601", "http://127.0.0.1:9200"


def create(workspace, binary):
    out = subprocess.run(
        [binary, "show-deployed", "--workspace", workspace],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    deployed = {
        n: (json.loads(f), e)
        for n, f, e in re.findall(r"^(\S.*)\n  filter (.*)\n  esql   ?(.*)$", out, re.MULTILINE)
    }
    call("POST", KB + "/api/detection_engine/index")
    for f in sorted(glob.glob(workspace + "/rules/*.yaml")):
        r = yaml.safe_load(pathlib.Path(f).read_text(encoding="utf-8"))
        filters, esql = deployed[r["name"]]
        for version in ("plain", "range"):
            rid = f"{r['uuid']}::{version}"
            call("DELETE", f"{KB}/api/detection_engine/rules?rule_id={rid}")
            b = {
                "rule_id": rid,
                "name": r["name"],
                "description": version,
                "risk_score": 21,
                "severity": "low",
                "enabled": True,
                "tags": [version],
                "interval": r["schedule"]["every"],
                "from": "now-" + r["schedule"]["lookback"],
                "type": r["type"],
                "query": r["query"],
            }
            dont = [{"query_string": {"query": x}} for x in r.get("exclusions", [])]
            if r["type"] == "esql":
                b["language"] = "esql"
                if version == "range":
                    b["query"] += esql
            else:
                b["language"] = "eql" if r["type"] == "eql" else "lucene"
                b["index"] = ["auditbeat-*"]
                if version == "range":
                    dont += filters
                if dont:
                    b["filters"] = [
                        {"meta": {"alias": "excluded"}, "query": {"bool": {"must_not": dont}}}
                    ]
            a = call("POST", KB + "/api/detection_engine/rules", b)
            if "error" in a:
                print(version, r["name"], a)
    print("rules:", len(deployed) * 2)


def read(since):
    a = call(
        "POST",
        ES + "/.alerts-security.alerts-default/_search",
        {
            "size": 5000,
            "query": {
                "bool": {
                    "filter": [
                        {
                            "range": {
                                "@timestamp": {
                                    "gte": int(float(since) * 1000),
                                    "format": "epoch_millis",
                                }
                            }
                        }
                    ],
                    "must_not": [{"exists": {"field": "kibana.alert.building_block_type"}}],
                }
            },
            "_source": [
                "kibana.alert.rule.name",
                "kibana.alert.rule.tags",
                "host.name",
                "host",
                "kibana.alert.original_time",
            ],
        },
    )
    n = collections.Counter()
    for h in a["hits"]["hits"]:
        s = h["_source"]
        host = s.get("host.name") or (s.get("host") or {}).get("name") or "(no host)"
        n[
            s["kibana.alert.rule.name"],
            s["kibana.alert.rule.tags"][0],
            host if isinstance(host, str) else ",".join(host),
        ] += 1
    for k, v in sorted(n.items()):
        print(f"{k[0]:<54} {k[1]:<6} {k[2]:<14} {v}")
    r = call("GET", KB + "/api/detection_engine/rules/_find?per_page=100")
    for x in r["data"]:
        last = x.get("execution_summary", {}).get("last_execution", {})
        if last.get("status") != "succeeded":
            print(
                "rule status:",
                x["tags"],
                x["name"],
                last.get("status"),
                str(last.get("message"))[:200],
            )


if __name__ == "__main__":
    {"create": create, "read": read}[sys.argv[1]](*sys.argv[2:])
