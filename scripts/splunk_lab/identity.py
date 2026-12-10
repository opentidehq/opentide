"""V15 to V17: can a saved search carry the rule's UUID somewhere other than its description?

Run against a lab Splunk (never a production one): it creates, edits and deletes saved
searches named `opentide id ...` in the search app.

    uv run python scripts/splunk_lab/identity.py https://localhost:8089 [--container splunk94]
"""

from __future__ import annotations

import argparse
import json
import sys
import urllib.parse
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from splunk_rest import Splunk

RULE = "6f1c2a3e-0000-4000-8000-00000000a001"
KEY = "action.opentide.param.rule_id"
META = "action.correlationsearch.metadata"
BASE = {"search": "index=_internal | head 1", "description": "Plain description, no marker."}


def lookup(splunk: Splunk, query: str) -> list[str]:
    """Names of every saved search a REST `search` filter returns, across apps and owners."""
    q = urllib.parse.quote(query, safe="")
    status, body = splunk.call("GET", f"/servicesNS/-/-/saved/searches?count=0&search={q}")
    return sorted(e["name"] for e in body.get("entry", [])) if status == 200 else [f"HTTP {status}"]


def show(label: str, value: object) -> None:
    print(f"{label:<44} {value}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("base")
    parser.add_argument("--container")
    parser.add_argument("--user", default="admin")
    parser.add_argument("--password", default="opentide-lab-pw1")
    args = parser.parse_args()
    splunk = Splunk(args.base, args.user, args.password, args.container)
    a, b = "opentide id A", "opentide id B renamed"
    for name in (a, b):
        splunk.delete(name)

    meta = json.dumps({"detection_id": RULE, "detection_version": "3"}, separators=(",", ":"))
    status, _ = splunk.create(a, {**BASE, KEY: RULE, META: meta})
    content = splunk.read(a)
    show("V15 create with both keys", status)
    show("  read back rule_id", content.get(KEY))
    show("  read back metadata", content.get(META))
    show("  actions", repr(content.get("actions")))
    show("  stored conf keys", sorted(k for k in splunk.stored(a) if k.startswith("action.")))

    splunk.update(a, {"description": "Edited as Splunk Web would, id not sent."})
    show("V15 kept after an update without it", splunk.read(a).get(KEY) == RULE)

    splunk.update(a, {"actions": "email", "action.email.to": "soc@example.com"})
    splunk.update(a, {"actions": ""})
    content = splunk.read(a)
    show("V15 kept after actions on, then all off", (content.get(KEY), content.get(META) == meta))

    show("V16 lookup rule_id=<uuid>", lookup(splunk, f"{KEY}={RULE}"))
    show("V16 lookup metadata=*<uuid>*", lookup(splunk, f"{META}=*{RULE}*"))
    show("V16 lookup free text <uuid>", lookup(splunk, RULE))

    status, _ = splunk.update(a, {"name": b, "search": "index=_internal | head 2"})
    show("V17 `name` on an update (no rename verb)", status)
    show(
        "  the old name keeps its search and id",
        (splunk.read(a).get("search"), splunk.read(a).get(KEY)),
    )
    show(
        "  a new saved search, without the id",
        (splunk.read(b).get("search"), splunk.read(b).get(KEY)),
    )
    splunk.delete(b)

    splunk.create(b, {**BASE, KEY: RULE})
    show("V17 rename: both found before delete", lookup(splunk, f"{KEY}={RULE}"))
    splunk.delete(a)
    show("V17 rename: after deleting the old name", lookup(splunk, f"{KEY}={RULE}"))

    status, _ = splunk.update(b, {KEY: ""})
    show("V17 clearing rule_id with an empty value", (status, splunk.read(b).get(KEY)))
    splunk.delete(b)


if __name__ == "__main__":
    main()
