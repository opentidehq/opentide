"""V13 of RFC 0026: send the reference mapping's requests to a lab Splunk and diff the read-back.

For each fixture: create, update with the same body, then (complete block) update
from the block with every optional field removed, disable and delete. After each
step every setting sent must read back unchanged through REST.

    python scripts/splunk_lab/verify.py https://127.0.0.1:8089 [--container splunk94]
"""

from __future__ import annotations

import argparse
import copy
import sys
from pathlib import Path
from typing import Any

import yaml

sys.path.insert(0, str(Path(__file__).parent))
from mapping import compile_block
from splunk_rest import Splunk, messages

FIXTURES = Path(__file__).parents[2] / "docs" / "internal" / "splunk-2.0" / "fixtures"


def mismatches(splunk: Splunk, name: str, sent: dict[str, str]) -> list[tuple[str, str, str]]:
    held = splunk.read(name)
    wrong = []
    for key, value in sent.items():
        if key == "actions":
            listed = {a.strip() for a in str(held.get("actions", "")).split(",") if a.strip()}
            if listed != {a for a in value.split(",") if a}:
                wrong.append((key, value, str(held.get("actions"))))
            continue
        got = held.get(key)
        got = ("1" if got else "0") if isinstance(got, bool) else ("" if got is None else str(got))
        if got != value:
            wrong.append((key, value, got))
    return wrong


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("base")
    parser.add_argument("--container")
    parser.add_argument("--user", default="admin")
    parser.add_argument("--password", default="opentide-lab-pw1")
    args = parser.parse_args()
    splunk = Splunk(args.base, args.user, args.password, args.container)
    failed = False

    def step(label: str, name: str, form: dict[str, str], reply: tuple[int, Any]) -> None:
        nonlocal failed
        status, body = reply
        wrong = mismatches(splunk, name, form) if status < 300 else []
        failed |= status >= 300 or bool(wrong)
        print(f"{label:16} HTTP {status} messages={messages(body)} mismatches={wrong}")

    for label, es in (("complete", True), ("minimal", False)):
        rule = yaml.safe_load((FIXTURES / f"splunk-2.0-{label}.yaml").read_text(encoding="utf-8"))
        tenant = {"enterprise_security": es}
        name, form = compile_block(rule, tenant)
        splunk.delete(name)
        step(f"{label} create", name, form, splunk.create(name, form))
        step(f"{label} update", name, form, splunk.update(name, form))
        if label == "complete":
            stripped = copy.deepcopy(rule)
            block = stripped["configurations"]["splunk"]
            for key in (
                "schedule",
                "trigger",
                "actions",
                "enterprise_security",
                "advanced",
                "run_as",
            ):
                block.pop(key, None)
            _, bare = compile_block(stripped, tenant)
            step("fields removed", name, bare, splunk.update(name, bare))
            block["status"] = "DISABLED"
            _, off = compile_block(stripped, tenant)
            step("disable", name, off, splunk.update(name, off))
    for label in ("complete", "minimal"):
        rule = yaml.safe_load((FIXTURES / f"splunk-2.0-{label}.yaml").read_text(encoding="utf-8"))
        name, _ = compile_block(rule, {"enterprise_security": label == "complete"})
        status, _ = splunk.delete(name)
        print(f"{label + ' delete':16} HTTP {status}")
        failed |= status >= 300
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
