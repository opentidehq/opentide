"""Write docs/internal/splunk-2.0/goldens/ from the fixtures with the reference mapping.

    uv run python scripts/splunk_lab/goldens.py [--check]

Each fixture gets the requests a deploy sends: create, update (the same body), disable and
delete for the complete block; create and update for the minimal one. `--check` fails when a
written golden differs instead of rewriting it.
"""

from __future__ import annotations

import argparse
import json
import sys
import urllib.parse
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).parent))
from mapping import compile_block

ROOT = Path(__file__).parents[2] / "docs" / "internal" / "splunk-2.0"
COLLECTION = "https://<tenant:url>:<tenant:port>/servicesNS/nobody/<tenant:app>/saved/searches"
HEADERS = {
    "Authorization": "Splunk <tenant:token>",
    "Content-Type": "application/x-www-form-urlencoded",
}
# fixture: (steps, tenant). The minimal block deploys to a tenant without Enterprise Security.
STEPS = {
    "complete": (["create", "update", "disable", "delete"], {"enterprise_security": True}),
    "minimal": (["create", "update"], {}),
}


def request(name: str, form: dict[str, str], step: str) -> dict[str, object]:
    entity = f"{COLLECTION}/{urllib.parse.quote(name, safe='')}"
    if step == "create":
        return {
            "method": "POST",
            "url": COLLECTION,
            "body": {"name": name, **form},
            "headers": HEADERS,
        }
    if step == "update":
        return {"method": "POST", "url": entity, "body": form, "headers": HEADERS}
    if step == "disable":
        return {
            "method": "POST",
            "url": entity,
            "body": {**form, "disabled": "1"},
            "headers": HEADERS,
        }
    return {"method": "DELETE", "url": entity, "body": None, "headers": HEADERS}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    stale = []
    for fixture, (steps, tenant) in STEPS.items():
        rule = yaml.safe_load(
            (ROOT / "fixtures" / f"splunk-2.0-{fixture}.yaml").read_text(encoding="utf-8")
        )
        name, form = compile_block(rule, tenant)
        for step in steps:
            path = ROOT / "goldens" / f"rule-splunk-2.0-{fixture}.{step}.api.json"
            text = json.dumps(request(name, form, step), indent=2, ensure_ascii=False) + "\n"
            if path.exists() and path.read_text(encoding="utf-8") == text:
                continue
            stale.append(path.name)
            if not args.check:
                path.write_text(text, encoding="utf-8")
    print(("stale: " if args.check else "written: ") + (", ".join(stale) or "none"))
    sys.exit(1 if args.check and stale else 0)


if __name__ == "__main__":
    main()
