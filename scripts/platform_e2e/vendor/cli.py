"""Command line over the vendor modules, for a person debugging a run (the
harness uses the modules directly):

    python3 -I vendor/cli.py <elastic|splunk|graylog> get <rule_ref>        (exit 3 if absent)
    python3 -I vendor/cli.py <platform> list [prefix]
    python3 -I vendor/cli.py <platform> tamper <rule_ref> [what]
    python3 -I vendor/cli.py <platform> delete-all [prefix]

The environment is the one start.sh exported. Prints JSON on stdout; `get` and
`list` leave out each rule's `raw` unless --raw is given.
"""

from __future__ import annotations

import importlib
import json
import os
import sys
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))


def _trim(rule: dict[str, Any] | None, raw: bool) -> dict[str, Any] | None:
    if rule is None or raw:
        return rule
    return {key: value for key, value in rule.items() if key != "raw"}


def main(argv: list[str]) -> int:
    args = [a for a in argv if a != "--raw"]
    raw = len(args) != len(argv)
    if len(args) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    platform, command, rest = args[0], args[1], args[2:]
    module = importlib.import_module(f"vendor.{platform}")
    env = os.environ
    if command == "get" and len(rest) == 1:
        rule = module.get_rule(env, rest[0])
        print(json.dumps(_trim(rule, raw), indent=2))
        return 0 if rule is not None else 3
    if command == "list" and len(rest) <= 1:
        print(json.dumps([_trim(r, raw) for r in module.list_rules(env, *rest)], indent=2))
        return 0
    if command == "tamper" and 1 <= len(rest) <= 2:
        print(json.dumps(module.tamper(env, *rest), indent=2))
        return 0
    if command == "delete-all" and len(rest) <= 1:
        print(json.dumps({"deleted": module.delete_all(env, *rest)}))
        return 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
