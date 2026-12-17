"""Which jobs of ``platform-e2e.yml`` run, from the filter the workflow was given.

    python3 -I scripts/platform_e2e/plan.py [--filter FILTER] [--event EVENT] [--github-output FILE]

``FILTER`` is a comma or space separated list of targets (``elastic-9.5``), groups (``stand-ins``,
``real-tenants``, ``containers``, ``elastic``, ``splunk``, ``graylog``, ``falco``), Falco versions
(``falco-0.45.2``) or ``all``; empty means ``all``. ``EVENT`` is the workflow's event: a
``pull_request`` never runs a real tenant (secrets do not reach it, and a change to the tier is
tested by what needs none).

Prints, and appends to ``--github-output``, ``containers`` (the matrix of container targets:
``{target, product, version}``), ``falco`` (versions), ``stand_ins`` and ``real_tenants``
(``true``/``false``), ``any`` (anything at all runs). Stdlib only.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parent))

import targets

FALCO_PINS = Path(__file__).resolve().parent / "containers" / "falco" / "pins.json"


def falco_versions() -> list[str]:
    """The Falco versions the end-to-end load runs: those of ``pins.json``."""
    return sorted(json.loads(FALCO_PINS.read_text(encoding="utf-8"))["versions"], reverse=True)


def plan(filter_text: str, event: str) -> dict[str, object]:
    """The outputs for *filter_text* on *event*; ``ValueError`` names an unknown token."""
    tokens = [t for t in re.split(r"[\s,]+", filter_text.strip()) if t] or ["all"]
    found = targets.registry()
    falco = falco_versions()
    containers: list[dict[str, str]] = []
    selected: set[str] = set()
    falco_selected: set[str] = set()
    unknown: list[str] = []
    for token in tokens:
        if token == "all":
            selected |= set(found)
            falco_selected |= set(falco)
        elif token == "falco":
            falco_selected |= set(falco)
        elif token.startswith("falco-") and token[6:] in falco:
            falco_selected.add(token[6:])
        else:
            names, bad = targets.expand([token], found)
            selected |= set(names)
            unknown += bad
    if unknown:
        raise ValueError(f"unknown target or group: {', '.join(unknown)}")
    stand_ins = real_tenants = False
    for name in sorted(selected):
        target = found[name]
        entry = target.job_entry()
        if entry is not None:
            containers.append(entry)
        member = targets.groups_of(target)
        stand_ins = stand_ins or "stand-ins" in member
        real_tenants = real_tenants or "real-tenants" in member
    # A group asked for by name runs its job even before its first member exists.
    stand_ins = stand_ins or "stand-ins" in tokens
    real_tenants = (real_tenants or "real-tenants" in tokens) and event != "pull_request"
    ordered = sorted(falco_selected, reverse=True)
    return {
        "containers": containers,
        "falco": ordered,
        "stand_ins": stand_ins,
        "real_tenants": real_tenants,
        "any": bool(containers or ordered or stand_ins or real_tenants),
    }


def _text(value: object) -> str:
    """A job output's text: ``true``/``false`` for a flag, compact JSON for the rest."""
    return (
        str(value).lower() if isinstance(value, bool) else json.dumps(value, separators=(",", ":"))
    )


def main(argv: list[str] | None = None) -> int:
    """The command line."""
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--filter", default="")
    parser.add_argument("--event", default="")
    parser.add_argument("--github-output", type=Path)
    args = parser.parse_args(argv)
    try:
        outputs = plan(args.filter, args.event)
    except ValueError as error:
        print(f"error: {error}", file=sys.stderr)
        return 2
    lines = [f"{key}={_text(value)}" for key, value in outputs.items()]
    print("\n".join(lines))
    if args.github_output:
        with args.github_output.open("a", encoding="utf-8") as handle:
            handle.write("\n".join(lines) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
