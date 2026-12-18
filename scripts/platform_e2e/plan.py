"""Which jobs of ``platform-e2e.yml`` run, from the filter the workflow was given.

    python3 -I scripts/platform_e2e/plan.py [--filter FILTER] [--github-output FILE]

``FILTER`` is a comma or space separated list of targets (``elastic-9.5``), groups (``containers``,
``elastic``, ``splunk``, ``graylog``) or ``all``; empty means ``all``.

Prints, and appends to ``--github-output``, ``containers`` (the matrix of container targets:
``{target, product, version, start_env}``) and ``any`` (something runs at all). Stdlib only.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parent))

import targets


def plan(filter_text: str) -> dict[str, object]:
    """The outputs for *filter_text*; ``ValueError`` names an unknown token."""
    tokens = [t for t in re.split(r"[\s,]+", filter_text.strip()) if t] or ["all"]
    found = targets.registry()
    names, unknown = targets.expand(tokens, found)
    if unknown:
        raise ValueError(f"unknown target or group: {', '.join(unknown)}")
    containers = [entry for name in sorted(names) if (entry := found[name].job_entry()) is not None]
    return {"containers": containers, "any": bool(containers)}


def _text(value: object) -> str:
    """A job output's text: ``true``/``false`` for a flag, compact JSON for the rest."""
    return (
        str(value).lower() if isinstance(value, bool) else json.dumps(value, separators=(",", ":"))
    )


def main(argv: list[str] | None = None) -> int:
    """The command line."""
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--filter", default="")
    parser.add_argument("--github-output", type=Path)
    args = parser.parse_args(argv)
    try:
        outputs = plan(args.filter)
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
