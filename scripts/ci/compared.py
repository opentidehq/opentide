"""Fail a check that compared nothing, or far less than it usually does (#4762).

    python3 scripts/ci/compared.py <check> <count>

`minimums.toml`, beside this file, holds each check's minimum and says what is
counted. A check calls `compared(check, count)` where it runs, after it has
printed its own failures. The call prints `compared <check>: <count> (minimum
<n>)` and exits 1, with an `::error::`, when the count is below the minimum or
the check has no entry.

The standard library only.
"""

from __future__ import annotations

import argparse
import sys
import tomllib
from collections.abc import Sequence
from pathlib import Path

MINIMUMS = Path(__file__).resolve().parent / "minimums.toml"


def minimums(path: Path | None = None) -> dict[str, int]:
    """Each check's minimum."""
    return tomllib.loads((path or MINIMUMS).read_text(encoding="utf-8"))


def compared(check: str, count: int, path: Path | None = None) -> None:
    """State how much `check` compared; `SystemExit(1)` when that is below its minimum."""
    minimum = minimums(path).get(check)
    if minimum is None:
        print(f"::error::{check}: no minimum in scripts/ci/minimums.toml", flush=True)
        raise SystemExit(1)
    print(f"compared {check}: {count} (minimum {minimum})", flush=True)
    if count < minimum:
        print(
            f"::error::{check} compared {count}, below its minimum of {minimum}: an input "
            "vanished or a tool stopped answering (scripts/ci/minimums.toml)",
            flush=True,
        )
        raise SystemExit(1)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("check")
    parser.add_argument("count", type=int)
    args = parser.parse_args(argv)
    compared(args.check, args.count)
    return 0


if __name__ == "__main__":
    sys.exit(main())
