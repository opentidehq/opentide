"""The Rust test shards' weights: what each crate costs a shard of ci.yml's `rust-tests`.

    python scripts/ci/shard_weights.py JUNIT CARGO_TIMING_HTML > scripts/ci/shard-weights.json

JUNIT is nextest's report of a full run (a push's `nextest-junit-0` artifact, profile `ci`), and
CARGO_TIMING_HTML the build's `cargo-timings-0` artifact from that run. A crate's weight, in
minutes, is the compile of its test targets on the runner's four cores (sccache caches no test
binary, so every shard pays for its own) plus its tests on eight threads, without the tests of
SLOW seconds or more (the `pr` profile leaves those out). `scripts/ci/changes.py` packs the
affected crates into shards by these weights. A stale weight only unbalances the shards; a crate
missing from the file weighs DEFAULT.
"""

from __future__ import annotations

import json
import re
import sys
import xml.etree.ElementTree as ET
from collections import defaultdict
from pathlib import Path

#: A test this slow or slower is the `pr` profile's to leave out (.config/nextest.toml).
SLOW = 30.0
#: The runner's cores (compiles) and nextest's threads (tests).
CORES = 4
THREADS = 8
#: The CLI snapshots' generated cases are slow and stay in the pull request's run.
KEPT = ("opentide-cli::cli_snapshots",)


def test_seconds(junit: str) -> dict[str, float]:
    """Each crate's tests on THREADS threads, in seconds: their total over THREADS, or the
    longest one when that is longer."""
    total: dict[str, float] = defaultdict(float)
    longest: dict[str, float] = defaultdict(float)
    for case in ET.fromstring(junit).iter("testcase"):
        binary = case.get("classname") or ""
        seconds = float(case.get("time") or 0)
        if seconds >= SLOW and binary not in KEPT:
            continue
        crate = binary.split("::")[0]
        total[crate] += seconds
        longest[crate] = max(longest[crate], seconds)
    return {crate: max(total[crate] / THREADS, longest[crate]) for crate in total}


def compile_seconds(timing_html: str) -> dict[str, float]:
    """Each workspace crate's test targets' compile on CORES cores, in seconds."""
    found = re.search(r"const UNIT_DATA = (\[.*?\]);\n", timing_html, re.DOTALL)
    if found is None:
        raise SystemExit("no UNIT_DATA in the cargo timing report")
    seconds: dict[str, float] = defaultdict(float)
    for unit in json.loads(found.group(1)):
        if "(test)" in unit.get("target", ""):
            seconds[unit["name"]] += unit["duration"] / CORES
    return dict(seconds)


def weights(junit: str, timing_html: str) -> dict[str, float]:
    """Minutes per crate, rounded to a hundredth."""
    tests, compiles = test_seconds(junit), compile_seconds(timing_html)
    crates = sorted(set(tests) | set(compiles))
    return {c: round((tests.get(c, 0.0) + compiles.get(c, 0.0)) / 60, 2) for c in crates}


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    junit, timing = (Path(a).read_text(encoding="utf-8") for a in argv)
    print(json.dumps({"minutes": weights(junit, timing)}, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
