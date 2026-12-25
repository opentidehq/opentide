"""The Rust test shards' weights: what each crate costs a shard of ci.yml's `rust-tests`.

    python scripts/ci/shard_weights.py JUNIT... CARGO_TIMING_HTML > scripts/ci/shard-weights.json

JUNIT is each of nextest's reports of a push (its `nextest-junit-*` artifacts, profile `ci`), and
CARGO_TIMING_HTML its whole build (`cargo-timings-0`). A crate's weight, in minutes, is the compile
of its test targets on the runner's four cores (sccache caches no test binary, so every shard pays
for its own) plus its tests on eight threads: those a pull request runs (`minutes`), or all
(`push`).
`scripts/ci/changes.py` packs the affected crates into shards by these weights. A stale weight only
unbalances the shards; a crate missing from the file weighs DEFAULT. `binary_minutes` and
`binary_push` hold the same for each test binary of the crates `changes.py` splits.
"""

from __future__ import annotations

import json
import re
import sys
import tomllib
import xml.etree.ElementTree as ET
from collections import defaultdict
from collections.abc import Callable, Iterable, Iterator
from fnmatch import translate
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

#: The runner's cores (compiles) and nextest's threads (tests).
CORES = 4
THREADS = 8
#: The crates split over several shards: `changes.SPLIT`'s, which reads this script's output.
SPLIT = ("opentide-cli",)

#: Whether a filter holds a test: its binary's id (`crate::target`) and its name.
Filter = Callable[[str, str], bool]
_TOKEN = re.compile(
    r"\s*(?:(?P<operator>not\b|[()&|])"
    r"|(?P<set>binary_id|test)\((?:/(?P<regex>(?:[^/\\]|\\.)*)/|(?P<text>[^/)][^)]*))\))"
)


def parse_filter(text: str) -> Filter:
    """A nextest filterset of the kind .config/nextest.toml writes: `binary_id()` and `test()` with
    a `/regex/`, an `=exact` name or nextest's default (a glob; a substring), joined by `not`, `&`,
    `|` and parentheses. SystemExit on anything else: a filter read wrong would weigh wrong."""
    tokens: list[re.Match[str]] = []
    end = 0
    while text[end:].strip():
        token = _TOKEN.match(text, end)
        if token is None:
            raise SystemExit(f"a filterset this script cannot read, from {text[end:].strip()[:60]}")
        tokens.append(token)
        end = token.end()

    def taken(operator: str) -> bool:
        if tokens and tokens[0]["operator"] == operator:
            tokens.pop(0)
            return True
        return False

    def union() -> Filter:
        parts = [intersection()]
        while taken("|"):
            parts.append(intersection())
        return lambda binary, name: any(part(binary, name) for part in parts)

    def intersection() -> Filter:
        parts = [term()]
        while taken("&"):
            parts.append(term())
        return lambda binary, name: all(part(binary, name) for part in parts)

    def term() -> Filter:
        if taken("not"):
            inner = term()
            return lambda binary, name: not inner(binary, name)
        if taken("("):
            inner = union()
            if not taken(")"):
                raise SystemExit("a filterset with an open parenthesis")
            return inner
        if not tokens or tokens[0]["set"] is None:
            raise SystemExit("a filterset that ends before a term")
        return one_set(tokens.pop(0))

    parsed = union()
    if tokens:
        raise SystemExit(f"a filterset with a stray {tokens[0][0].strip()}")
    return parsed


def one_set(token: re.Match[str]) -> Filter:
    """`binary_id(...)` or `test(...)`."""
    of_binary = token["set"] == "binary_id"
    text = token["text"] or ""
    if token["regex"] is not None:
        matches = re.compile(token["regex"]).search
    elif text.startswith("="):
        matches = text[1:].__eq__
    elif of_binary:
        matches = re.compile(translate(text)).match
    else:
        matches = re.compile(re.escape(text)).search
    return lambda binary, name: bool(matches(binary if of_binary else name))


def pull_request_filter() -> Filter:
    """What the `pr` profile runs."""
    config = tomllib.loads((ROOT / ".config" / "nextest.toml").read_text(encoding="utf-8"))
    return parse_filter(config["profile"]["pr"]["default-filter"])


def every_test(binary: str, name: str) -> bool:
    """What a push runs."""
    return True


def test_times(junits: Iterable[str], kept: Filter) -> Iterator[tuple[str, str, float]]:
    """(binary id, name, seconds) of each test in the reports that *kept* holds."""
    for junit in junits:
        for case in ET.fromstring(junit).iter("testcase"):
            binary, name = case.get("classname") or "", case.get("name") or ""
            if kept(binary, name):
                yield binary, name, float(case.get("time") or 0)


def crate_of(binary: str) -> str:
    """The crate of a test binary's id."""
    return binary.split("::")[0]


def whole(binary: str) -> str:
    """The binary itself: what a split crate is weighed by."""
    return binary


def test_seconds(
    junits: Iterable[str], kept: Filter, part: Callable[[str], str] = crate_of
) -> dict[str, float]:
    """Each crate's (or other *part* of a binary's id) tests on THREADS threads, in seconds:
    their total over THREADS, or the longest one when that is longer."""
    total: dict[str, float] = defaultdict(float)
    longest: dict[str, float] = defaultdict(float)
    for binary, _, seconds in test_times(junits, kept):
        key = part(binary)
        total[key] += seconds
        longest[key] = max(longest[key], seconds)
    return {key: max(total[key] / THREADS, longest[key]) for key in total}


def compile_seconds(timing_html: str, part: Callable[[str], str] = crate_of) -> dict[str, float]:
    """Each workspace crate's (or other *part* of a binary's id) test targets' compile on CORES
    cores, in seconds."""
    found = re.search(r"const UNIT_DATA = (\[.*?\]);\n", timing_html, re.DOTALL)
    if found is None:
        raise SystemExit("no UNIT_DATA in the cargo timing report")
    seconds: dict[str, float] = defaultdict(float)
    for unit in json.loads(found.group(1)):
        if "(test)" in unit.get("target", ""):
            named = re.match(r' (\S+) "test"', unit["target"])
            binary = f"{unit['name']}::{named[1]}" if named else unit["name"]
            seconds[part(binary)] += unit["duration"] / CORES
    return dict(seconds)


def weights(
    junits: Iterable[str], timing_html: str, kept: Filter, part: Callable[[str], str] = crate_of
) -> dict[str, float]:
    """Minutes per crate (or other *part* of a binary's id), rounded to a hundredth."""
    tests, compiles = test_seconds(junits, kept, part), compile_seconds(timing_html, part)
    crates = sorted(set(tests) | set(compiles))
    return {c: round((tests.get(c, 0.0) + compiles.get(c, 0.0)) / 60, 2) for c in crates}


def split(binaries: dict[str, float]) -> dict[str, float]:
    """Those of the crates whose binaries `changes.py` deals out to several shards."""
    return {b: minutes for b, minutes in binaries.items() if crate_of(b) in SPLIT}


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    *junits, timing = (Path(a).read_text(encoding="utf-8") for a in argv)
    kept = pull_request_filter()
    tables = {
        "minutes": weights(junits, timing, kept),
        "push": weights(junits, timing, every_test),
        "binary_minutes": split(weights(junits, timing, kept, whole)),
        "binary_push": split(weights(junits, timing, every_test, whole)),
    }
    print(json.dumps(tables, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
