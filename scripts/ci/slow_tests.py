"""The slow Rust tests, which a pull request leaves to the push (.github/AGENTS.md).

    python scripts/ci/slow_tests.py --write     # the list in .config/nextest.toml, made again
    python scripts/ci/slow_tests.py --check     # what crossed the limit since (nightly.yml)

Each push to the base branch runs every test and uploads nextest's reports, one a shard. The list
is the `pr` profile's `default-filter`: every test whose median over the last pushes is SLOW
seconds or more. Nobody edits it by hand. A listed test stays until it takes less than FAST, so one
near the limit does not come and go. The tests of KEPT binaries are never listed.

`--check` names each test on the wrong side of its limit in every one of the pushes, in the step's
summary. It warns when the slow tests that pull requests run add up to more than SPARE seconds, and
never fails: a slow test is no reason for a red night.

Both read the reports with the `gh` command line: GITHUB_REPOSITORY (default opentidehq/opentide),
BASE_BRANCH (default development), GH_TOKEN. `--reports DIR` reads them from a folder instead, one
subfolder a push.

The standard library only.
"""

from __future__ import annotations

import argparse
import io
import json
import os
import re
import statistics
import subprocess
import sys
import zipfile
from collections import defaultdict
from collections.abc import Callable, Collection, Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import shard_weights

ROOT = Path(__file__).resolve().parents[2]
CONFIG = ROOT / ".config" / "nextest.toml"

#: A test of SLOW seconds or more is the push's; a listed one of less than FAST is the pull
#: request's again.
SLOW = 10.0
FAST = 7.0
#: The pushes `--write` and `--check` read.
RUNS = 5
#: How many seconds of slow tests a pull request may run before `--check` warns.
SPARE = 300.0
#: The test binaries a pull request runs whole, and why.
KEPT: Mapping[str, str] = {
    "opentide-cli::cli_snapshots": "what a command prints: the tests that fail most",
}
#: The artifacts ci.yml's `rust-tests` uploads, one a shard.
ARTIFACT = "nextest-junit-"
BEGIN = "# slow_tests.py --write: begin"
END = "# slow_tests.py --write: end"

#: A test: its binary's id (`crate::target`) and its name.
Test = tuple[str, str]
#: One push: each test's seconds.
Run = Mapping[Test, float]
Gh = Callable[..., bytes]


def gh(*args: str) -> bytes:
    """Run the gh command line and return its standard output."""
    return subprocess.run(["gh", *args], check=True, capture_output=True).stdout


def read_run(junits: Iterable[str]) -> dict[Test, float]:
    """The tests of one push, from its shards' reports."""
    return {
        (binary, name): seconds
        for binary, name, seconds in shard_weights.test_times(junits, shard_weights.every_test)
    }


def fetch(run_gh: Gh, repo: str, branch: str, runs: int) -> list[dict[Test, float]]:
    """The last *runs* successful pushes to *branch*, newest first. A failed push is left out: a
    shard that broke has no report, or half of one."""
    listed = run_gh(
        "api",
        f"repos/{repo}/actions/workflows/ci.yml/runs"
        f"?branch={branch}&event=push&status=success&per_page={runs}",
        "--jq",
        "[.workflow_runs[].id]",
    )
    found = []
    for run in json.loads(listed):
        artifacts = json.loads(
            run_gh(
                "api",
                f"repos/{repo}/actions/runs/{run}/artifacts?per_page=100",
                "--jq",
                "[.artifacts[] | {id, name, expired}]",
            )
        )
        junits = []
        for artifact in artifacts:
            if artifact["name"].startswith(ARTIFACT) and not artifact["expired"]:
                packed = run_gh("api", f"repos/{repo}/actions/artifacts/{artifact['id']}/zip")
                with zipfile.ZipFile(io.BytesIO(packed)) as archive:
                    junits += [archive.read(name).decode() for name in archive.namelist()]
        if junits:
            found.append(read_run(junits))
    return found


def read_folder(folder: Path) -> list[dict[Test, float]]:
    """The pushes saved in *folder*, one subfolder each."""
    pushes = sorted((p for p in folder.iterdir() if p.is_dir()), reverse=True)
    runs = [read_run(p.read_text(encoding="utf-8") for p in d.rglob("junit.xml")) for d in pushes]
    return [run for run in runs if run]


def is_kept(test: Test) -> bool:
    """Whether a pull request runs *test* however slow it is."""
    return test[0] in KEPT


def slow_tests(runs: Sequence[Run], listed: Collection[Test]) -> list[Test]:
    """What the list is to hold: the tests of the newest push whose median is SLOW or more, or
    FAST or more when they are *listed* already."""
    slow = []
    for test in runs[0]:
        median = statistics.median(run[test] for run in runs if test in run)
        if not is_kept(test) and median >= (FAST if test in listed else SLOW):
            slow.append(test)
    return sorted(slow)


def filterset(slow: Iterable[Test]) -> str:
    """The nextest filterset of every test but *slow*: a line a binary."""
    names: dict[str, list[str]] = defaultdict(list)
    for binary, name in slow:
        if not re.fullmatch(r"[\w:]+", name):
            raise SystemExit(f"a test name this script cannot write as a regex: {name}")
        names[binary].append(name)
    if not names:
        return "all()"
    lines = [
        f"(binary_id(={binary}) & test(/^({'|'.join(sorted(tests))})$/))"
        for binary, tests in sorted(names.items())
    ]
    return "not (\n    " + "\n    | ".join(lines) + "\n)"


def with_list(config: str, slow: Iterable[Test]) -> str:
    """*config* (.config/nextest.toml) with the list between its two marks."""
    head, begin, rest = config.partition(BEGIN + "\n")
    _, end, tail = rest.partition(END + "\n")
    if not begin or not end:
        raise SystemExit(f"{CONFIG.name} has no `{BEGIN}` and `{END}`")
    # A literal string: a regex's backslashes stay as they are.
    return f"{head}{begin}default-filter = '''\n{filterset(slow)}\n'''\n{end}{tail}"


@dataclass(frozen=True)
class Crossed:
    """The tests on the wrong side of the limit in every push, with their median seconds."""

    slow: Mapping[Test, float] = field(default_factory=dict)
    fast: Mapping[Test, float] = field(default_factory=dict)

    @property
    def spent(self) -> float:
        """The seconds of slow tests a pull request runs."""
        return sum(self.slow.values())


def crossed(runs: Sequence[Run], in_pull_request: shard_weights.Filter) -> Crossed:
    """The tests a pull request runs that took SLOW or more in every one of *runs*, and those it
    leaves out that took less than FAST."""
    slow, fast = {}, {}
    for test in sorted(set.intersection(*(set(run) for run in runs))):
        seconds = [run[test] for run in runs]
        if in_pull_request(*test):
            if min(seconds) >= SLOW and not is_kept(test):
                slow[test] = statistics.median(seconds)
        elif max(seconds) < FAST:
            fast[test] = statistics.median(seconds)
    return Crossed(slow, fast)


def report(found: Crossed, runs: int) -> str:
    """The check's Markdown."""
    lines = [
        f"Slow Rust tests, over the last {runs} pushes: pull requests run {len(found.slow)} of "
        f"{SLOW:g} s or more ({found.spent:.0f} s of tests, {SPARE:g} at most), and leave out "
        f"{len(found.fast)} of less than {FAST:g} s.",
    ]
    for title, tests in (("Slow, and run", found.slow), ("Fast, and left out", found.fast)):
        if tests:
            lines += ["", f"| {title} | s |", "|---|---:|"]
            by_time = sorted(tests.items(), key=lambda test: -test[1])
            lines += [f"| `{binary} {name}` | {s:.0f} |" for (binary, name), s in by_time]
    if found.slow or found.fast:
        again = "`python scripts/ci/slow_tests.py --write`"
        lines += ["", f"Make a slow test faster or split it, or make the list again: {again}."]
    return "\n".join(lines) + "\n"


def check(runs: Sequence[Run]) -> int:
    """`--check`: the report, and a warning when pull requests run too much of the slow tests."""
    found = crossed(runs, shard_weights.pull_request_filter())
    text = report(found, len(runs))
    print(text)
    if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(summary, "a", encoding="utf-8") as handle:
            handle.write(text + "\n")
    if found.spent > SPARE:
        print(
            f"::warning::pull requests run {found.spent:.0f} s of slow tests, {SPARE:g} at most: "
            "make them faster, or run scripts/ci/slow_tests.py --write"
        )
    return 0


def write(runs: Sequence[Run], path: Path = CONFIG) -> int:
    """`--write`: the list, made from *runs*."""
    config = path.read_text(encoding="utf-8")
    kept = shard_weights.pull_request_filter()
    listed = {test for test in runs[0] if not kept(*test)}
    slow = slow_tests(runs, listed)
    path.write_text(with_list(config, slow), encoding="utf-8")
    seconds = sum(runs[0][test] for test in slow)
    print(f"{len(slow)} of {len(runs[0])} tests are the push's, {seconds / 60:.0f} minutes of them")
    return 0


def main(argv: Sequence[str] | None = None, run_gh: Gh = gh) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--write", action="store_true", help="make the list again")
    action.add_argument("--check", action="store_true", help="say what crossed the limit")
    parser.add_argument("--reports", type=Path, metavar="DIR", help="read the reports from DIR")
    args = parser.parse_args(argv)
    if args.reports is not None:
        runs = read_folder(args.reports)
    else:
        repo = os.environ.get("GITHUB_REPOSITORY", "opentidehq/opentide")
        runs = fetch(run_gh, repo, os.environ.get("BASE_BRANCH", "development"), RUNS)
    if len(runs) < RUNS:
        level = "error" if args.write else "warning"
        print(
            f"::{level}::{len(runs)} pushes with test reports, of {RUNS} needed: nothing compared"
        )
        return 1 if args.write else 0
    return write(runs) if args.write else check(runs)


if __name__ == "__main__":
    sys.exit(main())
