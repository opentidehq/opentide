"""Catch slow drift in the throughput counts (nightly.yml's `throughput-drift`, #2507).

`cargo xtask throughput --check` holds each count to its budget within
`DRIFT_TOLERANCE` (xtask/src/throughput.rs), over and under, where the budgets
were recorded. A gain or a creep must be recorded in the pull request that
made it, so on the pinned image this finds nothing; it is the backstop for what
the gate cannot see: two pull requests that each pass against the base and
together do not, a push straight to the base branch, a budget file that went
stale after a change to the runner image, or the gate's 3% band on an
environment other than the one the budgets name. It looks at what gets
through: a count more than THRESHOLD_PERCENT away from its budget, on the same
side, in each of the last RUNS counted pushes to the base branch (#2507). The
threshold is the gate's: tests/test_ci/test_throughput_drift.py holds them equal.

Each push whose throughput job ran leaves ``counts.json`` (xtask's
``counts_json``: every count beside the budget it was held to) as the
``throughput-counts`` artifact. A budget recorded between two runs starts the
drift over, because each file carries its own.

Usage (nightly.yml sets the environment)::

    python scripts/ci/throughput_drift.py [--threshold 1.0] [--runs 3] [DIR]

Downloads the artifacts into DIR (default ``throughput-history``), prints a
Markdown report (also appended to ``GITHUB_STEP_SUMMARY``), and exits 1 when a
count drifts, so the nightly's report files the issue.

A run that could not compare says so and never that nothing drifted. Fewer than
RUNS counted pushes (a history that just began again), or runs on different
environments, are a warning: exit 0. A counts file that is missing, unreadable
or without instruction counts, or runs that share none, fail: exit 1.

Environment: ``GITHUB_REPOSITORY``, ``BASE_BRANCH`` (default ``development``)
and ``GH_TOKEN`` for the gh command line.

The standard library only.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any

#: The artifact ci.yml's `throughput` job uploads on a push to the base branch.
ARTIFACT = "throughput-counts"
#: The file inside it, and the layout xtask writes (`COUNTS_SCHEMA`).
COUNTS_FILE = "counts.json"
SCHEMA = 1
#: How far from its budget a count is before it drifts: the gate's own
#: DRIFT_TOLERANCE (1%), so a count the gate would refuse is one this reports.
THRESHOLD_PERCENT = 1.0
#: How many consecutive counted pushes it takes.
RUNS = 3
#: How many artifacts to list: pushes whose job did not run have none.
LIMIT = 30

Gh = Callable[..., str]


def gh(*args: str) -> str:
    """Run the gh command line and return its standard output."""
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True).stdout


@dataclass(frozen=True)
class Drift:
    """A count that stayed off its budget by more than the threshold, on one side."""

    language: str
    key: str
    #: The change from the budget of each run, newest first, in percent.
    changes: tuple[float, ...]

    @property
    def rising(self) -> bool:
        return self.changes[0] > 0

    @property
    def smallest(self) -> float:
        """The run closest to the budget: what the drift certainly is."""
        return min(self.changes, key=abs)


def load(path: Path) -> dict[str, Any]:
    document = json.loads(path.read_text(encoding="utf-8"))
    if document.get("schema") != SCHEMA:
        raise ValueError(f"{path}: schema {document.get('schema')!r}, expected {SCHEMA}")
    return document


def instruction_rows(document: Mapping[str, Any]) -> dict[tuple[str, str], float]:
    """Each instruction count's change from its budget, in percent.

    Allocator calls are held exactly (within 2 calls), so they cannot creep.
    """
    changes: dict[tuple[str, str], float] = {}
    for row in document["rows"]:
        if str(row["key"]).endswith("_allocations") or not row["budget"]:
            continue
        # Rounded: a count exactly on the threshold is not past it.
        changes[(row["language"], row["key"])] = round((row["count"] / row["budget"] - 1) * 100, 6)
    return changes


def shared_counts(documents: Sequence[Mapping[str, Any]]) -> set[tuple[str, str]]:
    """The instruction counts every run has."""
    runs = [set(instruction_rows(document)) for document in documents]
    return set.intersection(*runs) if runs else set()


def environments(documents: Sequence[Mapping[str, Any]]) -> list[str]:
    """The distinct environments of the runs, newest first."""
    return list(dict.fromkeys(str(d.get("environment")) for d in documents))


def find_drift(
    documents: Sequence[Mapping[str, Any]], threshold: float = THRESHOLD_PERCENT
) -> list[Drift]:
    """The counts off their budget by more than `threshold` percent, on one side, in every run.

    `documents` are the counts files, newest first. A run on another environment
    (valgrind, glibc, architecture) than the newest cannot be compared with it:
    with one among them there is no verdict until the runs agree again.
    """
    if len(environments(documents)) != 1:
        return []
    runs = [instruction_rows(document) for document in documents]
    drifted: list[Drift] = []
    for key in sorted(shared_counts(documents)):
        changes = tuple(run[key] for run in runs)
        if all(change > threshold for change in changes) or all(
            change < -threshold for change in changes
        ):
            drifted.append(Drift(key[0], key[1], changes))
    return drifted


def report(
    drifted: Sequence[Drift], documents: Sequence[Mapping[str, Any]], threshold: float
) -> str:
    shas = ", ".join(str(d.get("sha", ""))[:9] or "?" for d in documents)
    if not drifted:
        return (
            f"No throughput count is more than {threshold:g}% off its budget in each of "
            f"the last {len(documents)} counted pushes ({shas}); "
            f"{len(shared_counts(documents))} instruction counts compared.\n"
        )
    lines = [
        f"{len(drifted)} throughput count(s) stayed more than {threshold:g}% off their "
        f"budget in each of the last {len(documents)} counted pushes ({shas}). The gate "
        "refuses that in the pull request that moves it, so one of these got through: "
        "two pull requests that passed apart, a push to the base branch without a "
        "record, or a change of the runner image (#2507).",
        "",
        "| language | pass | direction | change per run, newest first |",
        "|---|---|---|---|",
    ]
    for d in drifted:
        direction = "rising" if d.rising else "falling"
        changes = ", ".join(f"{c:+.2f}%" for c in d.changes)
        lines.append(f"| {d.language} | {d.key} | {direction} | {changes} |")
    lines += [
        "",
        "Find the merge that moved each rising count (the Throughput job's table on each "
        "push to the base branch shows every count; `cargo xtask throughput --language "
        "<name>` counts one language), recover it if it was not intended, or record the "
        "budgets again with the reason: `cargo xtask throughput --record` on the pinned "
        'image (ADR 0014, `docs/engine/THROUGHPUT.md`, "Record the budgets"). A '
        "falling count is a gain to record the same way.",
    ]
    return "\n".join(lines) + "\n"


def counted_artifacts(run_gh: Gh, repo: str, branch: str) -> list[dict[str, Any]]:
    """The base branch's counts artifacts, newest first, expired ones left out."""
    listed = run_gh(
        "api",
        f"repos/{repo}/actions/artifacts?name={ARTIFACT}&per_page={LIMIT}",
        "--jq",
        ".artifacts | map({id, expired, run: .workflow_run.id, "
        "branch: .workflow_run.head_branch, created: .created_at}) | .[] | @json",
    )
    artifacts = [json.loads(line) for line in listed.splitlines() if line.strip()]
    artifacts = [a for a in artifacts if a["branch"] == branch and not a["expired"]]
    return sorted(artifacts, key=lambda a: a["created"], reverse=True)


def fetch(run_gh: Gh, repo: str, branch: str, runs: int, destination: Path) -> list[Path]:
    """Download the newest `runs` counts files into `destination`, newest first."""
    paths: list[Path] = []
    for artifact in counted_artifacts(run_gh, repo, branch)[:runs]:
        target = destination / str(artifact["run"])
        run_gh(
            "run", "download", str(artifact["run"]), "--repo", repo, "--name", ARTIFACT,
            "--dir", str(target),
        )  # fmt: skip
        paths.append(target / COUNTS_FILE)
    return paths


def say(text: str) -> None:
    """Print `text`, and add it to the step summary."""
    print(text)
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a", encoding="utf-8") as handle:
            handle.write(text + "\n")


def no_verdict(why: str, level: str = "warning") -> int:
    """Say that nothing was compared: a warning (exit 0) or an error (exit 1)."""
    say(f"Throughput drift could not be checked: {why}.")
    print(f"::{level} title=Throughput drift not checked::{why}")
    return 1 if level == "error" else 0


def main(argv: Sequence[str] | None = None, run_gh: Gh = gh) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("directory", nargs="?", default="throughput-history", type=Path)
    parser.add_argument("--threshold", type=float, default=THRESHOLD_PERCENT)
    parser.add_argument("--runs", type=int, default=RUNS)
    args = parser.parse_args(argv)
    paths = fetch(
        run_gh,
        os.environ["GITHUB_REPOSITORY"],
        os.environ.get("BASE_BRANCH", "development"),
        args.runs,
        args.directory,
    )
    if len(paths) < args.runs:
        return no_verdict(f"{len(paths)} counted push(es) of {args.runs} needed, no verdict yet")
    try:
        documents = [load(path) for path in paths]
        empty = [str(p) for p, d in zip(paths, documents, strict=True) if not instruction_rows(d)]
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as error:
        return no_verdict(f"unreadable counts ({type(error).__name__}: {error})", "error")
    if empty:
        return no_verdict(f"no instruction count in {', '.join(empty)}", "error")
    if len(found := environments(documents)) > 1:
        return no_verdict(f"the runs' environments differ: {'; '.join(found)}")
    if not shared_counts(documents):
        return no_verdict("the runs share no instruction count", "error")
    drifted = find_drift(documents, args.threshold)
    say(report(drifted, documents, args.threshold))
    if drifted:
        print(f"::error::throughput: {len(drifted)} count(s) drifted past {args.threshold:g}%")
    return 1 if drifted else 0


if __name__ == "__main__":
    sys.exit(main())
