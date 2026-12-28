"""Find the benchmarks' reference: the base branch's last results (bench.yml).

The benchmarks run in two workflows: nightly.yml calls bench.yml (its
`benchmarks` job), so the job is named ``Benchmarks / Benchmarks (<engine>)``
and the run and its artifacts belong to nightly.yml; and Run workflow on bench.yml
runs it alone (``Benchmarks (<engine>)``). The references are the newest
``RESULTS`` runs of either on the base branch whose job for this engine
succeeded on this run's CPU model: GitHub's runners of one class come on
several CPU generations, and a 10% rule across two of them measures the
hardware. ``cargo xtask bench --check`` holds each command to the median of
them; with fewer it compares with the newest alone as advice only, reported
and never failed (xtask/src/bench/check.rs, ``REFERENCE_RESULTS``): one fast
runner's result is never the reference on its own (#3733). A job that
failed its check is never a reference, so a regression stays red until it
is fixed or the budgets are re-recorded on purpose.

A run's reference is its ``bench-<engine>`` artifact. A job that failed, or
left a time to a second machine, uploads ``bench-<engine>-no-reference``
instead: a run without the artifact is passed over.

Usage (bench.yml sets the environment)::

    python scripts/ci/bench_reference.py bench.json previous

Writes ``previous/bench.json``, a JSON array of the reports found (newest
first), when it finds one; exits 0 either way.

Environment: ``GITHUB_REPOSITORY``, ``GITHUB_RUN_ID``, ``BASE_BRANCH``,
``ENGINE``, and ``GH_TOKEN`` for the gh command line.

The standard library only.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from collections.abc import Callable, Iterable, Mapping
from pathlib import Path
from typing import Any

#: The workflows whose runs can hold benchmark results. ci.yml's: the nights
#: before nightly.yml had its own schedule (2026-12), whose results stay the
#: reference until a newer night's replaces them.
WORKFLOWS = ("nightly.yml", "bench.yml", "ci.yml")
#: Runs that measure the branch as it is (never a pull request's). A push runs
#: no benchmarks, and on a busy branch its runs would crowd the nightly out of
#: the newest LIMIT: each event is listed on its own.
EVENTS = ("schedule", "workflow_dispatch")
#: How many runs of each workflow and event to look through.
LIMIT = 50
#: How many results on this run's CPU model to gather: xtask's
#: ``REFERENCE_RESULTS``, the count a command is held to the median of.
RESULTS = 3

Gh = Callable[..., str]


def gh(*args: str) -> str:
    """Run the gh command line and return its standard output."""
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True).stdout


def candidate_runs(run_gh: Gh, repo: str, branch: str, this_run: str) -> list[str]:
    """The base branch's runs of either workflow, newest first, never this run."""
    runs: list[dict[str, Any]] = []
    for workflow in WORKFLOWS:
        for event in EVENTS:
            listed = run_gh(
                "run",
                "list",
                "--repo",
                repo,
                "--workflow",
                workflow,
                "--branch",
                branch,
                "--event",
                event,
                "--limit",
                str(LIMIT),
                "--json",
                "databaseId,event,createdAt",
            )
            runs += [run for run in json.loads(listed or "[]") if run["event"] == event]
    runs.sort(key=lambda run: run["createdAt"], reverse=True)
    return [str(run["databaseId"]) for run in runs if str(run["databaseId"]) != this_run]


def is_bench_job(name: str, engine: str) -> bool:
    """bench.yml's job for this engine, run alone or called from another workflow."""
    job = f"Benchmarks ({engine})"
    return name == job or name.endswith(f" / {job}")


def engine_succeeded(jobs: Iterable[Mapping[str, Any]], engine: str) -> bool:
    return any(
        is_bench_job(str(job.get("name", "")), engine) and job.get("conclusion") == "success"
        for job in jobs
    )


def run_jobs(run_gh: Gh, repo: str, run_id: str) -> list[dict[str, Any]]:
    # A nightly has about a hundred jobs: every page, one JSON object per line.
    out = run_gh(
        "api",
        "--paginate",
        f"repos/{repo}/actions/runs/{run_id}/jobs?per_page=100",
        "--jq",
        ".jobs[] | {name, conclusion} | @json",
    )
    return [json.loads(line) for line in out.splitlines() if line.strip()]


def cpu_model(path: Path) -> str:
    host = json.loads(path.read_text(encoding="utf-8")).get("host") or {}
    return str(host.get("cpu_model") or "")


def find_references(
    env: Mapping[str, str], current: Path, previous: Path, run_gh: Gh = gh
) -> list[str]:
    """Gather up to ``RESULTS`` references into ``previous``; return their run ids."""
    repo, engine = env["GITHUB_REPOSITORY"], env["ENGINE"]
    cpu = cpu_model(current)
    candidate = previous.with_name(previous.name + ".candidate")
    found: list[str] = []
    reports: list[Any] = []
    for run_id in candidate_runs(run_gh, repo, env["BASE_BRANCH"], env.get("GITHUB_RUN_ID", "")):
        try:
            jobs = run_jobs(run_gh, repo, run_id)
        except subprocess.CalledProcessError as error:
            # One run's jobs the API would not list (a transient error, a
            # rate limit) is not a reference; the next run may be.
            detail = (error.stderr or "").strip().splitlines()[-1:] or [""]
            print(f"::warning::the jobs of run {run_id} could not be listed: {detail[0]}")
            continue
        if not engine_succeeded(jobs, engine):
            continue
        shutil.rmtree(candidate, ignore_errors=True)
        try:
            run_gh(
                "run",
                "download",
                run_id,
                "--repo",
                repo,
                "--name",
                f"bench-{engine}",
                "--dir",
                str(candidate),
            )
        except subprocess.CalledProcessError:
            print(
                f"::warning::run {run_id} has no bench-{engine} artifact "
                "(expired, or its result is no reference)"
            )
            continue
        if cpu_model(candidate / "bench.json") == cpu:
            found.append(run_id)
            reports.append(json.loads((candidate / "bench.json").read_text(encoding="utf-8")))
            if len(found) == RESULTS:
                break
    shutil.rmtree(candidate, ignore_errors=True)
    if found:
        shutil.rmtree(previous, ignore_errors=True)
        previous.mkdir(parents=True)
        (previous / "bench.json").write_text(json.dumps(reports), encoding="utf-8")
    return found


def main(argv: list[str]) -> int:
    current, previous = Path(argv[1]), Path(argv[2])
    branch = os.environ["BASE_BRANCH"]
    found = find_references(os.environ, current, previous)
    if not found:
        print(
            f"No successful {branch} run on {cpu_model(current)} among the last {LIMIT} "
            f"of {' and '.join(WORKFLOWS)}: checking against the budgets alone."
        )
    else:
        print(
            f"The last {len(found)} {branch} result(s) on {cpu_model(current)}: "
            f"runs {', '.join(found)}"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
