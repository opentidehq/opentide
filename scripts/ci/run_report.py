"""The one issue of a workflow: opened when a run fails, closed when one passes.

The last job of nightly.yml, mutants.yml and engine-fuzz.yml, and of ci.yml on a push. It
reads the run's jobs (a called workflow's too) and groups the failed ones by family: what their name
says before " / " or " (", so sixteen failed shards are one line with sixteen links.
Each family is marked against the last scheduled run of the same workflow: new, also
failed last time, or did not run last time. The new ones come first.

- A failure on the base branch comments on the open issue that has the workflow's title,
  or opens one, never reopening a closed one: whoever handled a night's failures closes its
  issue. A pass closes it too. An issue a person retitled is theirs: neither.
- A run on another branch writes to its summary only, and exits 1 when a job failed.
- With ``--partial-by-hand`` (a workflow whose inputs choose what runs), a pass started
  with Run workflow closes nothing: it may have run one target of fifty.
- A schedule that runs other jobs (engine-fuzz.yml's Sunday) has a title of its own, or the
  next night's pass would close its issue.
- With ``--push`` (ci.yml's pushes), many runs overlap: one that a newer push has already
  outdated changes nothing, and a failure the open issue already names adds no comment. A job
  whose name says "(not required)" fails no push.

Then, on the base branch, it books the open issues that jobs filed without a milestone on the
next release's (every open issue is on one: the orchestration skill, section 9). The jobs that
file issues do not know the next release. A milestone whose description has the line
"Scope: locked" takes only what keeps the release from shipping: a failed run and a mutation
report with a gap in proved code. The rest goes on the first release after it that is not locked.
The same request gives each its type (the issues skill): a mutation report is a Task, the rest
are Bugs.

An answer GitHub refuses to give is an error here (exit 2), never "nothing failed" or
"no issue is open". The comparison alone is optional: without it the issue is still filed.

Usage (the workflow states the title)::

    python3 scripts/ci/run_report.py --title "Nightly CI failure"

Environment: what Actions sets (``GITHUB_REPOSITORY``, ``GITHUB_RUN_ID``, ...) and
``GH_TOKEN`` for the gh command line (`actions: read`, `issues: write`).

The standard library only.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Any

BASE_BRANCH = "development"
#: One label for the workflows' issues; the title tells them apart.
LABEL = "nightly-failure"
#: The conclusions that fail a run: a job past its `timeout-minutes` is `cancelled`.
FAILED = frozenset({"failure", "timed_out", "cancelled"})
#: What the name of a job that never fails a push says.
NOT_REQUIRED = "(not required)"
#: The failed jobs linked per family: past that, the run's page lists them.
LINKS = 10
#: The title of a release's milestone.
RELEASE = re.compile(r"\d+\.\d+\.\d+")
#: The line of a milestone's description that closes its scope.
LOCKED = re.compile(r"^scope: locked\b", re.IGNORECASE | re.MULTILINE)
#: What the title of a mutation report with a gap in proved code says (nightly_mutants.py).
PROOF_GAP = "proved-code gap"
#: The labels of the issues that say a run failed.
RUN_LABELS = frozenset({LABEL, "platform-e2e"})
#: The labels of the mutation reports: they ask for tests, so they are no bugs.
REPORT_LABELS = frozenset({"mutants", "fuzz-mutants"})
#: The jobs per page: GitHub answers a page of 100 of a long night's with a 502, every time.
PAGE = 50
#: The seconds to wait before each new try of a read.
RETRY_DELAYS = (5, 20)

NEW = "**new**"
AGAIN = "also failed last time"
UNSEEN = "did not run last time"
#: The marks in the order the report lists them.
MARKS = (NEW, UNSEEN, AGAIN, "")

Gh = Callable[..., str]
Job = Mapping[str, Any]


class GhError(RuntimeError):
    """gh failed: what it said, so that the job's log names the refusal."""


def gh(*args: str) -> str:
    """Run the gh command line and return its standard output.

    A read is asked again when it fails (GitHub answers some job lists with a 502); a write
    is not, because the first one may have gone through.
    """
    read = args[1] == "list" or (args[0] == "api" and "PATCH" not in args)
    delays = RETRY_DELAYS if read else ()
    for delay in (*delays, None):
        result = subprocess.run(["gh", *args], check=False, capture_output=True, text=True)
        if result.returncode == 0:
            return result.stdout
        if delay is not None:
            time.sleep(delay)
    raise GhError(f"gh {' '.join(args[:3])}: {result.stderr.strip() or 'failed'}")


@dataclass
class Family:
    """The failed jobs that share a name before " / " or " (", and how many jobs share it."""

    name: str
    total: int = 0
    failed: list[Job] = field(default_factory=list)
    mark: str = ""


def family_of(name: str) -> str:
    """`Mutants (tests, 3)` is `Mutants`; `Packages / Release pipeline / Smoke` is `Packages`."""
    return re.split(r" / | \(", name, maxsplit=1)[0]


def ran(jobs: Iterable[Job]) -> list[Job]:
    """The jobs that finished one way or another: not skipped, not still running (this one)."""
    return [job for job in jobs if job["conclusion"] not in (None, "skipped")]


def group(jobs: Sequence[Job], previous: Sequence[Job] | None) -> list[Family]:
    """The families with a failed job, marked against the jobs of the last scheduled run."""
    families: dict[str, Family] = {}
    for job in ran(jobs):
        family = families.setdefault(family_of(job["name"]), Family(family_of(job["name"])))
        family.total += 1
        if job["conclusion"] in FAILED:
            family.failed.append(job)
    failing = [family for family in families.values() if family.failed]
    if previous is not None:
        seen = {family_of(job["name"]) for job in ran(previous)}
        broken = {family_of(job["name"]) for job in previous if job["conclusion"] in FAILED}
        for family in failing:
            if family.name in broken:
                family.mark = AGAIN
            else:
                family.mark = NEW if family.name in seen else UNSEEN
    return sorted(failing, key=lambda family: (MARKS.index(family.mark), family.name))


def render(families: Sequence[Family], heading: str) -> str:
    """The issue's text: a line per family, and its failed jobs' links under it."""
    lines = [heading, ""]
    for family in families:
        jobs = "1 job" if family.total == 1 else f"{len(family.failed)} of {family.total} jobs"
        mark = f", {family.mark}" if family.mark else ""
        lines.append(f"- **{family.name}** ({jobs}){mark}")
        for job in family.failed[:LINKS]:
            lines.append(f"  - [{job['name']}]({job['html_url']}): {job['conclusion']}")
        if len(family.failed) > LINKS:
            lines.append(f"  - and {len(family.failed) - LINKS} more")
    return "\n".join(lines) + "\n"


def jobs_of(run_gh: Gh, repo: str, run: int) -> list[Job]:
    """The jobs of a run's last attempt, those of the workflows it calls included."""
    listed = run_gh(
        "api",
        "--paginate",
        f"repos/{repo}/actions/runs/{run}/jobs?per_page={PAGE}",
        "--jq",
        ".jobs[] | {name, conclusion, html_url} | @json",
    )
    jobs = [json.loads(line) for line in listed.splitlines() if line.strip()]
    if not jobs:
        raise GhError(f"run {run} lists no job")
    return jobs


def last_scheduled(run_gh: Gh, repo: str, run: int) -> int | None:
    """The newest finished scheduled run of the same workflow before `run`."""
    workflow = run_gh("api", f"repos/{repo}/actions/runs/{run}", "--jq", ".workflow_id").strip()
    listed = run_gh(
        "api",
        f"repos/{repo}/actions/workflows/{workflow}/runs"
        f"?event=schedule&branch={BASE_BRANCH}&status=completed&per_page=20",
        "--jq",
        ".workflow_runs[].id",
    )
    return max((int(line) for line in listed.split() if int(line) < run), default=None)


def previous_jobs(run_gh: Gh, repo: str, run: int) -> list[Job] | None:
    """The jobs to compare with; None, with a warning, when they cannot be read."""
    try:
        last = last_scheduled(run_gh, repo, run)
        return None if last is None else jobs_of(run_gh, repo, last)
    except GhError as error:
        print(f"::warning::no comparison with the last scheduled run: {error}")
        return None


def open_issue(run_gh: Gh, repo: str, title: str) -> int | None:
    """The number of the open issue with this very title, the newest if there are two."""
    listed = json.loads(
        run_gh(
            "issue", "list", "--repo", repo, "--label", LABEL, "--state", "open",
            "--limit", "100", "--json", "number,title",
        )
    )  # fmt: skip
    return max((issue["number"] for issue in listed if issue["title"] == title), default=None)


def file_failure(run_gh: Gh, repo: str, title: str, body: str) -> None:
    issue = open_issue(run_gh, repo, title)
    if issue is not None:
        run_gh("issue", "comment", str(issue), "--repo", repo, "--body", body)
        return
    run_gh(
        "label", "create", LABEL, "--repo", repo, "--force",
        "--color", "B60205", "--description", "A CI run on development failed",
    )  # fmt: skip
    run_gh("issue", "create", "--repo", repo, "--title", title, "--label", LABEL, "--body", body)


def newer_push(run_gh: Gh, repo: str, run: int, conclusion: str) -> bool:
    """Whether a push to the base branch after *run*'s has already ended with *conclusion*."""
    workflow = run_gh("api", f"repos/{repo}/actions/runs/{run}", "--jq", ".workflow_id").strip()
    listed = run_gh(
        "api",
        f"repos/{repo}/actions/workflows/{workflow}/runs"
        f"?event=push&branch={BASE_BRANCH}&status={conclusion}&per_page=20",
        "--jq",
        ".workflow_runs[].id",
    )
    return any(int(line) > run for line in listed.split())


def named(run_gh: Gh, repo: str, title: str, failed: Iterable[Job]) -> bool:
    """Whether the open issue with *title* already names every one of the *failed* jobs."""
    issue = open_issue(run_gh, repo, title)
    if issue is None:
        return False
    path = f"repos/{repo}/issues/{issue}"
    said = run_gh("api", path, "--jq", ".body")
    said += run_gh("api", "--paginate", f"{path}/comments?per_page=100", "--jq", ".[].body")
    return all(f"[{job['name']}](" in said for job in failed)


def report_push(run_gh: Gh, repo: str, title: str, run: int, jobs: Sequence[Job], what: str) -> str:
    """The issue of ci.yml's pushes, and what the run's summary says."""
    jobs = [job for job in jobs if NOT_REQUIRED not in job["name"]]
    failed = [job for job in jobs if job["conclusion"] in FAILED]
    if not failed:
        text = f"{what} passed"
        if not newer_push(run_gh, repo, run, "failure"):
            close_on_pass(run_gh, repo, title, text)
        return text
    text = render(group(jobs, None), f"{what} failed")
    if not newer_push(run_gh, repo, run, "success") and not named(run_gh, repo, title, failed):
        file_failure(run_gh, repo, title, text)
    return text


def close_on_pass(run_gh: Gh, repo: str, title: str, comment: str) -> None:
    issue = open_issue(run_gh, repo, title)
    if issue is not None:
        run_gh(
            "issue", "close", str(issue), "--repo", repo, "--reason", "completed",
            "--comment", comment,
        )  # fmt: skip


def on_base(env: Mapping[str, str]) -> bool:
    return env["GITHUB_REF"] == f"refs/heads/{BASE_BRANCH}"


def releases(milestones: Iterable[Mapping[str, Any]]) -> list[Mapping[str, Any]]:
    """The open releases, the lowest version first: `1.9.0` before `1.10.0`, and never a
    milestone that is no release (`setup-cli-v1`)."""
    found = [milestone for milestone in milestones if RELEASE.fullmatch(milestone["title"])]
    return sorted(found, key=lambda milestone: tuple(map(int, milestone["title"].split("."))))


def is_locked(milestone: Mapping[str, Any]) -> bool:
    return LOCKED.search(milestone.get("description") or "") is not None


def holds_the_release(issue: Mapping[str, Any]) -> bool:
    """Whether a release whose scope is locked still takes *issue*."""
    labels = {label["name"] for label in issue["labels"]}
    return bool(labels & RUN_LABELS) or PROOF_GAP in issue["title"]


def issue_type(issue: Mapping[str, Any]) -> str:
    """The type of an *issue* that a job filed."""
    labels = {label["name"] for label in issue["labels"]}
    return "Task" if labels & REPORT_LABELS else "Bug"


def book_issues(run_gh: Gh, repo: str) -> None:
    """Put the open issues the jobs filed without a milestone on a release's, with a type."""
    open_releases = releases(
        json.loads(run_gh("api", f"repos/{repo}/milestones?state=open&per_page=100"))
    )
    if not open_releases:
        print("::warning::no open release milestone: the jobs' issues are not booked on one")
        return
    following = open_releases[0]
    # With every release locked, the last one: no issue is without a milestone.
    unlocked = next((one for one in open_releases if not is_locked(one)), open_releases[-1])
    listed = run_gh(
        "api",
        f"repos/{repo}/issues?state=open&milestone=none&creator=github-actions%5Bbot%5D&per_page=100",
    )
    for issue in json.loads(listed):
        if "pull_request" not in issue:
            milestone = (following if holds_the_release(issue) else unlocked)["number"]
            path = f"repos/{repo}/issues/{issue['number']}"
            run_gh(
                "api", "-X", "PATCH", path,
                "-F", f"milestone={milestone}", "-f", f"type={issue_type(issue)}", "--silent",
            )  # fmt: skip


def report(args: argparse.Namespace, run_gh: Gh, env: Mapping[str, str]) -> int:
    repo, run, branch = env["GITHUB_REPOSITORY"], int(env["GITHUB_RUN_ID"]), env["GITHUB_REF_NAME"]
    url = f"{env['GITHUB_SERVER_URL']}/{repo}/actions/runs/{run}"
    subject = f"{env['GITHUB_WORKFLOW']} on {branch} ({env['GITHUB_SHA'][:12]})"
    base = on_base(env)

    jobs = jobs_of(run_gh, repo, run)
    if args.push:
        text = report_push(run_gh, repo, args.title, run, jobs, f"{subject} ({url})")
        print(text)
        return 0
    failing = any(job["conclusion"] in FAILED for job in jobs)
    if not failing:
        text = f"{subject} passed: {url}\n"
        by_hand = env["GITHUB_EVENT_NAME"] != "schedule"
        if base and not (by_hand and args.partial_by_hand):
            close_on_pass(run_gh, repo, args.title, text)
    else:
        text = render(group(jobs, previous_jobs(run_gh, repo, run)), f"{subject} failed: {url}")
        if base:
            file_failure(run_gh, repo, args.title, text)
    print(text)
    if summary := env.get("GITHUB_STEP_SUMMARY"):
        with open(summary, "a", encoding="utf-8") as handle:
            handle.write(text)
    # On the base branch the issue says it, and the failed jobs already turned the run red.
    return 1 if failing and not base else 0


def main(argv: Sequence[str] | None = None, run_gh: Gh = gh) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    parser.add_argument("--title", required=True, help="the workflow's issue, matched exactly")
    parser.add_argument(
        "--partial-by-hand",
        action="store_true",
        help="a pass started with Run workflow closes nothing: its inputs choose what runs",
    )
    parser.add_argument(
        "--push", action="store_true", help="the run is a push's, one of many that overlap"
    )
    args = parser.parse_args(argv)
    try:
        code = report(args, run_gh, os.environ)
    except GhError as error:
        print(f"::error::the run's report was not filed: {error}")
        code = 2
    if on_base(os.environ):
        try:
            book_issues(run_gh, os.environ["GITHUB_REPOSITORY"])
        except GhError as error:
            print(f"::error::the jobs' issues were not booked on a milestone: {error}")
            code = 2
    return code


if __name__ == "__main__":
    sys.exit(main())
