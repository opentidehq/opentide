"""scripts/ci/run_report.py: the one issue of each scheduled workflow.

gh is a fake that answers from tables and records what it is asked to write.
"""

from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
_SPEC = importlib.util.spec_from_file_location(
    "run_report", ROOT / "scripts" / "ci" / "run_report.py"
)
assert _SPEC is not None and _SPEC.loader is not None
run_report: ModuleType = importlib.util.module_from_spec(_SPEC)
sys.modules.setdefault("run_report", run_report)
_SPEC.loader.exec_module(run_report)

TITLE = "Nightly CI failure"


def job(name: str, conclusion: str | None = "success") -> dict[str, Any]:
    return {"name": name, "conclusion": conclusion, "html_url": f"https://x/{name[:3]}"}


def filed(number: int, title: str, *labels: str) -> dict[str, Any]:
    return {"number": number, "title": title, "labels": [{"name": label} for label in labels]}


#: What nightly_mutants.py titles a report with a gap in proved code.
WITH_A_GAP = "Mutation testing report D: 1 proved-code gap in 1 file, 2 survivors in 1 file"


class FakeGh:
    """The runs' jobs, the workflow's scheduled runs and the open issues; writes are recorded."""

    def __init__(
        self,
        runs: dict[int, list[dict[str, Any]]],
        scheduled: tuple[int, ...] = (),
        issues: tuple[tuple[int, str], ...] = (),
        refuses: str = "",
        milestones: tuple[str, ...] = (),
        locked: tuple[str, ...] = (),
        pushes: tuple[tuple[int, str], ...] = (),
        said: str = "",
    ) -> None:
        self.pushes, self.said = pushes, said
        self.runs, self.scheduled, self.issues, self.refuses = runs, scheduled, issues, refuses
        self.milestones = [
            {
                "number": n,
                "title": t,
                "description": "Exclusions.\n\nScope: locked (25 December)."
                if t in locked
                else None,
            }
            for n, t in enumerate(milestones, 1)
        ]
        self.writes: list[tuple[str, ...]] = []

    def __call__(self, *args: str) -> str:
        line = " ".join(args)
        if self.refuses and self.refuses in line:
            raise run_report.GhError("HTTP 502")
        if args[0] == "api" and "PATCH" not in args:
            if "/milestones?state=open" in line:
                return json.dumps(self.milestones)
            if "milestone=none" in line:
                assert "state=open" in line and "creator=github-actions%5Bbot%5D" in line
                return json.dumps(
                    [
                        filed(7, "Mutation testing report D: 3 survivors in 1 file", "mutants"),
                        filed(8, "A pull request") | {"pull_request": {}},
                        filed(9, WITH_A_GAP, "mutants"),
                        filed(10, "Nightly CI failure", "nightly-failure"),
                    ]
                )
            if "/jobs" in line:
                run = int(line.split("/runs/")[1].split("/")[0])
                return "\n".join(json.dumps(j) for j in self.runs[run])
            if "/workflows/" in line:
                assert "/workflows/77/" in line
                if "event=push" in line:
                    assert "branch=development" in line
                    return "\n".join(str(n) for n, how in self.pushes if f"status={how}&" in line)
                assert "event=schedule" in line
                assert "branch=development" in line and "status=completed" in line
                return "\n".join(map(str, self.scheduled))
            if "/issues/" in line:
                return self.said if "/comments" in line else ""
            return "77\n"
        if args[:2] == ("issue", "list"):
            return json.dumps([{"number": n, "title": t} for n, t in self.issues])
        self.writes.append(args)
        return ""

    def verbs(self) -> list[str]:
        return [" ".join(write[:2]) for write in self.writes]

    def body(self) -> str:
        write = self.writes[-1]
        return write[write.index("--body") + 1]


@pytest.fixture
def report(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> Any:
    """Run the script as Actions does: run 9 of the nightly, on development's schedule."""

    def call(fake: FakeGh, *flags: str, branch: str = "development", event: str = "schedule"):
        for name, value in {
            "GITHUB_REPOSITORY": "o/r",
            "GITHUB_RUN_ID": "9",
            "GITHUB_REF_NAME": branch,
            "GITHUB_REF": f"refs/heads/{branch}",
            "GITHUB_SERVER_URL": "https://github.com",
            "GITHUB_WORKFLOW": "Nightly",
            "GITHUB_SHA": "0123456789abcdef",
            "GITHUB_EVENT_NAME": event,
            "GITHUB_STEP_SUMMARY": str(tmp_path / "summary.md"),
        }.items():
            monkeypatch.setenv(name, value)
        return run_report.main(["--title", TITLE, *flags], run_gh=fake)

    return call


def test_a_family_is_what_a_name_says_before_a_matrix_or_a_called_workflow() -> None:
    names = {
        "Mutants (tests, 3)": "Mutants",
        "Packages / Release pipeline / Smoke (windows-latest)": "Packages",
        "Engine tests (macos-latest)": "Engine tests",
        "Throughput drift": "Throughput drift",
    }
    assert {name: run_report.family_of(name) for name in names} == names


def test_failures_are_grouped_and_the_new_ones_come_first(report: Any) -> None:
    fake = FakeGh(
        {
            9: [
                job("Coverage"),
                job("Benchmarks", "failure"),
                job("Oracle / KQL", "failure"),
                job("Oracle / SPL"),
                job("Packages / Smoke (mac)", "timed_out"),
                job("Packages / Smoke (win)", "cancelled"),
                job("Packages / Plan"),
                job("Verusdoc", "skipped"),
                job("Report", None),
            ],
            8: [
                job("Oracle / KQL"),
                job("Packages / Plan", "failure"),
                job("Benchmarks", "skipped"),
            ],
        },
        scheduled=(9, 8, 5),
    )
    assert report(fake) == 0
    assert fake.verbs() == ["label create", "issue create"]
    assert fake.body().splitlines() == [
        "Nightly on development (0123456789ab) failed: https://github.com/o/r/actions/runs/9",
        "",
        "- **Oracle** (1 of 2 jobs), **new**",
        "  - [Oracle / KQL](https://x/Ora): failure",
        "- **Benchmarks** (1 job), did not run last time",
        "  - [Benchmarks](https://x/Ben): failure",
        "- **Packages** (2 of 3 jobs), also failed last time",
        "  - [Packages / Smoke (mac)](https://x/Pac): timed_out",
        "  - [Packages / Smoke (win)](https://x/Pac): cancelled",
    ]


def test_a_family_links_ten_jobs_and_counts_the_rest() -> None:
    failed = [job(f"Mutants (tests, {n})", "failure") for n in range(12)]
    text = run_report.render(run_report.group(failed, None), "heading")
    assert text.count("](https://x/") == 10
    assert "- **Mutants** (12 of 12 jobs)\n" in text
    assert text.endswith("  - and 2 more\n")


def test_the_last_run_is_the_newest_scheduled_one_before_this_run() -> None:
    """A rerun of an old night is compared with the night before it, not a later one."""
    fake = FakeGh({}, scheduled=(12, 9, 7, 8, 3))
    assert run_report.last_scheduled(fake, "o/r", 9) == 8
    assert run_report.last_scheduled(FakeGh({}, scheduled=(9,)), "o/r", 9) is None


def test_the_open_issue_with_the_title_takes_the_comment(report: Any) -> None:
    """The issue is matched by title: the label alone is shared by three workflows, and an
    issue a person retitled is theirs."""
    issues = ((40, "Fuzzing CI failure"), (41, TITLE), (42, "Nightly: windows out of disk"))
    fake = FakeGh({9: [job("Oracle", "failure")]}, issues=issues)
    assert report(fake) == 0
    assert [write[:3] for write in fake.writes] == [("issue", "comment", "41")]
    others = FakeGh({9: [job("Oracle", "failure")]}, issues=(issues[0], issues[2]))
    assert report(others) == 0
    assert others.verbs() == ["label create", "issue create"]


def test_a_pass_closes_the_workflows_own_issue_only(report: Any) -> None:
    passed = {9: [job("Oracle"), job("Verusdoc", "skipped"), job("Report", None)]}
    fake = FakeGh(passed, issues=((40, "Fuzzing CI failure"), (41, TITLE)))
    assert report(fake) == 0
    assert [write[:3] for write in fake.writes] == [("issue", "close", "41")]
    none_open = FakeGh(passed, issues=((40, "Fuzzing CI failure"),))
    assert report(none_open) == 0
    assert none_open.writes == []


def test_a_red_push_opens_the_issue_and_says_each_failure_once(report: Any) -> None:
    """Twenty pushes in a row failed on one test: one issue, not twenty comments."""
    red = {9: [job("Tests / Rust (2/8)", "failure"), job("Lint / Rust"), job("Report", None)]}
    first = FakeGh(red)
    assert report(first, "--push", event="push") == 0
    assert first.verbs() == ["label create", "issue create"]
    assert "[Tests / Rust (2/8)](https://x/Tes): failure" in first.body()
    # The next push, with the same job red: the issue's text or a comment has it.
    again = FakeGh(red, issues=((41, TITLE),), said=first.body())
    assert report(again, "--push", event="push") == 0
    assert again.writes == []
    # Another job red as well.
    more = {9: [*red[9], job("Packages / Node", "failure")]}
    other = FakeGh(more, issues=((41, TITLE),), said=first.body())
    assert report(other, "--push", event="push") == 0
    assert other.verbs() == ["issue comment"]


def test_a_green_push_closes_the_issue_whatever_throughput_says(report: Any) -> None:
    jobs = [job("Tests / Rust (2/8)"), job("Throughput (not required)", "failure")]
    fake = FakeGh({9: jobs}, issues=((41, TITLE),))
    assert report(fake, "--push", event="push") == 0
    assert fake.verbs() == ["issue close"]
    assert report(none := FakeGh({9: jobs}), "--push", event="push") == 0
    assert none.writes == []


@pytest.mark.parametrize(
    ("conclusion", "pushes", "writes"),
    [
        # A pass says nothing of a newer push that failed, and all of an older one.
        ("success", ((10, "failure"),), 0),
        ("success", ((8, "failure"), (10, "success")), 1),
        # A failure a newer push has already repaired is no news.
        ("failure", ((10, "success"),), 0),
        ("failure", ((8, "success"), (10, "failure")), 1),
    ],
)
def test_a_push_that_a_newer_one_outdates_changes_nothing(
    report: Any, conclusion: str, pushes: tuple[tuple[int, str], ...], writes: int
) -> None:
    fake = FakeGh({9: [job("Lint / Rust", conclusion)]}, issues=((41, TITLE),), pushes=pushes)
    assert report(fake, "--push", event="push") == 0
    assert len(fake.writes) == writes


def test_a_partial_run_by_hand_closes_nothing_but_still_files_a_failure(report: Any) -> None:
    issues = ((41, TITLE),)
    passed = FakeGh({9: [job("Fuzz (1)")]}, issues=issues)
    assert report(passed, "--partial-by-hand", event="workflow_dispatch") == 0
    assert passed.writes == []
    assert report(passed, "--partial-by-hand") == 0
    assert passed.verbs() == ["issue close"]
    by_hand = FakeGh({9: [job("Oracle")]}, issues=issues)
    assert report(by_hand, event="workflow_dispatch") == 0
    assert by_hand.verbs() == ["issue close"]
    failed = FakeGh({9: [job("Fuzz (1)", "failure")]}, issues=issues)
    assert report(failed, "--partial-by-hand", event="workflow_dispatch") == 0
    assert failed.verbs() == ["issue comment"]


@pytest.mark.parametrize("branch", ["feat/x", "x/development"])
def test_another_branch_writes_its_summary_only(report: Any, tmp_path: Path, branch: str) -> None:
    failed = FakeGh({9: [job("Oracle", "failure")]}, issues=((41, TITLE),))
    assert report(failed, branch=branch, event="workflow_dispatch") == 1
    assert "**Oracle** (1 job)" in (tmp_path / "summary.md").read_text(encoding="utf-8")
    passed = FakeGh({9: [job("Oracle")]}, issues=((41, TITLE),))
    assert report(passed, branch=branch, event="workflow_dispatch") == 0
    assert failed.writes == passed.writes == []


def test_an_answer_github_refuses_is_an_error_not_a_pass(
    report: Any, capsys: pytest.CaptureFixture[str]
) -> None:
    for refused, conclusion in (("/jobs", "success"), ("issue list", "failure")):
        fake = FakeGh({9: [job("Oracle", conclusion)]}, issues=((41, TITLE),), refuses=refused)
        assert report(fake) == 2
        assert fake.writes == []
        assert "::error::the run's report was not filed: HTTP 502" in capsys.readouterr().out
    assert report(FakeGh({9: []})) == 2


def test_a_comparison_that_cannot_be_read_leaves_the_marks_out(
    report: Any, capsys: pytest.CaptureFixture[str]
) -> None:
    fake = FakeGh({9: [job("Oracle", "failure")]}, scheduled=(8,), refuses="/workflows/")
    assert report(fake) == 0
    assert "- **Oracle** (1 job)\n" in fake.body()
    assert "::warning::no comparison with the last scheduled run" in capsys.readouterr().out


@pytest.mark.parametrize(
    ("titles", "booked_on"),
    [
        # By version, not as text, and never a milestone that is no release.
        (("2.0.0", "1.10.0", "setup-cli-v1", "1.9.0"), 4),
        (("setup-cli-v1",), None),
        ((), None),
    ],
)
def test_the_jobs_issues_are_booked_on_the_next_release(
    report: Any, titles: tuple[str, ...], booked_on: int | None
) -> None:
    """Every open issue is on a release's milestone; a job that files one does not know which."""
    fake = FakeGh({9: [job("Oracle")]}, milestones=titles)
    assert report(fake) == 0
    assert fake.writes == [
        (
            "api",
            "-X",
            "PATCH",
            f"repos/o/r/issues/{n}",
            "-F",
            f"milestone={booked_on}",
            "-f",
            f"type={kind}",
            "--silent",
        )
        for n, kind in ((7, "Task"), (9, "Task"), (10, "Bug"))
        if booked_on is not None
    ]
    elsewhere = FakeGh({9: [job("Oracle")]}, milestones=titles)
    assert report(elsewhere, branch="feat/x", event="workflow_dispatch") == 0
    assert elsewhere.writes == []


@pytest.mark.parametrize(
    ("labels", "kind"),
    [
        (("mutants",), "Task"),
        (("area:fuzzing", "fuzz-mutants"), "Task"),
        (("bug", "area:fuzzing"), "Bug"),
        (("platform-e2e",), "Bug"),
        ((), "Bug"),
    ],
)
def test_a_mutation_report_is_a_task_and_what_else_a_job_files_a_bug(
    labels: tuple[str, ...], kind: str
) -> None:
    assert run_report.issue_type(filed(1, "Filed by a job", *labels)) == kind


@pytest.mark.parametrize(
    ("locked", "survivors_on"),
    [((), 1), (("1.6.0",), 2), (("1.6.0", "1.7.0"), 3), (("1.6.0", "1.7.0", "2.0.0"), 3)],
)
def test_a_release_whose_scope_is_locked_takes_only_what_holds_it_up(
    report: Any, locked: tuple[str, ...], survivors_on: int
) -> None:
    """A failed run and a gap in a proof go on the next release, a survivor on one still open."""
    fake = FakeGh({9: [job("Oracle")]}, milestones=("1.6.0", "1.7.0", "2.0.0"), locked=locked)
    assert report(fake) == 0
    assert [(write[3][-2:], write[5]) for write in fake.writes] == [
        ("/7", f"milestone={survivors_on}"),
        ("/9", "milestone=1"),
        ("10", "milestone=1"),
    ]


def test_issues_are_booked_when_the_report_fails_and_a_refused_booking_is_an_error(
    report: Any, capsys: pytest.CaptureFixture[str]
) -> None:
    unread = FakeGh({9: [job("Oracle")]}, milestones=("1.5.0",), refuses="/jobs")
    assert report(unread) == 2
    booked = [write[3].removeprefix("repos/o/r/issues/") for write in unread.writes]
    assert booked == ["7", "9", "10"]
    refused = FakeGh({9: [job("Oracle")]}, milestones=("1.5.0",), refuses="milestone=none")
    assert report(refused) == 2
    assert "::error::the jobs' issues were not booked on a milestone" in capsys.readouterr().out


def test_a_read_is_tried_again_and_a_write_is_not(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    calls = tmp_path / "calls"
    fake = tmp_path / "gh"
    fake.write_text(
        f"#!/bin/sh\necho x >> {calls}\n"
        f"if [ $(wc -l < {calls}) -ge 3 ]; then echo answer; exit 0; fi\n"
        "echo 'HTTP 502' >&2\nexit 1\n",
        encoding="utf-8",
    )
    fake.chmod(0o755)
    monkeypatch.setenv("PATH", str(tmp_path), prepend=":")
    monkeypatch.setattr(run_report, "RETRY_DELAYS", (0, 0))
    assert run_report.gh("api", "x") == "answer\n"
    calls.unlink()
    with pytest.raises(run_report.GhError, match="gh issue comment 41: HTTP 502"):
        run_report.gh("issue", "comment", "41")
    assert calls.read_text(encoding="utf-8").count("x") == 1
    calls.unlink()
    with pytest.raises(run_report.GhError, match="HTTP 502"):
        run_report.gh("api", "-X", "PATCH", "repos/o/r/issues/7")
    assert calls.read_text(encoding="utf-8").count("x") == 1
    calls.unlink()
    monkeypatch.setattr(run_report, "RETRY_DELAYS", (0,))
    with pytest.raises(run_report.GhError, match="HTTP 502"):
        run_report.gh("issue", "list", "--repo")
