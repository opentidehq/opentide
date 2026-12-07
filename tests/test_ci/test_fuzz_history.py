"""scripts/ci/fuzz_history.py: the weekly bug-history benchmark (#2782).

The first crash is read from the files an engine run leaves, the record is carried and
trimmed, and a bug not found opens one issue, capped and deduped by a marker. gh is a fake;
the engine is never run.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import os
import subprocess
import sys
import time
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts" / "ci"))
_SPEC = importlib.util.spec_from_file_location(
    "fuzz_history", ROOT / "scripts" / "ci" / "fuzz_history.py"
)
assert _SPEC is not None and _SPEC.loader is not None
fh: ModuleType = importlib.util.module_from_spec(_SPEC)
sys.modules.setdefault("fuzz_history", fh)
_SPEC.loader.exec_module(fh)

HISTORY = ROOT / "crates" / "opentide-fuzz" / "history"


class FakeGh:
    """`gh api`: open issues by body, artifacts as lines; records what is written."""

    def __init__(self, issues: list[str] | None = None, artifacts: str = "") -> None:
        self.issues = issues or []
        self.artifacts = artifacts
        self.posted: list[tuple[str, dict[str, Any]]] = []

    def __call__(self, *argv: str, stdin: str | None = None, **_: Any) -> str:
        path = next(a for a in argv[1:] if a.startswith("repos/"))
        if "-X" in argv and "POST" in argv:
            self.posted.append((path, json.loads(stdin or "{}")))
            return "https://github.com/o/r/issues/9\n" if path.endswith("/issues") else ""
        if "/labels/" in path:
            return "area:fuzzing\n"
        if "/actions/artifacts" in path:
            return self.artifacts
        if "/issues?" in path:
            return "".join(
                json.dumps({"number": i + 1, "body": body}) + "\n"
                for i, body in enumerate(self.issues)
            )
        raise AssertionError(argv)


def result(issue: int, found: bool, seconds: float | None = 12.5, target: str = "kql") -> dict:
    return {
        "issue": issue, "target": target, "found": found, "seconds": seconds if found else None,
        "budget_minutes": 30.0, "cores": 4, "seed": 1,
    }  # fmt: skip


def write_results(folder: Path, *results: dict) -> Path:
    folder.mkdir(parents=True, exist_ok=True)
    for one in results:
        (folder / f"{one['issue']}.json").write_text(json.dumps(one))
    return folder


def report_args(tmp_path: Path, results: Path, **extra: Any) -> argparse.Namespace:
    return argparse.Namespace(
        results=results, previous=extra.pop("previous", None), history=HISTORY,
        out=tmp_path / "out", file_issues=extra.pop("file_issues", False),
        dry_run=extra.pop("dry_run", False), known=extra.pop("known", False),
    )  # fmt: skip


# --- The patches' table --------------------------------------------------------


def test_every_patch_has_a_target_and_the_inputs_it_reproduces_with() -> None:
    table = fh.targets(HISTORY)
    patches = sorted(p.stem for p in HISTORY.glob("*.patch"))
    # 1927's patch is kept, not run, until `semantic` finds it (#2993); 1928's is a wrong value,
    # which `semantic` has no oracle for.
    assert set(table) == {"1926", "2272"} and set(table) <= set(patches)
    assert {"1926", "1927", "1928"} <= set(patches)
    for issue in table:
        paths = fh.inputs_of(HISTORY, issue)
        assert paths, f"#{issue}: the saved inputs the bug reproduces with"
        for path in paths:
            assert (ROOT / path).is_file(), path


# --- One bug -------------------------------------------------------------------


def test_the_first_crash_is_the_earliest_input_file_not_a_report(tmp_path: Path) -> None:
    assert fh.first_crash(tmp_path / "missing", 0.0) is None
    assert fh.first_crash(tmp_path, 0.0) is None
    (tmp_path / "a.json").write_text("{}")
    assert fh.first_crash(tmp_path, 0.0) is None, "a report is no crash"
    late = tmp_path / "late"
    late.write_text("x")
    early = tmp_path / "early"
    early.write_text("x")
    os.utime(early, (1_000_010, 1_000_010))
    os.utime(late, (1_000_050, 1_000_050))
    assert fh.first_crash(tmp_path, 1_000_000.0) == 10.0
    assert fh.first_crash(tmp_path, 2_000_000.0) == 0.0, "never negative"


def test_a_run_is_stopped_at_its_first_crash(tmp_path: Path) -> None:
    crashes = tmp_path / "crashes"
    script = (
        "import pathlib, time; d = pathlib.Path('crashes'); d.mkdir(); "
        "time.sleep(1); (d / 'input').write_text('x'); time.sleep(600)"
    )
    started = time.time()
    seconds = fh.hunt([sys.executable, "-c", script], tmp_path, crashes, budget_seconds=60)
    assert seconds is not None and 0.5 < seconds < 30
    assert time.time() - started < 60, "the run did not wait for its minutes"


def test_a_run_with_no_crash_ends_when_the_engine_does(tmp_path: Path) -> None:
    assert fh.hunt([sys.executable, "-c", "pass"], tmp_path, tmp_path / "crashes", 60) is None


def test_describe_names_the_time_or_the_budget() -> None:
    assert fh.describe(result(1, True, 3.04)) == "found after 3.0 s"
    assert fh.describe(result(1, False)) == "not found in 30 min"
    assert fh.describe(None) == "no result"


# --- The record ----------------------------------------------------------------


def test_the_record_carries_weeks_forward_and_keeps_a_year(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_RUN_ID", "77")
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary"))
    older = {"runs": [{"run": str(n), "results": {"2272": result(2272, True, float(n))}}
                      for n in range(fh.KEEP_RUNS)]}  # fmt: skip
    previous = tmp_path / "history.json"
    previous.write_text(json.dumps(older))
    results = write_results(
        tmp_path / "results", *(result(i, True, 4.0) for i in (2272, 1926, 1927, 1928))
    )
    assert fh.report(report_args(tmp_path, results, previous=previous), FakeGh()) == 0
    saved = json.loads((tmp_path / "out" / "history.json").read_text())["runs"]
    assert len(saved) == fh.KEEP_RUNS and saved[-1]["run"] == "77"
    assert saved[0]["run"] == "1", "the oldest week fell off"
    summary = (tmp_path / "summary").read_text()
    for issue in ("2272",):
        assert f"| #{issue} |" in summary
    assert "found after 4.0 s" in summary and "found after 51.0 s" in summary


def test_a_short_budget_is_shown_but_neither_recorded_nor_filed(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(fh, "targets", lambda _history: dict.fromkeys(("2272", "1926"), "kql"))
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary"))
    short = result(1926, False, target="semantic") | {"budget_minutes": 3.0}
    results = write_results(tmp_path / "r", short, result(2272, True, 7.0))
    gh = FakeGh()
    assert fh.report(report_args(tmp_path, results, file_issues=True), gh) == 0
    saved = json.loads((tmp_path / "out" / "history.json").read_text())["runs"]
    assert list(saved[0]["results"]) == ["2272"], "only the full budget is recorded"
    assert gh.posted == [], "a short run opens no issue"
    summary = (tmp_path / "summary").read_text()
    assert "not found in 3 min" in summary and "is shown here only" in summary
    only_short = write_results(tmp_path / "s", short)
    assert fh.report(report_args(tmp_path, only_short, file_issues=True), gh) == 0
    assert json.loads((tmp_path / "out" / "history.json").read_text())["runs"] == []


def test_a_corrupt_record_warns_and_starts_a_new_one(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    bad = tmp_path / "history.json"
    bad.write_text("not json")
    assert fh.read_history(bad) == []
    assert "::warning::" in capsys.readouterr().out


def test_a_missing_or_foreign_history_starts_a_new_record(tmp_path: Path) -> None:
    assert fh.read_history(None) == []
    assert fh.read_history(tmp_path / "none.json") == []
    foreign = tmp_path / "history.json"
    foreign.write_text("[1, 2]")
    assert fh.read_history(foreign) == []
    foreign.write_text("not json")
    assert fh.read_history(foreign) == []


def test_the_history_run_is_the_newest_kept_artifact_of_the_branch(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_OUTPUT", str(tmp_path / "out"))
    listing = "".join(
        json.dumps({"expired": False, "run": run, "branch": "development", "created": created})
        + "\n"
        for run, created in ((5, "2026-12-01T00:00:00Z"), (6, "2026-12-08T00:00:00Z"))
    )
    assert fh.previous(argparse.Namespace(), FakeGh(artifacts=listing)) == 0
    assert (tmp_path / "out").read_text() == "history-run=6\n"


# --- The issues ----------------------------------------------------------------


def test_a_bug_not_found_opens_one_issue_with_its_marker_last(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary"))
    gh = FakeGh()
    results = write_results(
        tmp_path / "r", result(1927, False, target="semantic"), result(2272, True)
    )
    assert fh.report(report_args(tmp_path, results, file_issues=True), gh) == 0
    posted = [(path, body) for path, body in gh.posted if path.endswith("/issues")]
    assert len(posted) == 1
    title, text = posted[0][1]["title"], posted[0][1]["body"]
    assert "#1927" in title and "semantic" in title
    assert text.rstrip().splitlines()[-1] == "<!-- fuzz-history: 1927 -->"
    assert posted[0][1]["labels"] == ["area:fuzzing", "bug"]


def test_a_known_bug_is_commented_on_not_filed_twice(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_RUN_ID", "5")
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary"))
    gh = FakeGh(issues=["text\n\n<!-- fuzz-history: 1927 -->\n"])
    results = write_results(tmp_path / "r", result(1927, False, target="semantic"))
    assert fh.report(report_args(tmp_path, results, file_issues=True), gh) == 0
    assert [p for p, _ in gh.posted] == ["repos/o/r/issues/1/comments"]
    assert "known (#1)" in (tmp_path / "summary").read_text()


def test_a_crash_issue_is_not_a_history_issue(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The nightly's signature markers and this marker do not see each other."""
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary"))
    gh = FakeGh(issues=["crash\n\n<!-- fuzz-signature: 0123456789abcdef -->\n"])
    results = write_results(tmp_path / "r", result(2272, False))
    assert fh.report(report_args(tmp_path, results, file_issues=True), gh) == 0
    assert [p for p, _ in gh.posted] == ["repos/o/r/issues"]


def test_a_dry_run_and_a_branch_file_nothing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary"))
    gh = FakeGh()
    results = write_results(tmp_path / "r", result(1928, False, target="semantic"))
    args = report_args(tmp_path, results, file_issues=True, dry_run=True, known=True)
    assert fh.report(args, gh) == 0
    assert gh.posted == []
    assert "would file" in (tmp_path / "summary").read_text()
    assert "<!-- fuzz-history: 1928 -->" in capsys.readouterr().out


def test_a_bug_whose_job_left_no_result_is_named_not_filed(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(fh, "targets", lambda _history: dict.fromkeys(("2272", "1926"), "kql"))
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary"))
    gh = FakeGh()
    results = write_results(tmp_path / "r", result(2272, True))
    assert fh.report(report_args(tmp_path, results, file_issues=True), gh) == 0
    assert gh.posted == []
    assert "#1926: no result" in (tmp_path / "summary").read_text()


def test_a_refused_issue_fails_the_report_after_the_others(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary"))

    class Refusing(FakeGh):
        def __call__(self, *argv: str, **kwargs: Any) -> str:
            if "-X" in argv and any(a.endswith("/issues") for a in argv):
                raise subprocess.CalledProcessError(1, argv, stderr="HTTP 403")
            return super().__call__(*argv, **kwargs)

    results = write_results(tmp_path / "r", result(1926, False), result(1928, False))
    assert fh.report(report_args(tmp_path, results, file_issues=True), Refusing()) == 1
    assert (tmp_path / "summary").read_text().count("could not file") == 2
