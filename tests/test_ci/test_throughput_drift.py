"""scripts/ci/throughput_drift.py: slow drift in the throughput counts (#2507).

The gate holds a count within 1% of its budget, over and under, on the image
the budgets are recorded on; the drift check asks for a count that stayed more
than 1% off, on one side, in each of the last three counted pushes to the base
branch: the backstop for what the gate cannot see. gh is a fake that answers from a table of
artifacts.
"""

from __future__ import annotations

import importlib.util
import json
import re
import sys
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
_SPEC = importlib.util.spec_from_file_location(
    "throughput_drift", ROOT / "scripts" / "ci" / "throughput_drift.py"
)
assert _SPEC is not None and _SPEC.loader is not None
throughput_drift: ModuleType = importlib.util.module_from_spec(_SPEC)
sys.modules.setdefault("throughput_drift", throughput_drift)
_SPEC.loader.exec_module(throughput_drift)

ENVIRONMENT = "valgrind-3.22.0, glibc 2.39, x86_64"


def counts(sha: str, rows: dict[tuple[str, str], tuple[int, int]], env: str = ENVIRONMENT) -> dict:
    """A counts file: each row's (count, budget), as xtask's `counts_json` writes it."""
    return {
        "schema": 1,
        "environment": env,
        "sha": sha,
        "rows": [
            {"language": language, "key": key, "count": count, "budget": budget}
            for (language, key), (count, budget) in rows.items()
        ],
    }


ESQL = ("esql", "parse_corpus")
KQL = ("kql", "parse_external")


def test_a_count_off_its_budget_in_every_run_drifts() -> None:
    documents = [
        counts("c", {ESQL: (1_026, 1_000)}),
        counts("b", {ESQL: (1_025, 1_000)}),
        counts("a", {ESQL: (1_024, 1_000)}),
    ]
    [found] = throughput_drift.find_drift(documents)
    assert (found.language, found.key, found.rising) == ("esql", "parse_corpus", True)
    assert found.changes == pytest.approx((2.6, 2.5, 2.4))
    assert found.smallest == pytest.approx(2.4)


def test_one_run_inside_the_threshold_ends_the_drift() -> None:
    """A count that was back near its budget in one run was noise or a fix, not a creep."""
    documents = [
        counts("c", {ESQL: (1_026, 1_000)}),
        counts("b", {ESQL: (1_009, 1_000)}),
        counts("a", {ESQL: (1_024, 1_000)}),
    ]
    assert throughput_drift.find_drift(documents) == []


def test_the_threshold_is_a_third_of_the_gates_tolerance() -> None:
    assert throughput_drift.THRESHOLD_PERCENT == 1.0
    on_the_line = [counts(s, {ESQL: (1_010, 1_000)}) for s in "abc"]
    assert throughput_drift.find_drift(on_the_line) == []
    past = [counts(s, {ESQL: (1_011, 1_000)}) for s in "abc"]
    assert len(throughput_drift.find_drift(past)) == 1
    assert len(throughput_drift.find_drift(on_the_line, threshold=0.5)) == 1


def test_a_fall_drifts_too_but_a_swing_does_not() -> None:
    falling = [counts(s, {ESQL: (970, 1_000)}) for s in "abc"]
    [found] = throughput_drift.find_drift(falling)
    assert not found.rising
    swinging = [
        counts("c", {ESQL: (1_020, 1_000)}),
        counts("b", {ESQL: (980, 1_000)}),
        counts("a", {ESQL: (1_020, 1_000)}),
    ]
    assert throughput_drift.find_drift(swinging) == []


def test_a_record_between_the_runs_starts_the_drift_over() -> None:
    """Each file carries its own budget: a count recorded at 2.4% over is on its budget."""
    documents = [
        counts("c", {ESQL: (1_026, 1_026)}),
        counts("b", {ESQL: (1_025, 1_000)}),
        counts("a", {ESQL: (1_024, 1_000)}),
    ]
    assert throughput_drift.find_drift(documents) == []


def test_allocator_calls_are_not_drift() -> None:
    key = ("esql", "parse_corpus_allocations")
    assert throughput_drift.find_drift([counts(s, {key: (1_100, 1_000)}) for s in "abc"]) == []


def test_runs_on_another_environment_give_no_verdict() -> None:
    documents = [
        counts("c", {ESQL: (1_026, 1_000)}),
        counts("b", {ESQL: (1_025, 1_000)}, env="valgrind-3.26.0, glibc 2.43, x86_64"),
        counts("a", {ESQL: (1_024, 1_000)}),
    ]
    assert throughput_drift.find_drift(documents) == []


def test_a_row_missing_from_a_run_is_skipped() -> None:
    documents = [
        counts("c", {ESQL: (1_026, 1_000), KQL: (1_030, 1_000)}),
        counts("b", {ESQL: (1_025, 1_000)}),
        counts("a", {ESQL: (1_024, 1_000), KQL: (1_029, 1_000)}),
    ]
    assert [d.language for d in throughput_drift.find_drift(documents)] == ["esql"]


def test_the_report_names_each_count_and_its_runs() -> None:
    documents = [counts(s, {ESQL: (1_026, 1_000)}) for s in ("ccccccccccc", "bbbbbbbbbbb", "a")]
    text = throughput_drift.report(
        throughput_drift.find_drift(documents), documents, throughput_drift.THRESHOLD_PERCENT
    )
    assert "| esql | parse_corpus | rising | +2.60%, +2.60%, +2.60% |" in text
    assert "ccccccccc, bbbbbbbbb, a" in text
    clean = throughput_drift.report([], documents, 1.0)
    assert clean.startswith("No throughput count is more than 1% off")


class FakeGh:
    """Answers gh's artifact listing and run download from a table."""

    def __init__(self, artifacts: list[dict[str, Any]], files: dict[str, dict]) -> None:
        self.artifacts = artifacts
        self.files = files
        self.calls: list[tuple[str, ...]] = []

    def __call__(self, *args: str) -> str:
        self.calls.append(args)
        if args[0] == "api":
            assert f"name={throughput_drift.ARTIFACT}" in args[1]
            return "\n".join(json.dumps(a) for a in self.artifacts)
        assert args[:2] == ("run", "download")
        run = args[2]
        target = Path(args[args.index("--dir") + 1])
        target.mkdir(parents=True)
        (target / throughput_drift.COUNTS_FILE).write_text(json.dumps(self.files[run]))
        return ""


def artifact(run: int, created: str, branch: str = "development", expired: bool = False) -> dict:
    return {"id": run * 10, "expired": expired, "run": run, "branch": branch, "created": created}


def test_it_downloads_the_newest_runs_of_the_base_branch(tmp_path: Path) -> None:
    fake = FakeGh(
        [
            artifact(1, "2026-12-01T00:00:00Z"),
            artifact(5, "2026-12-05T00:00:00Z"),
            artifact(4, "2026-12-04T00:00:00Z", branch="feat/x"),  # a branch's push
            artifact(3, "2026-12-03T00:00:00Z", expired=True),
            artifact(2, "2026-12-02T00:00:00Z"),
        ],
        {},
    )
    fake.files = {r: counts(r, {ESQL: (1_020, 1_000)}) for r in ("1", "2", "5")}
    paths = throughput_drift.fetch(fake, "o/r", "development", 2, tmp_path)
    assert [p.parent.name for p in paths] == ["5", "2"]
    assert all(p.is_file() for p in paths)


def test_main_fails_on_drift_and_waits_for_enough_runs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    monkeypatch.delenv("BASE_BRANCH", raising=False)
    artifacts = [artifact(n, f"2026-12-0{n}T00:00:00Z") for n in (1, 2, 3)]
    files = {str(n): counts(str(n), {ESQL: (1_020 + n, 1_000)}) for n in (1, 2, 3)}

    two = FakeGh(artifacts[:2], files)
    assert throughput_drift.main([str(tmp_path / "two")], run_gh=two) == 0
    assert "no verdict yet" in capsys.readouterr().out

    three = FakeGh(artifacts, files)
    assert throughput_drift.main([str(tmp_path / "three")], run_gh=three) == 1
    out = capsys.readouterr().out
    assert "| esql | parse_corpus | rising |" in out
    assert "::error::throughput: 1 count(s) drifted past 1%" in out

    ok = {str(n): counts(str(n), {ESQL: (1_001, 1_000)}) for n in (1, 2, 3)}
    assert throughput_drift.main([str(tmp_path / "ok")], run_gh=FakeGh(artifacts, ok)) == 0


@pytest.mark.parametrize(
    ("newest", "code", "said"),
    [
        (counts("3", {ESQL: (1_000, 1_000)}), 0, "1 instruction counts compared"),
        (counts("3", {ESQL: (1_000, 1_000)}, env="other"), 0, "environments differ"),
        (counts("3", {}), 1, "no instruction count"),
        (counts("3", {KQL: (1_000, 1_000)}), 1, "share no instruction count"),
        ({"schema": 1}, 1, "unreadable counts"),
    ],
)
def test_a_run_that_could_not_compare_says_so(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    newest: dict,
    code: int,
    said: str,
) -> None:
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    artifacts = [artifact(n, f"2026-12-0{n}T00:00:00Z") for n in (1, 2, 3)]
    files = {str(n): counts(str(n), {ESQL: (1_000, 1_000)}) for n in (1, 2)}
    fake = FakeGh(artifacts, {**files, "3": newest})
    assert throughput_drift.main([str(tmp_path / "history")], run_gh=fake) == code
    text = summary.read_text(encoding="utf-8")
    assert said in text and said in capsys.readouterr().out
    assert ("No throughput count" in text) == said.endswith("compared")


def test_too_few_runs_is_a_warning_that_names_the_count(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    assert throughput_drift.main([str(tmp_path)], run_gh=FakeGh([], {})) == 0
    out = capsys.readouterr().out
    assert "::warning title=Throughput drift not checked::0 counted push(es) of 3 needed" in out
    assert "No throughput count" not in out


def test_a_counts_file_of_another_layout_is_refused(tmp_path: Path) -> None:
    path = tmp_path / "counts.json"
    path.write_text(json.dumps({"schema": 2, "rows": []}))
    with pytest.raises(ValueError, match="schema 2"):
        throughput_drift.load(path)


def test_the_workflows_wire_the_check_to_what_ci_uploads() -> None:
    """ci.yml's throughput job uploads the artifact the nightly's job reads, on the
    base branch's pushes only, and xtask writes the file the script reads."""
    import yaml

    workflows = ROOT / ".github" / "workflows"
    ci = yaml.safe_load((workflows / "ci.yml").read_text(encoding="utf-8"))
    upload = next(
        step
        for step in ci["jobs"]["throughput"]["steps"]
        if step.get("with", {}).get("name") == throughput_drift.ARTIFACT
    )
    assert upload["with"]["path"] == f"target/throughput/{throughput_drift.COUNTS_FILE}"
    assert "refs/heads/development" in upload["if"]
    assert "push" in upload["if"]

    nightly = yaml.safe_load((workflows / "nightly.yml").read_text(encoding="utf-8"))
    job = nightly["jobs"]["throughput-drift"]
    assert job["permissions"]["actions"] == "read"  # gh run download of another run
    assert "scripts/ci/throughput_drift.py" in "\n".join(
        str(s.get("run", "")) for s in job["steps"]
    )
    assert job["env"]["BASE_BRANCH"] == "development"

    xtask = (ROOT / "xtask" / "src" / "throughput.rs").read_text(encoding="utf-8")
    assert f'COUNTS_FILE: &str = "{throughput_drift.COUNTS_FILE}"' in xtask
    assert f"COUNTS_SCHEMA: u64 = {throughput_drift.SCHEMA}" in xtask


def _rust_constant(name: str) -> float:
    source = (ROOT / "xtask" / "src" / "throughput.rs").read_text(encoding="utf-8")
    match = re.search(rf"pub const {name}: f64 = ([0-9.]+);", source)
    assert match, f"{name} is not in xtask/src/throughput.rs"
    return float(match.group(1))


def test_the_drift_threshold_is_the_gates_own_band() -> None:
    """The class of the nightly failures of 2026-12-06 to 09.

    The gate once let a fall through with a warning and a rise up to 3%, while
    this check flagged anything past 1%, so every gain turned the nightly red
    three pushes later. A band the gate holds that is wider than the one read
    here brings that back.
    """
    gate = _rust_constant("DRIFT_TOLERANCE") * 100
    assert pytest.approx(gate) == throughput_drift.THRESHOLD_PERCENT
    assert _rust_constant("TOLERANCE") * 100 >= gate


def test_the_gate_fails_a_fall_as_it_fails_a_rise() -> None:
    """`--check` must fail on an under-budget count, not warn (the 50% gains of 2026-12-08)."""
    source = (ROOT / "xtask" / "src" / "throughput.rs").read_text(encoding="utf-8")
    assert "Verdict::Under => println!" not in source
    assert "::warning::throughput: {} {} is {change} under its budget" not in source
    assert "verdict.fails()" in source
