"""scripts/ci/bench_reference.py: the benchmarks' reference (bench.yml).

The benchmarks run in the nightly (nightly.yml calls bench.yml, its jobs named
``Benchmarks / Benchmarks (<engine>)``; before 2026-12, ci.yml's nightly called
nightly.yml) and in bench.yml run alone; the references are the newest three
successful runs of any of them on the base branch, on the same CPU (xtask holds
each command to their median). gh is a fake that answers from the runs below.
"""

from __future__ import annotations

import importlib.util
import json
import re
import subprocess
import sys
from pathlib import Path
from types import ModuleType
from typing import Any

_SPEC = importlib.util.spec_from_file_location(
    "bench_reference",
    Path(__file__).resolve().parents[2] / "scripts" / "ci" / "bench_reference.py",
)
assert _SPEC is not None and _SPEC.loader is not None
bench_reference: ModuleType = importlib.util.module_from_spec(_SPEC)
sys.modules.setdefault("bench_reference", bench_reference)
_SPEC.loader.exec_module(bench_reference)

CPU = "AMD EPYC 7763 64-Core Processor"
ENV = {
    "GITHUB_REPOSITORY": "opentidehq/opentide",
    "GITHUB_RUN_ID": "900",
    "BASE_BRANCH": "development",
    "ENGINE": "rust",
}


class FakeGh:
    """Answers gh's run list, jobs and run download from a table of runs."""

    def __init__(self, runs: dict[str, dict[str, Any]]) -> None:
        self.runs = runs
        self.downloads: list[str] = []

    def __call__(self, *args: str) -> str:
        if args[:2] == ("run", "list"):
            workflow = args[args.index("--workflow") + 1]
            event = args[args.index("--event") + 1] if "--event" in args else None
            limit = int(args[args.index("--limit") + 1])
            # gh lists the newest runs first, and no more than --limit of them.
            listed = sorted(
                (
                    (run["at"], run_id, run)
                    for run_id, run in self.runs.items()
                    if run["workflow"] == workflow and event in (None, run["event"])
                ),
                reverse=True,
            )[:limit]
            return json.dumps(
                [
                    {"databaseId": int(run_id), "event": run["event"], "createdAt": at}
                    for at, run_id, run in listed
                ]
            )
        if args[0] == "api":
            run_id = args[2].split("/runs/")[1].split("/")[0]
            if self.runs[run_id]["jobs"] is None:
                raise subprocess.CalledProcessError(1, args, stderr="HTTP 502: Bad Gateway")
            return "\n".join(json.dumps(job) for job in self.runs[run_id]["jobs"])
        if args[:2] == ("run", "download"):
            run_id, target = args[2], Path(args[args.index("--dir") + 1])
            self.downloads.append(run_id)
            cpu = self.runs[run_id].get("cpu")
            artifacts = self.runs[run_id].get("artifacts", ["bench-rust"])
            if cpu is None or args[args.index("--name") + 1] not in artifacts:
                raise subprocess.CalledProcessError(1, args)
            target.mkdir(parents=True)
            (target / "bench.json").write_text(
                json.dumps({"host": {"cpu_model": cpu}, "run": run_id}), encoding="utf-8"
            )
            return ""
        raise AssertionError(args)


def nightly(at: str, conclusion: str = "success", cpu: str | None = CPU) -> dict[str, Any]:
    return {
        "workflow": "nightly.yml",
        "event": "schedule",
        "at": at,
        "cpu": cpu,
        "jobs": [
            {"name": "Benchmarks / Benchmarks (rust)", "conclusion": conclusion},
            # Another job's success never stands for the benchmark's.
            {"name": "Engine tests (windows-latest)", "conclusion": "success"},
        ],
    }


def ci_nightly(at: str, conclusion: str = "success", cpu: str | None = CPU) -> dict[str, Any]:
    """A night before nightly.yml had its own schedule: ci.yml's run."""
    return {
        "workflow": "ci.yml",
        "event": "workflow_dispatch",
        "at": at,
        "cpu": cpu,
        "jobs": [
            {"name": "Changes", "conclusion": "success"},
            {"name": "Nightly / Benchmarks / Benchmarks (rust)", "conclusion": conclusion},
            # Another job's success never stands for the benchmark's.
            {"name": "Nightly / Engine tests (windows-latest)", "conclusion": "success"},
        ],
    }


def bench_alone(at: str, conclusion: str = "success", cpu: str | None = CPU) -> dict[str, Any]:
    return {
        "workflow": "bench.yml",
        "event": "workflow_dispatch",
        "at": at,
        "cpu": cpu,
        "jobs": [{"name": "Benchmarks (rust)", "conclusion": conclusion}],
    }


def ci_push(at: str) -> dict[str, Any]:
    """A push runs no benchmarks: its called job is skipped."""
    run = ci_nightly(at)
    run["event"] = "push"
    run["jobs"] = [{"name": "Benchmarks", "conclusion": "skipped"}]
    return run


def find(tmp_path: Path, runs: dict[str, dict[str, Any]]) -> tuple[list[str], FakeGh]:
    tmp_path.mkdir(exist_ok=True)
    current = tmp_path / "bench.json"
    current.write_text(json.dumps({"host": {"cpu_model": CPU}}), encoding="utf-8")
    fake = FakeGh(runs)
    found = bench_reference.find_references(ENV, current, tmp_path / "previous", run_gh=fake)
    kept = tmp_path / "previous" / "bench.json"
    if found:
        # The reports themselves, newest first: what xtask's --previous reads.
        reports = json.loads(kept.read_text(encoding="utf-8"))
        assert [report["run"] for report in reports] == found
    else:
        assert not kept.exists()
    assert not (tmp_path / "previous.candidate").exists()
    return found, fake


def test_the_newest_of_either_workflow_wins(tmp_path: Path) -> None:
    runs = {
        "1": ci_nightly("2026-11-13T01:15:00Z"),
        "2": bench_alone("2026-11-14T10:00:00Z"),
        "3": ci_push("2026-11-14T12:00:00Z"),
    }
    assert find(tmp_path, runs)[0] == ["2", "1"]
    runs["4"] = ci_nightly("2026-11-15T01:15:00Z")
    assert find(tmp_path / "again", runs)[0] == ["4", "2", "1"]
    # The first night of nightly.yml's own schedule follows ci.yml's last.
    runs["5"] = nightly("2026-12-11T01:15:00Z")
    assert find(tmp_path / "split", runs)[0] == ["5", "4", "2"]


def test_a_failed_job_another_cpu_a_lost_artifact_this_run_or_a_pr_is_never_the_reference(
    tmp_path: Path,
) -> None:
    runs = {
        "1": bench_alone("2026-11-10T00:00:00Z"),
        "2": ci_nightly("2026-11-11T00:00:00Z", conclusion="failure"),
        "3": ci_nightly("2026-11-12T00:00:00Z", cpu="Intel Xeon Platinum 8573C"),
        "4": bench_alone("2026-11-13T00:00:00Z", cpu=None),
        # Its job passed and left a time to a second machine.
        "6": bench_alone("2026-11-14T00:00:00Z"),
    }
    runs["6"]["artifacts"] = ["bench-rust-no-reference", "bench-rust-again"]
    found, fake = find(tmp_path, runs)
    assert found == ["1"]
    assert fake.downloads == ["6", "4", "3", "1"]
    # This run (900) and a pull request's never are either.
    runs = {"900": ci_nightly("2026-11-15T00:00:00Z"), "5": bench_alone("2026-11-14T00:00:00Z")}
    runs["5"]["event"] = "pull_request"
    assert find(tmp_path / "own", runs)[0] == []


def test_a_busy_branchs_pushes_do_not_crowd_the_nightly_out(tmp_path: Path) -> None:
    """`development` takes more pushes in a day than `gh run list --limit` shows:
    the nightly's result is still found behind a hundred of them."""
    runs = {"1": ci_nightly("2026-11-10T00:00:00Z")}
    for index in range(100):
        runs[str(1000 + index)] = ci_push(f"2026-11-11T{index // 60:02d}:{index % 60:02d}:00Z")
    found, fake = find(tmp_path, runs)
    assert found == ["1"]
    assert fake.downloads == ["1"]


def test_a_run_whose_jobs_cannot_be_listed_is_skipped(tmp_path: Path) -> None:
    """One failed jobs request (a rate limit, a 502) must not fail the search."""
    runs = {"1": bench_alone("2026-11-10T00:00:00Z"), "2": ci_push("2026-11-11T00:00:00Z")}
    runs["2"]["jobs"] = None
    assert find(tmp_path, runs)[0] == ["1"]


def test_three_results_on_this_cpu_end_the_search(tmp_path: Path) -> None:
    """#3733: xtask holds each command to the median of the last three green results on
    this CPU, so one fast runner never sets the reference alone. Another CPU's and a red
    run's are passed over, and nothing older than the third is downloaded."""
    runs = {
        "1": nightly("2026-12-01T01:15:00Z"),
        "2": nightly("2026-12-02T01:15:00Z"),
        "3": nightly("2026-12-03T01:15:00Z", cpu="AMD EPYC 9V74 80-Core Processor"),
        "4": nightly("2026-12-04T01:15:00Z", conclusion="failure"),
        "5": bench_alone("2026-12-05T10:00:00Z"),
        "6": nightly("2026-12-06T01:15:00Z"),
    }
    found, fake = find(tmp_path, runs)
    assert found == ["6", "5", "2"]
    assert fake.downloads == ["6", "5", "3", "2"]
    # A later search replaces the earlier file.
    runs["7"] = nightly("2026-12-07T01:15:00Z")
    found, _ = find(tmp_path, runs)
    assert found == ["7", "6", "5"]


def test_it_gathers_as_many_results_as_xtask_takes_the_median_of() -> None:
    check = Path(__file__).resolve().parents[2] / "xtask" / "src" / "bench" / "check.rs"
    declared = re.search(
        r"^pub const REFERENCE_RESULTS: usize = (\d+);$",
        check.read_text(encoding="utf-8"),
        re.MULTILINE,
    )
    assert declared is not None
    assert bench_reference.RESULTS == int(declared.group(1)) == 3


def test_the_workflows_agree_with_the_names_it_looks_for() -> None:
    """nightly.yml's `benchmarks` (`Benchmarks`) calls bench.yml, whose job is
    `Benchmarks (rust)`: `Benchmarks / Benchmarks (rust)` in the nightly's run. The python
    engine (the oracle) is frozen: bench.yml measures the rust one alone, held to the base
    branch's last result."""
    import yaml

    workflows = Path(__file__).resolve().parents[2] / ".github" / "workflows"

    def caller(path: str, uses: str) -> dict[str, Any]:
        jobs = yaml.safe_load((workflows / path).read_text(encoding="utf-8"))["jobs"]
        return next(job for job in jobs.values() if job.get("uses") == uses)

    benchmarks = caller("nightly.yml", "./.github/workflows/bench.yml")
    bench = yaml.safe_load((workflows / "bench.yml").read_text(encoding="utf-8"))
    job = bench["jobs"]["bench"]
    assert job["name"] == "Benchmarks (rust)"
    name = f"{benchmarks['name']} / {job['name']}"
    assert bench_reference.is_bench_job(name, "rust")
    assert bench_reference.is_bench_job("Benchmarks (rust)", "rust")
    assert not bench_reference.is_bench_job("Benchmarks", "rust")
    assert "strategy" not in job
    assert job["env"]["ENGINE"] == "rust"
    steps = {step.get("name"): step for step in job["steps"]}
    find_step = steps["Find the base branch's last result"]
    assert "if" not in find_step
    check = steps["Check against the budgets"]
    assert "--previous" in check["run"]  # only when a reference exists
    assert "--require-reference" in check["run"]  # a command held to nothing fails
    assert "scripts/ci/bench_reference.py" in "\n".join(
        str(step.get("run", "")) for step in job["steps"]
    )
    assert set(bench_reference.WORKFLOWS) == {"nightly.yml", "bench.yml", "ci.yml"}
    # The nightly runs on its own schedule; the events the reference reads include it.
    on = yaml.safe_load((workflows / "nightly.yml").read_text(encoding="utf-8"))[True]
    assert "schedule" in on and "schedule" in bench_reference.EVENTS


def test_no_undecided_slow_time_passes_and_becomes_a_reference() -> None:
    """Each of these, broken, leaves the workflow green: a slow time would pass with no
    second machine, or a result nothing decided would become a reference."""
    import yaml

    path = Path(__file__).resolve().parents[2] / ".github" / "workflows" / "bench.yml"
    jobs = yaml.safe_load(path.read_text(encoding="utf-8"))["jobs"]
    first, second = jobs["bench"], jobs["bench-again"]
    assert bench_reference.is_bench_job(first["name"], "rust")
    assert not bench_reference.is_bench_job(second["name"], "rust")
    assert first["outputs"] == {
        "over": "${{ steps.check.outputs.over }}",
        "base": "${{ steps.check.outputs.base }}",
    }
    assert second["needs"] == "bench"
    assert second["if"] == "needs.bench.outputs.over != ''"
    for job in (first, second):
        assert not any("continue-on-error" in part for part in [job, *job["steps"]])

    # xtask writes both outputs, or neither when nothing is left to the second machine.
    check = next(step for step in first["steps"] if step.get("id") == "check")
    # The check is the step's last command, so its failure is the job's.
    assert check["run"].endswith(
        """bench.json "${previous[@]}" \\
  --require-reference \\
  --over "$GITHUB_OUTPUT" \\
  --summary "$GITHUB_STEP_SUMMARY"
"""
    )
    steps = {step.get("name"): step for step in second["steps"]}
    measure = steps["Measure both commits"]
    assert measure["env"] == {
        "BASE": "${{ needs.bench.outputs.base }}",
        "OVER": "${{ needs.bench.outputs.over }}",
    }
    lines = [line.strip() for line in measure["run"].splitlines()]
    assert 'git worktree add --detach ../base "$BASE"' in lines
    assert 'measure=(cargo xtask bench --engine "$ENGINE" --scale 1 --only "$OVER")' in lines
    assert not any(line.startswith("set ") for line in lines)
    assert lines[-4:-2] == [
        '(cd ../base && "${measure[@]}" --out "$GITHUB_WORKSPACE/base.json" > /dev/null)',
        '"${measure[@]}" --out head.json > /dev/null',
    ]
    # Last, and nothing after a failure: each result is of the commit it is taken for.
    assert lines[-2:] == [
        """jq -e --arg sha "$BASE" '.git_sha == $sha' base.json""",
        """jq -e --arg sha "$GITHUB_SHA" '.git_sha == $sha' head.json""",
    ]
    compare = steps["Compare the two commits"]
    assert compare["shell"] == "bash"  # pipefail: tee does not hide the comparison's failure
    assert compare["run"] == (
        "cargo xtask bench --beside tests/bench/budgets.toml base.json head.json"
        ' | tee -a "$GITHUB_STEP_SUMMARY"'
    )
    for step in (measure, compare):
        assert "if" not in step

    names = [
        step["with"]["name"]
        for job in (first, second)
        for step in job["steps"]
        if "upload-artifact@" in str(step.get("uses"))
    ]
    assert names == [
        "${{ job.status == 'success' && steps.check.outputs.over == ''"
        " && 'bench-rust' || 'bench-rust-no-reference' }}",
        "bench-rust-again",
    ]


def test_a_slow_cold_start_passes_only_with_a_second_machine_to_decide() -> None:
    """Broken, one of these can leave the workflow green on a slow cold start."""
    import yaml

    path = Path(__file__).resolve().parents[2] / ".github" / "workflows" / "bench.yml"
    jobs = yaml.safe_load(path.read_text(encoding="utf-8"))["jobs"]
    first, second = jobs["lsp-cold-start"], jobs["lsp-cold-start-again"]
    assert "if" not in first
    assert first["outputs"] == {"over": "${{ steps.check.outputs.over }}"}
    assert second["needs"] == "lsp-cold-start"
    assert second["if"] == "needs.lsp-cold-start.outputs.over != ''"
    checks = []
    for job in (first, second):
        assert not any("continue-on-error" in part for part in [job, *job["steps"]])
        uses = [step.get("uses") for step in job["steps"]]
        assert "./.github/actions/bench-cold-start" in uses
        (check,) = [s for s in job["steps"] if s.get("name") == "Check against the budgets"]
        assert "if" not in check
        checks.append(check)
    command = "python3 scripts/perf/check_cold_start.py tests/bench/lsp-cold-start.toml cold-start"
    summary = '--summary "$GITHUB_STEP_SUMMARY"'
    assert checks[0]["id"] == "check"
    assert checks[0]["run"] == f'{command} --over "$GITHUB_OUTPUT" {summary}'
    assert checks[1]["run"] == f"{command} {summary}"
