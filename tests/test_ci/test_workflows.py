"""The CI invariants that catch real mistakes (.github/AGENTS.md).

actionlint (in `lint`) checks the workflows' syntax, expressions and shell;
these tests hold what it cannot: the one required check sees every job, no
workflow runs the Python oracle's comparisons, actions are pinned, permissions
are least-privilege, runs are grouped, and only the release train publishes,
with an internal channel that reaches no registry.
"""

from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path
from typing import Any

import pytest
import yaml
from tests.test_ci import publish_commands

ROOT = Path(__file__).resolve().parents[2]
WORKFLOWS = ROOT / ".github" / "workflows"
CI = WORKFLOWS / "ci.yml"
PUBLISH = WORKFLOWS / "publish.yml"
ALL = sorted(WORKFLOWS.glob("*.yml"))
COMPOSITES = sorted((ROOT / ".github" / "actions").glob("*/action.yml"))

#: The jobs that may hold each write permission (workflow, job). Every other
#: permission is read, at the workflow or the job.
WRITES = {
    ("ci.yml", "python"): {"checks", "code-quality"},  # test report, coverage upload
    ("nightly.yml", "report"): {"issues"},  # the nightly-failure issue
    ("nightly.yml", "mutants-report"): {"issues"},
    # The cap on engine-fuzz.yml's jobs: only its `report` uses it.
    ("nightly.yml", "fuzz"): {"issues"},
    ("fuzz-weekly.yml", "weekly"): {"issues"},
    ("engine-fuzz.yml", "report"): {"issues"},
    ("engine-fuzz-weekly.yml", "replay-report"): {"issues"},
    ("engine-fuzz-weekly.yml", "differential-report"): {"issues"},
    ("engine-fuzz.yml", "history-report"): {"issues"},
    ("codeql.yml", None): {"security-events"},
    ("rust-audit.yml", "issue"): {"issues"},
    ("vocab-upstream.yml", None): {"contents", "pull-requests"},  # opens its PR
    ("publish.yml", "internal-release"): {"contents"},
    ("publish.yml", "release"): {"contents"},
    ("publish.yml", "attest"): {"id-token", "attestations"},
    ("publish.yml", "pypi"): {"id-token"},
    ("publish.yml", "crates"): {"id-token"},
    ("publish.yml", "npm"): {"id-token"},
    # Moves npm's `next` with trusted publishing (npm-dist-tags.yml).
    ("publish.yml", "npm-dist-tags"): {"id-token"},
    ("npm-dist-tags.yml", "next"): {"id-token"},
}

#: The Python oracle's byte-level comparisons run by hand only. `corpus
#: generate` and `corpus faults --out` write workspaces and run no oracle.
ORACLE = re.compile(
    r"xtask (?:golden|compare|mcp)\b|xtask corpus (?!generate\b|faults --out\b)|--oracle\b|"
    r"--check-determinism|golden (?:check|record|diff)\b|--runner (?:node|wasi)\b"
)


def load(path: Path) -> dict[Any, Any]:
    return yaml.safe_load(path.read_text(encoding="utf-8"))


def triggers(workflow: dict[Any, Any]) -> dict[str, Any]:
    """The workflow's `on` (PyYAML reads the key `on` as True)."""
    on = workflow.get("on", workflow.get(True))
    return {on: None} if isinstance(on, str) else dict(on)


def runs(path: Path) -> list[tuple[str, str]]:
    return [
        (job_id, str(step.get("run", "")))
        for job_id, job in load(path)["jobs"].items()
        for step in job.get("steps") or []
    ]


def ci_jobs() -> dict[str, Any]:
    return load(CI)["jobs"]


# --- The one required check ------------------------------------------------


#: Jobs that run beside the gate, not in it: none (the PR fuzzing joined it in #2978, on the
#: evidence in .github/AGENTS.md, "PR fuzzing").
#: The PR fuzzing's jobs: held to the rules of a job a fork's pull request runs, and outside the
#: gate (its build alone takes most of the gate's ten minutes): they report beside it.
PR_FUZZ_JOBS = {"fuzz-pr-select", "fuzz-pr"}
#: Jobs that report beside `PR gate`, over its ten-minute budget: the PR fuzzing, and the
#: instruction counts (`throughput`, a p90 of 12.8 min).
OUTSIDE_THE_GATE: set[str] = {*PR_FUZZ_JOBS, "throughput"}


#: The labels CI reads: `release` (scripts/ci/changes.py), `semver-breaking` (the two semver
#: jobs) and the fuzz floors' waiver (xtask/src/fuzz_floors.rs). A `labeled` event for any other
#: label only skips (`changes` and the gate), so it cannot cancel the run that checks the PR.
LABELS_CI_READS = ["release", "semver-breaking", "fuzz-floor-lowered"]
NOOP_LABEL_EVENT = (
    "(github.event.action == 'labeled' && !contains(fromJSON('"
    + json.dumps(LABELS_CI_READS, separators=(",", ":"))
    + "'), github.event.label.name))"
)


def test_the_labels_ci_reads_are_the_ones_a_label_event_runs_for() -> None:
    text = CI.read_text(encoding="utf-8")
    # Where a label is read: a new reader is a new place to list its label above.
    assert text.count("github.event.pull_request.labels") == 4, (
        "ci.yml reads pull request labels somewhere new: add its label to LABELS_CI_READS here "
        "and in the workflow's expressions, or a bot adding it would not run CI"
    )
    read = set(re.findall(r'index\("([\w-]+)"\)', text))
    changes = (ROOT / "scripts" / "ci" / "changes.py").read_text(encoding="utf-8")
    read |= set(re.findall(r'"([\w-]+)" in labels', changes))
    floors = (ROOT / "xtask" / "src" / "fuzz_floors.rs").read_text(encoding="utf-8")
    read |= set(re.findall(r'pub const LABEL: &str = "([\w-]+)"', floors))
    assert read == set(LABELS_CI_READS), read
    # The workflow's own expressions name exactly this list.
    assert (
        text.count(NOOP_LABEL_EVENT) == 6
    )  # group, cancel, changes, fuzz-pr-select, gate name, gate if
    assert ci_jobs()["changes"]["if"] == f"${{{{ !{NOOP_LABEL_EVENT} }}}}"


def test_every_job_skips_for_a_label_event_ci_does_not_read() -> None:
    """The run of such an event skips whole: each job needs `changes` (which skips), or says so."""
    jobs = ci_jobs()

    def skips(job_id: str) -> bool:
        """True for `changes`, a job naming the event itself, or one needing a job that skips."""
        if job_id == "changes" or NOOP_LABEL_EVENT in " ".join(
            str(jobs[job_id].get("if", "")).split()
        ):
            return True
        needs = jobs[job_id].get("needs") or []
        needs = [needs] if isinstance(needs, str) else needs
        return any(skips(n) for n in needs)

    for job_id in jobs:
        if job_id in {"changes", "gate"}:
            continue
        assert skips(job_id), (
            f"{job_id} runs for a label event CI does not read: it needs a path to `changes`, or "
            "`!` + NOOP_LABEL_EVENT in its `if`"
        )


def test_the_gate_needs_every_job() -> None:
    jobs = ci_jobs()
    gated = set(jobs["gate"]["needs"])
    expected = set(jobs) - {"gate"} - OUTSIDE_THE_GATE
    assert gated == expected, {"missing": expected - gated, "extra": gated - expected}
    # The required check's name; a label-only run renames its (skipped) gate.
    assert jobs["gate"]["name"].endswith("|| 'PR gate' }}")
    assert jobs["gate"]["if"] == f"${{{{ !cancelled() && !{NOOP_LABEL_EVENT} }}}}"
    # The branch rules require it alone; the guide lists what they require.
    guide = (ROOT / ".github" / "AGENTS.md").read_text(encoding="utf-8")
    block = guide.split("<!-- required-checks -->", 1)[1].split("```text\n", 1)[1]
    assert block.split("```", 1)[0].split("\n")[:-1] == ["PR gate"]


@pytest.mark.parametrize(
    ("results", "passes"),
    [
        ({"changes": "success", "build": "success", "node": "skipped"}, True),
        ({"changes": "success", "build": "failure"}, False),
        ({"changes": "success", "build": "cancelled"}, False),
        ({"changes": "failure", "build": "skipped"}, False),
    ],
)
def test_the_gate_fails_unless_every_needed_job_passed(
    results: dict[str, str], passes: bool
) -> None:
    script = ci_jobs()["gate"]["steps"][0]["run"]
    body = script.split("<<'PY'\n", 1)[1].rsplit("PY", 1)[0]
    needs = {job: {"result": result} for job, result in results.items()}
    done = subprocess.run(
        ["python3", "-c", body.replace("\n          ", "\n").strip()],
        env={"NEEDS": json.dumps(needs), "PATH": "/usr/bin:/bin"},
        capture_output=True,
        text=True,
        check=False,
    )
    assert (done.returncode == 0) is passes, done.stdout + done.stderr


def test_the_changes_jobs_outputs_are_what_changes_py_writes() -> None:
    """Each output is changes.py's own, read under its own name, and every one a job
    reads exists: a typo in `needs.changes.outputs.<x>` or a swapped mapping
    (`vocab: ${{ steps.plan.outputs.fields }}`) reads as empty or valid, and the job
    never runs."""
    from tests.test_ci.test_changes import changes, metadata

    outputs = ci_jobs()["changes"]["outputs"]
    dirs, _ = changes.workspace_graph(metadata())
    assert set(outputs) == set(changes.Plan(mode="pr").outputs(dirs))
    for name, value in outputs.items():
        assert value == f"${{{{ steps.plan.outputs.{name} }}}}", name
    read = set(re.findall(r"needs\.changes\.outputs\.([\w-]+)", CI.read_text(encoding="utf-8")))
    assert read <= set(outputs)


def test_engine_lint_runs_the_licence_scan_alone_for_a_legal_file() -> None:
    """A change to NOTICE or LICENSE (`licence`, without `rust`) starts engine-lint, and
    only the licence scan runs in it: the lints are `rust`'s (#2350)."""
    job = ci_jobs()["engine-lint"]
    assert "needs.changes.outputs.licence == 'true'" in job["if"]
    guarded = {"rustfmt", "clippy", "rustdoc"}
    steps = {step["name"]: step for step in job["steps"] if "name" in step}
    for name in guarded:
        assert steps[name]["if"] == "needs.changes.outputs.rust == 'true'", name
    scan = steps["license scan (no oracle references)"]
    assert "if" not in scan


#: Jobs pinned to one Linux image: `throughput`'s instruction budgets
#: (tests/bench/instructions.toml) are recorded under one valgrind and glibc, so
#: they are checked on that image, as bench.yml's timings are on theirs.
PINNED_RUNNERS = {"throughput": "ubuntu-24.04"}


def test_the_gates_jobs_run_on_linux_and_only_the_build_compiles() -> None:
    """A pull request's jobs run on Linux; `rust-tests` builds and runs the Rust tests and
    `native` builds the wheel the Python jobs install: no other job compiles again."""
    for job_id, job in ci_jobs().items():
        if "runs-on" in job:
            assert job["runs-on"] == PINNED_RUNNERS.get(job_id, "ubuntu-latest"), job_id
    compiles = re.compile(
        r"\bcargo (?:build|test|nextest run)\b|\bmaturin\b|\buv (?:sync|build)\b(?!.*--no-install)"
    )
    for job_id in ("python", "gitlab-ci-lint", "lint"):
        job = ci_jobs()[job_id]
        env = job.get("env") or {}
        for step in job["steps"]:
            run = str(step.get("run", ""))
            for line in run.replace("\\\n", " ").splitlines():
                assert not compiles.search(line), (job_id, line)
        runs = "\n".join(str(step.get("run", "")) for step in job["steps"])
        if job_id in ("python", "gitlab-ci-lint"):
            # The build's wheel, and `uv run` never builds the project again.
            assert "uv pip install --no-deps .native/opentide-*.whl" in runs, job_id
            assert env.get("UV_NO_SYNC") == "1", job_id
            # The wheel E2E tests install that wheel instead of building one.
            assert env.get("OPENTIDE_TEST_WHEELHOUSE") == "${{ github.workspace }}/.native"
    native = "\n".join(str(step.get("run", "")) for step in ci_jobs()["native"]["steps"])
    assert "maturin build --locked --profile dev" in native


def test_the_website_guard_runs_the_websites_one_check_on_this_runs_tree() -> None:
    """opentidehq/website syncs docs/ and lists crates/ every hour, and takes a tree only when its
    `pnpm check:upstream` passes; `website` runs that command on this run's own
    tree (not the branch the website's .gitmodules names), so a tree the site
    would hold back fails the pull request. The checks are the website's
    (its AGENTS.md, "Upstream checks"): the job lists none of them itself."""
    job = ci_jobs()["website"]
    assert job["if"] == "needs.changes.outputs.website == 'true'"
    checkouts = {
        str((step.get("with") or {}).get("path", ".")): step.get("with") or {}
        for step in job["steps"]
        if str(step.get("uses", "")).startswith("actions/checkout@")
    }
    assert set(checkouts) == {
        "website",
        "website/vendor/opentide",
        "website/vendor/specifications",
    }
    assert checkouts["website"]["repository"] == "opentidehq/website"
    assert checkouts["website"]["ref"] == "main"
    assert checkouts["website/vendor/specifications"]["repository"] == "opentidehq/specifications"
    assert checkouts["website/vendor/specifications"]["ref"] == "main"
    # This run's whole tree, a git checkout: no other repository, no other ref,
    # and not sparse. The site reads crates/*/Cargo.toml as well as docs/; a
    # docs-only checkout let a crate change pass a guard the sync then failed.
    ours = checkouts["website/vendor/opentide"]
    assert "repository" not in ours and "ref" not in ours
    assert "sparse-checkout" not in ours
    runs = [
        (str(step["run"]).strip(), step.get("working-directory"))
        for step in job["steps"]
        if "run" in step
    ]
    assert runs == [
        ("pnpm install --frozen-lockfile", "website"),
        ("pnpm check:upstream", "website"),
    ]
    # No check of the website's listed here, and no skip of one of its tests.
    text = yaml.safe_dump(job)
    for check in (
        "sync:content",
        "pnpm test",
        "types:check",
        "next build",
        "check:docs",
        "verify:docs",
    ):
        assert check not in text, check
    assert "NODE_OPTIONS" not in text and "test-skip-pattern" not in text
    assert not (ROOT / "scripts" / "ci" / "website-sync.sh").exists()


def test_the_deny_job_fails_on_an_exception_that_no_longer_matches() -> None:
    """An `[advisories] ignore` entry removes itself (docs/internal/supply-chain.md): cargo-deny
    reports an ignored advisory no crate matches as the lint `advisory-not-detected`, a warning
    unless denied. The workspace run denies it, so the entry for libafl's bincode fails CI the day
    a libafl release drops bincode. The placeholder crate's run reads the same deny.toml but never
    has libafl, so it must not carry the flag."""
    job = ci_jobs()["deny"]
    commands = {
        str(step["name"]): str(step["run"]).strip() for step in job["steps"] if "run" in step
    }
    workspace = commands["cargo deny (workspace)"]
    assert "--manifest-path" not in workspace
    assert re.search(r"\bcheck\b.* -D advisory-not-detected\b", workspace), workspace
    placeholder = commands["cargo deny (publishing/ placeholder crate)"]
    assert "--manifest-path publishing/placeholders/crates/opentide/Cargo.toml" in placeholder
    assert "advisory-not-detected" not in placeholder
    # The lint and the flag exist in the version CI pins (0.20.2): a pin moved to a release that
    # renames the lint needs this test and the docs to follow.
    tools = [
        str((step.get("with") or {}).get("tools", ""))
        for step in job["steps"]
        if "rust-setup" in str(step.get("uses", ""))
    ]
    assert tools == ["cargo-deny@0.20.2"]
    # Every exception is accepted risk or has an issue, and none is left without a way out.
    deny = (ROOT / "deny.toml").read_text(encoding="utf-8")
    assert "advisory-not-detected" in deny
    assert "2786" not in deny


def test_the_deny_job_reads_every_tracked_cargo_lock() -> None:
    """A Cargo.lock cargo-deny does not read is audited only by the daily run (#3161): a yanked
    crate or an advisory there reaches nobody until the nightly issue. The root lock is the
    workspace's own run; every other one needs a `--manifest-path` run in the deny job."""
    job = ci_jobs()["deny"]
    commands = " ".join(str(step["run"]) for step in job["steps"] if "run" in step)
    locks = subprocess.run(
        ["git", "ls-files", "-z", "--", ":(glob)**/Cargo.lock"],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.split("\0")
    for lock in filter(None, locks):
        if lock == "Cargo.lock":
            continue
        manifest = lock.removesuffix("Cargo.lock") + "Cargo.toml"
        assert f"--manifest-path {manifest} " in commands + " ", f"{lock}: no cargo deny run"


# --- What no workflow does ---------------------------------------------------


@pytest.mark.parametrize("path", ALL, ids=lambda p: p.name)
def test_no_workflow_runs_a_python_oracle_comparison(path: Path) -> None:
    for job_id, run in runs(path):
        assert not ORACLE.search(run), (path.name, job_id, run)


@pytest.mark.parametrize("path", ALL + COMPOSITES, ids=lambda p: f"{p.parent.name}/{p.name}")
def test_actions_are_pinned_by_commit_and_local_ones_exist(path: Path) -> None:
    """A local action's typo fails only when its step runs (actionlint does not see it)."""
    document = load(path)
    jobs = document["jobs"].values() if "jobs" in document else [document["runs"]]
    for job in jobs:
        uses = [job["uses"]] if "uses" in job else []
        uses += [s["uses"] for s in job.get("steps") or [] if "uses" in s]
        for action in uses:
            if action.startswith("./.github/actions/"):
                assert (ROOT / action / "action.yml").is_file(), (path.name, action)
            elif action.startswith("./.github/workflows/"):
                assert (ROOT / action).is_file(), (path.name, action)
            else:
                assert re.fullmatch(r"[\w.-]+/[\w./-]+@[0-9a-f]{40}", action), (path.name, action)


@pytest.mark.parametrize("path", ALL, ids=lambda p: p.name)
def test_permissions_are_least_privilege_and_checkouts_keep_no_credentials(path: Path) -> None:
    """Writes only where WRITES grants them (publish.yml's OIDC tokens in its four
    publishing jobs alone); no checkout leaves the token in .git/config, except
    vocab-upstream.yml's, which pushes the branch of the pull request it opens."""
    workflow = load(path)
    top = workflow.get("permissions")
    assert isinstance(top, dict), f"{path.name}: no workflow-level permissions"
    for job_id, job in [(None, {"permissions": top}), *workflow["jobs"].items()]:
        granted = job.get("permissions") or {}
        writes = {scope for scope, level in granted.items() if level == "write"}
        assert writes <= WRITES.get((path.name, job_id), set()), (path.name, job_id, writes)
    if path.name == "publish.yml":
        # Its publishing jobs do hold their OIDC token: without it, a release fails
        # only on the day it runs.
        holders = {
            job_id
            for job_id, job in workflow["jobs"].items()
            if (job.get("permissions") or {}).get("id-token") == "write"
        }
        assert holders == {"attest", "pypi", "crates", "npm", "npm-dist-tags"}
        assert top == {"contents": "read"}
    if path.name == "vocab-upstream.yml":
        return
    for job in workflow["jobs"].values():
        for step in job.get("steps") or []:
            if str(step.get("uses", "")).startswith("actions/checkout@"):
                assert (step.get("with") or {}).get("persist-credentials") is False, path.name


def test_runs_are_grouped_and_a_pull_request_cancels_its_stale_run() -> None:
    codeql = load(WORKFLOWS / "codeql.yml")["concurrency"]
    assert codeql["group"].endswith(
        "${{ github.event_name == 'pull_request' && github.ref || github.run_id }}"
    )
    assert codeql["cancel-in-progress"] == "${{ github.event_name == 'pull_request' }}"
    ci = load(CI)["concurrency"]
    # A label CI does not read leaves the pull request's group (its own, the run id) and
    # cancels nothing, so a bot's labels after `opened` stop killing the real run.
    assert ci["group"].endswith(
        "${{ github.event_name == 'pull_request' && !" + NOOP_LABEL_EVENT + " && github.ref"
        " || github.run_id }}"
    )
    assert ci["cancel-in-progress"] == (
        "${{ github.event_name == 'pull_request' && !" + NOOP_LABEL_EVENT + " }}"
    )
    publish = load(PUBLISH)["concurrency"]
    assert publish == {"group": "publish", "cancel-in-progress": False}


def test_the_pr_gate_runs_on_the_merge_queue_without_a_run_never_cancelled_or_skipped() -> None:
    """`PR gate` is the one required check, so a merge queue (#2028) needs it on `merge_group`:
    ci.yml takes the event, and its `changes` job reads the group's commits."""
    assert "merge_group" in triggers(load(CI))
    step = next(step for step in ci_jobs()["changes"]["steps"] if step.get("id") == "plan")
    for variable in ("BASE_SHA", "HEAD_SHA", "BASE_REF"):
        assert "github.event.merge_group." in step["env"][variable], variable
    # The gate is required whatever happened: it has no `if` that the event could turn off.
    assert ci_jobs()["gate"]["if"] == f"${{{{ !cancelled() && !{NOOP_LABEL_EVENT} }}}}"
    # No other workflow is a required check: none needs the event.
    for path in WORKFLOWS.glob("*.yml"):
        if path != CI:
            assert "merge_group" not in triggers(load(path)), path.name


def test_the_semver_label_declares_a_break_for_a_pull_request_and_its_merge() -> None:
    """A pull request labelled `semver-breaking` runs both semver jobs as a major release, and
    so does the push of its squash merge (the label of the pull request that made the commit);
    without the label nothing is passed."""
    for job_id in ("facade-semver", "facade-reexports"):
        job = ci_jobs()[job_id]
        assert "SEMVER_BREAKING" not in job.get("env", {}), job_id
        assert job["permissions"]["pull-requests"] == "read", job_id
        step = next(s for s in job["steps"] if "semver-breaking" in str(s.get("run", "")))
        script = str(step["run"])
        assert step["env"]["GH_TOKEN"] == "${{ github.token }}"
        assert "github.event.pull_request.labels" in step["env"]["LABELS"]
        assert "commits/${GITHUB_SHA}/pulls" in script, job_id
        assert 'index("semver-breaking")' in script and "$GITHUB_ENV" in script.replace("{", "")
        # The step precedes the checks that read it.
        text = "\n".join(str(s.get("run", "")) for s in job["steps"])
        assert text.index("SEMVER_BREAKING=true") < text.index('"${SEMVER_BREAKING:-}"'), job_id
        assert "args+=(--release-type major)" in text and "::notice::" in text, job_id
        # Unlabelled, the release type is never named: the commands run as before.
        assert "--release-type minor" not in text, job_id
    # `labeled` re-runs the pull request, so adding the label re-evaluates the gate.
    assert "labeled" in triggers(load(CI))["pull_request"]["types"]


def called_workflows(name: str) -> set[str]:
    """Every workflow `name` calls, and those they call in turn."""
    called: set[str] = set()
    for job in load(WORKFLOWS / name)["jobs"].values():
        uses = str(job.get("uses", ""))
        if uses.startswith("./.github/workflows/"):
            callee = uses.removeprefix("./.github/workflows/")
            called |= {callee, *called_workflows(callee)}
    return called


def test_each_workflow_has_one_cadence_and_ci_calls_none() -> None:
    """ci.yml is a change's checks (pull request, merge queue, push) and calls no workflow:
    a called workflow's jobs are drawn in every run's graph, skipped or not. The nightly and
    the release check are workflows of their own; what they call has no schedule of its own,
    so a failure there is the nightly's, which its `report` files."""
    assert called_workflows("ci.yml") == set()
    assert set(triggers(load(CI))) == {"push", "pull_request", "merge_group", "workflow_dispatch"}
    assert set(triggers(load(WORKFLOWS / "nightly.yml"))) == {"schedule", "workflow_dispatch"}
    called = called_workflows("nightly.yml")
    assert {
        "coverage.yml",
        "bench.yml",
        "oracle.yml",
        "engine-fuzz.yml",
        "release-check.yml",
        "release-pipeline.yml",
    } <= called
    for name in called:
        on = set(triggers(load(WORKFLOWS / name)))
        assert "workflow_call" in on and not on & {"schedule", "push", "merge_group"}, name
    # The release check runs on a release pull request, on demand and in the nightly: no schedule.
    assert "schedule" not in triggers(load(WORKFLOWS / "release-check.yml"))


def test_the_nightly_report_waits_for_every_job_and_closes_its_issue_on_a_pass() -> None:
    jobs = load(WORKFLOWS / "nightly.yml")["jobs"]
    report = jobs["report"]
    # It reads the run's failed jobs: one still running when it starts is missed.
    assert set(report["needs"]) == set(jobs) - {"report"}
    assert report["if"] == "always()"
    # The jobs that take the packages' artifacts run whatever else in them failed.
    for job_id in ("cli-windows-smoke", "engine-release-consumers"):
        assert jobs[job_id]["needs"] == "packages", job_id
        assert jobs[job_id]["if"] == "${{ !cancelled() }}", job_id
    assert jobs["packages"]["uses"] == "./.github/workflows/release-check.yml"
    assert jobs["packages"]["with"]["av-gate"] is False
    # A passing nightly on the base branch closes the open failure issue; one on another
    # branch (a Run workflow) never does (#2584 stayed open after its last failure).
    script = "\n".join(str(s.get("run", "")) for s in report["steps"])
    passed = script.index('echo "The nightly passed."')
    closing = script.index('gh issue close "${issue}" --reason completed')
    assert passed < closing < script.index("exit 0", passed)
    assert script.index('if [[ "${REF}" == "development" ]]', passed) < closing
    assert script.index('select(.title == "Nightly CI failure")', passed) < closing
    # The engine tests build with a push's features (changes.py), not an input to forget.
    steps = jobs["engine-test-os"]["steps"]
    assert any("scripts/ci/changes.py --features" in str(s.get("run", "")) for s in steps)


def test_the_release_check_runs_on_release_pull_requests_only() -> None:
    """A release pull request (a release/* branch into development, or the `release` label,
    which ci.yml's changes.py reads too) builds every package; any other pull request skips
    the run whole, and a label other than `release` neither runs nor cancels it."""
    workflow = load(WORKFLOWS / "release-check.yml")
    on = triggers(workflow)
    assert "labeled" in on["pull_request"]["types"]
    jobs = workflow["jobs"]
    condition = " ".join(str(jobs["release"]["if"]).split())
    assert condition.startswith("github.event_name != 'pull_request' ||")
    assert "contains(github.event.pull_request.labels.*.name, 'release')" in condition
    assert "startsWith(github.head_ref, 'release/')" in condition
    assert "github.event.label.name == 'release'" in condition
    assert "release" in LABELS_CI_READS
    noop = "!(github.event.action == 'labeled' && github.event.label.name != 'release')"
    assert noop in workflow["concurrency"]["group"]
    assert workflow["concurrency"]["cancel-in-progress"] == (
        f"${{{{ github.event_name == 'pull_request' && {noop} }}}}"
    )
    assert jobs["release"]["uses"] == "./.github/workflows/release-pipeline.yml"
    # The antivirus gate: a release pull request's and Run workflow's, not the nightly's.
    assert jobs["release"]["with"]["av-gate"] == (
        "${{ github.event_name == 'pull_request' || inputs.av-gate }}"
    )
    # The Python matrix runs on the pipeline's wheel: nothing else builds one.
    matrix = jobs["python-matrix"]
    assert matrix["needs"] == "release"
    assert matrix["if"] == "${{ !cancelled() && needs.release.result == 'success' }}"
    downloads = [s for s in matrix["steps"] if "download-artifact" in str(s.get("uses", ""))]
    assert [s["with"]["name"] for s in downloads] == ["wheels-linux-x64"]


def order_of(job: dict[Any, Any], name: str) -> int:
    return [s.get("name", "") for s in job["steps"]].index(name)


def test_the_weekly_fuzz_checks_run_on_a_schedule_only_and_write_issues_from_one_job() -> None:
    """The replay's mutants and the differentials cost runner-hours: on a schedule or by hand,
    never on a pull request or a push. The mutants are sharded by the plan and time-boxed like
    the nightly's; the replay is the one judge, with its own baseline (cargo-mutants' would
    run the mutated crate's tests); only the two report jobs write; the last release is the pinned
    one and the vendor oracles are oracle.yml's, fed the week's entries."""
    path = WORKFLOWS / "engine-fuzz-weekly.yml"
    workflow = load(path)
    assert set(triggers(workflow)) == {"schedule", "workflow_dispatch"}
    jobs = workflow["jobs"]
    assert {
        j for j, job in jobs.items() if (job.get("permissions") or {}).get("issues") == "write"
    } == {"replay-report", "differential-report"}
    assert jobs["plan"]["permissions"] == {"contents": "read", "actions": "read"}
    assert jobs["differential"]["permissions"] == {"contents": "read", "actions": "read"}
    shards = jobs["replay"]
    assert shards["strategy"]["matrix"] == "${{ fromJSON(needs.plan.outputs.shards) }}"
    assert shards["strategy"]["fail-fast"] is False and shards["strategy"]["max-parallel"] <= 12
    script = next(
        str(s["run"]) for s in shards["steps"] if s.get("name") == "The shard's mutants, time-boxed"
    )
    assert 'timeout --signal=INT --kill-after=10m "${MUTANTS_MINUTES}m"' in script
    # The tests run without the step's output files: a line a test appends there fails the
    # step (run 47961310901, shard 14).
    assert "env -u GITHUB_OUTPUT -u GITHUB_STEP_SUMMARY" in script
    assert "weekly_fuzz.py mutants-args --plan replay-plan" in script and '"${scope[@]}"' in script
    assert "--baseline skip" in script and "-- --test replay -E" in script
    assert "--shuffle" in script
    canary = next(s for s in shards["steps"] if str(s.get("name", "")).startswith("Canary"))
    assert "canary-check" in canary["run"] and "canary-args" in canary["run"]
    assert order_of(shards, canary["name"]) < order_of(shards, "The shard's mutants, time-boxed")
    # A hung canary fails on its own limit, and the worst case of the shard fits its job.
    assert canary["timeout-minutes"] <= 20
    baseline_limit = next(
        s["timeout-minutes"]
        for s in shards["steps"]
        if str(s.get("name", "")).startswith("Baseline")
    )
    assert (
        baseline_limit + canary["timeout-minutes"] + int(shards["env"]["MUTANTS_MINUTES"]) + 10
        <= (shards["timeout-minutes"])
    )
    assert "--cargo-test-arg=--profile=mutants" in script
    baseline = next(s for s in shards["steps"] if str(s.get("name", "")).startswith("Baseline"))
    assert "--package opentide-fuzz" in baseline["run"] and "--test replay" in baseline["run"]
    order = [s.get("name", "") for s in shards["steps"]]
    assert order.index(baseline["name"]) < order.index("The shard's mutants, time-boxed")
    assert int(shards["env"]["MUTANTS_MINUTES"]) + 30 <= shards["timeout-minutes"]
    planner = (ROOT / "scripts" / "ci" / "nightly_mutants.py").read_text(encoding="utf-8")
    box = re.search(r"^BOX_MINUTES = (\d+)$", planner, re.MULTILINE)
    assert box is not None and int(shards["env"]["MUTANTS_MINUTES"]) == int(box[1])
    assert "0 | 2 | 3) ;;" in script and "124 | 137)" in script
    # The corpus is read from the nightly's artifact and no job commits anything.
    for job in jobs.values():
        text = yaml.safe_dump(job)
        assert "git push" not in text and "git commit" not in text
    assert jobs["oracles"]["uses"] == "./.github/workflows/oracle.yml"
    assert jobs["oracles"]["with"] == {"feed": "fuzz-oracle-feed"}
    differential = "\n".join(str(s.get("run", "")) for s in jobs["differential"]["steps"])
    assert "weekly_fuzz.py release" in differential and "weekly_fuzz.py compare" in differential
    assert "--old release-bin/opentide-release" in differential
    assert (ROOT / "scripts" / "ci" / "last_release.toml").is_file()


def test_the_oracles_run_without_a_feed_as_they_always_did() -> None:
    """oracle.yml's `feed` input narrows it to the oracles that read the week's entries and
    leaves the rest of the jobs alone: with no feed, every job's condition is as it was."""
    jobs = load(WORKFLOWS / "oracle.yml")["jobs"]
    fed = {"kql", "falco", "yara", "elastic"}
    for job_id, job in jobs.items():
        condition = str(job.get("if", ""))
        if job_id in fed:
            assert "inputs.feed" not in condition, job_id
        else:
            assert "inputs.feed == ''" in condition, job_id
    # The reports of the fed jobs are uploaded only for a feed.
    for job_id in fed:
        steps = jobs[job_id]["steps"]
        uploads = [s for s in steps if str(s.get("name", "")) == "Upload the feed's report"]
        assert len(uploads) == 1 and "inputs.feed != ''" in uploads[0]["if"], job_id


def test_a_pull_request_gives_its_mutants_counts_and_the_gate_checks_them() -> None:
    """scripts/ci/pr_mutants.py is a step of `gate`, not a job: a pull request pays no runner
    for it. It reads the description and the files through the API, not the event, so after an
    edit "Re-run failed jobs" re-runs the gate alone and reads the new text (no empty commit, no
    close and reopen: the steward skill forbids both). On a pull request only: the merge queue's
    run skips it, as the description is not its event's. It runs no mutants itself."""
    jobs = load(WORKFLOWS / "ci.yml")["jobs"]
    assert "mutants-line" not in jobs
    gate = jobs["gate"]
    assert gate["permissions"] == {"contents": "read", "pull-requests": "read"}
    # The verdict on the needed jobs stays the first step, whatever follows.
    assert gate["steps"][0]["name"] == "Every needed job passed"
    fetch, check = gate["steps"][1:]
    when = "${{ !cancelled() && github.event_name == 'pull_request' }}"
    assert fetch["if"] == check["if"] == when
    assert fetch["with"]["sparse-checkout"].split() == [
        "scripts/ci/pr_mutants.py",
        ".cargo/mutants.toml",
    ]
    assert check["run"] == "python3 scripts/ci/pr_mutants.py"
    assert check["env"] == {
        "GH_TOKEN": "${{ github.token }}",
        "REPO": "${{ github.repository }}",
        "PR_NUMBER": "${{ github.event.pull_request.number }}",
    }
    assert "pull_request.body" not in str(gate)


def test_mutation_testing_runs_in_the_nightly_only_on_the_nights_diff() -> None:
    """Mutants cost runner-hours: never on a pull request or a push, sharded and time-boxed,
    and survivors never fail the nightly (only a shard's own error does)."""
    jobs = load(WORKFLOWS / "nightly.yml")["jobs"]
    for path in ALL:
        # The weekly replay's mutants (engine-fuzz-weekly.yml) have their own contract below.
        if path.name not in ("nightly.yml", "engine-fuzz-weekly.yml"):
            assert "cargo mutants" not in path.read_text(encoding="utf-8"), path.name
    plan, shards, report = jobs["mutants-plan"], jobs["mutants"], jobs["mutants-report"]
    assert "nightly_mutants.py plan" in "\n".join(str(s.get("run", "")) for s in plan["steps"])
    assert plan["permissions"] == {"contents": "read", "actions": "read"}
    # Sharded by the plan, in parallel but leaving runners, each one time-boxed.
    assert (
        shards["strategy"]["matrix"]["shard"]
        == "${{ fromJSON(needs.mutants-plan.outputs.shards) }}"
    )
    assert shards["strategy"]["fail-fast"] is False
    assert shards["strategy"]["max-parallel"] <= 12
    # The step is scripts/ci/mutants-shard.sh; test_mutants_shard.py runs every exit of it.
    step = next(s for s in shards["steps"] if s.get("name") == "The shard's mutants, time-boxed")
    assert step["run"].strip() == "scripts/ci/mutants-shard.sh"
    script = (ROOT / "scripts" / "ci" / "mutants-shard.sh").read_text(encoding="utf-8")
    assert 'timeout --signal=INT --kill-after=10m "$1"' in script
    assert 'mutants "${MUTANTS_MINUTES}m"' in script
    # The tests run without the step's output files: a line a test appends there fails the
    # step (run 47961310901, shard 14).
    assert "env -u GITHUB_OUTPUT -u GITHUB_STEP_SUMMARY" in script
    assert "--in-diff mutants-plan/mutants.diff" in script and '"${scope[@]}"' in script
    assert int(shards["env"]["MUTANTS_MINUTES"]) + 30 <= shards["timeout-minutes"]
    # Each shard's packages and part come from the plan, which weighs them by cost against
    # the same box (run 47460346599's shard 1 drew slow mutants by count and reached a sixth).
    assert "nightly_mutants.py shard-args --plan mutants-plan" in script
    planner = (ROOT / "scripts" / "ci" / "nightly_mutants.py").read_text(encoding="utf-8")
    box = re.search(r"^BOX_MINUTES = (\d+)$", planner, re.MULTILINE)
    assert box is not None and int(shards["env"]["MUTANTS_MINUTES"]) == int(box[1])
    upload = next(s for s in plan["steps"] if s.get("name") == "Upload the plan")
    assert {"mutants-plan/shards.json", "mutants-plan/costs.json"} <= set(
        upload["with"]["path"].split()
    )
    assert "0 | 2 | 3) ;;" in script and "124 | 137)" in script
    # A mutant that loops while allocating must fail its test, not kill the runner (run
    # 47460346599): the tests run under nextest's `mutants` profile and its address-space cap,
    # and every outcome is in the log, which is what a lost shard leaves.
    assert "--cargo-test-arg=--profile=mutants" in script
    assert "--caught --unviable" in script
    # An address-space cap, not a resident one: the tests' resident memory sits far below it
    # (the whole workspace at 8 threads peaked at 3.7 GB, eight runaway mutants' tests at
    # 5.4 GB), so its eight-fold sum may reach the runner's 16 GB, never pass it.
    assert (
        0
        < int(shards["env"]["MUTANTS_TEST_AS_MB"]) * int(shards["env"]["NEXTEST_TEST_THREADS"])
        <= 16 * 1024
    )
    nextest = (ROOT / ".config" / "nextest.toml").read_text(encoding="utf-8")
    assert "[profile.mutants]" in nextest and 'run-wrapper = "mutants-cap"' in nextest
    assert shards["permissions"] == {"contents": "read"}
    # Every job checks out the run's own commit, never a job output (CodeQL's cache poisoning).
    for job in (plan, shards, report):
        checkout = next(
            s for s in job["steps"] if str(s.get("uses", "")).startswith("actions/checkout@")
        )
        assert "ref" not in checkout["with"]
    # The report runs whatever the shards did, files issues only on development's nights,
    # and moves the base only from them.
    assert report["if"] == "always() && needs.mutants-plan.result == 'success'"
    assert report["needs"] == ["mutants-plan", "mutants"]
    text = "\n".join(str(s.get("run", "")) for s in report["steps"])
    assert '"${GITHUB_REF}" == "refs/heads/development"' in text and "--file-issues" in text
    upload = next(s for s in report["steps"] if s.get("with", {}).get("name") == "mutants-state")
    assert upload["if"].startswith("github.ref == 'refs/heads/development'")


def test_the_nightly_fuzz_is_planned_from_the_classes_and_files_issues_in_one_job() -> None:
    """Every target runs through the plan (xtask/fuzz.toml, held to the harness by a Rust test),
    only `report` writes, and nothing in it runs on a pull request or a push."""
    workflow = load(WORKFLOWS / "engine-fuzz.yml")
    assert set(triggers(workflow)) == {"workflow_call", "workflow_dispatch"}
    for on in ("workflow_call", "workflow_dispatch"):
        assert {"minutes", "targets"} <= set(triggers(workflow)[on]["inputs"])
    jobs = workflow["jobs"]
    assert set(jobs) == {
        "plan",
        "fuzz",
        "merge",
        "throughput",
        "reach",
        "report",
        "history",
        "history-report",
    }
    # The throughput table only warns: it reads the shards' figures and writes nothing.
    assert jobs["throughput"]["permissions"] == {"contents": "read"}
    assert jobs["fuzz"]["strategy"]["matrix"] == "${{ fromJSON(needs.plan.outputs.shards) }}"
    writers = {
        job_id
        for job_id, job in jobs.items()
        if "write" in " ".join(map(str, (job.get("permissions") or {}).values()))
    }
    assert writers == {"report", "history-report"}
    assert jobs["report"]["permissions"] == {"contents": "read", "issues": "write"}
    assert jobs["history-report"]["permissions"] == {
        "contents": "read",
        "actions": "read",
        "issues": "write",
    }
    assert jobs["history"]["permissions"] == {"contents": "read"}
    # `reach` replays the corpus's inputs: it reads other runs' artifacts and writes nothing,
    # and the gate fails the job (no `continue-on-error` on the step that runs it).
    assert jobs["reach"]["permissions"] == {"contents": "read", "actions": "read"}
    assert jobs["reach"]["needs"] == ["plan", "merge"]
    gate = next(s for s in jobs["reach"]["steps"] if "nightly_fuzz.py reach" in s.get("run", ""))
    assert "continue-on-error" not in gate
    upload = next(s for s in jobs["reach"]["steps"] if s.get("with", {}).get("name") == "fuzz-reach"
                  and "upload-artifact" in s["uses"])  # fmt: skip
    assert upload["if"] == "always()" and upload["with"]["retention-days"] == 30
    text = "\n".join(step for _, step in runs(WORKFLOWS / "engine-fuzz.yml"))
    assert "--file-issues" in text and '"${GITHUB_REF}" == "refs/heads/development"' in text
    # The caller's job caps every job here: it grants what they ask, and the nightly's
    # report names the workflow among those that write.
    caller = load(WORKFLOWS / "nightly.yml")["jobs"]["fuzz"]
    assert caller["uses"] == "./.github/workflows/engine-fuzz.yml"
    assert caller["permissions"] == {"contents": "read", "actions": "read", "issues": "write"}


def test_the_weekly_run_has_a_schedule_and_one_history_job_per_patch() -> None:
    """#2782: the weekly schedule is fuzz-weekly.yml's, the benchmark's matrix lists each
    `history/<issue>.patch`, and the record is carried as an artifact, never committed."""
    workflow = load(WORKFLOWS / "engine-fuzz.yml")
    weekly = load(WORKFLOWS / "fuzz-weekly.yml")
    assert set(triggers(weekly)) == {"schedule", "workflow_dispatch"}
    assert len(triggers(weekly)["schedule"]) == 1
    caller = weekly["jobs"]["weekly"]
    assert caller["uses"] == "./.github/workflows/engine-fuzz.yml"
    assert caller["with"]["mode"] == "weekly"
    assert caller["permissions"] == {"contents": "read", "actions": "read", "issues": "write"}
    assert set(triggers(weekly)["workflow_dispatch"]["inputs"]) == {
        "minutes",
        "targets",
        "week",
        "history-minutes",
    }
    for on in ("workflow_call", "workflow_dispatch"):
        assert {"mode", "week", "history-minutes"} <= set(triggers(workflow)[on]["inputs"])
    import tomllib

    history = ROOT / "crates" / "opentide-fuzz" / "history"
    hunted = sorted(tomllib.loads((history / "targets.toml").read_text(encoding="utf-8")))
    matrix = workflow["jobs"]["history"]["strategy"]["matrix"]["issue"]
    assert sorted(matrix) == hunted
    assert set(hunted) <= {path.stem for path in history.glob("*.patch")}
    for job in ("history", "history-report"):
        assert workflow["jobs"][job]["if"].endswith("needs.plan.outputs.mode == 'weekly'")
    text = "\n".join(step for _, step in runs(WORKFLOWS / "engine-fuzz.yml"))
    assert "fuzz_history.py report" in text and "--file-issues" in text
    assert not list((ROOT / "crates" / "opentide-fuzz").rglob("history.json"))


def test_every_class_target_of_the_fuzz_config_is_planned() -> None:
    import tomllib

    config = tomllib.loads((ROOT / "xtask" / "fuzz.toml").read_text(encoding="utf-8"))
    assert config["target"], "no targets"
    assert {entry["class"] for entry in config["target"].values()} <= set(config["class"])


# --- Publishing ---------------------------------------------------------------


def test_only_the_release_train_publishes() -> None:
    seen = 0
    for path in ALL:
        if path.name == "publish.yml":
            continue
        for job_id, run in runs(path):
            for command in publish_commands.publishes(run):
                seen += 1
                assert publish_commands.is_dry_run(command), (path.name, job_id, command)
    assert seen, "the dry run's publishes are found: the parser reads the commands"
    assert set(triggers(load(PUBLISH))) == {"workflow_dispatch", "repository_dispatch"}
    # A pushed tag starts nothing: publish.yml creates the tag it releases.
    for path in ALL:
        assert "tags" not in (triggers(load(path)).get("push") or {}), path.name


def test_the_internal_channel_publishes_to_no_registry() -> None:
    jobs = load(PUBLISH)["jobs"]
    for job_id in (
        "attest",
        "release",
        "verify-assets",
        "pypi",
        "crates",
        "npm",
        "smoke-registries",
    ):
        condition = str(jobs[job_id]["if"])
        assert "'internal'" not in condition and "channel !=" not in condition, job_id
        assert "needs.guard.outputs.channel == 'release'" in condition, job_id
    internal = jobs["internal-release"]
    assert internal["if"] == "needs.guard.outputs.channel == 'internal'"
    assert internal["permissions"] == {"contents": "write"}
    script = "\n".join(str(s.get("run", "")) for s in internal["steps"])
    for flag in ("--draft", "--prerelease", "--latest=false", "--verify-tag"):
        assert flag in script, flag
    assert not re.search(r"\b(?:twine|uv publish|cargo publish|npm publish)\b", script)


def test_the_av_gates_clamav_job_scans_both_trees_and_extracts_first() -> None:
    """The gate's design (#1743, kept by the CI review of 2026-11): ClamAV opens the
    archives itself on the artifacts, and scans the extractor's files one by one too,
    each seeing what the other might skip. A faster scan may not drop a tree."""
    steps = load(WORKFLOWS / "release-pipeline.yml")["jobs"]["av-scan"]["steps"]
    runs_ = [str(step.get("run", "")) for step in steps]
    extract = next(i for i, run in enumerate(runs_) if "scripts/av/extract.py" in run)
    scan = next(i for i, run in enumerate(runs_) if "scripts/av/clamav-scan.sh" in run)
    assert extract < scan
    assert runs_[extract].split()[-2:] == ["av-artifacts", "av-extracted"]
    assert runs_[scan].split()[-2:] == ["av-artifacts", "av-extracted"]
    assert (ROOT / "scripts" / "av" / "clamav-scan.sh").is_file()


def test_the_pr_fuzzing_has_no_secret_and_no_write_and_reports_beside_the_gate() -> None:
    """A fork's pull request runs it: a read-only token, no secret, no `pull_request_target`,
    nothing saved to a cache. Both jobs run on a pull request only (#2766)."""
    jobs = ci_jobs()
    text = CI.read_text(encoding="utf-8")
    for job_id in PR_FUZZ_JOBS:
        job = jobs[job_id]
        assert job_id not in jobs["gate"]["needs"], "left the gate in 2026-12 (its budget)"
        assert set(job["permissions"].values()) == {"read"}, job_id
        assert "secrets." not in json.dumps(job), job_id
        assert not any("sccache-save" in str(s.get("uses", "")) for s in job["steps"]), job_id
        # A cache is saved from a pull request of this repository only: a fork restores.
        for step in job["steps"]:
            if "actions/cache/save" in str(step.get("uses", "")):
                assert "head.repo.full_name == github.repository" in str(step["if"]), job_id
    # Every pull request (#2978), or Run workflow with `fuzz-base`: never a push, the merge queue
    # or the nightly (a skipped need passes the gate), and no label to ask for it.
    gate = " ".join(str(jobs["fuzz-pr-select"]["if"]).split())
    assert gate == (
        "(github.event_name == 'pull_request' "
        "|| (github.event_name == 'workflow_dispatch' && inputs.fuzz-base != '')) "
        f"&& !{NOOP_LABEL_EVENT}"
    )
    assert "labels" not in gate
    triggers = yaml.safe_load(CI.read_text(encoding="utf-8"))[True]
    assert "labeled" in triggers["pull_request"]["types"]  # labelling starts the run
    assert triggers["workflow_dispatch"]["inputs"]["fuzz-base"]["default"] == ""
    # Nothing else runs it: no other job needs the selection, and `fuzz-pr` waits for it.
    assert [j for j, job in jobs.items() if "fuzz-pr-select" in str(job.get("needs"))] == [
        "fuzz-pr",
    ]
    assert jobs["fuzz-pr"]["needs"] == "fuzz-pr-select"
    assert "pull_request_target" not in text
    # The build instruments every crate, as the nightly's and `fuzz-smoke`'s do (#2978): a narrowed
    # list changes the compiler flags of every crate that leaves it, and the cache misses them all.
    assert "OPENTIDE_FUZZ_INSTRUMENT" not in jobs["fuzz-pr"]["env"]
    outputs = jobs["fuzz-pr-select"]["outputs"]
    assert not {"instrument", "instrument-key"} & set(outputs)
    # A crash that is new fails the job, after the shard ran.
    runs = [str(s.get("run", "")) for s in jobs["fuzz-pr"]["steps"]]
    assert any("pr_fuzz.py classify" in run for run in runs)


def test_the_pr_fuzzing_diffs_the_pull_request_or_the_dispatchs_base() -> None:
    """Never a hard-coded path: the select step reads the change from its base and head."""
    steps = ci_jobs()["fuzz-pr-select"]["steps"]
    select = next(s for s in steps if s.get("id") == "select")
    # `${xtask}` is the restored binary, or `cargo xtask` on a cache miss (#2978).
    assert '${xtask} fuzz select --base "${BASE_SHA}" --head "${HEAD_SHA}"' in select["run"]
    assert "--paths" not in select["run"] and "TEMPORARY" not in select["run"]
    assert select["env"]["BASE_SHA"] == (
        "${{ github.event.pull_request.base.sha || inputs.fuzz-base }}"
    )
    assert select["env"]["HEAD_SHA"] == "${{ github.event.pull_request.head.sha || github.sha }}"


def test_the_fuzz_floors_step_runs_on_pull_requests_with_the_label_and_body_from_the_event() -> (
    None
):
    """#2891: the floors-only-rise check sits in the `wiring` job, reads the labels and the
    description through the environment (never the shell text) and fetches the base."""
    steps = load(WORKFLOWS / "ci.yml")["jobs"]["wiring"]["steps"]
    step = next(s for s in steps if s.get("name") == "The fuzz floors only rise")
    assert step["if"] == "github.event_name == 'pull_request'"
    assert set(step["env"]) == {"BASE_SHA", "FUZZ_FLOOR_LABELS", "FUZZ_FLOOR_BODY"}
    assert "${{" not in step["run"]
    assert 'cargo xtask fuzz-floors --base "${BASE_SHA}"' in step["run"]


def test_the_xtask_tests_that_read_every_crates_rust_run_on_any_rust_change() -> None:
    """#3074: `unsafe_listing` reads the source of every crate, but a pull request tests only the
    changed crates and their reverse dependencies, and xtask is not one of an engine crate's. A
    new `unsafe` without its row in docs/internal/unsafe.md passed the gate and turned
    development red. Every xtask test that walks the tree's `.rs` files runs in the `wiring` job,
    which any `.rs` change starts (scripts/ci/changes.py)."""
    walkers = sorted(
        path.stem
        for path in (ROOT / "xtask" / "tests").glob("*.rs")
        if 'ext == "rs"' in path.read_text(encoding="utf-8")
    )
    assert "unsafe_listing" in walkers, "the test that bit (#3074) is found by this scan"
    steps = load(CI)["jobs"]["wiring"]["steps"]
    command = " ".join(s["run"] for s in steps if "cargo nextest run" in s.get("run", ""))
    assert "-p xtask" in command
    for name in walkers:
        assert f"--test {name}" in command, f"xtask/tests/{name}.rs reads every crate's Rust"


def test_the_xtask_binary_is_restored_by_its_sources_and_saved_from_development() -> None:
    """#2978: `cargo xtask` compiles xtask first, about 200 s of every PR-tier job. A pull request
    restores the binary `fuzz-smoke` saved on a push to development (the one cache a pull request
    can read), keyed on what xtask is built from, and runs it directly; a miss builds as before,
    and the selection job (which the shards wait for) saves it for them."""
    jobs = ci_jobs()
    keys = []
    for job_id in ("fuzz-pr-select", "fuzz-pr", "fuzz-smoke"):
        steps = {s.get("name"): s for s in jobs[job_id]["steps"]}
        restore = steps["The xtask binary"]
        assert restore["uses"].startswith("actions/cache/restore@")
        assert restore["with"]["path"] == "target/debug/xtask"
        keys.append(restore["with"]["key"])
        if job_id != "fuzz-pr":
            assert steps["Save the xtask binary"]["with"]["key"] == restore["with"]["key"]
        else:
            assert "Save the xtask binary" not in steps, "the selection job saves it, once"
    assert len(set(keys)) == 1, "the jobs that save and the jobs that restore share the key"
    for part in ("xtask/**", "Cargo.lock", "rust-toolchain.toml"):
        assert part in keys[0], part
    # A hit runs the binary; a miss falls back to `cargo xtask`.
    build = next(s for s in jobs["fuzz-pr"]["steps"] if s.get("name") == "Build the engine")
    assert (
        "target/debug/xtask fuzz build" in build["run"] and "cargo xtask fuzz build" in build["run"]
    )
    assert build["env"]["XTASK_CACHED"] == "${{ steps.xtask-cache.outputs.cache-hit }}"
    select = next(
        s
        for s in jobs["fuzz-pr-select"]["steps"]
        if s.get("name") == "The targets this change reaches"
    )
    assert "xtask=target/debug/xtask" in select["run"] and 'xtask="cargo xtask"' in select["run"]
    assert "${xtask} fuzz select" in select["run"]
    assert select["env"]["XTASK_CACHED"] == "${{ steps.xtask-cache.outputs.cache-hit }}"
    # Saved from development's pushes by the smoke job, and by a repository's own runs by the
    # selection job: never from a fork's pull request.
    smoke = next(s for s in jobs["fuzz-smoke"]["steps"] if s.get("name") == "Save the xtask binary")
    assert "github.ref == 'refs/heads/development'" in smoke["if"]
    assert "cache-hit != 'true'" in smoke["if"]
    saved = next(
        s for s in jobs["fuzz-pr-select"]["steps"] if s.get("name") == "Save the xtask binary"
    )
    assert "head.repo.full_name == github.repository" in saved["if"]
    assert "cache-hit != 'true'" in saved["if"]


def test_the_pr_tiers_shard_runs_the_built_xtask() -> None:
    """#2978: the shard's `cargo xtask fuzz run` recompiled xtask (about 200 s) after the build
    step had it: the step names the binary the build left in `target/debug/`."""
    step = next(s for s in ci_jobs()["fuzz-pr"]["steps"] if s.get("name") == "Fuzz the shard")
    from tests.test_ci.test_nightly_fuzz import nf

    # The script reads the variable the workflow sets: the names must be the same string.
    assert nf.XTASK_BINARY_VAR == "OPENTIDE_XTASK"
    assert step["env"][nf.XTASK_BINARY_VAR] == "${{ github.workspace }}/target/debug/xtask"


def test_the_pr_fuzzing_runs_only_when_its_selection_says_so() -> None:
    """`fuzz-pr` runs only when the selection says so, so a clean change skips it."""
    assert ci_jobs()["fuzz-pr"]["if"] == "needs.fuzz-pr-select.outputs.any == 'true'"


FACADE_FEATURES = (
    "opentide/analysis,opentide/cli,opentide/connectors,opentide/lsp,"
    "opentide/plugins,opentide/queries"
)


def test_the_pr_cross_checks_the_windows_and_macos_targets_beside_the_build() -> None:
    """The nightly's Engine tests fail on Windows or macOS for code that compiles on Linux
    only (dead code behind a cfg, a harness-less test with no `main`, E0601), four nights
    running. `engine-lint-cross` lints every target for both OSes on the pull request, in
    parallel with `build` (it waits for `changes` alone), only when Rust changes."""
    job = ci_jobs()["engine-lint-cross"]
    assert job["needs"] == "changes"
    assert job["if"] == "needs.changes.outputs.rust == 'true'"
    assert job["runs-on"] == "ubuntu-latest"
    assert job["env"]["RUSTFLAGS"] == "-Dwarnings"
    runs = "\n".join(str(step.get("run", "")) for step in job["steps"])
    assert "scripts/ci/cross-check.sh" in runs
    # sccache would wrap the C stand-ins (the cc crate does) and fail their compiles.
    assert "RUSTC_WRAPPER" not in job["env"]
    assert "unset RUSTC_WRAPPER" in (ROOT / "scripts/ci/cross-check.sh").read_text(encoding="utf-8")
    script = (ROOT / "scripts" / "ci" / "cross-check.sh").read_text(encoding="utf-8")
    nightly = yaml.safe_load((WORKFLOWS / "nightly.yml").read_text(encoding="utf-8"))
    matrix = nightly["jobs"]["engine-test-os"]["strategy"]["matrix"]["os"]
    assert sorted(matrix) == ["macos-latest", "windows-latest"]
    # One target per OS the nightly tests on, linted over every target of the workspace.
    assert "x86_64-pc-windows-msvc aarch64-apple-darwin" in script
    assert "clippy --workspace --all-targets --locked" in script
    assert "-- -D warnings" in script
    # The features the nightly builds with (changes.py), whatever crates the change touches.
    assert f'features="{FACADE_FEATURES}"' in script


def test_the_cross_check_uses_the_features_the_tests_build_with() -> None:
    changes = (ROOT / "scripts" / "ci" / "changes.py").read_text(encoding="utf-8")
    declared = "".join(re.findall(r'"(opentide/[a-z,/]*)"', changes.split("FEATURES:", 1)[1][:200]))
    assert declared == FACADE_FEATURES


# --- Compiler caches -------------------------------------------------------------------


def test_compiler_caches_are_saved_per_run_and_restored_newest_first() -> None:
    """A save's key ends in the run, so the restore never matches exactly and takes this
    week's newest copy, else the family's: a copy a push saved mid-week, when the week's
    first had gone stale, is the one the next run restores."""
    setup = load(ROOT / ".github" / "actions" / "rust-setup" / "action.yml")
    steps = {step.get("id"): step for step in setup["runs"]["steps"]}
    key = steps["key"]["run"]
    assert 'week="${PREFIX}$(date -u +%G-W%V)-"' in key
    assert 'echo "key=${week}${GITHUB_RUN_ID}-${GITHUB_RUN_ATTEMPT}"' in key
    restore = steps["restore"]["with"]
    assert restore["restore-keys"].splitlines() == [
        "${{ steps.key.outputs.week }}",
        "${{ steps.key.outputs.prefix }}",
    ]
    # A pull request saves only when it found no copy of the family at all.
    assert "steps.restore.outputs.cache-matched-key == ''" in setup["outputs"]["save"]["value"]

    save = load(ROOT / ".github" / "actions" / "sccache-save" / "action.yml")
    stats, store = save["runs"]["steps"]
    assert stats["id"] == "stats"
    assert store["if"] == "steps.stats.outputs.save == 'true'"
    assert store["with"]["key"] == "${{ inputs.key }}"
    script = stats["run"]
    # No copy, a copy of an earlier week, or a stale one: the three reasons to save.
    assert '-z "${SCCACHE_MATCHED_KEY:-}"' in script
    assert '"${SCCACHE_MATCHED_KEY}" != "${SCCACHE_WEEK_PREFIX:-}"*' in script
    assert "hits * 100 < STALE_PERCENT * (hits + misses)" in script
    assert stats["env"]["SAVE"] == "${{ inputs.save }}"


def test_the_rust_tests_run_in_the_shards_changes_plans() -> None:
    """One job per shard of `changes`' plan (scripts/ci/changes.py `shard_crates`): each builds
    its crates with the anchors and runs its crates' tests under the plan's profile (`pr` on a
    pull request, without the slow tests; `ci` on a push). One shard saves the compiler cache."""
    jobs = ci_jobs()
    job = jobs["rust-tests"]
    assert "rust-tests" in jobs["gate"]["needs"]
    assert job["strategy"]["matrix"]["shard"] == "${{ fromJSON(needs.changes.outputs.shards) }}"
    assert job["strategy"]["fail-fast"] is False
    assert job["env"]["PROFILE"] == "${{ needs.changes.outputs.profile }}"
    for key in ("crates", "packages", "features", "filter"):
        assert job["env"][key.upper()] == f"${{{{ matrix.shard.{key} }}}}"
    nextest = next(s for s in job["steps"] if s.get("name") == "cargo nextest")
    assert '--profile "${PROFILE}"' in nextest["run"]
    assert '-E "${FILTER}"' in nextest["run"]
    save = next(s for s in job["steps"] if s.get("name") == "Save the compiler cache")
    assert "strategy.job-index == 0" in save["with"]["save"]
    # Saved right after the build passed: the tests (24 minutes on a push) and a failed
    # test or check neither delay nor hold back the refresh.
    names = [s.get("name") for s in job["steps"]]
    assert names.index("Save the compiler cache") == names.index("Build the Rust tests") + 1
    assert "if" not in save
    outputs = jobs["changes"]["outputs"]
    assert {"shards", "profile"} <= set(outputs)
    assert not {"packages", "features", "filter"} & set(outputs)


def test_the_checks_against_the_specifications_run_after_the_tests() -> None:
    """They read opentidehq/specifications' `main`, which can drift without this repository
    changing: a drift must not stop a shard before its tests run (2026-12: one did)."""
    names = [s.get("name") for s in ci_jobs()["rust-tests"]["steps"]]
    nextest = names.index("cargo nextest")
    for name in ("Checkout specifications", "Vocabulary and pin sync drift"):
        assert names.index(name) > nextest, name
    assert names.index("Model field descriptions against the specifications") > nextest


def test_the_npm_pack_check_installs_every_package_it_packs() -> None:
    """check-npm-packs.mjs packs each package, which builds it with its own tsc."""
    packs = (ROOT / "scripts" / "engine" / "check-npm-packs.mjs").read_text(encoding="utf-8")
    listed = set(re.findall(r"'([\w-]+)'", packs.split("for (const name of [", 1)[1].split("]")[0]))
    step = next(
        s for s in ci_jobs()["wasm"]["steps"] if s.get("name") == "npm packages build and pack"
    )
    installed = set(step["run"].split("for p in ", 1)[1].split(";", 1)[0].split())
    assert listed <= installed, listed - installed


def test_the_wheel_is_built_from_the_commit_the_python_tests_check_out() -> None:
    """`python` tests the head (its coverage maps to the diff): a wheel of the merge commit held
    the base's newer code under the head's tests and failed them when the base moved."""
    jobs = ci_jobs()

    def ref(job_id: str) -> str | None:
        checkout = next(
            s for s in jobs[job_id]["steps"] if "actions/checkout" in str(s.get("uses", ""))
        )
        return (checkout.get("with") or {}).get("ref")

    assert (
        ref("native") == ref("python") == "${{ github.event.pull_request.head.sha || github.sha }}"
    )


def test_a_nightly_off_development_never_writes_to_the_issue() -> None:
    """Run workflow from a feature branch reports in its summary; the issue is development's."""
    report = load(WORKFLOWS / "nightly.yml")["jobs"]["report"]
    script = report["steps"][0]["run"]
    guard = script.index('if [[ "${REF}" != "development" ]]; then')
    assert guard < script.index("gh issue comment") and guard < script.index("gh issue create")
