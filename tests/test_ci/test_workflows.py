"""The CI invariants that catch real mistakes (.github/AGENTS.md).

actionlint (in `lint`) checks the workflows' syntax, expressions and shell;
these tests hold what it cannot: the one required check sees every job, no
workflow runs the Python oracle's comparisons, actions are pinned, permissions
are least-privilege, runs are grouped, and only the release train publishes,
with an internal channel that reaches no registry.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import time
from pathlib import Path
from typing import Any

import pytest
import yaml
from tests.gate import require
from tests.test_ci import publish_commands

ROOT = Path(__file__).resolve().parents[2]
WORKFLOWS = ROOT / ".github" / "workflows"
CI = WORKFLOWS / "ci.yml"
PUBLISH = WORKFLOWS / "publish.yml"
ALL = sorted(WORKFLOWS.glob("*.yml"))
LOADER = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
COMPOSITES = sorted((ROOT / ".github" / "actions").glob("*/action.yml"))

#: The jobs that may hold each write permission (workflow, job). Every other
#: permission is read, at the workflow or the job.
WRITES = {
    ("ci.yml", "python"): {"checks", "code-quality"},  # test report, coverage upload
    # The one issue of development's pushes and of each scheduled workflow (run_report.py).
    ("ci.yml", "push-report"): {"issues"},
    ("nightly.yml", "report"): {"issues"},
    ("mutants.yml", "run-report"): {"issues"},
    ("engine-fuzz.yml", "run-report"): {"issues"},
    ("mutants.yml", "survivors"): {"issues"},  # an issue per pull request with survivors
    # The cap on platform-e2e.yml's jobs: only its `report`, the one tracking issue's, uses it.
    ("nightly.yml", "platform-e2e"): {"issues"},
    ("platform-e2e.yml", "report"): {"issues"},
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

#: The Python oracle's byte-level comparisons run by hand only.
ORACLE = re.compile(
    r"xtask (?:golden|compare|mcp)\b|--oracle\b|"
    r"--check-determinism|golden (?:check|record|diff)\b|--runner (?:node|wasi)\b"
)


def load(path: Path) -> dict[Any, Any]:
    """The workflow, by libyaml where PyYAML has it: the tests read each file many times."""
    return yaml.load(path.read_text(encoding="utf-8"), Loader=LOADER)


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


#: Jobs that report beside `PR gate`, over its ten-minute budget: the instruction counts
#: (`throughput`, a p90 of 12.8 min), and what follows it on a push
#: (`push-report`). Fuzzing and mutation testing run in the nightly only.
OUTSIDE_THE_GATE: set[str] = {"throughput", "push-report"}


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
    script = (ROOT / "scripts" / "ci" / "semver-label.sh").read_text(encoding="utf-8")
    read = set(re.findall(r'index\("([\w-]+)"\)', text + script))
    changes = (ROOT / "scripts" / "ci" / "changes.py").read_text(encoding="utf-8")
    read |= set(re.findall(r'"([\w-]+)" in labels', changes))
    floors = (ROOT / "xtask" / "src" / "fuzz_floors.rs").read_text(encoding="utf-8")
    read |= set(re.findall(r'pub const LABEL: &str = "([\w-]+)"', floors))
    assert read == set(LABELS_CI_READS), read
    # The workflow's own expressions name exactly this list.
    assert text.count(NOOP_LABEL_EVENT) == 5  # group, cancel, changes, gate name, gate if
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
    """Each output is changes.py's own under its own name, and a job reads it: a typo in
    `needs.changes.outputs.<x>` or a swapped mapping
    (`vocab: ${{ steps.plan.outputs.fields }}`) reads as empty or valid, and the job
    never runs."""
    from tests.test_ci.test_changes import changes, metadata

    outputs = ci_jobs()["changes"]["outputs"]
    dirs, _ = changes.workspace_graph(metadata())
    assert set(outputs) <= set(changes.Plan(mode="pr").outputs(dirs))
    for name, value in outputs.items():
        assert value == f"${{{{ steps.plan.outputs.{name} }}}}", name
    read = set(re.findall(r"needs\.changes\.outputs\.([\w-]+)", CI.read_text(encoding="utf-8")))
    assert read == set(outputs)


#: The groups a pull request's checks are shown in: GitHub sorts them by name. The rest stand alone.
GROUPS = ("Lint", "Tests", "API", "Packages")
ALONE = ("Plan", "Docs", "Supply chain", "Throughput (not required)", "Report")


def test_the_checks_are_named_in_groups_and_listed_in_their_order() -> None:
    """A person reads about thirty lines beside a pull request: `<group> / <what it checks>`, with
    no expression in a name (a skipped matrix job shows it unread), and the file in the same
    order."""
    jobs = ci_jobs()
    seen = []
    for job_id, job in jobs.items():
        if job_id == "gate":
            continue
        name = job["name"]
        assert "${{" not in name, name
        group, slash, _ = name.partition(" / ")
        assert group in GROUPS if slash else name in ALONE, name
        seen.append(group)
    assert len({job["name"] for job in jobs.values()}) == len(jobs)
    grouped = [group for group in seen if group in GROUPS]
    assert grouped == sorted(grouped, key=GROUPS.index), "the file keeps each group together"
    assert next(iter(jobs)) == "changes" and list(jobs)[-1] == "gate"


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
    for job_id in ("python", "lint"):
        job = ci_jobs()[job_id]
        env = job.get("env") or {}
        for step in job["steps"]:
            run = str(step.get("run", ""))
            for line in run.replace("\\\n", " ").splitlines():
                assert not compiles.search(line), (job_id, line)
        runs = "\n".join(str(step.get("run", "")) for step in job["steps"])
        if job_id == "python":
            # The build's wheel, and `uv run` never builds the project again.
            assert "uv pip install --no-deps .native/opentide-*.whl" in runs, job_id
            assert env.get("UV_NO_SYNC") == "1", job_id
            # The wheel E2E tests install that wheel instead of building one.
            assert env.get("OPENTIDE_TEST_WHEELHOUSE") == "${{ github.workspace }}/.native"
    native = "\n".join(str(step.get("run", "")) for step in ci_jobs()["native"]["steps"])
    assert "maturin build --locked --profile dev" in native


def test_the_website_guard_runs_the_websites_one_check_on_this_runs_tree() -> None:
    """opentidehq/website syncs docs/ and lists crates/ every hour, and takes a tree only when its
    `pnpm check:upstream` passes; `docs` runs that command on this run's own
    tree (not the branch the website's .gitmodules names), so a tree the site
    would hold back fails the pull request. The checks are the website's
    (its AGENTS.md, "Upstream checks"): the job lists none of them itself."""
    job = ci_jobs()["docs"]
    assert "needs.changes.outputs.website == 'true'" in job["if"]
    assert job["env"]["WEBSITE"] == "${{ needs.changes.outputs.website }}"
    # A failed docs test does not hide the website's answer.
    guard = "${{ !cancelled() && env.WEBSITE == 'true' }}"
    steps = [step for step in job["steps"] if step["if"] == guard]
    assert all(step["if"] in (guard, "env.DOCS == 'true'") for step in job["steps"])
    checkouts = {
        str((step.get("with") or {}).get("path", ".")): step.get("with") or {}
        for step in steps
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
        (str(step["run"]).strip(), step.get("working-directory")) for step in steps if "run" in step
    ]
    assert runs == [
        ("pnpm install --frozen-lockfile", "website"),
        ("pnpm check:upstream", "website"),
    ]
    # No check of the website's listed here, and no skip of one of its tests.
    text = yaml.safe_dump(steps)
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


def test_both_semver_jobs_read_the_label_before_their_check() -> None:
    for job_id in ("facade-semver", "facade-reexports"):
        job = ci_jobs()[job_id]
        assert "SEMVER_BREAKING" not in job.get("env", {}), job_id
        assert job["permissions"]["pull-requests"] == "read", job_id
        steps = [str(s.get("run", "")) for s in job["steps"]]
        label = steps.index("scripts/ci/semver-label.sh")
        assert job["steps"][label]["env"] == {
            "GH_TOKEN": "${{ github.token }}",
            "LABELS": "${{ toJSON(github.event.pull_request.labels.*.name) }}",
        }
        reads = [i for i, run in enumerate(steps) if '"${SEMVER_BREAKING:-}"' in run]
        assert reads and min(reads) > label, job_id
        text = "\n".join(steps)
        assert "args+=(--release-type major)" in text and "::notice::" in text, job_id
        # Unlabelled, the release type is never named.
        assert "--release-type minor" not in text, job_id
    # `labeled` re-runs the pull request, so adding the label re-evaluates the gate.
    assert "labeled" in triggers(load(CI))["pull_request"]["types"]


@pytest.mark.parametrize(
    ("event", "labels", "merged", "declared"),
    [
        ("pull_request", '["bug","semver-breaking"]', "exit 1", True),
        ("pull_request", '["bug"]', """echo '["semver-breaking"]'""", False),
        # The push of a squash merge reads the labels of the pull request that made the commit.
        ("push", "null", """echo '["semver-breaking"]'""", True),
        ("push", "null", "echo '[]'", False),
        ("push", "null", "exit 1", False),
        ("merge_group", "null", """echo '["semver-breaking"]'""", False),
    ],
)
def test_the_semver_label_declares_a_break_for_a_pull_request_and_its_merge(
    tmp_path: Path, event: str, labels: str, merged: str, declared: bool
) -> None:
    gh = tmp_path / "bin" / "gh"
    gh.parent.mkdir()
    gh.write_text(
        f'#!/bin/bash\n[[ "$2" == "repos/o/r/commits/abc/pulls" ]] || exit 9\n{merged}\n',
        encoding="utf-8",
    )
    gh.chmod(0o755)
    env = tmp_path / "env"
    env.write_text("", encoding="utf-8")
    done = run_bash(
        str(ROOT / "scripts" / "ci" / "semver-label.sh"),
        tmp_path,
        PATH=f"{gh.parent}:{os.environ['PATH']}",
        GITHUB_EVENT_NAME=event,
        GITHUB_REPOSITORY="o/r",
        GITHUB_SHA="abc",
        GITHUB_ENV=str(env),
        LABELS=labels,
    )
    assert done.returncode == 0, done.stderr
    assert env.read_text(encoding="utf-8") == ("SEMVER_BREAKING=true\n" if declared else "")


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
        "platform-e2e.yml",
        "release-check.yml",
        "release-pipeline.yml",
    } <= called
    for name in called:
        on = set(triggers(load(WORKFLOWS / name)))
        assert "workflow_call" in on and not on & {"schedule", "push", "merge_group"}, name
    # The release check runs on a release pull request, on demand and in the nightly: no schedule.
    assert "schedule" not in triggers(load(WORKFLOWS / "release-check.yml"))


def test_the_platform_e2e_tier_runs_three_platforms_in_containers_with_no_secret() -> None:
    """The tier is Elastic, Splunk and Graylog in containers we run ourselves: no stand-in
    tenant, no Falco job, no real tenant, so no secret passed in or read (#3995)."""
    text = (WORKFLOWS / "platform-e2e.yml").read_text(encoding="utf-8")
    workflow = load(WORKFLOWS / "platform-e2e.yml")
    assert set(workflow["jobs"]) == {"plan", "build", "containers", "report"}
    assert "secrets" not in triggers(load(WORKFLOWS / "platform-e2e.yml"))["workflow_call"]
    assert "secrets." not in text
    for gone in ("stand-in", "stand_in", "falco", "real-tenant", "real_tenant", "xtask"):
        assert gone not in text.lower(), gone
    nightly = load(WORKFLOWS / "nightly.yml")["jobs"]["platform-e2e"]
    assert "secrets" not in nightly
    assert nightly["permissions"] == {"contents": "read", "issues": "write"}
    assert set(workflow["jobs"]["report"]["needs"]) == {"plan", "build", "containers"}


#: The scheduled workflows with one issue each: the job that keeps it, and the issue's title.
RUN_REPORTS = {
    "nightly.yml": ("report", "Nightly CI failure"),
    "mutants.yml": ("run-report", "Mutants CI failure"),
    "engine-fuzz.yml": ("run-report", "${TITLE}"),
}


@pytest.mark.parametrize("name", RUN_REPORTS)
def test_a_scheduled_workflow_ends_with_one_report_that_waits_for_every_job(name: str) -> None:
    """It reads the run's jobs: one still running when it starts is missed. The title is the
    issue's identity (scripts/ci/run_report.py matches it), so no two workflows share one."""
    job_id, title = RUN_REPORTS[name]
    jobs = load(WORKFLOWS / name)["jobs"]
    report = jobs[job_id]
    assert set(report["needs"]) == set(jobs) - {job_id}
    assert report["if"] == "always()"
    assert report["permissions"] == {"contents": "read", "actions": "read", "issues": "write"}
    assert report["concurrency"]["cancel-in-progress"] is False
    [run] = [str(s["run"]) for s in report["steps"] if "run" in s]
    assert run.startswith(f'python3 scripts/ci/run_report.py --title "{title}"')
    # Only the workflow whose inputs choose what runs may pass on a part of itself.
    assert ("--partial-by-hand" in run) == bool(
        (triggers(load(WORKFLOWS / name))["workflow_dispatch"] or {}).get("inputs")
    )
    assert len({title for _, title in RUN_REPORTS.values()}) == len(RUN_REPORTS)


def test_a_red_push_to_development_opens_an_issue() -> None:
    """A pull request leaves the slow tests and most packages to the push (#5269, #5272)."""
    job = ci_jobs()["push-report"]
    assert job["needs"] == "gate"  # it waits for every job but `throughput`
    # Whatever the gate said, and on no pull request: it can write issues.
    assert job["if"] == (
        "${{ always() && github.event_name == 'push' && github.ref == 'refs/heads/development' }}"
    )
    assert job["permissions"] == {"contents": "read", "actions": "read", "issues": "write"}
    [run] = [str(s["run"]) for s in job["steps"] if "run" in s]
    title = "CI failure on development"
    assert run == f'python3 scripts/ci/run_report.py --title "{title}" --push'
    assert title not in {other for _, other in RUN_REPORTS.values()}


def test_sundays_fuzzing_has_an_issue_no_nights_pass_closes() -> None:
    workflow = load(WORKFLOWS / "engine-fuzz.yml")
    sunday = triggers(workflow)["schedule"][1]["cron"]
    [step] = [s for s in workflow["jobs"]["run-report"]["steps"] if "run" in s]
    assert step["env"]["TITLE"] == (
        f"${{{{ (inputs.mode == 'weekly' || github.event.schedule == '{sunday}') "
        "&& 'Weekly fuzzing CI failure' || 'Fuzzing CI failure' }}"
    )


def test_a_job_that_builds_every_test_on_linux_fits_its_disk() -> None:
    """Every test program of the workspace, with debug information and the incremental compiler's
    state, is 109 GB: the machine stops with no log to read (nightly run 51920185494)."""
    needed = {
        "CARGO_PROFILE_DEV_DEBUG": "0",
        "CARGO_PROFILE_DEV_STRIP": "debuginfo",
        "CARGO_INCREMENTAL": "0",
    }
    built = load(WORKFLOWS / "nightly.yml")["jobs"]["tests-ahead"]
    assert any("nextest run --locked --profile ci --workspace" in str(s) for s in built["steps"])
    for job in (built, ci_jobs()["rust-tests"]):
        assert {key: job["env"].get(key) for key in needed} == needed


def test_the_nightlys_jobs_on_the_packages_run_whatever_else_failed() -> None:
    jobs = load(WORKFLOWS / "nightly.yml")["jobs"]
    assert jobs["cli-windows-smoke"]["needs"] == "packages"
    assert jobs["cli-windows-smoke"]["if"] == "${{ !cancelled() }}"
    assert jobs["packages"]["uses"] == "./.github/workflows/release-check.yml"
    assert jobs["packages"]["with"]["av-gate"] is False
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
    # The Python matrix runs on the pipeline's wheel: nothing else builds one. A smoke cell
    # that failed on another OS does not skip it (22 December 2026).
    matrix = jobs["python-matrix"]
    assert matrix["needs"] == "release"
    assert matrix["if"] == "${{ !cancelled() && needs.release.result != 'skipped' }}"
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
    assert triggers(workflow)["schedule"] == [{"cron": "23 4 * * 0"}]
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
    # Built as the shard's mutants are: on 2026-12-23 a wrapper broke every build of the shards
    # and the canary, built without it, passed.
    wrapper = '"RUSTC_WRAPPER=${PWD}/scripts/ci/mutants-rustc-wrapper.sh"'
    assert wrapper in canary["run"] and wrapper in script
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


def test_a_pull_request_and_a_push_run_no_fuzzing_and_check_no_mutants_counts() -> None:
    """Fuzzing and mutation testing are the nightly's (2026-12-12): the PR tier of the
    fuzzing, the push's fuzz smoke test and the gate's mutants-counts line held merges back
    for hours. ci.yml runs neither, and no step reads a mutants line from a description."""
    text = CI.read_text(encoding="utf-8")
    jobs = ci_jobs()
    assert not {"fuzz-pr-select", "fuzz-pr", "fuzz-smoke"} & set(jobs)
    for needle in ("xtask fuzz smoke", "xtask fuzz run", "xtask fuzz select", "pr_fuzz.py"):
        assert needle not in text, needle
    assert "pr_mutants" not in text
    assert not (ROOT / "scripts" / "ci" / "pr_mutants.py").exists()
    assert [s["name"] for s in jobs["gate"]["steps"]] == ["Every needed job passed"]


def test_mutation_testing_has_a_workflow_of_its_own_on_the_nights_diff() -> None:
    """cargo-mutants costs runner-hours: never on a pull request or a push, time-boxed shards,
    and survivors never fail the run (only a shard's own error does)."""
    workflow = load(WORKFLOWS / "mutants.yml")
    assert set(triggers(workflow)) == {"schedule", "workflow_dispatch"}
    assert set(triggers(workflow)["schedule"][0]) == {"cron"}
    nightly = triggers(load(WORKFLOWS / "nightly.yml"))["schedule"][0]["cron"]
    assert triggers(workflow)["schedule"][0]["cron"].split()[1] != nightly.split()[1]
    jobs = workflow["jobs"]
    for path in ALL:
        # The weekly replay's mutants (engine-fuzz-weekly.yml) have their own contract below.
        if path.name not in ("mutants.yml", "engine-fuzz-weekly.yml"):
            assert "cargo mutants" not in path.read_text(encoding="utf-8"), path.name
    plan, shards, report = jobs["plan"], jobs["shards"], jobs["survivors"]
    assert "nightly_mutants.py plan" in "\n".join(str(s.get("run", "")) for s in plan["steps"])
    assert plan["permissions"] == {"contents": "read", "actions": "read"}
    # Sharded by the plan, one matrix for both kinds, each shard time-boxed.
    assert shards["strategy"]["matrix"] == "${{ fromJSON(needs.plan.outputs.matrix) }}"
    assert shards["strategy"]["fail-fast"] is False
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
    # The report reads all of these; the names of the artifacts are what the next night looks up.
    files = {"mutants.diff", "bases.json", "planned.json", "deferred.json", "shards.json"}
    for kind, folder in {"tests": "mutants-plan", "spec": "spec-plan"}.items():
        upload = next(s for s in plan["steps"] if s.get("with", {}).get("name") == folder)
        assert {f"{folder}/{name}" for name in files | {"costs.json"}} == set(
            upload["with"]["path"].split()
        )
        assert f"steps.{kind}.outputs.shard-count > 0" in upload["if"]
    names = [str(s.get("with", {}).get("name")) for s in shards["steps"]]
    assert "${{ matrix.kind == 'spec' && 'spec-plan' || 'mutants-plan' }}" in names
    prefix = "${{ matrix.kind == 'spec' && 'spec-shard' || 'mutants-shard' }}"
    assert f"{prefix}-${{{{ matrix.shard }}}}" in names
    assert shards["env"]["MUTANTS_KIND"] == "${{ matrix.kind }}"
    # Verus is installed for the kind that proves, and only for it.
    verus = [s for s in shards["steps"] if "erus" in str(s.get("name", ""))]
    assert len(verus) == 4 and all("matrix.kind == 'spec'" in s["if"] for s in verus)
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
    # Each rustc has one too: a mutant that loops in the compiler loops in two at once, the
    # crate's and its unit tests'.
    assert 0 < int(shards["env"]["MUTANTS_RUSTC_AS_MB"]) * 2 <= 16 * 1024
    # The weekly replay runs mutants on the same runners.
    weekly = yaml.safe_load((WORKFLOWS / "engine-fuzz-weekly.yml").read_text(encoding="utf-8"))
    replay = weekly["jobs"]["replay"]
    assert replay["env"]["MUTANTS_RUSTC_AS_MB"] == shards["env"]["MUTANTS_RUSTC_AS_MB"]
    box = next(s["run"] for s in replay["steps"] if "time-boxed" in str(s.get("name", "")))
    assert "scripts/ci/mutants-rustc-wrapper.sh" in box and "--build-timeout 600" in box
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
    # and moves the bases only from them, under the names the plan looks up.
    assert report["if"] == "${{ always() }}" and report["needs"] == ["plan", "shards"]
    text = "\n".join(str(s.get("run", "")) for s in report["steps"])
    assert "nightly_mutants.py report --shards" in text
    assert "nightly_mutants.py report --kind spec" in text and "--file-issues" not in text
    assert report["env"]["FILE_ISSUES"] == (
        "${{ github.ref == 'refs/heads/development' && '--file-issues' || '' }}"
    )
    for state, kind in (("mutants-state", "tests"), ("spec-gaps-state", "spec")):
        assert f'"{state}"' in planner
        upload = next(s for s in report["steps"] if s.get("with", {}).get("name") == state)
        assert "github.ref == 'refs/heads/development'" in upload["if"]
        # A report that failed, or whose issue was refused, filed nothing for what survived: its
        # base does not move.
        assert f"steps.{kind}.outcome == 'success'" in upload["if"]
        assert "steps.file.outcome == 'success'" in upload["if"]
        folder = Path(upload["with"]["path"]).parent
        [filed] = [s for s in report["steps"] if f"--state-dir {folder} " in str(s.get("run", ""))]
        assert filed["id"] == kind
    # One issue a night, from what both kinds' reports left.
    [filing] = [s for s in report["steps"] if "nightly_mutants.py file " in str(s.get("run", ""))]
    assert filing["id"] == "file" and "${FILE_ISSUES}" in filing["run"]
    assert "--tests-state mutants-state --spec-state spec-state" in filing["run"]
    # One kind's plan or report that fails leaves the other's to run.
    for job in (plan, report):
        for step in (s for s in job["steps"] if "spec" in str(s.get("run", ""))):
            assert re.search(r"always\(\)|!cancelled\(\)", step["if"]), step["name"]


@pytest.mark.parametrize(
    ("tests", "spec", "expected"),
    [
        ("[0, 1]", "[0]", [("tests", 0), ("tests", 1), ("spec", 0)]),
        ("[]", "[0]", [("spec", 0)]),
        ("[]", "[]", []),
    ],
)
def test_both_kinds_shards_make_one_matrix(
    tmp_path: Path, tests: str, spec: str, expected: list[tuple[str, int]]
) -> None:
    require(shutil.which("jq"), "jq", jobs=("ci.yml:lint",))
    jobs = load(WORKFLOWS / "mutants.yml")["jobs"]
    step = next(s for s in jobs["plan"]["steps"] if s.get("id") == "matrix")
    output = tmp_path / "output"
    env = {**os.environ, "TESTS": tests, "SPEC": spec, "GITHUB_OUTPUT": str(output)}
    subprocess.run(["bash", "-euo", "pipefail", "-c", step["run"]], env=env, check=True)
    name, _, value = output.read_text(encoding="utf-8").partition("=")
    assert name == "matrix" and value.count("\n") == 1
    include = json.loads(value)["include"]
    assert [(entry["kind"], entry["shard"]) for entry in include] == expected
    # An empty matrix is an error to GitHub: the job's condition reads the same text.
    assert ("shard" in value) == bool(expected)
    assert "contains(needs.plan.outputs.matrix, 'shard')" in jobs["shards"]["if"]


def test_the_fuzz_shard_keeps_its_scratch_folders_in_memory_on_linux() -> None:
    """#3352, #3424: a save syncs its file and on the runner's disk a sync waited past the
    engine's 2 s timeout, so the shard step's `tempfile::tempdir()` folders live in `/dev/shm`
    (Linux only: the job must not run elsewhere, which has no such folder)."""
    job = load(WORKFLOWS / "engine-fuzz.yml")["jobs"]["fuzz"]
    assert str(job["runs-on"]).startswith("ubuntu-")
    step = next(s for s in job["steps"] if s.get("name") == "Fuzz the shard")
    assert step["env"]["TMPDIR"] == "/dev/shm"


def test_the_nightly_fuzz_is_planned_from_the_classes_and_files_issues_in_one_job() -> None:
    """Every target runs through the plan (xtask/fuzz.toml, held to the harness by a Rust test),
    only the reports write, and nothing in it runs on a pull request or a push."""
    workflow = load(WORKFLOWS / "engine-fuzz.yml")
    assert set(triggers(workflow)) == {"schedule", "workflow_dispatch"}
    assert {"minutes", "targets"} <= set(triggers(workflow)["workflow_dispatch"]["inputs"])
    jobs = workflow["jobs"]
    assert set(jobs) == {
        "plan",
        "engine",
        "fuzz",
        "merge",
        "throughput",
        "reach",
        "report",
        "history",
        "history-report",
        "run-report",
    }
    # The throughput table only warns: it reads the shards' figures and writes nothing.
    assert jobs["throughput"]["permissions"] == {"contents": "read"}
    assert jobs["fuzz"]["strategy"]["matrix"] == "${{ fromJSON(needs.plan.outputs.shards) }}"
    writers = {
        job_id
        for job_id, job in jobs.items()
        if "write" in " ".join(map(str, (job.get("permissions") or {}).values()))
    }
    assert writers == {"report", "history-report", "run-report"}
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


def test_the_fuzz_shards_start_the_engine_one_job_built() -> None:
    """19 shards compiled the engine for about 13 minutes each: `engine` builds it once, the
    shards download it and compile nothing."""
    jobs = load(WORKFLOWS / "engine-fuzz.yml")["jobs"]
    build = next(s for s in jobs["engine"]["steps"] if s.get("name") == "Build the engine")
    assert "cargo xtask fuzz build" in build["run"]
    shard = jobs["fuzz"]
    assert shard["needs"] == ["plan", "engine"]
    given = {"OPENTIDE_XTASK": "xtask", "OPENTIDE_FUZZ_ENGINE": "opentide-fuzz-engine"}
    for variable, binary in given.items():
        assert shard["env"][variable] == f"${{{{ github.workspace }}}}/fuzz-bin/{binary}"
        assert binary in build["run"]
    source = (ROOT / "xtask" / "src" / "fuzz" / "mod.rs").read_text(encoding="utf-8")
    assert 'ENGINE_VAR: &str = "OPENTIDE_FUZZ_ENGINE"' in source
    [name] = {
        s["with"]["name"]
        for job in (jobs["engine"], shard)
        for s in job["steps"]
        if s.get("with", {}).get("path") == "fuzz-bin"
    }
    assert name == "fuzz-engine"
    assert any(s.get("run") == "chmod +x fuzz-bin/*" for s in shard["steps"])
    assert not any("rust-setup" in str(s.get("uses", "")) for s in shard["steps"])
    # The benchmark's engines hold a bug each: every one is its own build.
    assert "OPENTIDE_FUZZ_ENGINE" not in jobs["history"]["env"]


def test_the_weekly_run_has_a_schedule_and_one_history_job_per_patch() -> None:
    """#2782: Sunday's schedule selects the weekly mode, the benchmark's matrix lists each
    `history/<issue>.patch`, and the record is carried as an artifact, never committed."""
    workflow = load(WORKFLOWS / "engine-fuzz.yml")
    nightly, sunday = (entry["cron"] for entry in triggers(workflow)["schedule"])
    assert nightly.endswith(" * * *") and sunday.endswith(" * * 0")
    mode = workflow["jobs"]["plan"]["env"]["MODE"]
    assert f"github.event.schedule == '{sunday}' && 'weekly'" in mode
    assert mode.startswith("${{ inputs.mode || ") and mode.endswith(" || 'nightly' }}")
    inputs = set(triggers(workflow)["workflow_dispatch"]["inputs"])
    assert {"mode", "week", "history-minutes"} <= inputs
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


def test_the_fuzz_floors_step_runs_on_pull_requests_with_the_label_and_body_from_the_event() -> (
    None
):
    """#2891: the floors-only-rise check runs in the shard that built xtask (which both tables'
    change affects), reads the labels and the description through the environment (never the
    shell text) and fetches the base."""
    steps = ci_jobs()["rust-tests"]["steps"]
    step = next(s for s in steps if s.get("name") == "The fuzz floors only rise")
    assert step["if"] == (
        "steps.bins.outputs.xtask == 'true' && github.event_name == 'pull_request'"
    )
    assert set(step["env"]) == {"BASE_SHA", "FUZZ_FLOOR_LABELS", "FUZZ_FLOOR_BODY"}
    assert "${{" not in step["run"]
    assert 'target/debug/xtask fuzz-floors --base "${BASE_SHA}"' in step["run"]


def test_the_xtask_tests_that_read_every_crates_rust_run_on_any_rust_change() -> None:
    """#3074: `unsafe_listing` reads the source of every crate, but a pull request tests only the
    changed crates and their reverse dependencies, and xtask is not one of an engine crate's. A
    new `unsafe` without its row in docs/internal/unsafe.md passed the gate and turned
    development red. Every xtask test that walks the tree's `.rs` files is one of WIRING_TESTS,
    which any `.rs` change runs (scripts/ci/changes.py)."""
    from tests.test_ci.test_changes import changes

    walkers = sorted(
        path.stem
        for path in (ROOT / "xtask" / "tests").glob("*.rs")
        if 'ext == "rs"' in path.read_text(encoding="utf-8")
    )
    assert "unsafe_listing" in walkers, "the test that bit (#3074) is found by this scan"
    assert set(walkers) <= set(changes.WIRING_TESTS)
    # Each is a test target, or the shard's filter names nothing.
    for name in changes.WIRING_TESTS:
        assert (ROOT / "xtask" / "tests" / f"{name}.rs").is_file(), name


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
    assert job["strategy"]["matrix"] == {
        "target": ["x86_64-pc-windows-msvc", "aarch64-apple-darwin"]
    }
    assert job["strategy"]["fail-fast"] is False
    assert "--workspace --all-targets --locked" in script
    assert "-- -D warnings" in script
    # The features the nightly builds with (changes.py), whatever crates the change touches.
    assert f'features="{FACADE_FEATURES}"' in script


def test_the_cross_check_uses_the_features_the_tests_build_with() -> None:
    changes = (ROOT / "scripts" / "ci" / "changes.py").read_text(encoding="utf-8")
    declared = "".join(re.findall(r'"(opentide/[a-z,/]*)"', changes.split("FEATURES:", 1)[1][:200]))
    assert declared == FACADE_FEATURES


def test_the_stubs_job_builds_as_the_tests_do_and_saves_no_cache() -> None:
    """Its compiles are the tests', but PyO3's: the same settings (they are in each cache key),
    family and features. A second family for them was 773 MB of the 10 GB."""
    jobs = ci_jobs()
    stubs, tests = jobs["stubs"], jobs["rust-tests"]
    for key in stubs["env"]:
        assert stubs["env"][key] == tests["env"][key], key

    def family(job: dict[str, Any]) -> str:
        setup = next(s for s in job["steps"] if str(s.get("uses", "")).endswith("/rust-setup"))
        return setup["with"]["cache"]

    assert family(stubs) == family(tests)
    build = next(s for s in stubs["steps"] if "cargo build" in str(s.get("run", "")))
    assert {"opentide-native/stubs", "opentide-ci-anchor/queries", *FACADE_FEATURES.split(",")} <= (
        set(build["env"]["FEATURES"].split(","))
    )
    save = next(s for s in stubs["steps"] if str(s.get("uses", "")).endswith("/sccache-save"))
    assert save["with"]["save"] == "false"


# --- Compiler caches -------------------------------------------------------------------


def test_compiler_caches_are_saved_per_run_and_restored_newest_first() -> None:
    """A save's key ends in the run, so the restore never matches exactly and takes this
    week's newest copy, else the family's: a copy a push saved mid-week, when the week's
    first had gone stale, is the one the next run restores."""
    setup = load(ROOT / ".github" / "actions" / "rust-setup" / "action.yml")
    steps = {step.get("id"): step for step in setup["runs"]["steps"]}
    key = steps["key"]["run"]
    assert 'week="${PREFIX}$(date -u +%G-W%V)-"' in key
    # The time is what sccache-save reads a copy's age from.
    assert 'echo "key=${week}$(date +%s)-${GITHUB_RUN_ID}-${GITHUB_RUN_ATTEMPT}"' in key
    restore = steps["restore"]["with"]
    assert restore["restore-keys"].splitlines() == [
        "${{ steps.key.outputs.week }}",
        "${{ steps.key.outputs.prefix }}",
    ]
    # A pull request saves nothing: its copy would push one of the base branch's out.
    may_save = setup["outputs"]["save"]["value"]
    assert set(re.findall(r"github\.event_name == '(\w+)'", may_save)) == {
        "push",
        "schedule",
        "workflow_dispatch",
    }
    assert "cache-matched-key" not in may_save

    save = load(ROOT / ".github" / "actions" / "sccache-save" / "action.yml")
    stats, store = save["runs"]["steps"]
    assert stats["id"] == "stats"
    assert store["if"] == "steps.stats.outputs.save == 'true'"
    assert store["with"]["key"] == "${{ inputs.key }}"
    assert stats["env"]["SAVE"] == "${{ inputs.save }}"


WEEK = "sccache-build-0-2026-W52-"


@pytest.mark.parametrize(
    ("event", "age", "hits", "misses", "seconds", "saves"),
    [
        # No copy of the family, and one of an earlier week.
        ("push", None, 0, 0, 0, True),
        ("push", "sccache-build-0-2026-W51-1766000000-1-1", 900, 1, 1, True),
        # Stale by its hit rate, whatever its age: a lockfile change.
        ("workflow_dispatch", 60, 40, 100, 0, True),
        ("push", 60, 10, 99, 299, False),
        # Stale by what a pull request would compile again: on a push, once the copy is old.
        ("push", 4 * 3600 + 5, 900, 30, 300, True),
        ("push", 4 * 3600 + 5, 900, 30, 299, False),
        ("push", 3600, 900, 30, 3000, False),
        ("workflow_dispatch", 5 * 3600, 900, 30, 3000, False),
        # A key of the form before, with no time in it: no age to read.
        ("push", f"{WEEK}48099999999-1", 900, 30, 3000, False),
    ],
)
def test_a_compiler_cache_is_saved_when_its_copy_no_longer_serves(
    tmp_path: Path,
    event: str,
    age: int | str | None,
    hits: int,
    misses: int,
    seconds: int,
    saves: bool,
) -> None:
    action = load(ROOT / ".github" / "actions" / "sccache-save" / "action.yml")
    step = action["runs"]["steps"][0]
    counted = {
        "stats": {
            "cache_hits": {"counts": {"Rust": hits}},
            "cache_misses": {"counts": {"Rust": misses}},
            "compiler_write_duration": {"secs": seconds, "nanos": 0},
        }
    }
    fake = tmp_path / "sccache"
    fake.write_text(f"#!/bin/sh\necho '{json.dumps(counted)}'\n", encoding="utf-8")
    fake.chmod(0o755)
    key = f"{WEEK}{int(time.time()) - age}-48099999999-1" if isinstance(age, int) else age or ""
    limits = {name: value for name, value in step["env"].items() if name != "SAVE"}

    def outcome(may_save: str) -> str:
        output = tmp_path / f"output-{may_save}"
        env = {
            "PATH": f"{tmp_path}:/usr/bin:/bin",
            "GITHUB_OUTPUT": str(output),
            "GITHUB_EVENT_NAME": event,
            "SCCACHE_MATCHED_KEY": key,
            "SCCACHE_WEEK_PREFIX": WEEK,
            "SAVE": may_save,
            **limits,
        }
        # As a composite's `shell: bash` runs it.
        subprocess.run(["bash", "-eo", "pipefail", "-c", step["run"]], env=env, check=True)
        return output.read_text(encoding="utf-8").strip()

    assert outcome("true") == f"save={str(saves).lower()}"
    # The job's policy comes first.
    assert outcome("false") == "save=false"


def test_the_rust_tests_run_in_the_shards_changes_plans() -> None:
    """One job per shard of `changes`' plan (scripts/ci/changes.py `shard_crates`): each builds
    its crates with the anchor and runs its crates' tests under the plan's profile (`pr` on a
    pull request, without the slow tests; `ci` on a push). The first saves the compiler cache."""
    jobs = ci_jobs()
    job = jobs["rust-tests"]
    assert "rust-tests" in jobs["gate"]["needs"]
    # Plain names: GitHub writes one beside the job's (`Tests / Rust (1/5)`), an object it cannot.
    names = "${{ fromJSON(needs.changes.outputs.shard_names) }}"
    assert job["strategy"]["matrix"]["shard"] == names
    assert job["strategy"]["fail-fast"] is False
    assert job["env"]["PROFILE"] == "${{ needs.changes.outputs.profile }}"
    for key in ("crates", "packages", "features", "targets", "filter"):
        planned = "fromJSON(needs.changes.outputs.shards)[matrix.shard]"
        assert job["env"][key.upper()] == f"${{{{ {planned}.{key} }}}}"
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
    # A push's first job has no filter: it builds, saves and uploads its timings, and runs no
    # check or test, whatever steps are added.
    before = names.index("Save the compiler cache") + 1
    for step in job["steps"][before:]:
        guard = str(step.get("if", ""))
        if step.get("name") != "Upload the build's timings":
            assert "env.FILTER != ''" in guard or "steps.bins.outputs." in guard, step
    outputs = jobs["changes"]["outputs"]
    assert {"shards", "profile"} <= set(outputs)
    assert not {"packages", "features", "filter"} & set(outputs)


def test_codeql_starts_on_a_pull_request_only_when_a_language_may_be_analysed(
    tmp_path: Path,
) -> None:
    """Rust is analysed on a release pull request, which changes the root Cargo.toml; the crates'
    own paths would start three jobs that analyse nothing on every Rust change."""
    workflow = load(WORKFLOWS / "codeql.yml")
    paths = triggers(workflow)["pull_request"]["paths"]
    assert "Cargo.toml" in paths
    assert not [p for p in paths if p.startswith(("crates/", "bindings/", "xtask/", "vendor/"))]
    step = next(s for s in workflow["jobs"]["analyze"]["steps"] if s.get("id") == "scope")
    static = {k: v for k, v in step["env"].items() if k.endswith("_PATHS")}

    def git(*args: str) -> None:
        identity = ["-c", "user.name=t", "-c", "user.email=t@example.com"]
        subprocess.run(["git", *identity, *args], cwd=tmp_path, check=True, capture_output=True)

    def analysed(changed: str, head: str = "feat/x", labels: str = "[]") -> set[str]:
        git("switch", "-q", "main")
        git("switch", "-q", "-C", "change")
        file = tmp_path / changed
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text("changed", encoding="utf-8")
        git("add", "-A")
        git("commit", "-q", "--no-gpg-sign", "-m", "change")
        git("switch", "-q", "-C", "merge", "main")
        git("merge", "-q", "--no-ff", "--no-gpg-sign", "-m", "merge", "change")
        found = set()
        for language in workflow["jobs"]["analyze"]["strategy"]["matrix"]["language"]:
            output = tmp_path.parent / f"{tmp_path.name}-output"
            output.write_text("", encoding="utf-8")
            done = run_bash(
                step["run"],
                tmp_path,
                **static,
                EVENT_NAME="pull_request",
                LANGUAGE=language,
                BASE_REF="development",
                HEAD_REF=head,
                LABELS=labels,
                GITHUB_OUTPUT=str(output),
            )
            assert done.returncode == 0, done.stderr
            if output.read_text(encoding="utf-8") == "analyse=true\n":
                found.add(language)
        return found

    git("init", "-q", "-b", "main")
    git("commit", "-q", "--no-gpg-sign", "--allow-empty", "-m", "base")
    assert analysed("crates/a/src/lib.rs") == set()
    assert analysed("Cargo.toml") == set()
    assert analysed("Cargo.toml", head="release/1.5.0") == {"rust"}
    assert analysed("Cargo.toml", labels='["release"]') == {"rust"}
    assert analysed("scripts/a.py") == {"python"}
    assert analysed(".github/workflows/ci.yml") == {"actions"}
    assert analysed(".github/workflows/codeql.yml") == {"python", "rust", "actions"}


def test_the_checks_against_the_specifications_read_the_recorded_commit() -> None:
    """A merge in opentidehq/specifications must not fail a run here: both checks read the commit
    data/specifications.lock.json records. They run after the tests, so neither hides a result."""
    names = [s.get("name") for s in ci_jobs()["rust-tests"]["steps"]]
    order = [
        "cargo nextest",
        "Checkout specifications",
        "The specifications commit the lockfile records",
        "Vocabulary and pin sync drift",
        "Model field descriptions against the specifications",
    ]
    assert sorted(order, key=names.index) == order


def run_bash(script: str, cwd: Path, **env: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["bash", "-e", "-o", "pipefail", "-c", script],
        cwd=cwd,
        env={**os.environ, **env},
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )


def test_the_recorded_specifications_commit_must_be_on_main_with_its_tag(tmp_path: Path) -> None:
    step = next(
        s
        for s in ci_jobs()["rust-tests"]["steps"]
        if s.get("name") == "The specifications commit the lockfile records"
    )
    specs = tmp_path / "specifications"
    specs.mkdir()
    (tmp_path / "data").mkdir()

    def git(*args: str) -> str:
        identity = ["-c", "user.name=t", "-c", "user.email=t@example.com"]
        return subprocess.run(
            ["git", *identity, *args], cwd=specs, check=True, capture_output=True, text=True
        ).stdout.strip()

    def commit(message: str) -> str:
        git("commit", "-q", "--no-gpg-sign", "--allow-empty", "-m", message)
        return git("rev-parse", "HEAD")

    git("init", "-q", "-b", "main")
    recorded = commit("recorded")
    git("tag", "spec-2026.12.23.1")
    git("switch", "-q", "-c", "proposal")
    unmerged = commit("unmerged")
    git("switch", "-q", "main")
    tip = commit("later")

    def run(sha: str | None, tag: str | None) -> subprocess.CompletedProcess[str]:
        git("switch", "-q", "main")
        lock = {"specifications_git_sha": sha, "specifications_tag": tag}
        (tmp_path / "data" / "specifications.lock.json").write_text(
            json.dumps(lock), encoding="utf-8"
        )
        return run_bash(step["run"], tmp_path)

    for tag in ("spec-2026.12.23.1", None):
        done = run(recorded, tag)
        assert done.returncode == 0, done.stderr
        assert git("rev-parse", "HEAD") == recorded != tip
    refused = run(unmerged, None)
    assert refused.returncode == 1
    assert "is not on opentidehq/specifications' main" in refused.stdout
    missing = run(recorded, "spec-2026.12.23.2")
    assert missing.returncode == 1
    assert "has no tag spec-2026.12.23.2" in missing.stdout
    assert run(None, None).returncode != 0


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


EXTENSION_ACTION = "./.github/actions/vscode-extension"


def test_every_release_build_runs_the_extension_tests_on_its_assets() -> None:
    """1.4.0's browser engine trapped on workspace/diagnostic and only vscode-extension's
    browser tests, run after the release, caught it (#4099); 1.5.0's language server hung under
    one of the extension's two WASI hosts, and again only its tests did (#4885). Every release
    build runs them on its own assets and wheel, under every host and system, before anything
    publishes, against the extension's main (#4907)."""
    pipeline = load(WORKFLOWS / "release-pipeline.yml")["jobs"]
    job = pipeline["vscode-extension"]
    assert set(job["needs"]) == {"plan", "assemble"}
    assert "if" not in job
    prepare = next(i for i, s in enumerate(job["steps"]) if s.get("uses") == EXTENSION_ACTION)
    tests = next(
        i for i, s in enumerate(job["steps"]) if 'npm run "${SUITE}"' in str(s.get("run", ""))
    )
    assert prepare < tests
    assert "needs.plan.outputs.tag" in job["steps"][prepare]["with"]["tag"]
    assert job["steps"][tests]["env"] == {"OPENTIDE_PERF": "1", "SUITE": "${{ matrix.suite }}"}

    matrix = job["strategy"]["matrix"]
    cells = {(suite, platform) for suite in matrix["suite"] for platform in matrix["platform"]}
    cells |= {(c["suite"], c["platform"]) for c in matrix["include"] if "suite" in c}
    everywhere = {"linux-x64", "macos-arm64", "windows-x64"}
    systems = {suite: {p for s, p in cells if s == suite} for suite, _ in cells}
    assert systems == {
        "test:web": {"linux-x64"},
        "test:opentide": {"linux-x64", "windows-x64"},
        "test:wasi": everywhere,
        "test:wasi-launcher": everywhere,
        "test:engine": everywhere,
        "test:integration": everywhere,
        "test:restricted": everywhere,
    }
    # A server that hangs fails the job: neither it nor its tests may be let through.
    assert job["timeout-minutes"] <= 30
    assert "continue-on-error" not in job
    assert all("continue-on-error" not in step for step in job["steps"])
    # publish.yml publishes only after the whole pipeline passed: this job gates it.
    publish = load(WORKFLOWS / "publish.yml")["jobs"]
    assert publish["build"]["uses"] == "./.github/workflows/release-pipeline.yml"
    # The nightly's copy, pinned to a stale extension commit, is gone.
    assert "engine-release-consumers" not in load(WORKFLOWS / "nightly.yml")["jobs"]


def test_the_extension_is_its_main_on_this_runs_assets_and_wheel() -> None:
    steps = load(ROOT / EXTENSION_ACTION / "action.yml")["runs"]["steps"]
    extension = next(s for s in steps if str(s.get("uses", "")).startswith("actions/checkout@"))
    assert extension["with"]["repository"] == "opentidehq/vscode-extension"
    assert extension["with"]["ref"] == "main"
    assert extension["with"]["persist-credentials"] is False
    runs = [str(s.get("run", "")) for s in steps]
    install = next(i for i, r in enumerate(runs) if r.strip() == "npm ci")
    prepare = next(i for i, r in enumerate(runs) if "check-vscode-extension.mjs" in r)
    assert install < prepare
    # The extension skips its tests of the command line without this variable.
    assert any("OPENTIDE_TEST_BIN=" in r and "GITHUB_ENV" in r for r in runs)


def test_what_the_extension_owes_is_reported_and_holds_no_release() -> None:
    """A new command's class or a grammar is the extension's to add, not a defect here (#4907)."""
    job = load(WORKFLOWS / "release-pipeline.yml")["jobs"]["vscode-extension-owed"]
    assert job["continue-on-error"] is True
    assert any(s.get("uses") == EXTENSION_ACTION for s in job["steps"])
    assert any(s.get("run") == "npm run test:owed" for s in job["steps"])


def test_the_nightly_runs_the_companion_repositories_on_its_own_build() -> None:
    """Their own checks start at the published release, too late to stop it (#4908)."""
    jobs = load(WORKFLOWS / "nightly.yml")["jobs"]
    job = jobs["companions"]
    assert job["needs"] == "packages"
    assert job["if"] == "${{ !cancelled() }}"
    assert "companions" in jobs["report"]["needs"]
    repositories = job["strategy"]["matrix"]["repository"]
    assert repositories == ["skills", "library", "explorer"]
    # The issue names the failed job, so the name has to say which repository.
    assert "matrix.repository" in job["name"]
    script = (ROOT / "scripts/ci/companion.sh").read_text(encoding="utf-8")
    assert all(f"\n  {name})\n" in script for name in repositories)
