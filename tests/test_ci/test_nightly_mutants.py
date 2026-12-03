"""scripts/ci/nightly_mutants.py: the nightly's mutation testing of each night's new code.

The plan diffs from the commit the last night tested; the report files an issue
per pull request for survivors nobody reported, never for code the Linux test
build leaves out. gh is a fake that answers from a table; git runs in a
repository of the test's own.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import os
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
_SPEC = importlib.util.spec_from_file_location(
    "nightly_mutants", ROOT / "scripts" / "ci" / "nightly_mutants.py"
)
assert _SPEC is not None and _SPEC.loader is not None
nm: ModuleType = importlib.util.module_from_spec(_SPEC)
sys.modules.setdefault("nightly_mutants", nm)
_SPEC.loader.exec_module(nm)

_GIT_ENV = {
    "GIT_CONFIG_NOSYSTEM": "1",
    "GIT_CONFIG_GLOBAL": os.devnull,
    "GIT_AUTHOR_NAME": "t",
    "GIT_AUTHOR_EMAIL": "t@example.invalid",
    "GIT_COMMITTER_NAME": "t",
    "GIT_COMMITTER_EMAIL": "t@example.invalid",
}


def git_in(repo: Path) -> Callable[..., str]:
    def git(*argv: str) -> str:
        return subprocess.run(
            list(argv),
            cwd=repo,
            env={**os.environ, **_GIT_ENV},
            check=True,
            capture_output=True,
            text=True,
        ).stdout

    return git


def commit(repo: Path, files: dict[str, str], message: str, when: int) -> str:
    git = git_in(repo)
    for name, text in files.items():
        (repo / name).parent.mkdir(parents=True, exist_ok=True)
        (repo / name).write_text(text, encoding="utf-8")
    git("git", "add", "-A")
    stamp = f"@{when} +0000"
    subprocess.run(
        ["git", "commit", "-q", "-m", message],
        cwd=repo,
        env={**os.environ, **_GIT_ENV, "GIT_AUTHOR_DATE": stamp, "GIT_COMMITTER_DATE": stamp},
        check=True,
    )
    return git("git", "rev-parse", "HEAD").strip()


@pytest.fixture
def repo(tmp_path: Path) -> Path:
    path = tmp_path / "repo"
    path.mkdir()
    git_in(path)("git", "init", "-q", "-b", "development")
    return path


def entry(file: str, line: int, description: str, *, package: str = "p", fn: str = "f") -> dict:
    """One mutant as cargo-mutants' mutants.json writes it."""
    return {
        "name": f"{file}:{line}:9: {description}",
        "package": package,
        "file": file,
        "function": {"function_name": fn, "span": {"start": {"line": line - 1}}},
        "span": {"start": {"line": line, "column": 9}, "end": {"line": line, "column": 20}},
        "diff": f"--- {file}\n+++ {description}\n-a\n+b\n",
    }


# --- Keys ----------------------------------------------------------------------


def test_a_key_holds_across_line_moves_and_tells_twins_apart() -> None:
    before = [nm.Mutant.from_json(entry("src/a.rs", 10, "replace == with != in f"))]
    after = [nm.Mutant.from_json(entry("src/a.rs", 42, "replace == with != in f"))]
    assert list(nm.keys(before).values()) == list(nm.keys(after).values())
    twins = [
        nm.Mutant.from_json(entry("src/a.rs", 12, "replace == with != in f")),
        nm.Mutant.from_json(entry("src/a.rs", 10, "replace == with != in f")),
    ]
    found = nm.keys(twins)
    assert len(set(found.values())) == 2
    # The first in the file keeps the key it had alone.
    assert found[twins[1].name] == next(iter(nm.keys(before).values()))
    other = [nm.Mutant.from_json(entry("src/b.rs", 10, "replace == with != in f"))]
    assert set(nm.keys(other).values()).isdisjoint(found.values())


def test_a_mutant_name_without_a_location_is_refused() -> None:
    with pytest.raises(ValueError, match="not a mutant name"):
        nm.Mutant.from_json({"name": "replace x with y"})


# --- cfg ------------------------------------------------------------------------


@pytest.mark.parametrize(
    ("predicate", "features", "holds"),
    [
        ("unix", set(), True),
        ("windows", set(), False),
        ("not(windows)", set(), True),
        ('target_os = "linux"', set(), True),
        ('target_os = "macos"', set(), False),
        ('all(unix, not(target_os = "macos"))', set(), True),
        ('any(windows, target_family = "wasm")', set(), False),
        ("test", set(), False),
        ("all(test, unix)", set(), False),
        ('feature = "stubs"', set(), False),
        ('feature = "stubs"', {"stubs"}, True),
        ('not(feature = "stubs")', set(), True),
        ("coverage", set(), False),
        ("any(coverage, windows)", set(), False),
        ('all(target_family = "wasm", target_os = "unknown")', set(), False),
    ],
)
def test_a_cfg_is_read_as_the_linux_runner_builds(
    predicate: str, features: set[str], holds: bool
) -> None:
    assert nm.evaluate_cfg(predicate, features) is holds


SOURCE = """\
use std::fmt;

#[cfg(windows)]
fn on_windows(a: u8, b: u8) -> u8 {
    if a == b { '{' as u8 } else { b'}' }
}

#[cfg(not(windows))]
fn on_unix() -> bool {
    true
}

struct S {
    #[cfg(windows)]
    handle: Vec<(u8, u8)>,
    kept: bool,
}

#[cfg(feature = "stubs")]
/// A doc comment between the attribute and the item.
#[inline]
fn generic<A, B>(a: A, b: B) -> (A, B) {
    let s = "} not the end {";
    (a, b)
}

fn after() -> u8 {
    // #[cfg(windows)] in a comment is no attribute
    1
}
"""


def test_the_lines_a_false_cfg_leaves_out() -> None:
    ranges = nm.gated_lines(SOURCE, set())
    lines = SOURCE.splitlines()

    def gated(text: str) -> bool:
        number = next(i for i, line in enumerate(lines, 1) if text in line)
        return any(start <= number <= end for start, end in ranges)

    assert gated("if a == b")  # the body of a windows function, past '{' and b'}'
    assert not gated("true")  # not(windows) holds
    assert gated("handle: Vec")  # a field ends at its comma
    assert not gated("kept: bool")
    assert gated("let s =") and gated("    (a, b)")  # generics' commas do not end it
    assert not gated("    1")  # after the string with braces; the comment is no attribute
    assert nm.gated_lines(SOURCE, {"stubs"}) == ranges[:2]


def test_a_file_under_a_false_cfg_is_left_out_whole() -> None:
    source = "#![cfg(windows)]\n//! Windows only.\n\nfn f() {}\n"
    assert nm.gated_lines(source, set()) == [(1, 4)]
    assert nm.gated_lines(source.replace("windows", "unix"), set()) == []


def test_a_module_declared_under_a_false_cfg_is_left_out(tmp_path: Path) -> None:
    src = tmp_path / "crates" / "p" / "src"
    (src / "win").mkdir(parents=True)
    (src / "lib.rs").write_text("#[cfg(windows)]\nmod win;\nmod both;\n", encoding="utf-8")
    (src / "win.rs").write_text("mod deep;\nfn f() -> u8 {\n    1\n}\n", encoding="utf-8")
    (src / "win" / "deep.rs").write_text("fn g() -> u8 {\n    2\n}\n", encoding="utf-8")
    (src / "both.rs").write_text("fn h() -> u8 {\n    3\n}\n", encoding="utf-8")
    features = {"p": set()}

    def mutant(file: str) -> Any:
        return nm.Mutant.from_json(entry(f"crates/p/src/{file}", 3, "replace f -> u8 with 0"))

    assert nm.is_gated(mutant("win.rs"), tmp_path, features)
    assert nm.is_gated(mutant("win/deep.rs"), tmp_path, features)
    assert not nm.is_gated(mutant("both.rs"), tmp_path, features)


def test_default_features_follow_the_features_they_enable() -> None:
    metadata = {
        "packages": [
            {
                "name": "p",
                "features": {
                    "default": ["terminal", "dep:x", "y/z"],
                    "terminal": ["colour"],
                    "colour": [],
                    "stubs": [],
                },
            }
        ]
    }
    assert nm.default_features(metadata) == {"p": {"terminal", "colour"}}


# --- Plan -----------------------------------------------------------------------

DAY = 24 * 3600


def test_the_base_is_the_last_nights_commit_or_a_day_back(repo: Path) -> None:
    git = git_in(repo)
    old = commit(repo, {"a.rs": "fn a() {}\n"}, "old", 1_790_000_000)
    yesterday = commit(repo, {"a.rs": "fn a() { }\n"}, "yesterday", 1_790_000_000 + DAY)
    head = commit(repo, {"a.rs": "fn a() {  }\n"}, "today", 1_790_000_000 + 2 * DAY + 60)
    assert nm.choose_base(old, head, git)[0] == old  # a missed night leaves no gap
    base, reason = nm.choose_base(None, head, git)
    assert base == yesterday and "no earlier night" in reason
    git("git", "checkout", "-q", "-b", "side", old)
    side = commit(repo, {"b.rs": "fn b() {}\n"}, "side", 1_790_000_000 + 10)
    base, reason = nm.choose_base(side, head, git)
    assert base == yesterday and "not behind the head" in reason
    assert nm.choose_base(None, old, git)[0] is None  # nothing a day before the first commit


def test_shards_hold_about_a_hundred_and_fifty_mutants_up_to_the_cap() -> None:
    assert nm.shard_count(0) == 0
    assert nm.shard_count(1) == 1
    assert nm.shard_count(nm.PER_SHARD + 1) == 2
    assert nm.shard_count(100_000) == nm.MAX_SHARDS


class FakeGh:
    """gh, answering `api <path>` from a table; records what it was asked."""

    def __init__(self, answers: dict[str, str] | None = None) -> None:
        self.answers = answers or {}
        self.calls: list[tuple[str, ...]] = []
        self.issues: list[dict[str, str]] = []
        self.state_dir: Path | None = None

    def __call__(self, *argv: str) -> str:
        self.calls.append(argv)
        if argv[:2] == ("api", "-X") and argv[3].endswith("/issues"):
            fields = dict(a.split("=", 1) for a in argv[4:] if "=" in a and not a.startswith("."))
            self.issues.append(fields)
            return f"https://github.com/o/r/issues/{len(self.issues)}\n"
        if argv[0] == "run" and argv[1] == "download":
            target = Path(argv[argv.index("--dir") + 1])
            target.mkdir(parents=True, exist_ok=True)
            (target / nm.STATE_FILE).write_text(self.answers["state"], encoding="utf-8")
            return ""
        for prefix, answer in self.answers.items():
            if len(argv) > 1 and argv[1].startswith(prefix):
                return answer
        if len(argv) > 1 and "/labels/" in argv[1]:
            raise subprocess.CalledProcessError(1, argv)
        return ""


def test_the_plan_reads_the_last_state_and_lists_the_diffs_mutants(
    repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    base = commit(repo, {"src/a.rs": "fn a() {}\n"}, "base", 1_790_000_000)
    head = commit(repo, {"src/a.rs": "fn a() -> u8 { 1 }\n", "x.md": "x"}, "head", 1_790_000_100)
    artifacts = json.dumps(
        {"id": 1, "expired": False, "run": 7, "branch": "development", "created": "2026-12-02"}
    )
    gh = FakeGh(
        {
            "repos/o/r/actions/artifacts": artifacts + "\n",
            "state": json.dumps({"schema": 1, "sha": base}),
        }
    )
    listed: list[str] = []

    def cargo(*argv: str) -> str:
        listed.append(Path(argv[-1]).read_text(encoding="utf-8"))
        return json.dumps([entry("src/a.rs", 1, "replace a -> u8 with 0")] * 151)

    outputs = tmp_path / "outputs"
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_OUTPUT", str(outputs))
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    args = argparse.Namespace(out=tmp_path / "plan", no_state=False)
    assert nm.plan(args, run_gh=gh, git=git_in(repo), cargo=cargo) == 0
    values = dict(line.split("=", 1) for line in outputs.read_text().splitlines())
    assert values == {
        "base": base,
        "head": head,
        "count": "151",
        "shard-count": "2",
        "shards": "[0, 1]",
    }
    # The Rust files only.
    assert "src/a.rs" in listed[0] and "x.md" not in listed[0]


def test_a_night_without_rust_changes_plans_no_shard(
    repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    commit(repo, {"a.md": "a"}, "base", 1_790_000_000)
    commit(repo, {"a.md": "b"}, "head", 1_790_000_000 + DAY + 1)

    def cargo(*argv: str) -> str:
        raise AssertionError("no mutants to list")

    outputs = tmp_path / "outputs"
    monkeypatch.setenv("GITHUB_OUTPUT", str(outputs))
    args = argparse.Namespace(out=tmp_path / "plan", no_state=True)
    nm.plan(args, run_gh=FakeGh(), git=git_in(repo), cargo=cargo)
    values = dict(line.split("=", 1) for line in outputs.read_text().splitlines())
    assert (values["count"], values["shard-count"], values["shards"]) == ("0", "0", "[]")


# --- Report ---------------------------------------------------------------------


def write_shard(
    folder: Path, listed: list[dict], outcomes: dict[str, list[str]], status: int | None
) -> None:
    out = folder / "mutants.out"
    out.mkdir(parents=True)
    (out / "mutants.json").write_text(json.dumps(listed), encoding="utf-8")
    for outcome, names in outcomes.items():
        (out / f"{outcome}.txt").write_text("".join(f"{n}\n" for n in names), encoding="utf-8")
    if status is not None:
        (folder / "status").write_text(f"{status}\n", encoding="utf-8")


LIB = "fn a(x: u8) -> bool {\n    x == 1\n}\n\nfn b(x: u8) -> bool {\n    x > 2\n}\n"
WIN = "#[cfg(windows)]\nfn w(x: u8) -> bool {\n    x == 3\n}\n"


@pytest.fixture
def night(repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> dict[str, Any]:
    """Two pull requests' code, one survivor each, a survivor in Windows code and one known."""
    base = commit(repo, {"README.md": "r"}, "start", 1_790_000_000)
    commit(repo, {"src/lib.rs": LIB.split("\n\n")[0] + "\n"}, "feat: a (#11)", 1_790_000_100)
    head = commit(repo, {"src/lib.rs": LIB, "src/win.rs": WIN}, "fix: b (#12)", 1_790_000_200)
    metadata = tmp_path / "metadata.json"
    metadata.write_text(json.dumps({"packages": [{"name": "p", "features": {}}]}), "utf-8")
    a = entry("src/lib.rs", 2, "replace == with != in a", fn="a")
    b = entry("src/lib.rs", 6, "replace > with >= in b", fn="b")
    known = entry("src/lib.rs", 6, "replace > with < in b", fn="b")
    windows = entry("src/win.rs", 3, "replace == with != in w", fn="w")
    caught = entry("src/lib.rs", 2, "replace a -> bool with true", fn="a")
    listed = [a, b, known, windows, caught]
    known_key = nm.keys([nm.Mutant.from_json(e) for e in listed])[known["name"]]
    shards = tmp_path / "shards"
    missed = [a["name"], b["name"], known["name"], windows["name"]]
    write_shard(shards / "mutants-shard-0", listed[:3], {"missed": missed[:3]}, 2)
    write_shard(
        shards / "mutants-shard-1",
        [windows, caught, entry("src/lib.rs", 6, "replace b -> bool with false", fn="b")],
        {"missed": missed[3:], "caught": [caught["name"]]},
        124,
    )
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_RUN_ID", "99")
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    known_bodies = [f"x <!-- mutants-key: {known_key} -->"]
    gh = FakeGh({"repos/o/r/issues?labels=mutants": json.dumps(known_bodies[0]) + "\n"})
    args = argparse.Namespace(
        shards=shards,
        shard_count=2,
        base=base,
        head=head,
        root=repo,
        state_dir=tmp_path / "state",
        metadata=metadata,
        file_issues=True,
        known=False,
        dry_run_dir=None,
    )
    return {
        "args": args,
        "gh": gh,
        "git": git_in(repo),
        "summary": summary,
        "head": head,
        "known": known_bodies,
    }


def test_the_report_files_one_issue_per_pull_request_for_new_survivors_only(
    night: dict[str, Any],
) -> None:
    gh: FakeGh = night["gh"]
    assert nm.report(night["args"], run_gh=gh, git=night["git"]) == 0
    titles = sorted(issue["title"] for issue in gh.issues)
    assert titles == [
        "Mutation testing: 1 survivor in #11's code",
        "Mutation testing: 1 survivor in #12's code",
    ]
    bodies = {issue["title"]: issue["body"] for issue in gh.issues}
    eleven = bodies["Mutation testing: 1 survivor in #11's code"]
    assert "replace == with != in a" in eleven and "replace > with" not in eleven
    assert eleven.count("<!-- mutants-key: ") == 1
    assert all(issue["labels[]"] == "mutants" for issue in gh.issues)
    # The label is created when missing.
    assert any(call[:4] == ("api", "-X", "POST", "repos/o/r/labels") for call in gh.calls)
    summary = night["summary"].read_text(encoding="utf-8")
    assert "1 in code the Linux test build leaves out" in summary
    assert "1 already reported, 2 new" in summary
    assert "1 not reached in the time box" in summary
    state = json.loads((night["args"].state_dir / "state.json").read_text(encoding="utf-8"))
    assert state["sha"] == night["head"] and state["schema"] == 1


def test_a_second_report_of_the_same_night_files_nothing(night: dict[str, Any]) -> None:
    gh: FakeGh = night["gh"]
    nm.report(night["args"], run_gh=gh, git=night["git"])
    bodies = [*(issue["body"] for issue in gh.issues), *night["known"]]
    markers = "".join(json.dumps(body) + "\n" for body in bodies)
    second = FakeGh({"repos/o/r/issues?labels=mutants": markers})
    nm.report(night["args"], run_gh=second, git=night["git"])
    assert second.issues == []


def test_off_development_the_report_files_nothing(night: dict[str, Any], tmp_path: Path) -> None:
    args = night["args"]
    args.file_issues = False
    args.dry_run_dir = tmp_path / "issues"
    gh: FakeGh = night["gh"]
    nm.report(args, run_gh=gh, git=night["git"])
    assert gh.issues == [] and gh.calls == []
    assert sorted(p.name for p in args.dry_run_dir.iterdir()) == ["11.md", "12.md"]


def test_a_shard_that_did_not_report_keeps_the_base(night: dict[str, Any]) -> None:
    args = night["args"]
    (args.shards / "mutants-shard-1" / "status").write_text("101\n", encoding="utf-8")
    nm.report(args, run_gh=night["gh"], git=night["git"])
    assert not (args.state_dir / "state.json").exists()
    assert "Shard(s) 1 did not report" in night["summary"].read_text(encoding="utf-8")


def test_too_many_new_survivors_make_one_issue(
    night: dict[str, Any], monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(nm, "MAX_NEW", 1)
    nm.report(night["args"], run_gh=night["gh"], git=night["git"])
    [issue] = night["gh"].issues
    assert issue["title"].startswith("Mutation testing: 2 survivors in ")
    assert issue["body"].count("<!-- mutants-key: ") == 2


def test_groups_past_the_cap_fold_into_one() -> None:
    groups = [nm.Group(title=f"t{i}", reference=f"#{i}", mutants=[]) for i in range(12)]
    merged = nm.merge_groups(groups, 10)
    assert len(merged) == 10
    assert merged[-1].reference == "3 more changes" and "#9, #10, #11" in merged[-1].title


def test_a_long_issue_keeps_every_key() -> None:
    mutants = [
        nm.Mutant.from_json(entry("src/a.rs", line, f"replace x with {line} in f"))
        for line in range(1, 400)
    ]
    found = nm.keys(mutants)
    group = nm.Group(title="t", reference="#1", mutants=mutants)
    context = {"run_url": "u", "window": "a..b", "repo": "o/r", "head": "h", "server": "s"}
    title, body = nm.render_issue(group, found, context, limit=20_000)
    assert len(body) <= 20_000 and "cut short" in body
    assert body.count("<!-- mutants-key: ") == len(mutants)
    assert title == "Mutation testing: 399 survivors in #1's code"


def test_an_unreadable_state_falls_back_to_a_day(
    repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    commit(repo, {"a.md": "a"}, "old", 1_790_000_000)
    yesterday = commit(repo, {"a.md": "b"}, "yesterday", 1_790_000_000 + DAY)
    commit(repo, {"a.md": "c"}, "today", 1_790_000_000 + 2 * DAY + 60)

    def failing_gh(*argv: str) -> str:
        raise subprocess.CalledProcessError(1, argv)

    outputs = tmp_path / "outputs"
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_OUTPUT", str(outputs))
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    args = argparse.Namespace(out=tmp_path / "plan", no_state=False)
    nm.plan(args, run_gh=failing_gh, git=git_in(repo), cargo=lambda *a: "[]")
    values = dict(line.split("=", 1) for line in outputs.read_text().splitlines())
    assert values["base"] == yesterday
    assert "could not be read (CalledProcessError)" in summary.read_text(encoding="utf-8")


def test_a_shard_that_reached_nothing_is_named(night: dict[str, Any]) -> None:
    args = night["args"]
    folder = args.shards / "mutants-shard-1" / "mutants.out"
    for outcome in ("missed", "caught"):
        (folder / f"{outcome}.txt").write_text("", encoding="utf-8")
    nm.report(args, run_gh=night["gh"], git=night["git"])
    assert "Shard(s) 1 reached no mutant" in night["summary"].read_text(encoding="utf-8")
