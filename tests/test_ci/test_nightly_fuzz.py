"""scripts/ci/nightly_fuzz.py: the nightly's fuzzing on the Rust engine.

The plan packs xtask/fuzz.toml's targets into shards by class; a shard runs `cargo
xtask fuzz` (a fake `call` here); the merge carries corpora between nights; the
report opens one issue per fault no open issue holds. gh is a fake that
answers from a table; nothing is filed.
"""

from __future__ import annotations

import argparse
import base64
import importlib.util
import json
import subprocess
import sys
from collections.abc import Sequence
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
_SPEC = importlib.util.spec_from_file_location(
    "nightly_fuzz", ROOT / "scripts" / "ci" / "nightly_fuzz.py"
)
assert _SPEC is not None and _SPEC.loader is not None
nf: ModuleType = importlib.util.module_from_spec(_SPEC)
sys.modules.setdefault("nightly_fuzz", nf)
_SPEC.loader.exec_module(nf)

CONFIG = ROOT / "xtask" / "fuzz.toml"


class FakeGh:
    """`gh`: answers `api` calls from a table and records the requests that write."""

    def __init__(self, artifacts: str = "", issues: Sequence[str] = (), has_label: bool = True):
        self.artifacts = artifacts
        self.issues = list(issues)
        self.has_label = has_label
        self.posted: list[tuple[str, dict[str, Any]]] = []

    def __call__(self, *argv: str, stdin: str | None = None, **_: Any) -> str:
        path = next(a for a in argv[1:] if a.startswith("repos/")) if argv[0] == "api" else ""
        if "-X" in argv and "POST" in argv:
            payload = json.loads(stdin or "{}")
            self.posted.append((path, payload))
            return "https://github.com/o/r/issues/1\n" if path.endswith("/issues") else ""
        if "/labels/" in path:
            if self.has_label:
                return "area:fuzzing\n"
            raise subprocess.CalledProcessError(1, argv, stderr="HTTP 404: Not Found")
        if "/actions/artifacts" in path:
            return self.artifacts
        if "/issues?" in path:
            page = int(path.rsplit("page=", 1)[1])
            chunk = self.issues[(page - 1) * 100 : page * 100]
            start = (page - 1) * 100
            return "".join(
                json.dumps({"number": start + i + 1, "body": body}) + "\n"
                for i, body in enumerate(chunk)
            )
        raise AssertionError(argv)


def artifact(run: int, created: str, branch: str = "development", expired: bool = False) -> str:
    return json.dumps({"expired": expired, "run": run, "branch": branch, "created": created}) + "\n"


# --- The classes and the plan ------------------------------------------------


def test_the_config_gives_every_target_a_class_that_fits_a_shard() -> None:
    classes, class_of = nf.read_classes(CONFIG)
    assert set(classes) == {"deep", "structured", "decoders"}
    assert class_of["kql"] == "deep" and class_of["protocol"] == "decoders"
    assert classes["deep"].plateau_minutes is None  # never stops early
    assert classes["structured"] == nf.FuzzClass("structured", 4, 20.0, 5.0, 77_000)
    assert classes["decoders"] == nf.FuzzClass("decoders", 2, 10.0, 3.0, 170_000)
    shards = nf.plan_shards(classes, class_of, sorted(class_of))
    planned = [t for shard in shards for t in shard["targets"]]
    assert sorted(planned) == sorted(class_of), "each target in exactly one shard"
    for shard in shards:
        assert len(shard["targets"]) * shard["minutes"] <= nf.SHARD_MINUTES


def test_packing_fills_each_shard_up_to_the_limit_and_isolates_a_long_target() -> None:
    assert nf.pack({"a": 30, "b": 30, "c": 30}, limit=75) == [["a", "b"], ["c"]]
    assert nf.pack({"a": 100, "b": 10}, limit=75) == [["a"], ["b"]]
    assert nf.pack({}, limit=75) == []
    # Largest first, so a short one fills the gap a long one leaves.
    assert nf.pack({"x": 40, "y": 40, "z": 30}, limit=75) == [["x", "z"], ["y"]]


def test_a_target_without_a_class_fails_the_plan_and_names_it() -> None:
    classes, class_of = nf.read_classes(CONFIG)
    with pytest.raises(ValueError, match="newtarget"):
        nf.plan_shards(classes, class_of, ["kql", "newtarget"])


def test_minutes_replace_the_classes_and_the_plateau_stays() -> None:
    classes, class_of = nf.read_classes(CONFIG)
    shards = nf.plan_shards(classes, class_of, ["kql", "tide", "core"], minutes=1.5)
    assert {s["name"]: (s["minutes"], s["cores"], s["plateau_minutes"]) for s in shards} == {
        "deep-1": (1.5, 4, None),
        "structured-1": (1.5, 4, 5.0),
        "decoders-1": (1.5, 2, 3.0),
    }
    # 75 minutes hold 50 such targets: one shard however many fit.
    assert len(nf.plan_shards(classes, class_of, sorted(class_of), minutes=1.5)) == 3


def test_a_selection_must_name_real_targets() -> None:
    assert nf.select_targets(["b", "a"], "") == ["a", "b"]
    assert nf.select_targets(["b", "a", "c"], "c, a\nc") == ["a", "c"]
    with pytest.raises(ValueError, match="nope"):
        nf.select_targets(["a"], "a,nope")


def test_the_corpus_comes_from_the_newest_kept_artifact_of_the_branch() -> None:
    listing = (
        artifact(1, "2026-12-01T03:00:00Z")
        + artifact(3, "2026-12-03T03:00:00Z", expired=True)
        + artifact(2, "2026-12-02T03:00:00Z")
        + artifact(9, "2026-12-04T03:00:00Z", branch="feat/x")
    )
    assert nf.corpus_run(FakeGh(listing), "o/r", "development") == "2"
    assert nf.corpus_run(FakeGh(listing), "o/r", "feat/x") == "9"
    assert nf.corpus_run(FakeGh(""), "o/r", "development") == "", "the first night"
    assert nf.corpus_run(FakeGh(artifact(4, "x", expired=True)), "o/r", "development") == ""


def test_the_plan_writes_the_matrix_and_the_corpus_run(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    out = tmp_path / "out"
    github_output = tmp_path / "github_output"
    monkeypatch.setenv("GITHUB_OUTPUT", str(github_output))
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("BASE_BRANCH", "development")
    args = argparse.Namespace(
        config=CONFIG, targets_file=None, only="kql, tide", minutes="2", out=out, no_corpus=False,
        weekly=False, week="",
    )  # fmt: skip
    assert nf.plan(args, FakeGh(artifact(7, "2026-12-01T00:00:00Z"))) == 0
    values = dict(line.split("=", 1) for line in github_output.read_text().splitlines())
    assert json.loads(values["shards"]) == {
        "include": [
            {"shard": "deep-1", "timeout": 62},
            {"shard": "structured-1", "timeout": 62},
        ]
    }
    assert values["corpus-run"] == "7" and values["target-count"] == "2"
    shards = json.loads((out / "shards.json").read_text())
    assert [(s["targets"], s["minutes"]) for s in shards] == [(["kql"], 2.0), (["tide"], 2.0)]
    assert "Corpus carried from run: 7" in capsys.readouterr().out


# --- The weekly plan (#2782) ---------------------------------------------------


def test_the_weekly_plan_runs_six_deep_targets_and_the_long_ones_a_shard_each() -> None:
    _, class_of = nf.read_classes(CONFIG)
    weekly = nf.read_weekly(CONFIG)
    for week in range(6):
        shards = nf.plan_weekly(weekly, class_of, week)
        deep = [s for s in shards if s["class"] == "deep"]
        assert [s["targets"] for s in deep] == [[t] for t in weekly.rotation[week % 3]]
        assert len(deep) == 6
        assert {(s["cores"], s["minutes"], s["plateau_minutes"]) for s in deep} == {
            (4, 240.0, None)
        }
        long = [s for s in shards if s["class"] == "long"]
        assert [s["targets"] for s in long] == [["session"], ["serve"], ["mcp"]]
        assert {(s["cores"], s["minutes"]) for s in long} == {(4, 120.0)}
        # A job's limit is 6 hours.
        assert all(nf.timeout_minutes(s) <= 360 for s in shards)
    names = [s["name"] for s in nf.plan_weekly(weekly, class_of, 0)]
    assert len(set(names)) == len(names)


def test_every_deep_target_comes_round_within_the_rotation() -> None:
    classes, class_of = nf.read_classes(CONFIG)
    weekly = nf.read_weekly(CONFIG)
    seen = {t for week in range(len(weekly.rotation)) for t in weekly.rotation[week]}
    assert seen == {t for t, c in class_of.items() if c == "deep"}
    assert "deep" in classes


def test_the_week_turns_over_on_thursday_and_minutes_replace_both_times() -> None:
    from datetime import UTC, datetime

    assert nf.week_of(datetime(1970, 1, 1, tzinfo=UTC)) == 0
    assert nf.week_of(datetime(1970, 1, 8, tzinfo=UTC)) == 1
    assert nf.week_of(datetime(1970, 1, 7, 23, tzinfo=UTC)) == 0
    _, class_of = nf.read_classes(CONFIG)
    shards = nf.plan_weekly(nf.read_weekly(CONFIG), class_of, 1, minutes=2.0, only=["eql", "mcp"])
    assert [(s["targets"], s["minutes"]) for s in shards] == [(["eql"], 2.0), (["mcp"], 2.0)]


def test_a_weekly_target_without_a_class_fails_and_names_it() -> None:
    weekly = nf.Weekly([["ghost"]], 4, 240.0, [], 4, 120.0)
    with pytest.raises(ValueError, match="ghost"):
        nf.plan_weekly(weekly, {"kql": "deep"}, 0)


def test_the_weekly_plan_writes_the_matrix_and_names_the_rotation(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    github_output = tmp_path / "github_output"
    monkeypatch.setenv("GITHUB_OUTPUT", str(github_output))
    args = argparse.Namespace(
        config=CONFIG, targets_file=None, only="", minutes="3", out=tmp_path / "out",
        no_corpus=True, weekly=True, week="1",
    )  # fmt: skip
    assert nf.plan(args) == 0
    values = dict(line.split("=", 1) for line in github_output.read_text().splitlines())
    matrix = json.loads(values["shards"])["include"]
    assert [m["shard"] for m in matrix][:2] == ["weekly-eql", "weekly-kuery"]
    assert values["shard-count"] == "9" and values["target-count"] == "9"
    assert all(m["timeout"] == 63 for m in matrix)
    printed = capsys.readouterr().out
    assert "week 2 of 3" in printed
    assert "- **2: eql, kuery, lucene, cql, datadog, lower**" in printed


def test_the_first_night_has_no_corpus_run(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.delenv("GITHUB_OUTPUT", raising=False)
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    args = argparse.Namespace(
        config=CONFIG, targets_file=None, only="", minutes="", out=tmp_path, no_corpus=False,
        weekly=False, week="",
    )  # fmt: skip
    assert nf.plan(args, FakeGh("")) == 0
    printed = capsys.readouterr().out
    assert "corpus-run=\n" in printed and "none (the seeds only)" in printed


# --- A shard -------------------------------------------------------------------

SHARD = {"name": "s-1", "class": "deep", "targets": ["kql", "tide"], "cores": 4,
         "minutes": 30.0, "plateau_minutes": None}  # fmt: skip


def test_a_targets_commands_are_the_xtask_ones(tmp_path: Path) -> None:
    carried = tmp_path / "carried"
    (carried / "kql").mkdir(parents=True)
    work = tmp_path / "work"
    commands = nf.shard_commands(SHARD, "kql", work, carried)
    assert commands["run"] == [
        "cargo", "xtask", "fuzz", "run", "kql", "--cores", "4", "--minutes", "30",
        "--out", str(work / "out/kql"), "--seeds", str(carried / "kql"),
    ]  # fmt: skip
    assert commands["cmin"][3:] == [
        "cmin",
        "kql",
        "--dir",
        str(work / "out/kql/corpus"),
        "--out",
        str(work / "corpus/kql"),
    ]
    assert commands["triage"][3:] == [
        "triage", str(work / "out/kql"), "--target", "kql", "--json",
        "--out", str(work / "triage/kql"),
    ]  # fmt: skip
    # No carried corpus for tide, and a plateau where the class has one.
    plateau = {**SHARD, "plateau_minutes": 5.0, "minutes": 1.5}
    run_tide = nf.shard_commands(plateau, "tide", work, carried)["run"]
    assert "--seeds" not in run_tide
    assert run_tide[-2:] == ["--plateau-minutes", "5"] and "1.5" in run_tide


class FakeCall:
    """`cargo xtask fuzz`: writes what each subcommand would and returns its exit code."""

    def __init__(self, exits: dict[tuple[str, str], int], crash: set[str] = frozenset()):
        self.exits = exits
        self.crash = set(crash)
        self.calls: list[tuple[str, str]] = []

    def __call__(self, argv: Sequence[str], stdout_path: Path | None = None) -> int:
        action = argv[3]
        # `triage`'s first argument is the folder: its target is `--target`'s.
        target = argv[argv.index("--target") + 1] if action == "triage" else argv[4]
        self.calls.append((action, target))
        out = Path(argv[argv.index("--out") + 1]) if "--out" in argv else None
        if action == "run" and out is not None:
            (out / "corpus").mkdir(parents=True)
            (out / "corpus" / "a").write_bytes(b"x")
            if target in self.crash:
                (out / "crashes").mkdir()
                (out / "crashes" / "c").write_bytes(b"boom")
        if action == "cmin" and out is not None:
            out.mkdir(parents=True)
            (out / "a").write_bytes(b"x")
        if action == "triage" and stdout_path is not None:
            stdout_path.write_text("[]")
        return self.exits.get((action, target), 0)


def shard_args(tmp_path: Path) -> argparse.Namespace:
    plan = tmp_path / "plan"
    plan.mkdir()
    (plan / "shards.json").write_text(json.dumps([SHARD]))
    return argparse.Namespace(plan=plan, shard="s-1", work=tmp_path / "work", carried=None)


def test_a_crash_does_not_fail_the_shard_and_is_triaged(tmp_path: Path) -> None:
    call = FakeCall({("run", "kql"): 1}, crash={"kql"})
    assert nf.shard(shard_args(tmp_path), call) == 0
    assert call.calls == [
        ("run", "kql"), ("cmin", "kql"), ("triage", "kql"), ("run", "tide"), ("cmin", "tide"),
    ]  # fmt: skip
    assert (tmp_path / "work/triage/kql.json").is_file()
    assert (tmp_path / "work/corpus/tide/a").is_file()


def test_a_target_that_uses_up_its_restarts_with_a_crash_kept_is_a_finding(
    tmp_path: Path,
) -> None:
    call = FakeCall({("run", "kql"): 2}, crash={"kql"})
    assert nf.shard(shard_args(tmp_path), call) == 0


def test_a_run_that_did_not_complete_fails_the_shard_after_the_others_ran(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    call = FakeCall({("run", "kql"): 2})
    assert nf.shard(shard_args(tmp_path), call) == 1
    assert ("run", "tide") in call.calls, "the next target still ran"
    assert "::error::kql: run exited 2" in capsys.readouterr().out


def test_a_failed_cmin_keeps_the_unminimised_corpus_and_fails_the_shard(tmp_path: Path) -> None:
    call = FakeCall({("cmin", "tide"): 2})
    # The fake's cmin writes nothing when it fails.
    assert nf.shard(shard_args(tmp_path), call) == 1
    assert (tmp_path / "work/corpus/tide/a").is_file()


# --- The corpus ----------------------------------------------------------------


def test_the_merge_takes_a_target_from_its_shard_else_from_the_last_night(
    tmp_path: Path,
) -> None:
    shards = tmp_path / "shards"
    for artifact_name, target, inputs in [
        ("fuzz-shard-deep-1", "kql", ["new1", "new2"]),
        ("fuzz-shard-decoders-1", "core", ["c1"]),
    ]:
        for name in inputs:
            (shards / artifact_name / target / name).parent.mkdir(parents=True, exist_ok=True)
            (shards / artifact_name / target / name).write_bytes(b"n")
    previous = tmp_path / "previous"
    for target, inputs in {"kql": ["old"], "spl": ["s1", "s2", "s3"]}.items():
        for name in inputs:
            (previous / target).mkdir(parents=True, exist_ok=True)
            (previous / target / name).write_bytes(b"o")
    out = tmp_path / "corpus"
    (out).mkdir()
    (out / "stale").write_text("x")
    assert nf.merge(argparse.Namespace(shards=shards, previous=previous, out=out)) == 0
    names = {t.name: sorted(f.name for f in t.iterdir()) for t in out.iterdir()}
    assert names == {
        "kql": ["new1", "new2"],  # this night's replaces the last night's
        "core": ["c1"],
        "spl": ["s1", "s2", "s3"],  # no shard reached it: carried
    }


def test_the_merge_with_no_previous_corpus_and_no_shard_output_is_empty(tmp_path: Path) -> None:
    shards = tmp_path / "shards"
    shards.mkdir()
    out = tmp_path / "corpus"
    assert nf.merge(argparse.Namespace(shards=shards, previous=tmp_path / "none", out=out)) == 0
    assert out.is_dir() and not any(out.iterdir())


# --- Crash issues --------------------------------------------------------------


def write_crash(
    folder: Path, target: str, signature: str, data: bytes, message: str = "boom", **extra: Any
) -> None:
    """What a shard's `triage --json` leaves: `<target>.json` and `<target>/<input>`."""
    (folder / target).mkdir(parents=True, exist_ok=True)
    (folder / target / "abc123").write_bytes(data)
    # The sidecar of the input is an object, not a report.
    (folder / target / "abc123.json").write_text(json.dumps({"signature": signature}))
    entry = {
        "signature": signature, "kind": "panic", "target": target, "message": message,
        "location": extra.pop("location", "crates/x/src/lib.rs:1:1"),
        "inputs": ["/runner/a"], "reproduces": extra.pop("reproduces", True),
        "size": len(data), "minimised_size": len(data),
        "minimised": f"/runner/work/triage/{target}/abc123",
        **extra,
    }  # fmt: skip
    path = folder / f"{target}.json"
    existing = json.loads(path.read_text()) if path.exists() else []
    path.write_text(json.dumps([*existing, entry]))


def test_a_crash_issue_carries_the_signature_target_reproducer_and_the_input(
    tmp_path: Path,
) -> None:
    write_crash(tmp_path, "kql", "crates/x/src/lib.rs:1:1: index out of bounds", b"\x00\xffab")
    (crash,) = nf.read_triage(tmp_path)
    title, body = nf.render_issue(crash, "https://github.com/o/r/actions/runs/5")
    assert title == "fuzz(kql): panic: boom"
    assert "crates/x/src/lib.rs:1:1: index out of bounds" in body
    assert "| Target | `kql` |" in body
    assert base64.b64encode(b"\x00\xffab").decode() in body
    assert "cargo xtask fuzz replay kql --dir repro" in body
    assert "base64 -d > repro/kql/input" in body
    assert "Part of #2759." in body
    assert f"<!-- fuzz-signature: {crash.key} -->" in body
    assert "https://github.com/o/r/actions/runs/5" in body


def test_a_long_input_is_an_artifact_not_a_block(tmp_path: Path) -> None:
    write_crash(tmp_path, "tide", "sig", b"\x01" * 20_000)
    (crash,) = nf.read_triage(tmp_path)
    _, body = nf.render_issue(crash, "https://example.invalid/run")
    assert base64.b64encode(b"\x01" * 100).decode() not in body
    assert "too long to inline" in body and "`abc123`" in body
    assert len(body) < 65_536


def test_a_message_with_fences_and_a_long_one_stay_in_the_issue(tmp_path: Path) -> None:
    message = "assertion `left == right` failed ```" + "x" * 400
    write_crash(tmp_path, "kql", "sig", b"q", message=message)
    (crash,) = nf.read_triage(tmp_path)
    title, body = nf.render_issue(crash, "run")
    assert len(title) <= len("fuzz(kql): panic: ") + nf.TITLE_MESSAGE
    assert title.endswith("…")
    assert "````\n" + message + "\n````" in body, "a fence longer than the longest in the text"


def test_the_signature_is_a_marker_per_target_and_one_crash_is_read_once(tmp_path: Path) -> None:
    write_crash(tmp_path, "kql", "same", b"a")
    write_crash(tmp_path, "spl", "same", b"b")
    write_crash(tmp_path / "other-shard", "kql", "same", b"c")
    crashes = nf.read_triage(tmp_path)
    assert sorted(c.target for c in crashes) == ["kql", "spl"], "one per target and signature"
    assert len({c.key for c in crashes}) == 2
    assert all(len(c.key) == 16 for c in crashes)


def test_crashes_of_one_check_or_place_are_one_fault(tmp_path: Path) -> None:
    # The night of 2026-12-24 filed 17 issues for seven faults: each input that failed a
    # check had a message, and so an issue, of its own.
    messages = {
        "datadog": ["[datadog_trimmed] a at 0..13", "[datadog_trimmed] b at 4..6"],
        "s1ql": ["[lone_cr/s1ql_backtick] x", "[lone_cr/s1ql_pipe_in_rule] y"],
        "yara": ["[lone_cr/yara_hex_string] x", "[line_comments/yara_parse_error] y"],
    }
    for target, texts in messages.items():
        for text in texts:
            write_crash(tmp_path, target, f"known.rs:1:1: {text}", b"a", message=text)
    write_crash(tmp_path, "kql", "a.rs:1:1: `x`", b"a", message="at `x`", location="a.rs:1:1")
    write_crash(tmp_path, "kql", "a.rs:1:1: `y`", b"a", message="at `y`", location="a.rs:1:1")
    write_crash(tmp_path, "kql", "a.rs:2:1: `x`", b"a", message="at `x`", location="a.rs:2:1")
    write_crash(tmp_path, "spl", "timeout", b"a", kind="timeout", location=None)
    write_crash(tmp_path, "spl", "leak", b"a", kind="leak", location=None)
    faults = nf.by_fault(nf.read_triage(tmp_path))
    assert [(fault[0].target, len(fault)) for fault in faults] == [
        ("datadog", 2), ("kql", 2), ("kql", 1), ("s1ql", 2), ("spl", 1), ("spl", 1),
        ("yara", 1), ("yara", 1),
    ]  # fmt: skip


def test_a_faults_issue_and_comment_hold_every_input(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    for i in range(nf.OTHERS + 3):
        write_crash(tmp_path, "kql", f"s{i}", b"in", message=f"[check] input {i}.")
    crashes = nf.read_triage(tmp_path)
    args = argparse.Namespace(triage=tmp_path, file_issues=True, dry_run=False, known=False)

    fake = FakeGh()
    assert nf.report(args, fake) == 0
    (issue,) = [p for path, p in fake.posted if path.endswith("/issues")]
    assert "failed on 12 more inputs" in issue["body"]
    assert "input 10." in issue["body"] and "input 11." not in issue["body"]
    assert "2 more are in the run's" in issue["body"]
    assert issue["body"].count("aW4=") == 2 + nf.OTHERS, "the block, the recipe and each other"
    assert nf.marker_of(issue["body"]) == crashes[0].key
    assert "13 signatures of 1 faults, 1 new" in capsys.readouterr().out

    fake = FakeGh(issues=[issue["body"]])
    assert nf.report(args, fake) == 0
    ((path, comment),) = fake.posted
    assert path == "repos/o/r/issues/1/comments"
    assert "input 0." in comment["body"] and "input 9." in comment["body"]


def test_a_crash_that_reproduces_heads_its_faults_issue(tmp_path: Path) -> None:
    write_crash(tmp_path, "kql", "a", b"a", message="[check] flaky", reproduces=False)
    write_crash(tmp_path, "kql", "b", b"b", message="[check] steady")
    ((first, *others),) = nf.by_fault(nf.read_triage(tmp_path))
    title, body = nf.render_issue(first, "run", others)
    assert title.endswith("[check] steady")
    assert "It passed on a second run" in body[body.index("[check] flaky") :]


def test_the_largest_issue_fits_a_github_body(tmp_path: Path) -> None:
    for i in range(nf.OTHERS + 1):
        write_crash(tmp_path, "kql", f"{i}" * 600, b"\x01" * 700, message=f"[c] {i}" + "x" * 9_000)
    first, *others = nf.read_triage(tmp_path)
    (tmp_path / "kql" / "abc123").write_bytes(b"\x01" * 8_900)
    _, body = nf.render_issue(first, "run", others)
    assert len(body) < 65_536


def issue_body(key: str) -> str:
    return f"A crash.\n\n<!-- fuzz-signature: {key} -->\n"


def test_a_signature_an_open_issue_holds_is_not_filed_again(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    write_crash(tmp_path, "kql", "old", b"a")
    write_crash(tmp_path, "spl", "new", b"b")
    known, new = nf.read_triage(tmp_path)
    if known.target != "kql":
        known, new = new, known
    fake = FakeGh(issues=[issue_body(known.key), "no marker here"])
    args = argparse.Namespace(triage=tmp_path, file_issues=True, dry_run=False, known=False)
    assert nf.report(args, fake) == 0
    filed = [(path, payload) for path, payload in fake.posted if path.endswith("/issues")]
    assert len(filed) == 1
    payload = filed[0][1]
    assert payload["labels"] == ["area:fuzzing", "bug"]
    assert payload["title"].startswith(f"fuzz({new.target}):")
    assert f"fuzz-signature: {new.key}" in payload["body"]
    out = capsys.readouterr().out
    assert "1 new" in out and "known (#1):" in out
    # The known signature's issue (the first listed) gets a comment, not a second issue.
    comments = [(path, payload) for path, payload in fake.posted if path.endswith("/comments")]
    assert [path for path, _ in comments] == ["repos/o/r/issues/1/comments"]
    assert "Seen again in" in comments[0][1]["body"]


def test_a_dry_run_comments_on_nothing(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    write_crash(tmp_path, "kql", "old", b"a")
    (crash,) = nf.read_triage(tmp_path)
    fake = FakeGh(issues=[issue_body(crash.key)])
    args = argparse.Namespace(triage=tmp_path, file_issues=False, dry_run=True, known=True)
    assert nf.report(args, fake) == 0
    assert fake.posted == []


def test_a_huge_message_and_signature_are_capped_and_fenced(tmp_path: Path) -> None:
    message = "assertion failed: ``` input `" + "A" * 50_000 + "`"
    write_crash(tmp_path, "kql", "S" * 3_000, b"q", message=message)
    (crash,) = nf.read_triage(tmp_path)
    _, body = nf.render_issue(crash, "run")
    assert len(body) < 10_000
    assert "more characters left out" in body
    assert "A" * 3_000 not in body and "S" * 600 not in body
    assert "````" in body, "the fence outgrows the backticks in the text"


def test_known_keys_page_through_every_open_issue() -> None:
    bodies = [issue_body(f"{i:016x}") for i in range(130)]
    assert nf.known_keys(FakeGh(issues=bodies), "o/r") == {f"{i:016x}" for i in range(130)}


def test_the_label_is_created_when_github_says_it_does_not_exist(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    write_crash(tmp_path, "kql", "sig", b"a")
    fake = FakeGh(has_label=False)
    args = argparse.Namespace(triage=tmp_path, file_issues=True, dry_run=False, known=False)
    assert nf.report(args, fake) == 0
    assert [p for p, _ in fake.posted] == ["repos/o/r/labels", "repos/o/r/issues"]
    assert fake.posted[0][1]["name"] == "area:fuzzing"


def test_a_dry_run_prints_the_issues_and_files_nothing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    write_crash(tmp_path, "kql", "sig", b"hello")
    fake = FakeGh()  # no gh answer would do: a dry run never asks
    args = argparse.Namespace(triage=tmp_path, file_issues=False, dry_run=True, known=False)
    assert nf.report(args, fake) == 0
    out = capsys.readouterr().out
    assert "===== fuzz(kql): panic: boom" in out and "would file:" in out
    assert base64.b64encode(b"hello").decode() in out
    assert fake.posted == []


def test_the_command_line_runs_a_dry_run_end_to_end(tmp_path: Path) -> None:
    write_crash(tmp_path, "kql", "sig", b"hello")
    done = subprocess.run(
        [sys.executable, "-I", str(ROOT / "scripts/ci/nightly_fuzz.py"),
         "report", "--triage", str(tmp_path), "--dry-run"],
        check=True, capture_output=True, text=True,
        env={"PATH": "/usr/bin:/bin", "GITHUB_REPOSITORY": "o/r", "GITHUB_RUN_ID": "9"},
    )  # fmt: skip
    assert "===== fuzz(kql): panic: boom" in done.stdout
    assert "actions/runs/9" in done.stdout


def test_dry_run_wins_over_file_issues(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    write_crash(tmp_path, "kql", "new", b"a")
    write_crash(tmp_path, "spl", "old", b"b")
    known = next(c for c in nf.read_triage(tmp_path) if c.target == "spl")
    fake = FakeGh(issues=[issue_body(known.key)])
    args = argparse.Namespace(triage=tmp_path, file_issues=True, dry_run=True, known=False)
    assert nf.report(args, fake) == 0
    assert fake.posted == [], "no issue, label or comment"


def test_one_refused_issue_does_not_hide_the_next(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    write_crash(tmp_path, "kql", "a", b"a")
    write_crash(tmp_path, "spl", "b", b"b")

    class Refusing(FakeGh):
        def __call__(self, *argv: str, stdin: str | None = None, **kw: Any) -> str:
            if stdin and '"fuzz(kql)' in stdin:
                raise subprocess.CalledProcessError(1, argv, stderr="HTTP 422: too long")
            return super().__call__(*argv, stdin=stdin, **kw)

    fake = Refusing()
    args = argparse.Namespace(triage=tmp_path, file_issues=True, dry_run=False, known=False)
    assert nf.report(args, fake) == 1, "the job still fails, so the nightly says so"
    titles = [p["title"] for path, p in fake.posted if path.endswith("/issues")]
    assert titles == ["fuzz(spl): panic: boom"]
    assert "::error::filing fuzz(kql)" in capsys.readouterr().out


def test_a_long_location_is_capped_in_the_issue(tmp_path: Path) -> None:
    write_crash(tmp_path, "kql", "s", b"a", location="x" * 5_000 + "`")
    (crash,) = nf.read_triage(tmp_path)
    _, body = nf.render_issue(crash, "run")
    assert len(body) < 5_000 and "x" * 300 not in body


def test_a_bad_triage_file_is_skipped_and_named(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    write_crash(tmp_path, "kql", "ok", b"a")
    (tmp_path / "half.json").write_text('[{"signature": "x", "kin')
    (tmp_path / "bad-entry.json").write_text('[{"signature": "x"}]')
    assert [c.target for c in nf.read_triage(tmp_path)] == ["kql"]
    out = capsys.readouterr().out
    assert "half.json: not JSON" in out and "bad-entry.json: an entry without" in out


def report_args(triage: Path) -> argparse.Namespace:
    return argparse.Namespace(triage=triage, file_issues=True, dry_run=False, known=False)


@pytest.mark.parametrize("broken", ['[{"signature": "x", "kin', "", '{"not": "a list"}'])
def test_an_unreadable_triage_files_the_other_crashes_and_fails(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, broken: str
) -> None:
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    write_crash(tmp_path, "kql", "ok", b"a")
    (tmp_path / "spl.json").write_text(broken)
    gh = FakeGh()
    assert nf.report(report_args(tmp_path), gh) == 1
    assert [path.rsplit("/", 1)[1] for path, _ in gh.posted] == ["issues"]


def test_a_missing_triage_folder_fails_and_one_without_crashes_passes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    assert nf.report(report_args(tmp_path / "gone"), FakeGh()) == 1
    assert "no triage folder, though the shards ran" in capsys.readouterr().out
    assert nf.shard(shard_args(tmp_path), FakeCall({})) == 0
    triage = tmp_path / "work" / "triage"
    assert [p.name for p in triage.iterdir()] == ["s-1.ran"]
    assert nf.report(report_args(triage), FakeGh()) == 0


def test_the_report_job_makes_no_triage_folder_of_its_own() -> None:
    """`mkdir -p fuzz-triage` there would hide a night whose triage was lost."""
    workflow = (ROOT / ".github/workflows/engine-fuzz.yml").read_text(encoding="utf-8")
    assert "mkdir -p fuzz-triage" not in workflow


def test_the_marker_counts_only_on_the_bodys_last_line() -> None:
    key = "0123456789abcdef"
    marker = f"<!-- fuzz-signature: {key} -->"
    assert nf.marker_of(f"text\n\n{marker}\n") == key
    assert nf.marker_of(f"```\n{marker}\n```\nmore text\n") is None, "inside a message"
    assert nf.marker_of("") is None


def test_a_shards_time_box_grows_with_a_longer_run() -> None:
    assert nf.timeout_minutes({"targets": ["a", "b"], "minutes": 30.0}) == 120
    assert nf.timeout_minutes({"targets": ["a"], "minutes": 180.0}) == 240


# --- Throughput (#2890) ----------------------------------------------------------


def stats_file(folder: Path, target: str, **over: Any) -> None:
    figures: dict[str, Any] = {
        "target": target, "class_": "deep", "executions": 3_600_000, "seconds": 1800.0,
        "edges": 900, "corpus": 40, "minutes": 30, "floor_inputs": 1_000_000,
    }  # fmt: skip
    figures.update(over)
    folder.mkdir(parents=True, exist_ok=True)
    (folder / f"{target}.json").write_text(json.dumps(figures))


def test_the_config_has_a_floor_for_every_target() -> None:
    floors = nf.read_floors(CONFIG)
    _, class_of = nf.read_classes(CONFIG)
    assert set(floors) == set(class_of)
    classes, _ = nf.read_classes(CONFIG)
    # A target's floor is its own or its class's, and never above what the class asks.
    for target, name in class_of.items():
        assert 0 < floors[target] <= classes[name].floor_inputs  # type: ignore[operator]
    # The slow ones carry their own, below the class's: kql runs 80 inputs a second.
    assert floors["kql"] < classes["deep"].floor_inputs  # type: ignore[operator]
    assert floors["spl"] == classes["deep"].floor_inputs


def test_a_target_may_override_its_classs_floor(tmp_path: Path) -> None:
    config = tmp_path / "fuzz.toml"
    config.write_text(
        "[class.a]\ncores = 1\nminutes = 1\nfloor_inputs = 100\n"
        '[target]\nx = { class = "a" }\ny = { class = "a", floor_inputs = 7 }\n'
    )
    assert nf.read_floors(config) == {"x": 100, "y": 7}


def test_the_plan_carries_each_targets_floor_to_its_shard() -> None:
    classes, class_of = nf.read_classes(CONFIG)
    floors = nf.read_floors(CONFIG)
    shards = nf.plan_shards(classes, class_of, ["kql", "tide"], None, floors)
    assert {t: f for s in shards for t, f in s["floors"].items()} == {
        "kql": floors["kql"], "tide": floors["tide"],
    }  # fmt: skip


def test_a_shard_keeps_each_runs_figures_with_its_floor_and_time(tmp_path: Path) -> None:
    class Call(FakeCall):
        def __call__(self, argv: Sequence[str], stdout_path: Path | None = None) -> int:
            if argv[3] == "run" and argv[4] == "kql":
                out = Path(argv[argv.index("--out") + 1])
                (out / "stats").mkdir(parents=True)
                (out / "stats" / "summary.json").write_text(
                    json.dumps({"executions": 10, "seconds": 2.0, "edges": 5, "corpus": 3})
                )
            return super().__call__(argv, stdout_path)

    args = shard_args(tmp_path)
    shards = json.loads((args.plan / "shards.json").read_text())
    shards[0]["floors"] = {"kql": 99}
    shards[0]["class_minutes"] = 30.0
    shards[0]["minutes"] = 1.0
    (args.plan / "shards.json").write_text(json.dumps(shards))
    nf.shard(args, Call({}))
    kept = json.loads((tmp_path / "work/stats/kql.json").read_text())
    assert kept["executions"] == 10 and kept["floor_inputs"] == 99
    assert (
        kept["target"] == "kql" and kept["minutes"] == 30.0
    )  # the class's time, not the manual run's
    assert not (tmp_path / "work/stats/tide.json").exists()  # no summary: no figures


def test_inputs_a_second_is_judged_against_the_floor_over_the_classs_time(tmp_path: Path) -> None:
    stats_file(tmp_path, "fast")  # 2,000/s against 1,000,000 / 1800 = 556/s
    stats_file(tmp_path, "datadog", executions=121 * 1800)  # 121/s
    stats_file(tmp_path, "nofloor", floor_inputs=None, executions=1)
    rows = {row.target: row for row in nf.read_throughput(tmp_path)}
    assert rows["fast"].per_second == pytest.approx(2000)
    assert not rows["fast"].too_slow
    assert rows["datadog"].too_slow
    assert rows["nofloor"].floor_per_second is None and not rows["nofloor"].too_slow


def test_a_plateau_that_cut_the_run_short_is_not_slow_by_its_input_count(tmp_path: Path) -> None:
    stats_file(tmp_path, "early", executions=2_000_000, seconds=300.0)  # 6,667/s, 5 min of 30
    assert not nf.read_throughput(tmp_path)[0].too_slow


def test_the_summary_lists_the_slow_targets_and_those_without_figures(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    stats = tmp_path / "stats"
    stats_file(stats, "datadog", executions=121 * 1800)
    stats_file(stats, "kql")
    plan = tmp_path / "plan"
    plan.mkdir()
    (plan / "shards.json").write_text(json.dumps([{"targets": ["datadog", "kql", "gone"]}]))
    assert nf.throughput(argparse.Namespace(stats=stats, plan=plan)) == 1  # "gone"
    text = summary.read_text()
    assert "| datadog | deep | 217,800 | - | 1,800 | 121 | 556 | 900 | 40 | too slow |" in text
    assert "| kql | deep | 3,600,000 | - | 1,800 | 2,000 | 556 | 900 | 40 | ok |" in text
    assert "**Too slow (1):** datadog" in text and "the run did not finish?):** gone" in text
    out = capsys.readouterr().out
    assert "::warning title=Fuzz target too slow::datadog ran 121 inputs a second" in out
    assert out.count("::warning") == 1  # datadog too slow
    assert "::error title=Fuzz target not fuzzed::gone left no figures" in out


def test_no_stats_at_all_fails(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    assert nf.throughput(argparse.Namespace(stats=tmp_path / "none", plan=None)) == 1
    assert "no figures from any target" in capsys.readouterr().out


@pytest.mark.parametrize(
    "figures", [{"fuzz_seconds": 0.0, "fuzz_executions": 0}, {"seconds": 0.0, "executions": 0}]
)
def test_a_target_that_fuzzed_for_0_seconds_fails(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], figures: dict[str, float]
) -> None:
    stats = tmp_path / "stats"
    stats_file(stats, "kql")
    stats_file(stats, "cli", **figures)
    plan = tmp_path / "plan"
    plan.mkdir()
    (plan / "shards.json").write_text(json.dumps([{"targets": ["cli", "kql"]}]))
    assert nf.throughput(argparse.Namespace(stats=stats, plan=plan)) == 1
    out = capsys.readouterr().out
    assert "::error title=Fuzz target not fuzzed::cli fuzzed for 0 seconds" in out
    # One that crashed while loading has its crash filed: not a second failure.
    stats_file(stats, "cli", ended="restarts", **figures)
    assert nf.throughput(argparse.Namespace(stats=stats, plan=plan)) == 0
    assert "not fuzzed::kql" not in out


def test_a_slow_target_alone_only_warns(tmp_path: Path) -> None:
    stats = tmp_path / "stats"
    stats_file(stats, "datadog", executions=121 * 1800)
    plan = tmp_path / "plan"
    plan.mkdir()
    (plan / "shards.json").write_text(json.dumps([{"targets": ["datadog"]}]))
    assert nf.throughput(argparse.Namespace(stats=stats, plan=plan)) == 0


def test_a_short_manual_run_is_judged_against_the_classs_time_not_its_own(tmp_path: Path) -> None:
    stats_file(tmp_path, "kql", executions=100_000, seconds=60.0, minutes=30)  # 1,667/s vs 556/s
    assert not nf.read_throughput(tmp_path)[0].too_slow


def test_a_malformed_or_key_less_figures_file_is_a_warning_and_a_row_never_a_failure(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    stats = tmp_path / "stats"
    stats_file(stats, "kql")
    (stats / "broken.json").write_text("{not json")
    (stats / "nokeys.json").write_text(json.dumps({"target": "spl"}))
    (stats / "list.json").write_text("[1, 2]")
    assert nf.throughput(argparse.Namespace(stats=stats, plan=None)) == 0
    text = summary.read_text()
    assert "| kql | deep |" in text and "**Unreadable figures:**" in text
    for name in ("broken.json", "nokeys.json", "list.json"):
        assert f"- {name}:" in text
    out = capsys.readouterr().out
    assert out.count("::warning title=Unreadable fuzz figures::") == 3


def test_a_planned_target_without_readable_figures_fails_and_is_named(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    stats = tmp_path / "stats"
    stats_file(stats, "kql")
    (stats / "spl.json").write_text("{not json")
    plan = tmp_path / "plan"
    plan.mkdir()
    (plan / "shards.json").write_text(json.dumps([{"targets": ["kql", "spl", "ghost"]}]))
    assert nf.throughput(argparse.Namespace(stats=stats, plan=plan)) == 1
    out = capsys.readouterr().out
    assert "::error title=Fuzz target not fuzzed::ghost left no figures" in out
    assert "::error title=Fuzz target not fuzzed::spl left no figures" in out
    assert "::warning title=Unreadable fuzz figures::spl.json" in out


def test_a_malformed_plan_is_reported_and_the_table_still_comes(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    stats = tmp_path / "stats"
    stats_file(stats, "kql")
    plan = tmp_path / "plan"
    plan.mkdir()
    (plan / "shards.json").write_text("nope")
    assert nf.throughput(argparse.Namespace(stats=stats, plan=plan)) == 1
    out = capsys.readouterr().out
    assert "| kql | deep |" in out and "Unreadable fuzz figures::the plan" in out
    assert "the plan names no target that can be read" in out


def test_a_row_without_a_floor_says_so_and_a_met_floor_says_ok(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    stats = tmp_path / "stats"
    stats_file(stats, "free", floor_inputs=None)
    stats_file(stats, "fast")
    assert nf.throughput(argparse.Namespace(stats=stats, plan=None)) == 0
    out = capsys.readouterr().out
    assert "| free | deep | 3,600,000 | - | 1,800 | 2,000 | - | 900 | 40 | no floor |" in out
    assert "| fast | deep | 3,600,000 | - | 1,800 | 2,000 | 556 | 900 | 40 | ok |" in out


def test_a_manual_minutes_override_keeps_the_classs_own_minutes_for_the_floor() -> None:
    classes, class_of = nf.read_classes(CONFIG)
    shards = nf.plan_shards(classes, class_of, ["kql"], 2.0, nf.read_floors(CONFIG))
    assert shards[0]["minutes"] == 2.0 and shards[0]["class_minutes"] == 30.0


def test_a_slow_start_is_not_a_slow_target(tmp_path: Path) -> None:
    """A large corpus to load takes most of the run: judged on the whole run, 300,000 inputs in
    900 s is 333/s, under the floor of 556/s; judged on the fuzzing, 2,000/s."""
    stats_file(tmp_path, "slowstart", executions=300_000, seconds=900.0,
               fuzz_executions=1_200_000, fuzz_seconds=600.0)  # fmt: skip
    stats_file(tmp_path, "oldfigures", executions=300_000, seconds=900.0)  # no fuzz_* keys
    rows = {row.target: row for row in nf.read_throughput(tmp_path)}
    assert rows["slowstart"].per_second == pytest.approx(2000)
    assert not rows["slowstart"].too_slow
    assert rows["oldfigures"].too_slow  # without the split, the whole run counts


def test_a_run_that_fuzzed_for_no_time_is_slow_not_a_division_by_zero(tmp_path: Path) -> None:
    stats_file(tmp_path, "stuck", fuzz_executions=0, fuzz_seconds=0.0)
    assert nf.read_throughput(tmp_path)[0].too_slow


def test_the_table_shows_the_fuzzing_time_beside_the_wall_time(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    stats_file(tmp_path, "kql", seconds=264.0, fuzz_executions=60_000, fuzz_seconds=60.0)
    assert nf.throughput(argparse.Namespace(stats=tmp_path, plan=None)) == 0
    assert "| kql | deep | 3,600,000 | 60 | 264 | 1,000 | 556 | 900 | 40 | ok |" in (
        capsys.readouterr().out
    )


def test_a_run_that_mostly_loaded_is_not_reported_plain_ok(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    common: dict[str, Any] = {"run_minutes": 30, "fuzz_executions": 3_600_000}
    stats_file(tmp_path, "loaded", fuzz_seconds=600.0, ended="time", **common)  # 10 of 30 min
    stats_file(tmp_path, "plateaued", fuzz_seconds=600.0, ended="plateau", **common)
    stats_file(tmp_path, "full", fuzz_seconds=1700.0, ended="time", **common)
    stats_file(tmp_path, "oldrun", fuzz_seconds=600.0)  # no run_minutes: not judged
    rows = {row.target: row for row in nf.read_throughput(tmp_path)}
    assert rows["loaded"].mostly_loading
    assert not rows["plateaued"].mostly_loading  # the plateau ended it on purpose
    assert not rows["full"].mostly_loading
    assert not rows["oldrun"].mostly_loading
    assert nf.throughput(argparse.Namespace(stats=tmp_path, plan=None)) == 0
    out = capsys.readouterr().out
    assert "| ok, mostly loading |" in out
    assert out.count("::warning title=Fuzz run mostly loading::") == 1
    assert "mostly loading::loaded fuzzed 600 s of 1,800 s" in out


def test_a_shard_records_the_budget_the_run_was_given(tmp_path: Path) -> None:
    class Call(FakeCall):
        def __call__(self, argv: Sequence[str], stdout_path: Path | None = None) -> int:
            if argv[3] == "run" and argv[4] == "kql":
                out = Path(argv[argv.index("--out") + 1])
                (out / "stats").mkdir(parents=True)
                (out / "stats" / "summary.json").write_text(json.dumps({"executions": 1}))
            return super().__call__(argv, stdout_path)

    args = shard_args(tmp_path)
    shards = json.loads((args.plan / "shards.json").read_text())
    shards[0]["minutes"] = 2.0
    (args.plan / "shards.json").write_text(json.dumps(shards))
    nf.shard(args, Call({}))
    assert json.loads((tmp_path / "work/stats/kql.json").read_text())["run_minutes"] == 2.0


# --- Reach over the merged corpus ----------------------------------------------


def write_target_map(folder: Path, target: str, files: dict[str, list[list[int]]]) -> None:
    folder.mkdir(parents=True, exist_ok=True)
    (folder / f"{target}.json").write_text(
        json.dumps({"version": 1, "target": target, "files": files}), encoding="utf-8"
    )


class FakeReachCall:
    """`cargo xtask coverage fuzz|gate`: the replay writes `reach.json`, the gate prints a table."""

    def __init__(self, out: Path, gate_code: int = 0, replay_code: int = 0):
        self.out, self.gate_code, self.replay_code = out, gate_code, replay_code
        self.calls: list[list[str]] = []

    def __call__(self, argv: Sequence[str], stdout_path: Path | None = None) -> int:
        self.calls.append(list(argv))
        if argv[3] == "fuzz":
            if self.replay_code == 0:
                (self.out / "reach.json").write_text('{"version":1,"crates":{}}')
                write_target_map(
                    self.out / "reach-by-target",
                    "kql",
                    {"crates/opentide-kql/src/lib.rs": [[1, 3], [7, 7]]},
                )
            return self.replay_code
        assert stdout_path is not None
        stdout_path.write_text("## Fuzz reach per crate\n\n| Crate |\n")
        return self.gate_code


def reach_args(tmp_path: Path, previous: Path | None = None, dry_run: bool = False) -> Any:
    return argparse.Namespace(
        corpus=tmp_path / "corpus", previous=previous, out=tmp_path / "reach", dry_run=dry_run
    )


def test_the_reach_commands_gate_the_replays_reach_json_against_the_previous(
    tmp_path: Path,
) -> None:
    commands = nf.reach_commands(tmp_path / "c", tmp_path / "o", tmp_path / "p" / "reach.json")
    assert commands["replay"] == [
        "cargo", "xtask", "coverage", "fuzz", "--corpus", str(tmp_path / "c"),
        "--out", str(tmp_path / "o"),
    ]  # fmt: skip
    assert commands["gate"] == [
        "cargo", "xtask", "coverage", "gate", "--fuzz", str(tmp_path / "o" / "reach.json"),
        "--previous", str(tmp_path / "p" / "reach.json"),
    ]  # fmt: skip
    assert "--previous" not in nf.reach_commands(tmp_path / "c", tmp_path / "o", None)["gate"]


def test_a_target_summary_counts_files_lines_and_crates(tmp_path: Path) -> None:
    write_target_map(
        tmp_path, "kql",
        {
            "crates/opentide-kql/src/a.rs": [[1, 3], [7, 7]],
            "crates/opentide-parse/src/b.rs": [[5, 5]],
        },
    )  # fmt: skip
    write_target_map(tmp_path, "tide", {})
    (tmp_path / "broken.json").write_text("{not json")
    text = nf.target_summary(tmp_path)
    assert "| kql | 2 | 5 | 2 (opentide-kql, opentide-parse) |" in text
    assert "| tide | 0 | 0 | 0 () |" in text
    assert "2 targets" in text, "the unreadable map is skipped, not counted"
    assert "No target map" in nf.target_summary(tmp_path / "none")


def test_the_reach_passes_the_previous_night_and_summarises(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    previous = tmp_path / "previous"
    previous.mkdir()
    (previous / "reach.json").write_text("{}")
    call = FakeReachCall(tmp_path / "reach")
    assert nf.reach(reach_args(tmp_path, previous), call) == 0
    assert [c[3] for c in call.calls] == ["fuzz", "gate"]
    assert call.calls[1][-2:] == ["--previous", str(previous / "reach.json")]
    text = summary.read_text(encoding="utf-8")
    assert "Fuzz reach per crate" in text and "| kql | 1 | 4 |" in text


def test_the_first_night_gates_the_floors_alone(tmp_path: Path) -> None:
    call = FakeReachCall(tmp_path / "reach")
    # No folder, and a folder of an artifact that held no reach.json, are the same.
    (tmp_path / "empty").mkdir()
    for previous in (None, tmp_path / "none", tmp_path / "empty"):
        call.calls.clear()
        assert nf.reach(reach_args(tmp_path, previous), call) == 0
        assert "--previous" not in call.calls[1]


def test_a_gate_that_fails_fails_the_job_after_the_summary(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    call = FakeReachCall(tmp_path / "reach", gate_code=1)
    assert nf.reach(reach_args(tmp_path), call) == 1
    assert "Fuzz reach per target" in summary.read_text(encoding="utf-8")
    assert "::error::fuzz reach fell below" in capsys.readouterr().out


def test_a_replay_that_wrote_nothing_is_not_gated(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    call = FakeReachCall(tmp_path / "reach", replay_code=101)
    assert nf.reach(reach_args(tmp_path), call) == 1
    assert [c[3] for c in call.calls] == ["fuzz"], "no gate over a missing reach.json"
    assert "::error::coverage fuzz exited 101" in capsys.readouterr().out


def test_the_reach_dry_run_prints_the_commands_and_runs_none(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    call = FakeReachCall(tmp_path / "reach")
    assert nf.reach(reach_args(tmp_path, dry_run=True), call) == 0
    assert call.calls == []
    out = capsys.readouterr().out
    assert "replay: cargo xtask coverage fuzz --corpus" in out and "gate: cargo xtask" in out


def test_the_command_line_runs_a_reach_dry_run(tmp_path: Path) -> None:
    done = subprocess.run(
        [sys.executable, str(ROOT / "scripts/ci/nightly_fuzz.py"), "reach",
         "--corpus", str(tmp_path), "--dry-run"],
        check=False, capture_output=True, text=True,
    )  # fmt: skip
    assert done.returncode == 0, done.stderr
    assert "coverage gate --fuzz " in done.stdout and "fuzz-reach/reach.json" in done.stdout


def test_the_reach_commands_name_absolute_paths(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The replay runs from the harness crate's folder, where `fuzz-corpus` is not."""
    monkeypatch.chdir(tmp_path)
    (tmp_path / "prev").mkdir()
    (tmp_path / "prev" / "reach.json").write_text("{}")
    call = FakeReachCall(tmp_path / "out")
    args = argparse.Namespace(
        corpus=Path("corpus"), previous=Path("prev"), out=Path("out"), dry_run=False
    )
    assert nf.reach(args, call) == 0
    replay, gate = call.calls
    assert replay[replay.index("--corpus") + 1] == str(tmp_path / "corpus")
    assert replay[replay.index("--out") + 1] == str(tmp_path / "out")
    assert all(Path(a).is_absolute() for a in gate[5:] if a != "--previous")


def test_a_built_xtask_replaces_cargo_xtask_when_the_variable_names_one(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """#2978: `cargo xtask` compiles xtask again before every command of a shard."""
    monkeypatch.delenv(nf.XTASK_BINARY_VAR, raising=False)
    assert nf.xtask("run", "kql") == ["cargo", "xtask", "fuzz", "run", "kql"]
    monkeypatch.setenv(nf.XTASK_BINARY_VAR, "/w/target/debug/xtask")
    assert nf.xtask("run", "kql") == ["/w/target/debug/xtask", "fuzz", "run", "kql"]
    monkeypatch.setenv(nf.XTASK_BINARY_VAR, "")
    assert nf.xtask("cmin") == ["cargo", "xtask", "fuzz", "cmin"], "an empty value is unset"
    monkeypatch.setenv(nf.XTASK_BINARY_VAR, "/w/xtask")
    for name in ("run", "cmin", "triage"):
        assert nf.shard_commands(SHARD, "kql", Path("/work"), None)[name][:2] == [
            "/w/xtask",
            "fuzz",
        ]
