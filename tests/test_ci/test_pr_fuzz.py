"""scripts/ci/pr_fuzz.py: what a crash of the pull request's fuzzing means (#2766).

The selection moved to `cargo xtask fuzz select` (`xtask/src/fuzz/select.rs`, #2977), which holds
its own tests. `gh` is a fake here: nothing is read or filed.
"""

from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
_SPEC = importlib.util.spec_from_file_location("pr_fuzz", ROOT / "scripts" / "ci" / "pr_fuzz.py")
assert _SPEC is not None and _SPEC.loader is not None
pf: ModuleType = importlib.util.module_from_spec(_SPEC)
sys.modules.setdefault("pr_fuzz", pf)
_SPEC.loader.exec_module(pf)


# --- What a crash means -------------------------------------------------------------------------


def crash(target: str = "kql", message: str = "boom at x", signature: str = "sig-a") -> Any:
    return pf.nightly.Crash(
        signature, "panic", target, message, "a.rs:1:2", True, Path(f"{target}-{signature}")
    )


def test_a_crash_that_is_new_fails_and_one_that_is_known_does_not() -> None:
    classes = {("jsonc", "jsonc_missing_comma")}
    new = crash("kql", "index out of bounds")
    issue = crash("spl", "x", "sig-b")
    known_class = crash("jsonc", "oracle: jsonc_missing_comma accepted", "sig-c")
    same_code_other_target = crash("kql", "jsonc_missing_comma", "sig-d")
    fresh, known = pf.classify_crashes(
        [new, issue, known_class, same_code_other_target], classes, {issue.key: 2841}
    )
    assert fresh == [new, same_code_other_target]
    assert [(c.target, why) for c, why in known] == [
        ("spl", "open issue #2841"),
        ("jsonc", "known class `jsonc_missing_comma`"),
    ]


def write_triage(folder: Path, crashes: list[Any]) -> None:
    folder.mkdir(parents=True)
    for c in crashes:
        entry = {
            "signature": c.signature, "kind": c.kind, "target": c.target,
            "message": c.message, "location": c.location, "minimised": f"x/{c.minimised.name}",
            "reproduces": True,
        }  # fmt: skip
        (folder / f"{c.target}.json").write_text(json.dumps([entry]), encoding="utf-8")


class Args:
    def __init__(self, triage: Path, known: Path, baseline: Path | None = None) -> None:
        self.triage, self.known, self.baseline = triage, known, baseline


def test_classify_exits_one_for_a_new_crash_and_reads_the_open_issues(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    known = tmp_path / "known.toml"
    known.write_text('[[class]]\ntarget = "jsonc"\ncode = "jc"\nissue = 1\nreason = "r"\n')
    triage = tmp_path / "triage"
    seen = crash("spl", "x", "sig-b")
    write_triage(triage, [crash("kql"), seen])
    calls: list[tuple[str, ...]] = []

    def gh(*argv: str, **_: Any) -> str:
        calls.append(argv)
        return json.dumps({"number": 7, "body": f"<!-- fuzz-signature: {seen.key} -->"})

    assert pf.classify_command(Args(triage, known), gh) == 1
    assert len(calls) == 1 and calls[0][0] == "api"  # read only
    only_known = tmp_path / "triage2"
    write_triage(only_known, [seen])
    assert pf.classify_command(Args(only_known, known), gh) == 0


def test_classify_with_no_crash_reads_nothing_and_passes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    (tmp_path / "triage").mkdir()

    def gh(*argv: str, **_: Any) -> str:
        raise AssertionError("no crash: no request")

    assert (
        pf.classify_command(Args(tmp_path / "triage", ROOT / "crates/opentide-fuzz/known.toml"), gh)
        == 0
    )


def test_issues_that_cannot_be_read_never_make_a_crash_known(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    triage = tmp_path / "triage"
    write_triage(triage, [crash()])

    def gh(*argv: str, **_: Any) -> str:
        raise subprocess.CalledProcessError(1, "gh", stderr="403")

    code = pf.classify_command(Args(triage, ROOT / "crates/opentide-fuzz/known.toml"), gh)
    assert code == 1


def test_known_classes_are_the_target_and_code_of_each_class_row(tmp_path: Path) -> None:
    known = tmp_path / "known.toml"
    known.write_text(
        '[[class]]\ntarget = "jsonc"\ncode = "jc"\nissue = 1\nreason = "r"\n'
        '[[class]]\ntarget = "kql"\ncode = "kc"\nissue = 2\nreason = "r"\n',
        encoding="utf-8",
    )
    assert pf.known_classes(known) == {("jsonc", "jc"), ("kql", "kc")}
    # The real file parses, whatever it holds tonight.
    real = pf.known_classes(ROOT / "crates" / "opentide-fuzz" / "known.toml")
    assert all(isinstance(t, str) and isinstance(c, str) for t, c in real)


@pytest.mark.parametrize("kind", ["timeout", "out-of-memory"])
def test_a_timeout_or_an_out_of_memory_is_a_warning_and_does_not_fail(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], kind: str
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    slow = pf.nightly.Crash(
        "sig-t", kind, "mcp_protocol", "a run took too long", None, True, Path("t")
    )
    write_triage(tmp_path / "triage", [slow])

    def gh(*argv: str, **_: Any) -> str:
        return ""

    code = pf.classify_command(
        Args(tmp_path / "triage", ROOT / "crates/opentide-fuzz/known.toml"), gh
    )
    assert code == 0
    assert f"::warning::fuzz target mcp_protocol: {kind}" in capsys.readouterr().out
    assert "does not fail the PR tier" in summary.read_text(encoding="utf-8")


def test_a_panic_still_fails_beside_a_timeout(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    slow = pf.nightly.Crash("sig-t", "timeout", "spl", "slow", None, True, Path("t"))
    bad = pf.nightly.Crash(
        "sig-p", "panic", "kql", "index out of bounds", "a.rs:1:1", True, Path("p")
    )
    write_triage(tmp_path / "triage", [slow, bad])

    def gh(*argv: str, **_: Any) -> str:
        return ""

    code = pf.classify_command(
        Args(tmp_path / "triage", ROOT / "crates/opentide-fuzz/known.toml"), gh
    )
    assert code == 1


def test_the_corpus_run_is_read_from_the_base_branch_and_empty_when_unreadable(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("GITHUB_REPOSITORY", raising=False)
    monkeypatch.delenv("GH_TOKEN", raising=False)
    assert pf.nightly_corpus_run() == ""  # no repository or token: the seeds alone
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GH_TOKEN", "t")
    monkeypatch.setenv("BASE_BRANCH", "main")
    seen: list[tuple[str, str]] = []

    def corpus(run_gh: Any, repo: str, branch: str, artifact: str) -> str:
        seen.append((repo, branch))
        return "123"

    monkeypatch.setattr(pf.nightly, "corpus_run", corpus)
    assert pf.nightly_corpus_run() == "123"
    assert seen == [("o/r", "main")]

    def broken(run_gh: Any, repo: str, branch: str, artifact: str) -> str:
        raise subprocess.CalledProcessError(1, "gh")

    monkeypatch.setattr(pf.nightly, "corpus_run", broken)
    assert pf.nightly_corpus_run() == ""


def test_the_corpus_run_command_sets_the_step_output(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    out = tmp_path / "out"
    monkeypatch.setenv("GITHUB_OUTPUT", str(out))
    monkeypatch.setattr(pf, "nightly_corpus_run", lambda artifact="corpus": f"{artifact}-77")
    assert pf.main(["corpus-run"]) == 0
    assert (
        out.read_text(encoding="utf-8")
        == f"corpus-run=corpus-77\nengine-run={pf.ENGINE_ARTIFACT}-77\n"
    )


# --- A crash the base branch's engine has too (#2976) --------------------------------------------


@pytest.mark.parametrize(
    ("returncode", "signature", "verdict"),
    [
        (0, False, pf.PASSES),  # the input passes
        (2, False, pf.UNUSABLE),  # unknown target, unreadable input: nothing was run
        (55, False, pf.CRASHES),  # a panic's exit status, no signature file
        (134, False, pf.CRASHES),  # an abort
        (-11, False, pf.CRASHES),  # a signal
        (1, False, pf.CRASHES),
        (55, True, pf.CRASHES),
        (2, True, pf.CRASHES),  # a signature is a failure whatever the status
    ],
)
def test_a_probe_run_is_read_as_crashes_passes_or_unusable(
    returncode: int, signature: bool, verdict: str
) -> None:
    assert pf.replay_verdict(returncode, signature) == verdict


def test_a_crash_the_base_engine_has_is_inherited_one_it_lacks_is_introduced() -> None:
    both, mine, broken = crash("kql", "a", "s1"), crash("spl", "b", "s2"), crash("core", "c", "s3")
    verdicts = {
        both.target: (pf.CRASHES, "panic: a"),
        mine.target: (pf.PASSES, "the input passes"),
        broken.target: (pf.UNUSABLE, "unknown target core"),
    }
    introduced, inherited, unchecked = pf.split_by_baseline(
        [both, mine, broken], lambda c: verdicts[c.target]
    )
    assert introduced == [mine, broken], "nothing is excused without a proof"
    assert inherited == [(both, "panic: a")]
    assert unchecked == [(broken, "unknown target core")]


def test_no_new_crash_replays_nothing() -> None:
    def replay(_: Any) -> tuple[str, str]:
        raise AssertionError("nothing to replay")

    assert pf.split_by_baseline([], replay) == ([], [], [])


def fake_engine(tmp_path: Path, body: str) -> Path:
    """A stand-in for the engine: `probe <target> <input> --sidecar <file>` runs `body`."""
    binary = tmp_path / "engine"
    binary.write_text("#!/bin/sh\n" + body, encoding="utf-8")
    binary.chmod(0o755)
    return binary


def with_input(tmp_path: Path, c: Any) -> Any:
    c.minimised.parent.mkdir(parents=True, exist_ok=True)
    c.minimised.write_bytes(b"x")
    return c


def an_input(tmp_path: Path) -> Any:
    c = pf.nightly.Crash("s", "panic", "kql", "m", None, True, tmp_path / "in")
    return with_input(tmp_path, c)


def test_replaying_runs_the_engine_with_the_target_the_input_and_a_sidecar(
    tmp_path: Path,
) -> None:
    seen = tmp_path / "args"
    engine = fake_engine(tmp_path, f'echo "$@" > {seen}\nexit 0\n')
    assert pf.replay_on_baseline(engine, an_input(tmp_path)) == (pf.PASSES, "the input passes")
    words = seen.read_text(encoding="utf-8").split()
    assert words[:3] == ["probe", "kql", str(tmp_path / "in")] and words[3] == "--sidecar"


def test_replaying_reads_the_signature_the_engine_wrote(tmp_path: Path) -> None:
    engine = fake_engine(
        tmp_path,
        'printf \'{"kind":"panic","message":"index out of bounds"}\' > "$5"\nexit 55\n',
    )
    assert pf.replay_on_baseline(engine, an_input(tmp_path)) == (
        pf.CRASHES,
        "panic: index out of bounds",
    )


def test_replaying_a_status_with_no_signature_is_a_crash_with_the_status(tmp_path: Path) -> None:
    engine = fake_engine(tmp_path, "exit 134\n")
    assert pf.replay_on_baseline(engine, an_input(tmp_path)) == (pf.CRASHES, "exit status 134")


def test_replaying_an_engine_that_cannot_run_the_input_is_unusable(tmp_path: Path) -> None:
    engine = fake_engine(tmp_path, 'echo "unknown target kql" >&2\nexit 2\n')
    c = an_input(tmp_path)
    assert pf.replay_on_baseline(engine, c) == (pf.UNUSABLE, "unknown target kql")
    # A missing input and a missing engine prove nothing either.
    gone = pf.nightly.Crash("s", "panic", "kql", "m", None, True, tmp_path / "absent")
    assert pf.replay_on_baseline(engine, gone) == (pf.UNUSABLE, "no input at absent")
    verdict, why = pf.replay_on_baseline(tmp_path / "no-engine", c)
    assert verdict == pf.UNUSABLE and why.startswith("the engine did not start")


def test_a_replay_that_never_ends_is_a_crash_of_the_base_engine(tmp_path: Path) -> None:
    engine = fake_engine(tmp_path, "sleep 30\n")
    assert pf.replay_on_baseline(engine, an_input(tmp_path), seconds=0.2) == (
        pf.CRASHES,
        "no end after 0.2 s",
    )


def classify_with_engine(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, engine: Path | None, summary: Path
) -> int:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    bad = pf.nightly.Crash("sig-p", "panic", "kql", "oob", "a.rs:1:1", True, Path("p"))
    triage = tmp_path / "triage"
    if not triage.exists():
        write_triage(triage, [bad])
    (triage / "kql").mkdir(exist_ok=True)
    (triage / "kql" / "p").write_bytes(b"x")
    return pf.classify_command(
        Args(triage, ROOT / "crates/opentide-fuzz/known.toml", engine), lambda *a, **k: ""
    )


def test_classify_does_not_fail_on_a_crash_the_base_engine_has(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    summary = tmp_path / "summary.md"
    engine = fake_engine(tmp_path, 'printf \'{"kind":"panic","message":"oob"}\' > "$5"\nexit 55\n')
    assert classify_with_engine(tmp_path, monkeypatch, engine, summary) == 0
    assert "the base branch's engine crashes on this input too" in capsys.readouterr().out
    text = summary.read_text(encoding="utf-8")
    assert "0 new, 0 known, 1 already on the base branch" in text and "reported, not failed" in text


def test_classify_fails_on_a_crash_the_base_engine_lacks(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    engine = fake_engine(tmp_path, "exit 0\n")
    assert classify_with_engine(tmp_path, monkeypatch, engine, tmp_path / "s.md") == 1
    assert "::error::fuzz target kql crashed" in capsys.readouterr().out


def test_classify_fails_with_no_engine_to_replay_on(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    assert classify_with_engine(tmp_path, monkeypatch, None, tmp_path / "s.md") == 1
    assert "no nightly engine" in capsys.readouterr().out
    # An engine named but not downloaded (an expired artifact) is the same.
    assert classify_with_engine(tmp_path, monkeypatch, tmp_path / "missing", tmp_path / "s.md") == 1


def test_classify_names_a_replay_that_could_not_run(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    summary = tmp_path / "summary.md"
    engine = fake_engine(tmp_path, 'echo "unknown target kql" >&2\nexit 2\n')
    assert classify_with_engine(tmp_path, monkeypatch, engine, summary) == 1
    assert "not replayed on the base branch's engine (`kql`): unknown target kql" in (
        summary.read_text(encoding="utf-8")
    )


def test_a_timeout_is_never_replayed(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    slow = pf.nightly.Crash("sig-t", "timeout", "spl", "slow", None, True, Path("t"))
    write_triage(tmp_path / "triage", [slow])
    marker = tmp_path / "ran"
    engine = fake_engine(tmp_path, f"touch {marker}\n")
    code = pf.classify_command(
        Args(tmp_path / "triage", ROOT / "crates/opentide-fuzz/known.toml", engine),
        lambda *a, **k: "",
    )
    assert code == 0 and not marker.exists()


def test_the_selection_names_the_run_of_the_nightly_engine(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    asked: list[str] = []

    def corpus_run(_gh: Any, _repo: str, branch: str, artifact: str = "fuzz-corpus") -> str:
        asked.append(f"{branch}:{artifact}")
        return {"fuzz-corpus": "11", "fuzz-engine": "12"}[artifact]

    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GH_TOKEN", "t")
    monkeypatch.setenv("BASE_BRANCH", "development")
    monkeypatch.setattr(pf.nightly, "corpus_run", corpus_run)
    assert pf.nightly_corpus_run() == "11"
    assert pf.nightly_corpus_run(pf.ENGINE_ARTIFACT) == "12"
    assert asked == ["development:fuzz-corpus", "development:fuzz-engine"]
