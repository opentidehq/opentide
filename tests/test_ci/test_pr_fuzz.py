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
    def __init__(self, triage: Path, known: Path) -> None:
        self.triage, self.known = triage, known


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

    def corpus(run_gh: Any, repo: str, branch: str) -> str:
        seen.append((repo, branch))
        return "123"

    monkeypatch.setattr(pf.nightly, "corpus_run", corpus)
    assert pf.nightly_corpus_run() == "123"
    assert seen == [("o/r", "main")]

    def broken(run_gh: Any, repo: str, branch: str) -> str:
        raise subprocess.CalledProcessError(1, "gh")

    monkeypatch.setattr(pf.nightly, "corpus_run", broken)
    assert pf.nightly_corpus_run() == ""


def test_the_corpus_run_command_sets_the_step_output(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    out = tmp_path / "out"
    monkeypatch.setenv("GITHUB_OUTPUT", str(out))
    monkeypatch.setattr(pf, "nightly_corpus_run", lambda: "77")
    assert pf.main(["corpus-run"]) == 0
    assert out.read_text(encoding="utf-8") == "corpus-run=77\n"
