"""scripts/ci/pr_mutants.py: a pull request that changes Rust gives its mutants counts.

The mutants skill (section 6) asks for `cargo mutants --in-diff` on a pull
request's own diff, with the counts in its description; the `mutants-line` step
of ci.yml's `changes` job reports, and `gate` holds a pull request to it.
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from types import ModuleType

import pytest

ROOT = Path(__file__).resolve().parents[2]
_SPEC = importlib.util.spec_from_file_location(
    "pr_mutants", ROOT / "scripts" / "ci" / "pr_mutants.py"
)
assert _SPEC is not None and _SPEC.loader is not None
pr_mutants: ModuleType = importlib.util.module_from_spec(_SPEC)
sys.modules.setdefault("pr_mutants", pr_mutants)
_SPEC.loader.exec_module(pr_mutants)

RUST = ["crates/opentide-yaral/src/assist.rs"]


@pytest.mark.parametrize(
    ("path", "counted"),
    [
        ("crates/opentide-yaral/src/assist.rs", True),
        ("xtask/src/fuzz/select.rs", True),
        ("bindings/python/src/lib.rs", True),
        ("crates/opentide-fuzz/src/generate/query/esql.rs", True),
        ("crates/opentide-cli/tests/cli_snapshots.rs", False),
        ("crates/opentide-kql/benches/parse.rs", False),
        ("crates/opentide/examples/validate.rs", False),
        ("crates/opentide-kql/src/syntax/generated/nodes.rs", False),
        ("crates/opentide-lsp/src/checks/tests.rs", False),
        ("bindings/python/src/models/generated.rs", False),
        ("scripts/engine/tool.rs", False),
        ("crates/opentide-kql/src/assist.py", False),
        ("crates/opentide-kql/Cargo.toml", False),
    ],
)
def test_only_rust_that_cargo_mutants_mutates_counts(path: str, counted: bool) -> None:
    assert pr_mutants.mutated([path]) == ([path] if counted else [])


def test_no_mutated_rust_needs_no_line() -> None:
    verdict = pr_mutants.judge("", [])
    assert verdict.ok
    assert "No Rust" in verdict.message


def test_rust_without_the_line_fails_and_names_the_files() -> None:
    verdict = pr_mutants.judge("## What and why\n\nA fix.", RUST)
    assert not verdict.ok
    assert "crates/opentide-yaral/src/assist.rs" in verdict.message
    assert "cargo mutants --in-diff" in verdict.message


def test_more_than_three_files_are_shortened() -> None:
    files = [f"crates/a/src/f{n}.rs" for n in range(5)]
    message = pr_mutants.judge("", files).message
    assert "5 Rust file(s)" in message
    assert "f2.rs, ..." in message
    assert "f3.rs" not in message


@pytest.mark.parametrize(
    "line",
    [
        "cargo mutants --in-diff: 41 caught, 0 missed, 3 unviable",
        "- `cargo mutants --in-diff: 41 caught, 0 missed`",
        "Cargo Mutants --in-diff (-F 'assist'): 12 caught, 0 missed",
        "cargo mutants --in-diff: 7 caught,0 missed",
    ],
)
def test_zero_missed_passes(line: str) -> None:
    verdict = pr_mutants.judge(f"Intro\n{line}\nmore", RUST)
    assert verdict.ok, verdict.message


def test_the_count_caught_is_reported() -> None:
    assert pr_mutants.judge("cargo mutants --in-diff: 41 caught, 0 missed", RUST).message == (
        "41 caught, 0 missed."
    )


def test_a_miss_fails_without_an_equivalence_reason() -> None:
    verdict = pr_mutants.judge("cargo mutants --in-diff: 40 caught, 2 missed", RUST)
    assert not verdict.ok
    assert "2 mutant(s) missed" in verdict.message


def test_a_miss_with_an_equivalence_reason_passes() -> None:
    body = (
        "cargo mutants --in-diff: 40 caught, 2 missed (equivalent: both arms write the same text)"
    )
    verdict = pr_mutants.judge(body, RUST)
    assert verdict.ok
    assert verdict.message == "40 caught, 2 missed, each equivalent."


def test_an_equivalence_needs_a_real_reason() -> None:
    assert not pr_mutants.judge(
        "cargo mutants --in-diff: 4 caught, 1 missed (equivalent: x)", RUST
    ).ok


def test_not_needed_takes_a_reason_of_ten_characters() -> None:
    good = pr_mutants.judge(
        "cargo mutants --in-diff: not needed: a move, see ast_equivalence.py", RUST
    )
    assert good.ok
    assert good.message == "Not needed: a move, see ast_equivalence.py"
    short = pr_mutants.judge("cargo mutants --in-diff: not needed: tests", RUST)
    assert not short.ok
    assert "10 characters" in short.message


def test_a_line_with_neither_counts_nor_not_needed_fails() -> None:
    verdict = pr_mutants.judge("cargo mutants --in-diff: ran it, all good", RUST)
    assert not verdict.ok
    assert "neither" in verdict.message


def test_a_later_line_with_counts_answers_after_one_without() -> None:
    body = "cargo mutants --in-diff: see below\ncargo mutants --in-diff: 3 caught, 0 missed"
    assert pr_mutants.judge(body, RUST).ok


def test_main_reads_the_diff_and_the_body(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    calls: list[tuple[str, ...]] = []

    def run(*args: str) -> str:
        calls.append(args)
        return "crates/opentide-yaral/src/assist.rs\ndocs/usage/x.md\n\n"

    monkeypatch.setenv("BASE_SHA", "base")
    monkeypatch.setenv("HEAD_SHA", "head")
    monkeypatch.setenv("PR_BODY", "nothing")
    assert pr_mutants.main([], run) == 1
    assert calls == [("git", "diff", "--name-only", "--diff-filter=AMR", "base...head")]
    assert "::error::1 Rust file(s)" in capsys.readouterr().out

    monkeypatch.setenv("PR_BODY", "cargo mutants --in-diff: 5 caught, 0 missed")
    assert pr_mutants.main([], run) == 0
    assert capsys.readouterr().out == "5 caught, 0 missed.\n"


def test_main_passes_with_no_body_when_no_rust_changed(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("BASE_SHA", "base")
    monkeypatch.setenv("HEAD_SHA", "head")
    monkeypatch.delenv("PR_BODY", raising=False)
    assert pr_mutants.main([], lambda *_: "docs/a.md\n") == 0


def test_report_writes_the_verdict_and_never_fails(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    output = tmp_path / "output"
    monkeypatch.setenv("GITHUB_OUTPUT", str(output))
    monkeypatch.setenv("BASE_SHA", "base")
    monkeypatch.setenv("HEAD_SHA", "head")
    rust = lambda *_: "crates/opentide-yaral/src/assist.rs\n"  # noqa: E731 -- a one-line stub

    monkeypatch.setenv("PR_BODY", "nothing")
    assert pr_mutants.main(["--report"], rust) == 0
    monkeypatch.setenv("PR_BODY", "cargo mutants --in-diff: 5 caught, 0 missed")
    assert pr_mutants.main(["--report"], rust) == 0
    assert output.read_text(encoding="utf-8") == "verdict=missing\nverdict=ok\n"


def test_report_without_an_output_file_still_passes(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.delenv("GITHUB_OUTPUT", raising=False)
    monkeypatch.setenv("BASE_SHA", "base")
    monkeypatch.setenv("HEAD_SHA", "head")
    monkeypatch.setenv("PR_BODY", "nothing")
    assert pr_mutants.main(["--report"], lambda *_: "crates/a/src/lib.rs\n") == 0
