"""scripts/ci/pr_mutants.py: a pull request that changes Rust gives its mutants counts.

The mutants skill (section 6) asks for `cargo mutants --in-diff` on a pull
request's own diff, with the counts in its description; a step of ci.yml's `gate`
job holds a pull request to it.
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
        ("crates/opentide-fuzz/src/known.rs", True),
        ("crates/opentide-fuzz/src/targets/tide/workspace.rs", False),
        ("crates/opentide-fuzz/src/targets/mod.rs", False),
        ("crates/opentide-fuzz/src/oracles.rs", False),
        ("crates/opentide-yaral/src/generated/nodes.rs", False),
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


@pytest.mark.parametrize(
    ("glob", "path", "matches"),
    [
        ("**/src/generated/**", "crates/a/src/generated/x.rs", True),
        ("**/src/generated/**", "src/generated/x.rs", True),
        ("**/src/generated/**", "crates/a/src/syntax/generated/x.rs", False),
        ("crates/opentide-fuzz/src/targets/**", "crates/opentide-fuzz/src/targets/a/b.rs", True),
        ("crates/opentide-fuzz/src/targets/**", "crates/opentide-fuzz/src/targets.rs", False),
        ("crates/*/src/lib.rs", "crates/a/src/lib.rs", True),
        ("crates/*/src/lib.rs", "crates/a/b/src/lib.rs", False),
        ("crates/a?c.rs", "crates/abc.rs", True),
        ("crates/a?c.rs", "crates/a/c.rs", False),
        ("tests.rs", "crates/a/src/x/tests.rs", True),
        ("tests.rs", "crates/a/src/x/not_tests.rs", False),
        ("a.b.rs", "crates/axb.rs", False),
        ("crates/a.rs", "crates/a.rs.orig", False),
    ],
)
def test_a_glob_matches_as_cargo_mutants_reads_it(glob: str, path: str, matches: bool) -> None:
    assert bool(pr_mutants.glob_pattern(glob).match(path)) is matches


def test_the_globs_are_read_from_the_settings_and_given_ones_replace_them(
    tmp_path: Path,
) -> None:
    assert "crates/opentide-fuzz/src/targets/**" in pr_mutants.exclude_globs()
    config = tmp_path / "mutants.toml"
    config.write_text('exclude_globs = ["crates/a/**"]\n', encoding="utf-8")
    assert pr_mutants.exclude_globs(config) == ("crates/a/**",)
    config.write_text('test_tool = "nextest"\n', encoding="utf-8")
    assert pr_mutants.exclude_globs(config) == ()
    paths = ["crates/a/src/x.rs", "crates/b/src/y.rs"]
    assert pr_mutants.mutated(paths, ["crates/a/**"]) == ["crates/b/src/y.rs"]
    assert pr_mutants.mutated(paths, []) == paths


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
        # cargo-mutants' own summaries, pasted as printed.
        "cargo mutants --in-diff: 20 mutants tested in 3m: 20 caught",
        "cargo mutants --in-diff: 10 caught, 1 timeout, 0 missed",
        "`cargo mutants --in-place --in-diff x.diff`: 22 caught, 3 unviable, 1 timeouts",
        "cargo mutants -p opentide-datadog --in-diff d (-F 'assist::values_at'): 4 caught",
    ],
)
def test_zero_missed_passes(line: str) -> None:
    verdict = pr_mutants.judge(f"Intro\n{line}\nmore", RUST)
    assert verdict.ok, verdict.message


@pytest.mark.parametrize(
    "line",
    [
        "cargo mutants --in-diff -- --lib: 12 caught, 2 missed",
        "`cargo mutants --in-place --in-diff x.diff -- --lib`: 12 caught, 1 missed",
        "cargo mutants --in-diff (-F 'reads_back') -- --lib --bins: 12 caught, 1 missed",
        "cargo mutants --in-diff -- --lib: 12 caught, 1 missed (equivalent: the guard repeats)",
    ],
)
def test_a_miss_from_the_unit_tests_only_fails(line: str) -> None:
    verdict = pr_mutants.judge(f"Intro\n{line}", RUST, excludes=True)
    assert not verdict.ok
    assert "--lib" in verdict.message


@pytest.mark.parametrize(
    "line",
    [
        "cargo mutants --in-diff -- --lib: 12 caught, 0 missed",
        "`cargo mutants --in-place --in-diff x.diff -- --lib`: 12 caught",
        "cargo mutants --in-diff (-F 'reads_back') -- --lib --bins: 12 caught, 0 missed",
    ],
)
def test_nothing_missed_by_the_unit_tests_only_passes(line: str) -> None:
    # The unit tests are a subset of the package's: what they catch, the nightly catches.
    verdict = pr_mutants.judge(f"Intro\n{line}", RUST)
    assert verdict.ok, verdict.message


@pytest.mark.parametrize(
    "line",
    [
        "cargo mutants --in-diff (in place, no --lib): 12 caught, 0 missed",
        "cargo mutants --in-diff (-F 'f', no `--lib`): 12 caught, 0 missed",
        "cargo mutants --in-diff -- --test regexp: 12 caught, 0 missed",
    ],
)
def test_saying_no_lib_or_naming_a_test_target_passes(line: str) -> None:
    verdict = pr_mutants.judge(line, RUST)
    assert verdict.ok, verdict.message


def test_lib_in_the_verdict_text_is_not_a_flag() -> None:
    verdict = pr_mutants.judge("cargo mutants --in-diff: 3 caught (the --library helper)", RUST)
    assert verdict.ok, verdict.message


def test_the_count_caught_is_reported() -> None:
    assert pr_mutants.judge("cargo mutants --in-diff: 41 caught, 0 missed", RUST).message == (
        "41 caught, 0 missed."
    )


def test_a_miss_fails_without_an_equivalence_reason() -> None:
    verdict = pr_mutants.judge("cargo mutants --in-diff: 40 caught, 2 missed", RUST)
    assert not verdict.ok
    assert "2 mutant(s) missed" in verdict.message


def test_a_miss_counts_in_any_order() -> None:
    verdict = pr_mutants.judge("cargo mutants --in-diff: 1 missed, 22 caught, 3 unviable", RUST)
    assert not verdict.ok
    assert "1 mutant(s) missed" in verdict.message


@pytest.mark.parametrize(
    "line",
    ["cargo mutants --in-diff: 0 caught, 0 missed", "cargo mutants --in-diff: 0 caught"],
)
def test_a_run_that_tested_nothing_fails(line: str) -> None:
    verdict = pr_mutants.judge(line, RUST)
    assert not verdict.ok
    assert "tested no mutant" in verdict.message


def test_a_timeout_alone_is_a_mutant_tested() -> None:
    assert pr_mutants.judge("cargo mutants --in-diff: 0 caught, 1 timeout", RUST).ok


def test_a_line_without_in_diff_is_not_the_line() -> None:
    assert not pr_mutants.judge("cargo mutants -p x: 4 caught, 0 missed", RUST).ok


def test_a_miss_with_an_equivalence_reason_and_its_exclusion_passes() -> None:
    body = (
        "cargo mutants --in-diff: 40 caught, 2 missed (equivalent: both arms write the same text)"
    )
    verdict = pr_mutants.judge(body, RUST, excludes=True)
    assert verdict.ok
    assert verdict.message == "40 caught, 2 missed, each equivalent."


def test_an_equivalence_needs_a_real_reason() -> None:
    assert not pr_mutants.judge(
        "cargo mutants --in-diff: 4 caught, 1 missed (equivalent: x)", RUST, excludes=True
    ).ok


@pytest.mark.parametrize(
    "body",
    [
        # #3354: on the line.
        "cargo mutants --in-diff: 34 caught, 3 missed (equivalent: see below), 1 unviable",
        # #3385: left out of the count, named in prose.
        "cargo mutants --in-diff: 124 caught, 0 missed\n\n"
        "131 mutants: 124 caught, 4 unviable, 3 equivalent, not counted as missed.",
        "cargo mutants --in-diff: 5 caught, 0 missed\n| `f` `+`→`-` | Equivalent | why |",
    ],
)
def test_an_equivalent_without_an_exclusion_fails(body: str) -> None:
    verdict = pr_mutants.judge(body, RUST)
    assert not verdict.ok
    assert "exclude_re" in verdict.message


@pytest.mark.parametrize(
    "body",
    [
        "cargo mutants --in-diff: 5 caught, 0 missed\nNo equivalent: each one is killed.",
        "cargo mutants --in-diff: 5 caught, 0 missed\nKilled, not by calling them equivalent.",
        "cargo mutants --in-diff: 5 caught, 0 missed\nNo equivalents; ast_equivalence.py holds",
    ],
)
def test_denying_an_equivalent_is_no_claim(body: str) -> None:
    verdict = pr_mutants.judge(body, RUST)
    assert verdict.ok, verdict.message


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


class Api:
    """`gh api` as the pull request's pages answer it."""

    def __init__(self, files: list[tuple[str, str]], body: str | None) -> None:
        self.files, self.body = files, body
        self.calls: list[tuple[str, ...]] = []

    def __call__(self, *args: str) -> str:
        self.calls.append(args)
        assert args[:2] == ("gh", "api")
        path = args[2]
        if "/files?" in path:
            page = int(path.rsplit("page=", 1)[1])
            rows = self.files[(page - 1) * 100 : page * 100]
            return "".join(f"{status}\t{name}\n" for status, name in rows)
        assert path == "repos/o/r/pulls/7"
        return f"{self.body or ''}\n"


@pytest.fixture
def pull(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("REPO", "o/r")
    monkeypatch.setenv("PR_NUMBER", "7")


@pytest.mark.usefixtures("pull")
def test_main_reads_the_files_and_the_description_through_the_api(
    capsys: pytest.CaptureFixture[str],
) -> None:
    files = [("modified", "crates/opentide-yaral/src/assist.rs"), ("added", "docs/usage/x.md")]
    api = Api(files, "nothing")
    assert pr_mutants.main(api) == 1
    assert api.calls[0][2] == "repos/o/r/pulls/7/files?per_page=100&page=1"
    assert api.calls[1][2:] == ("repos/o/r/pulls/7", "--jq", '.body // ""')
    assert "::error::1 Rust file(s)" in capsys.readouterr().out

    assert pr_mutants.main(Api(files, "cargo mutants --in-diff: 5 caught, 0 missed")) == 0
    assert capsys.readouterr().out == "5 caught, 0 missed.\n"


@pytest.mark.usefixtures("pull")
def test_main_lets_an_equivalent_through_with_its_exclusion() -> None:
    body = "cargo mutants --in-diff: 5 caught, 1 missed (equivalent: both arms are the same)"
    rust = [("modified", "crates/opentide-yaral/src/assist.rs")]
    assert pr_mutants.main(Api(rust, body)) == 1
    assert pr_mutants.main(Api([*rust, ("modified", ".cargo/mutants.toml")], body)) == 0


@pytest.mark.usefixtures("pull")
def test_a_removed_file_needs_no_line_and_no_description_is_read() -> None:
    api = Api([("removed", "crates/a/src/lib.rs"), ("modified", "docs/a.md")], None)
    assert pr_mutants.main(api) == 0
    assert len(api.calls) == 1


@pytest.mark.usefixtures("pull")
def test_every_page_of_files_is_read() -> None:
    files = [("modified", f"docs/{n}.md") for n in range(200)] + [
        ("renamed", "crates/a/src/lib.rs")
    ]
    api = Api(files, None)
    assert pr_mutants.main(api) == 1
    pages = [call[2] for call in api.calls if "/files?" in call[2]]
    assert pages == [f"repos/o/r/pulls/7/files?per_page=100&page={n}" for n in (1, 2, 3)]


@pytest.mark.usefixtures("pull")
def test_an_empty_description_is_no_line() -> None:
    assert pr_mutants.main(Api([("added", "crates/a/src/lib.rs")], None)) == 1


@pytest.mark.usefixtures("pull")
def test_an_api_failure_is_a_clear_error_not_a_traceback(
    capsys: pytest.CaptureFixture[str],
) -> None:
    import subprocess

    def down(*args: str) -> str:
        raise subprocess.CalledProcessError(1, list(args), stderr="gh: HTTP 503\nService down\n")

    assert pr_mutants.main(down) == 1
    out = capsys.readouterr().out
    assert out.startswith("::error::The GitHub API did not answer (Service down)")
    assert "Re-run failed jobs" in out
