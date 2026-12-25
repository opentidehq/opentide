"""Every short query (scripts/engine/oracles/short.py): what it writes out, and what fails it.

The comparison itself runs in CI only (.github/workflows/oracle.yml), where the vendors' parsers
are; these tests give it verdicts instead.
"""

from __future__ import annotations

import importlib.util
import io
import re
import sys
import urllib.error
from collections.abc import Callable
from email.message import Message
from pathlib import Path
from types import ModuleType

import pytest

ROOT = Path(__file__).resolve().parents[2]
SHORT = ROOT / "scripts" / "engine" / "oracles" / "short.py"


@pytest.fixture(scope="module")
def short() -> ModuleType:
    spec = importlib.util.spec_from_file_location("short_oracle", SHORT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def asks(short: ModuleType, ours: set[str], theirs: set[str]) -> Callable:
    """A comparison in which each side accepts the queries it is given here."""

    def ask(_language: str, queries: list[str]) -> list:
        return [
            short.Verdict(
                q,
                None if q in ours else "kql_parse_error: no",
                None if q in ours else "kql_parse_error: no",
                None if q in theirs else "no",
            )
            for q in queries
        ]

    return ask


def test_a_construct_is_every_sequence_in_every_frame(short: ModuleType) -> None:
    construct = short.Construct("x", ("a", "b"), 2, "-", ("({})", "{}!"))
    assert list(construct.queries()) == [
        *("(a)", "a!", "(b)", "b!"),
        *("(a-a)", "a-a!", "(a-b)", "a-b!", "(b-a)", "b-a!", "(b-b)", "b-b!"),
    ]


def test_the_alphabets_read_and_stay_small(short: ModuleType) -> None:
    for language in short.LANGUAGES:
        found = short.constructs(language)
        assert found, language
        assert len({c.name for c in found}) == len(found), language
        count = sum(
            len(c.frames) * sum(len(c.tokens) ** n for n in range(1, c.length + 1)) for c in found
        )
        # KQL's 1.4 million take under two minutes on four processors (#5222).
        assert count < 2_000_000, language


def test_a_frame_without_its_place_is_refused(short: ModuleType, tmp_path: Path) -> None:
    path = tmp_path / "short.toml"
    path.write_text('[[kql]]\nname = "x"\ntokens = ["a"]\nlength = 1\nframes = ["T"]\n')
    with pytest.raises(SystemExit, match="a frame has no"):
        short.constructs("kql", path)


def test_agreement_passes_and_counts(short: ModuleType) -> None:
    alphabet = [short.Construct("x", ("a", "b"), 2)]
    assert short.check("kql", alphabet, [], asks(short, {"a"}, {"a"})) == (6, [])


@pytest.mark.parametrize(
    ("ours", "theirs", "message"),
    [
        ({"a"}, {"a", "b"}, "b: ours rejects (kql_parse_error: no), Kusto.Language accepts"),
        ({"a", "b"}, {"a"}, "b: ours accepts, Kusto.Language rejects (no)"),
    ],
)
def test_a_disagreement_either_way_fails(
    short: ModuleType, ours: set[str], theirs: set[str], message: str
) -> None:
    _, errors = short.check(
        "kql", [short.Construct("x", ("a", "b"), 1)], [], asks(short, ours, theirs)
    )
    assert errors[0] == message
    assert errors[1].startswith("1 unlisted disagreements")


def test_an_error_after_parsing_is_no_acceptance_and_no_refusal(short: ModuleType) -> None:
    """Ours reports an unknown type, say: the user is told, whatever the vendor's parser says."""
    assert short.Verdict("q", None, "esql_unknown_type: no", "no").disagreement is None
    assert short.Verdict("q", None, "esql_unknown_type: no", None).disagreement is None


def test_only_the_shortest_disagreements_are_shown(short: ModuleType) -> None:
    alphabet = [short.Construct("x", ("a", "b"), 2)]
    _, errors = short.check("kql", alphabet, [], asks(short, {"a"}, {"a", "b", "a b", "b b"}))
    assert [e.split(":")[0] for e in errors[:-1]] == ["b"]
    assert errors[-1].startswith("3 unlisted disagreements, 1 of them the shortest")


def test_a_pattern_lists_a_disagreement_of_its_side_only(short: ModuleType) -> None:
    alphabet = [short.Construct("x", ("a", "b"), 1)]
    ask = asks(short, {"a"}, {"a", "b"})
    rejects = short.Known("e", "rejects", re.compile("^b$"))
    assert short.check("kql", alphabet, [rejects], ask)[1] == []
    accepts = short.Known("e", "accepts", re.compile("^b$"))
    errors = short.check("kql", alphabet, [accepts], ask)[1]
    assert any("b: ours rejects" in e for e in errors)
    assert any("matches no disagreement" in e for e in errors)


def test_a_pattern_that_says_too_much_fails(short: ModuleType) -> None:
    alphabet = [short.Construct("x", ("a", "b"), 1)]
    broad = short.Known("e", "rejects", re.compile("a|b"))
    errors = short.check("kql", alphabet, [broad], asks(short, {"a"}, {"a", "b"}))[1]
    assert errors == ["exception e: `a|b` also matches a query both accept: a"]


def test_a_construct_the_vendor_never_accepts_fails(short: ModuleType) -> None:
    alphabet = [short.Construct("x", ("a",), 1), short.Construct("y", ("b",), 1)]
    errors = short.check("kql", alphabet, [], asks(short, {"a"}, {"a"}))[1]
    assert errors == ["y: Kusto.Language accepts none of its queries"]


def test_refusals_only_leaves_out_what_the_vendor_accepts(short: ModuleType) -> None:
    alphabet = [short.Construct("x", ("a", "b", "c"), 1, refusals_only=True)]
    errors = short.check("eql", alphabet, [], asks(short, {"a", "c"}, {"a", "b"}))[1]
    assert errors[0] == "c: ours accepts, EqlBase.g4 rejects (no)"
    assert len(errors) == 2


def test_acceptances_only_leaves_out_what_the_vendor_refuses(short: ModuleType) -> None:
    alphabet = [short.Construct("x", ("a", "b", "c"), 1, acceptances_only=True)]
    errors = short.check("spl", alphabet, [], asks(short, {"a", "c"}, {"a", "b"}))[1]
    assert errors[0].startswith("b: ours rejects")
    assert len(errors) == 2


def test_splunk_is_asked_as_a_rule_runs(short: ModuleType, monkeypatch: pytest.MonkeyPatch) -> None:
    """An authored query runs as if it began with `search`; an answer is one line, in order."""
    asked: list[str] = []

    class Splunk:
        def wait(self, _seconds: int) -> None:
            pass

        def define_macro(self, _name: str, _args: list[str], _definition: str) -> None:
            pass

        def parse(self, query: str) -> list[str]:
            asked.append(query)
            return ["two\nlines\there"] if query.endswith("!") else []

    monkeypatch.setattr(short.oracle, "Splunk", Splunk)
    assert short.splunk(["a", "| b", "c!"]) == ["OK", "OK", "ERR\ttwo lines here"]
    assert sorted(asked) == ["search a", "search c!", "| b"]


def test_the_ledger_reads(short: ModuleType) -> None:
    entries = {p.entry for language in short.LANGUAGES for p in short.known(language)}
    assert "kql-short-named-operand" in entries


def test_a_pattern_needs_its_side(short: ModuleType, tmp_path: Path) -> None:
    path = tmp_path / "exceptions.toml"
    path.write_text('[[kql]]\nid = "x"\nreason = "y"\nshort = ["a"]\n')
    with pytest.raises(SystemExit, match="needs `ours`"):
        short.known("kql", path)


def test_a_side_that_does_not_answer_every_query_fails(short: ModuleType) -> None:
    with pytest.raises(SystemExit, match="answered 1 of"):
        short.lines([sys.executable, "-c", "print('OK')"], ["a", "b"] * 100)


@pytest.mark.parametrize(
    ("answers", "asked"),
    [([503, 503, b"x"], 3), ([503, 503, 503, b"x"], 3), ([404, b"x"], 1), ([429, b"x"], 1)],
)
def test_a_busy_server_is_asked_again_and_a_refusal_is_not(
    short: ModuleType, monkeypatch: pytest.MonkeyPatch, answers: list[int | bytes], asked: int
) -> None:
    calls: list[str] = []

    def urlopen(url: str, timeout: int) -> io.BytesIO:
        answer = answers[len(calls)]
        calls.append(url)
        if isinstance(answer, int):
            raise urllib.error.HTTPError(url, answer, "no", Message(), None)
        return io.BytesIO(answer)

    monkeypatch.setattr(short.oracle.urllib.request, "urlopen", urlopen)
    monkeypatch.setattr(short.oracle.time, "sleep", lambda _: None)
    if answers[asked - 1] == b"x":
        assert short.oracle.download("https://x/g4") == b"x"
    else:
        with pytest.raises(urllib.error.HTTPError):
            short.oracle.download("https://x/g4")
    assert len(calls) == asked
