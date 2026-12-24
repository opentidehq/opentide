#!/usr/bin/env python3
"""S1QL oracle: the engine's verdicts against SentinelOne's `pq_lint.py` and its live cases.

SentinelOne publishes no grammar and no parser. `pq_lint.py` (stdlib-only Python, AGPL-3.0,
version 1.2.3), the offline linter of SentinelOne's `ai-siem` repository, is the reference:
every one of its rules is a behaviour its authors measured on a live tenant (an HTTP 400 or 500,
a query that returns no rows, a rule that is accepted and never matches). It is the contract the
specification (`specs/languages/s1ql-1.0.md`, "The oracle") names, and the table of
`s1ql_*` diagnostics there pairs each `pq_lint.py` rule with the engine's code.

`pq_lint.py` is never vendored and never imported. It is fetched at run time from
raw.githubusercontent.com at one pinned commit, its SHA-256 checked before it runs (into
`.cache/`, not committed), and run as a child process: `python3 -I pq_lint.py --jsonl FILE
--type events` (or `--type correlation`, or no `--type` for a hunt). Nothing derived from it
ships.

The two profiles are two comparisons.

Profile ``rule``: a rule body. Corpus (each file one query):

- ``crates/testdata/corpus/s1ql/*.s1ql``: the first (tag) line removed, as the corpus gate does;
  `--type events`;
- ``crates/testdata/conformance/external/s1ql/*.s1ql``, with the ``.broken.`` twins: SentinelOne's
  public detection-as-code bodies. Those of a correlation rule are sub-queries and run with
  `--type correlation` (``SOURCES.md`` says which);
- ``crates/testdata/oracles/s1ql/*.s1ql``: one probe per rule of ``RULES`` (the form `pq_lint.py`
  and the engine both refuse), the valid look-alikes of each, and the specification's deliberate
  differences. The corpus has too few parsed files to exercise every rule, so a rule that no
  file shows both sides reporting fails the run (``unexercised``).

Ours is ``opentide-lsp analyze --language s1ql FILE``: every error-severity diagnostic. For each
file the two sides' errors, `pq_lint.py`'s mapped to the engine's codes (``RULES``), must be the
same set, with these structural rules (the specification's "The oracle"):

- A file with a pipe is compared on `E_EVENTS_PIPE` and `s1ql_pipe_in_rule` alone.
- `pq_lint.py` has no parser, so a file the engine does not parse (`s1ql_parse_error`) is outside
  the comparison, unless `pq_lint.py` reports `E_BACKSLASH_QUOTE` (an unterminated string, which
  is a parse error), which the engine then must report too.
- The rules of PowerQuery pipelines and aggregates (``PIPELINE``), and `E_SUBQUERY_TOO_LONG` (the
  engine reports it for Tide YAML only), are not a rule body's concern; the engine's two errors
  `pq_lint.py` has no rule for (``ENGINE_ONLY``) cannot be compared.

Profile ``search``: a hunt, a whole PowerQuery. Ours is ``opentide-lsp analyze`` on a Tide rule
whose one ``response.procedure.searches[]`` entry has ``system: sentinel_one`` and holds the
query, so what is compared is what a hunt gets: every error with an ``s1ql_`` code. Two references:

- `pq_lint.py` with no ``--type``, on ``crates/testdata/oracles/s1ql/search/*.powerquery``. The two
  sides' errors, mapped by ``SEARCH_RULES``, must be the same set, `s1ql_parse_error` too: the
  probes are written here and none is meant to be unparsed but ``backslash_quote``. A probe's
  file name (up to a ``__``) is what it is for, and is checked: ``<rule>`` (``E_`` dropped, lower
  case) is the only error `pq_lint.py` reports; ``ok_*`` is a valid look-alike it reports no
  error on; ``engine_<code>`` (``s1ql_`` dropped) is an error the engine must report and
  `pq_lint.py` does not. Each rule of ``SEARCH_RULES`` needs a probe that both sides report
  (``unexercised``). The corpus's hunts are compared too, but for the ones the engine does not
  parse, which the corpus gate holds.
- ``pq_live_cases.json``, the queries SentinelOne ran on a tenant to establish those rules, with
  what the tenant answered: fetched, checked and never vendored, as `pq_lint.py` is. A case the
  tenant refused (``expect.error_contains``) must be an error of the engine. A query it ran (any
  other case, and the ``with`` query a case is compared with) must have none, except the errors
  `pq_lint.py` reports on it: the forms that run and silently match nothing, or everything. A
  code of ``SEARCH_ENGINE_ONLY`` that names a live case must be reported on it.

A difference fails unless a ``[[s1ql]]`` entry of ``crates/testdata/oracles/exceptions.toml``
lists it with a ``reason``, and a listed one that is gone fails as stale. An entry lists files
(``paths``, with the engine's ``code``, and the ``rule`` of `pq_lint.py` it concerns) or live
cases (``cases``, by id, ``<id>#with`` for its second query: without a ``code``, a query the
tenant refuses and the engine does not; with one, an error of the engine on a query that ran).
The check refuses a pin that moved: every error rule of `pq_lint.py --rules` must be in
``RULES``, ``PIPELINE`` or ``TIDE_ONLY`` and in ``SEARCH_RULES`` or ``SEARCH_OUT``, and each of
those must still exist.

Usage:
    python3 scripts/engine/oracles/s1ql/oracle.py [--binary target/debug/opentide-lsp] \\
        [--ai-siem DIR] [--report report.json]
    python3 scripts/engine/oracles/s1ql/oracle.py --probes         # the references, no binary
    python3 scripts/engine/oracles/s1ql/oracle.py --self-test      # no network, no binary

``--ai-siem`` reads the two references from a Sentinel-One/ai-siem checkout instead of the
network; their SHA-256 is checked all the same.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import tomllib
import urllib.request
from collections.abc import Iterable, Mapping, Sequence
from typing import Any, NamedTuple

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "scripts" / "ci"))
from compared import compared  # noqa: E402

CORPUS = ROOT / "crates/testdata/corpus/s1ql"
SEARCH_CORPUS = ROOT / "crates/testdata/corpus/s1ql-search"
EXTERNAL = ROOT / "crates/testdata/conformance/external/s1ql"
PROBES = ROOT / "crates/testdata/oracles/s1ql"
SEARCH_PROBES = PROBES / "search"
SOURCES = EXTERNAL / "SOURCES.md"
EXCEPTIONS = ROOT / "crates/testdata/oracles/exceptions.toml"
CACHE = HERE / ".cache"

#: Sentinel-One/ai-siem, the commit the specification pins (`pq_lint.py` 1.2.3).
PQ_LINT_REPO = "Sentinel-One/ai-siem"
PQ_LINT_COMMIT = "f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a"
PQ_LINT_VERSION = "1.2.3"
SKILL = "plugins/s1-secops-skills/skills/powerquery"


class Reference(NamedTuple):
    """One file of the pinned commit: run or read as data, never committed here."""

    path: str
    sha256: str

    @property
    def name(self) -> str:
        return self.path.rpartition("/")[2]

    @property
    def url(self) -> str:
        return f"https://raw.githubusercontent.com/{PQ_LINT_REPO}/{PQ_LINT_COMMIT}/{self.path}"


PQ_LINT = Reference(
    f"{SKILL}/scripts/pq_lint.py",
    "562a304836e907d6e64e2272e2765c1a8ce8888cb062c272183f2c5f1d7d3ba4",
)
LIVE_CASES = Reference(
    f"{SKILL}/tests/live/pq_live_cases.json",
    "95723f3e55274a4346e77aceb708b09677b2986e61d9c9ba2c6912c01390d6ee",
)

PIPE = "s1ql_pipe_in_rule"
PARSE = "s1ql_parse_error"

#: Each error rule of `pq_lint.py` that applies to a rule body, and the engine's code for it
#: (the last column of the specification's table of diagnostics).
RULES: dict[str, str] = {
    "E_EVENTS_PIPE": PIPE,
    "E_BARE_STAR": "s1ql_bare_star",
    "E_NOT_STAR": "s1ql_not_star",
    "E_NULL_EQ": "s1ql_null_comparison",
    "E_BARE_NEGATION": "s1ql_unparenthesised_negation",
    "E_NOT_IN": "s1ql_unparenthesised_negation",
    "E_QUERYLANG_1_OPERATOR": "s1ql_legacy_operator",
    "E_SHORTCUT_FIELD": "s1ql_shortcut_field",
    "E_ANY_QUOTED_FIELD": "s1ql_any_quoted_field",
    "E_INDEXED_ARRAY": "s1ql_indexed_array",
    "E_INDEXED_ARRAY_QUOTED": "s1ql_indexed_array",
    "E_BRACKET_KEY": "s1ql_bracket_key",
    "E_BACKTICK": "s1ql_backtick",
    "E_ANYCASE_EQ": "s1ql_anycase_eq",
    "E_UNKNOWN_FUNCTION": "s1ql_unknown_function",
    "E_BACKSLASH_QUOTE": PARSE,
    "E_REGEX_BACKSLASH": "s1ql_regex_backslash",
    "E_CONTRADICTION": "s1ql_contradiction",
}

#: Errors of PowerQuery pipelines, aggregates and scheduled rules: not a rule body's concern
#: (the specification's list of deliberate differences). A rule body has no pipe, so a query
#: that trips one of them is a pipe (`s1ql_pipe_in_rule`) or a call of an unlisted function.
PIPELINE: frozenset[str] = frozenset(
    {
        "E_COUNT_PRESENCE",
        "E_DOT_QUOTE",
        "E_HEAD",
        "E_SORT_DIRECTION",
        "E_COLUMNS_STAR",
        "E_UNION_POSITION",
        "E_TRANSPOSE_POSITION",
        "E_COMPARE_POSITION",
        "E_LET_DUPLICATE",
        "E_HYPHEN_ARITH",
        "E_NAMED_SUBQUERY",
        "E_FIRST_LAST_NO_SORT",
        "E_NOLIMIT_SUBQUERY",
        "E_SCHEDULED_NO_GROUP",
        "E_SCHEDULED_TIME_FN",
        "E_SCHEDULED_LOOKUP_TYPE",
        "E_TIMEBUCKET_SMALL",
        "E_SCHEDULED_NOLIMIT",
        "E_QUERY_TOO_LONG",
        "E_SCHEDULED_UNSUPPORTED",
    }
)

#: `E_SUBQUERY_TOO_LONG` is `s1ql_subquery_too_long` in the engine, which reports it where Tide
#: YAML injects a correlation sub-query and never for a `.s1ql` file.
TIDE_ONLY: frozenset[str] = frozenset({"E_SUBQUERY_TOO_LONG"})

#: The engine's errors `pq_lint.py` has no rule for (`s1ql_regex_too_long`: syntax §5's 1,000-byte
#: ceiling) or reports for Tide YAML only: nothing to compare them with.
ENGINE_ONLY: frozenset[str] = frozenset({"s1ql_regex_too_long", "s1ql_subquery_too_long"})

#: Each error rule of `pq_lint.py` that applies to a hunt, and the engine's code for it. The
#: rules of a filter are the rule body's; the others are those of a pipeline.
SEARCH_RULES: dict[str, str] = {
    rule: code for rule, code in RULES.items() if rule not in ("E_EVENTS_PIPE", "E_SHORTCUT_FIELD")
} | {
    "E_COUNT_PRESENCE": "s1ql_presence_in_expression",
    "E_DOT_QUOTE": "s1ql_dot_quote",
    "E_HEAD": "s1ql_unknown_command",
    "E_SORT_DIRECTION": "s1ql_sort_direction",
    "E_COLUMNS_STAR": "s1ql_columns_star",
    "E_UNION_POSITION": "s1ql_command_position",
    "E_TRANSPOSE_POSITION": "s1ql_command_position",
    "E_COMPARE_POSITION": "s1ql_command_position",
    "E_LET_DUPLICATE": "s1ql_duplicate_let",
    "E_HYPHEN_ARITH": "s1ql_ambiguous_hyphen",
    "E_NAMED_SUBQUERY": "s1ql_named_subquery",
    "E_FIRST_LAST_NO_SORT": "s1ql_first_last_without_sort",
    "E_NOLIMIT_SUBQUERY": "s1ql_nolimit_subquery",
}

#: The error rules that stay out of a hunt's comparison, with the reason. `pq_lint.py` checks
#: every one of them only for a `--type`, so one that fires with no `--type` is a moved pin.
SEARCH_OUT: dict[str, str] = {
    "E_EVENTS_PIPE": "a hunt is a pipeline",
    "E_SHORTCUT_FIELD": "a shortcut is valid in a hunt's initial filter",
    "E_SUBQUERY_TOO_LONG": "the length of a correlation sub-query",
    "E_SCHEDULED_NO_GROUP": "a scheduled rule needs a `group`, a hunt does not",
    "E_SCHEDULED_TIME_FN": "the scheduled evaluator refuses the time functions before a `group`",
    "E_SCHEDULED_LOOKUP_TYPE": "the scheduled evaluator refuses `=:cidr` before a `group`",
    "E_TIMEBUCKET_SMALL": "a bucket under 30 seconds is refused in a scheduled rule only",
    "E_SCHEDULED_NOLIMIT": "`nolimit` is a command of a hunt",
    "E_QUERY_TOO_LONG": "the length of a scheduled rule",
    "E_SCHEDULED_UNSUPPORTED": "`dataset`, `datasource` and `savelookup` are commands of a hunt",
}

#: A hunt's errors that `pq_lint.py` has no rule for (without a `--type`), and the live case
#: that shows the tenant refusing the form, or None where the references say it in prose.
SEARCH_ENGINE_ONLY: dict[str, str | None] = {
    "s1ql_regex_too_long": None,
    "s1ql_shortcut_field": None,
    "s1ql_subquery_position": "sq-after-group-rejected",
}

#: The `missed` key of a live case the tenant refuses and the engine does not: no code to name.
REFUSED = ""


class OracleError(Exception):
    """The oracle cannot run: the reference is wrong, missing, or answered nothing."""


def verify(data: bytes, reference: Reference) -> None:
    """Refuse bytes whose SHA-256 is not the pinned one."""
    digest = hashlib.sha256(data).hexdigest()
    if digest != reference.sha256:
        raise OracleError(f"{reference.name}: SHA-256 {digest}, expected {reference.sha256}")


def fetch(
    reference: Reference, ai_siem: pathlib.Path | None = None, cache: pathlib.Path = CACHE
) -> pathlib.Path:
    """The file at the pinned commit, its hash checked (a cached copy's or a checkout's too)."""
    if ai_siem is not None:
        local = ai_siem / reference.path
        verify(local.read_bytes(), reference)
        return local
    target = cache / reference.name
    if target.exists():
        try:
            verify(target.read_bytes(), reference)
            return target
        except OracleError:
            pass  # a stale or tampered cache: fetch again
    cache.mkdir(exist_ok=True)
    with urllib.request.urlopen(reference.url, timeout=60) as response:
        data = response.read()
    verify(data, reference)
    target.write_bytes(data)
    return target


def run_pq_lint(
    script: pathlib.Path, queries: Sequence[str], rule_type: str | None
) -> list[list[dict]]:
    """`pq_lint.py --type <rule_type>` on each query (no `--type` for a hunt): its findings. A
    child process (the reference is never imported), in isolated mode, one JSON object per query."""
    if not queries:
        return []
    with tempfile.TemporaryDirectory() as tmp:
        jsonl = pathlib.Path(tmp) / "queries.jsonl"
        jsonl.write_text(
            "".join(json.dumps({"query": q}) + "\n" for q in queries), encoding="utf-8"
        )
        done = subprocess.run(
            [
                sys.executable,
                "-I",
                str(script),
                "--jsonl",
                str(jsonl),
                "--field",
                "query",
                *(["--type", rule_type] if rule_type else []),
            ],
            capture_output=True,
            text=True,
            check=False,
        )
    # Exit 1 means "some query has an error finding"; anything else is a failure.
    if done.returncode not in (0, 1):
        raise OracleError(f"pq_lint.py exited {done.returncode}: {done.stderr.strip()}")
    rows = [json.loads(line) for line in done.stdout.splitlines() if line.strip()]
    if [row.get("line") for row in rows] != list(range(1, len(queries) + 1)):
        raise OracleError("pq_lint.py did not answer every query")
    return [row["findings"] for row in rows]


def reference_rules(script: pathlib.Path) -> dict[str, str]:
    """`pq_lint.py --rules`: each rule id and its severity."""
    done = subprocess.run(
        [sys.executable, "-I", str(script), "--rules"],
        capture_output=True,
        text=True,
        check=True,
    )
    return {entry["rule"]: entry["severity"] for entry in json.loads(done.stdout)}


def check_catalogue(rules: Mapping[str, str]) -> list[str]:
    """Problems between the reference's rule catalogue and the maps above: an error rule of the
    reference that nothing places, or a place for a rule it no longer has."""
    problems = []
    placed = set(RULES) | PIPELINE | TIDE_ONLY
    searched = set(SEARCH_RULES) | set(SEARCH_OUT)
    for rule, severity in sorted(rules.items()):
        if severity == "error" and rule not in placed:
            problems.append(f"{rule}: an error rule of pq_lint.py that RULES does not place")
        if severity == "error" and rule not in searched:
            problems.append(f"{rule}: an error rule of pq_lint.py that SEARCH_RULES does not place")
    for rule in sorted(placed | searched):
        if rules.get(rule) != "error":
            problems.append(f"{rule}: placed in the oracle, but pq_lint.py has no such error rule")
    return problems


def strip_tag(text: str) -> str:
    """A corpus fixture without its tag line (`// prod:<rule> valid`), as the corpus gate does."""
    return text.partition("\n")[2]


def rule_types() -> dict[str, str]:
    """`pq_lint.py --type` for each file of the external corpus: `correlation` for a body that is
    a sub-query of a correlation rule, `events` for a single-event body. `SOURCES.md` has a row
    per body (`name.s1ql`, ..., `queryType`); a `.broken.` twin has its body's."""
    types: dict[str, str] = {}
    for line in SOURCES.read_text(encoding="utf-8").splitlines():
        cells = [c.strip().strip("`") for c in line.strip().strip("|").split("|")]
        if len(cells) >= 4 and cells[0].endswith(".s1ql") and cells[3] in ("events", "correlation"):
            types[cells[0]] = cells[3]
    return types


def corpus() -> list[tuple[str, str, str]]:
    """`(repository path, query, pq_lint type)` for every file compared."""
    out: list[tuple[str, str, str]] = []
    for path in sorted(CORPUS.glob("*.s1ql")):
        text = path.read_text(encoding="utf-8")
        out.append((path.relative_to(ROOT).as_posix(), strip_tag(text), "events"))
    types = rule_types()
    for path in sorted(EXTERNAL.glob("*.s1ql")):
        body = path.name.replace(".broken.s1ql", ".s1ql")
        if body not in types:
            raise OracleError(f"{path.name}: no row for {body} in {SOURCES.name}")
        out.append(
            (
                path.relative_to(ROOT).as_posix(),
                path.read_text(encoding="utf-8"),
                types[body],
            )
        )
    for path in sorted(PROBES.glob("*.s1ql")):
        out.append((path.relative_to(ROOT).as_posix(), path.read_text(encoding="utf-8"), "events"))
    return out


def search_probes() -> list[tuple[str, str]]:
    """`(repository path, query)` for every probe of the `search` profile."""
    return [
        (path.relative_to(ROOT).as_posix(), path.read_text(encoding="utf-8"))
        for path in sorted(SEARCH_PROBES.glob("*.powerquery"))
    ]


def search_fixtures() -> list[tuple[str, str]]:
    """`(repository path, query)` for every hunt of the corpus, its tag line removed."""
    return [
        (path.relative_to(ROOT).as_posix(), strip_tag(path.read_text(encoding="utf-8")))
        for path in sorted(SEARCH_CORPUS.glob("*.powerquery"))
    ]


def expected_of(path: str) -> tuple[set[str], str | None]:
    """What a probe's file name says: the error rules `pq_lint.py` reports on it, and the code the
    engine must report beyond them."""
    kind = pathlib.PurePosixPath(path).stem.partition("__")[0]
    if kind.startswith("ok_"):
        return set(), None
    if kind.startswith("engine_"):
        return set(), "s1ql_" + kind.removeprefix("engine_")
    return {"E_" + kind.upper()}, None


def error_rules(findings: Iterable[Mapping[str, str]]) -> set[str]:
    return {f["rule"] for f in findings if f["severity"] == "error"}


def check_probes(reference: Mapping[str, Iterable[Mapping[str, str]]]) -> list[str]:
    """The probes `pq_lint.py` does not judge as their names say, the names no map knows, and the
    rules of `SEARCH_RULES` with no probe."""
    problems = []
    probed: set[str] = set()
    codes = set(SEARCH_RULES.values()) | set(SEARCH_ENGINE_ONLY)
    for path, findings in sorted(reference.items()):
        rules, code = expected_of(path)
        if not rules <= set(SEARCH_RULES) or (code is not None and code not in codes):
            problems.append(f"{path}: its name is not a rule or a code of the oracle")
            continue
        found = error_rules(findings)
        if found != rules:
            says = ", ".join(sorted(found)) or "no error"
            problems.append(
                f"{path}: pq_lint.py reports {says}, not {', '.join(rules) or 'no error'}"
            )
        probed |= rules & found
    problems += [f"{rule}: no search probe" for rule in sorted(set(SEARCH_RULES) - probed)]
    return problems


class LiveCase(NamedTuple):
    """One query SentinelOne ran on a tenant (`pq_live_cases.json`)."""

    ident: str
    query: str
    refused: bool

    @property
    def key(self) -> str:
        """Its name in a report: the case's id, never its query, which stays theirs."""
        return f"live:{self.ident}"


def live_cases(text: str) -> list[LiveCase]:
    """The cases of the file: each query, and the query a case compares its result with, which ran
    or there would be no result. A case is refused when it expects the tenant's error."""
    out: list[LiveCase] = []
    for case in json.loads(text)["cases"]:
        expect: Mapping[str, Any] = case["expect"]
        out.append(LiveCase(case["id"], case["query"], "error_contains" in expect))
        if "with" in expect:
            out.append(LiveCase(f"{case['id']}#with", expect["with"], False))
    if len({case.ident for case in out}) != len(out):
        raise OracleError(f"{LIVE_CASES.name}: two cases have one id")
    return out


def hunt(query: str) -> str:
    """A Tide rule whose one hunt is the query: what makes the engine read it as a search."""
    lines = query.strip().splitlines()
    return (
        "name: S1QL oracle\n"
        "metadata:\n"
        "  uuid: 00000000-0000-4000-8000-000000000000\n"
        "  schema: rule::1.0\n"
        "response:\n"
        "  procedure:\n"
        "    searches:\n"
        "      - purpose: oracle\n"
        "        system: sentinel_one\n"
        "        query: |-\n"
        + "".join(f"          {line}\n" if line.strip() else "\n" for line in lines)
    )


def hunt_errors(binary: pathlib.Path, query: str) -> set[str]:
    """The error-severity `s1ql_*` codes the engine reports for the query as a hunt (the object's
    own findings, a missing key of the rule, are not the query's)."""
    with tempfile.TemporaryDirectory() as tmp:
        path = pathlib.Path(tmp) / "hunt.yaml"
        path.write_text(hunt(query), encoding="utf-8")
        done = subprocess.run(
            [str(binary), "analyze", "--language", "opentide-yaml", str(path)],
            capture_output=True,
            text=True,
            check=True,
        )
    return {
        d["code"]
        for d in json.loads(done.stdout)
        if d.get("severity") == "error" and d["code"].startswith("s1ql_")
    }


def engine_errors(binary: pathlib.Path, query: str) -> set[str]:
    """The error-severity codes the engine reports for the query."""
    with tempfile.NamedTemporaryFile("w", suffix=".s1ql", encoding="utf-8", delete=False) as f:
        f.write(query)
        name = f.name
    try:
        done = subprocess.run(
            [str(binary), "analyze", "--language", "s1ql", name],
            capture_output=True,
            text=True,
            check=True,
        )
    finally:
        os.unlink(name)
    return {d["code"] for d in json.loads(done.stdout) if d.get("severity") == "error"}


def compare(
    findings: Iterable[Mapping[str, str]], engine: set[str]
) -> tuple[dict[str, set[str]], dict[str, set[str]], str | None, set[str]]:
    """The two sides of one file.

    Returns the codes the reference reports and the engine does not (`missed`: code → the rules
    of `pq_lint.py` that report it), the codes the engine reports and the reference does not
    (`extra`: code → ``{""}``), why the file was only partly compared (or None), and the codes
    both report (`agreed`)."""
    rules = error_rules(findings)
    reference: dict[str, set[str]] = {}
    for rule in rules:
        if rule in RULES:
            reference.setdefault(RULES[rule], set()).add(rule)
        elif rule not in PIPELINE and rule not in TIDE_ONLY:
            raise OracleError(f"{rule}: an error rule of pq_lint.py that RULES does not place")
    ours = {c for c in engine if c not in ENGINE_ONLY}
    note: str | None = None
    if PIPE in reference or PIPE in ours:
        reference = {PIPE: reference[PIPE]} if PIPE in reference else {}
        ours &= {PIPE}
        note = "pipe"
    elif PARSE in ours:
        # `pq_lint.py` has no parser: a file the engine does not parse is outside the comparison,
        # but an unterminated string it reports must be the engine's parse error too.
        reference = {PARSE: reference[PARSE]} if PARSE in reference else {}
        ours = {PARSE}
        note = "unparsed"
        if PARSE not in reference:
            return {}, {}, note, set()
    missed = {c: r for c, r in reference.items() if c not in ours}
    extra = {c: {""} for c in ours if c not in reference}
    return missed, extra, note, set(reference) & ours


def search_reference(findings: Iterable[Mapping[str, str]]) -> dict[str, set[str]]:
    """The errors of `pq_lint.py` on a hunt, by the engine's code: code → the rules."""
    reference: dict[str, set[str]] = {}
    for rule in error_rules(findings):
        if rule not in SEARCH_RULES:
            raise OracleError(f"{rule}: pq_lint.py reports it on a hunt, SEARCH_RULES has it not")
        reference.setdefault(SEARCH_RULES[rule], set()).add(rule)
    return reference


def compare_search(
    path: str, findings: Iterable[Mapping[str, str]], engine: set[str]
) -> tuple[dict[str, set[str]], dict[str, set[str]], set[str]]:
    """The two sides of one search probe: `missed` and `extra` as `compare` returns them, and the
    rules of `pq_lint.py` both sides report. An `engine_<code>` probe must have its code, and one
    of `SEARCH_ENGINE_ONLY` is no difference: the reference cannot have it."""
    reference = search_reference(findings)
    missed = {c: r for c, r in reference.items() if c not in engine}
    extra = {c: {""} for c in engine if c not in reference and c not in SEARCH_ENGINE_ONLY}
    wanted = expected_of(path)[1]
    if wanted is not None and wanted not in engine:
        missed.setdefault(wanted, set()).add("its name")
    return missed, extra, {r for c, rules in reference.items() if c in engine for r in rules}


def compare_live(
    case: LiveCase, findings: Iterable[Mapping[str, str]], engine: set[str]
) -> tuple[dict[str, set[str]], dict[str, set[str]]]:
    """The tenant's verdict against the engine's: a refused query needs an error, a query that ran
    may have only those `pq_lint.py` reports on it (they run and match nothing, or everything). An
    error `pq_lint.py` reports is needed in both, unless the engine does not parse the query."""
    reference = search_reference(findings)
    missed = {} if PARSE in engine else {c: r for c, r in reference.items() if c not in engine}
    extra: dict[str, set[str]] = {}
    if case.refused:
        if not engine:
            missed = {REFUSED: set()}
    else:
        extra = {c: {""} for c in engine if c not in reference}
    for code, ident in SEARCH_ENGINE_ONLY.items():
        if ident == case.ident and code not in engine:
            missed[code] = {"the tenant"}
    return missed, extra


def ledger(path: pathlib.Path = EXCEPTIONS) -> dict[tuple[str, str], str]:
    """`(path or live case, engine code)` → the id of the `[[s1ql]]` entry that lists it."""
    doc = tomllib.loads(path.read_text(encoding="utf-8"))
    codes = {*RULES.values(), *SEARCH_RULES.values(), *SEARCH_ENGINE_ONLY}
    out: dict[tuple[str, str], str] = {}
    for entry in doc.get("s1ql", []):
        name = entry.get("id")
        paths, cases = entry.get("paths", []), entry.get("cases", [])
        if not name or not entry.get("reason") or bool(paths) == bool(cases):
            raise OracleError(f"[[s1ql]] {name}: an id, a reason and paths or cases are required")
        code = entry.get("code", REFUSED)
        rule = entry.get("rule", "")
        if code not in codes and not (cases and code == REFUSED):
            raise OracleError(f"[[s1ql]] {name}: `code` is not an engine code ({code!r})")
        if rule and code not in {
            RULES.get(rule, code if rule in PIPELINE else None),
            SEARCH_RULES.get(rule),
        }:
            raise OracleError(f"[[s1ql]] {name}: `rule` {rule} is not a rule of {code}")
        for listed in (*paths, *(f"live:{case}" for case in cases)):
            out[(listed, code)] = name
    return out


def judge(
    results: Sequence[tuple[str, dict[str, set[str]], dict[str, set[str]]]],
    listed: Mapping[tuple[str, str], str],
) -> tuple[list[str], list[str]]:
    """`(unlisted, stale)` lines for the files' differences and the ledger."""
    unlisted: list[str] = []
    seen: set[tuple[str, str]] = set()
    for path, missed, extra in results:
        for code, rules in sorted(missed.items()):
            seen.add((path, code))
            if (path, code) not in listed:
                unlisted.append(
                    f"{path}: the tenant refuses the query, the engine reports no error"
                    if code == REFUSED
                    else f"{path}: pq_lint.py reports {'/'.join(sorted(rules))}, "
                    f"the engine does not report {code}"
                )
        for code in sorted(extra):
            seen.add((path, code))
            if (path, code) not in listed:
                other = "the tenant ran the query" if path.startswith("live:") else "not pq_lint.py"
                unlisted.append(f"{path}: the engine reports {code}, {other}")
    stale = [
        f"{path} {code or 'refused'} ({name}) agrees now: delete it from exceptions.toml"
        for (path, code), name in sorted(listed.items())
        if (path, code) not in seen
    ]
    return unlisted, stale


def unexercised_codes(agreed: set[str]) -> list[str]:
    """The engine codes of `RULES` that no file shows both sides reporting: a rule the oracle
    would pass without ever comparing it."""
    return sorted(set(RULES.values()) - agreed)


def toml_for(unlisted: Sequence[str]) -> str:
    """The unlisted differences as `[[s1ql]]` entries to start from."""
    out = []
    for item in unlisted:
        path, _, text = item.partition(": ")
        match = re.search(r"s1ql_\w+", text)
        code = f'code = "{match.group(0)}"\n' if match else ""
        case = path.removeprefix("live:")
        where = f'paths = ["{path}"]' if case == path else f'cases = ["{case}"]'
        out.append(f'[[s1ql]]\nid = "TODO"\nreason = "TODO"\n{code}{where}\n')
    return "\n".join(out)


Differences = list[tuple[str, dict[str, set[str]], dict[str, set[str]]]]


def rule_differences(
    script: pathlib.Path, binary: pathlib.Path, pool: concurrent.futures.Executor
) -> tuple[Differences, dict[str, int], set[str]]:
    """The `rule` profile: every file's differences, how many files were partly compared and why,
    and the codes both sides report."""
    cases = corpus()
    reference: dict[str, list[dict]] = {}
    for rule_type in ("events", "correlation"):
        chosen = [c for c in cases if c[2] == rule_type]
        found = run_pq_lint(script, [c[1] for c in chosen], rule_type)
        reference.update({c[0]: f for c, f in zip(chosen, found, strict=True)})
    ours = list(pool.map(lambda case: engine_errors(binary, case[1]), cases))
    results: Differences = []
    notes: dict[str, int] = {}
    agreed: set[str] = set()
    for (path, _, _), engine in zip(cases, ours, strict=True):
        missed, extra, note, both = compare(reference[path], engine)
        if note:
            notes[note] = notes.get(note, 0) + 1
        agreed |= both
        results.append((path, missed, extra))
    return results, notes, agreed


def search_differences(
    findings: Mapping[str, list[dict]],
    script: pathlib.Path,
    live: Sequence[LiveCase],
    binary: pathlib.Path,
    pool: concurrent.futures.Executor,
) -> tuple[Differences, Differences, set[str]]:
    """The `search` profile: the differences on the probes and on the live cases, and the rules of
    `pq_lint.py` both sides report on a probe."""
    probes = search_probes()
    ours = list(pool.map(lambda probe: hunt_errors(binary, probe[1]), probes))
    on_probes: Differences = []
    agreed: set[str] = set()
    for (path, _), engine in zip(probes, ours, strict=True):
        missed, extra, both = compare_search(path, findings[path], engine)
        agreed |= both
        on_probes.append((path, missed, extra))
    fixtures = search_fixtures()
    linted = run_pq_lint(script, [query for _, query in fixtures], None)
    ours = list(pool.map(lambda fixture: hunt_errors(binary, fixture[1]), fixtures))
    for (path, _), found, engine in zip(fixtures, linted, ours, strict=True):
        if PARSE not in engine:
            missed, extra, _ = compare_search(path, found, engine)
            on_probes.append((path, missed, extra))
    on_live: Differences = []
    linted = run_pq_lint(script, [case.query for case in live], None)
    ours = list(pool.map(lambda case: hunt_errors(binary, case.query), live))
    for case, found, engine in zip(live, linted, ours, strict=True):
        on_live.append((case.key, *compare_live(case, found, engine)))
    return on_probes, on_live, agreed


def tally(results: Differences) -> str:
    differing = sum(1 for _, m, e in results if m or e)
    return f"{len(results) - differing} agree, {differing} differ"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--binary", type=pathlib.Path, default=ROOT / "target/debug/opentide-lsp")
    ap.add_argument("--ai-siem", type=pathlib.Path, help="read the references from this checkout")
    ap.add_argument("--report", type=pathlib.Path)
    ap.add_argument("--probes", action="store_true", help="check the search probes, no binary")
    ap.add_argument("--self-test", action="store_true", help="check the oracle itself, offline")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    script = fetch(PQ_LINT, args.ai_siem)
    live = live_cases(fetch(LIVE_CASES, args.ai_siem).read_text(encoding="utf-8"))
    probes = search_probes()
    findings = dict(
        zip([p for p, _ in probes], run_pq_lint(script, [q for _, q in probes], None), strict=True)
    )
    problems = check_catalogue(reference_rules(script)) + check_probes(findings)
    idents = {case.ident for case in live}
    problems += [
        f"{ident}: not a case of {LIVE_CASES.name} (SEARCH_ENGINE_ONLY)"
        for ident in SEARCH_ENGINE_ONLY.values()
        if ident is not None and ident not in idents
    ]
    if problems:
        print("\n".join(problems))
        return 1
    if args.probes:
        refused = sum(case.refused for case in live)
        print(
            f"s1ql: pq_lint.py {PQ_LINT_VERSION} judges the {len(probes)} search probes as their "
            f"names say; {len(live)} live queries, {refused} refused by the tenant"
        )
        return 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as pool:
        rule, notes, agreed = rule_differences(script, args.binary, pool)
        on_probes, on_live, searched = search_differences(findings, script, live, args.binary, pool)
    results = [*rule, *on_probes, *on_live]
    unlisted, stale = judge(results, ledger())
    unexercised = unexercised_codes(agreed)
    unexercised += [f"{r} (search)" for r in sorted(set(SEARCH_RULES) - searched)]
    print(
        f"s1ql: {len(rule)} rule bodies against pq_lint.py {PQ_LINT_VERSION} "
        f"({PQ_LINT_COMMIT[:12]}), {tally(rule)}; compared on the pipe alone: "
        f"{notes.get('pipe', 0)}, not parsed by the engine, outside the comparison: "
        f"{notes.get('unparsed', 0)}"
    )
    print(
        f"s1ql: {len(on_probes)} hunts (probes and corpus) against pq_lint.py, {tally(on_probes)}"
    )
    print(f"s1ql: {len(on_live)} queries SentinelOne ran on a tenant, {tally(on_live)}")
    print(f"s1ql: {len(unlisted)} differences unlisted, {len(stale)} entries stale")
    for item in unlisted:
        print(f"  unlisted: {item}")
    for item in stale:
        print(f"  stale: {item}")
    for code in unexercised:
        print(f"  unexercised: no file has both sides reporting {code}: add a probe")
    if args.report:
        args.report.write_text(
            json.dumps(
                {
                    "reference": {
                        "commit": PQ_LINT_COMMIT,
                        "sha256": {r.name: r.sha256 for r in (PQ_LINT, LIVE_CASES)},
                        "version": PQ_LINT_VERSION,
                    },
                    "files": len(rule),
                    "hunts": len(on_probes),
                    "live_queries": len(on_live),
                    "differ": sum(1 for _, m, e in results if m or e),
                    "unlisted": unlisted,
                    "stale": stale,
                    "unexercised": unexercised,
                    "notes": notes,
                },
                indent=2,
            ),
            encoding="utf-8",
        )
    if unlisted:
        print("\nTOML to start from:")
        print(toml_for(unlisted))
    compared("oracle.s1ql.rules", len(rule) - notes.get("unparsed", 0))
    compared("oracle.s1ql.hunts", len(on_probes))
    compared("oracle.s1ql.live", len(on_live))
    return 1 if unlisted or stale or unexercised else 0


def self_test() -> int:
    """The oracle's own logic, with no network and no engine: the pin, the comparison, the
    ledger, the corpus."""
    failures: list[str] = []

    def check(name: str, ok: bool) -> None:
        if not ok:
            failures.append(name)

    def finding(rule: str, severity: str = "error") -> dict[str, str]:
        return {"rule": rule, "severity": severity}

    # The pin: the right bytes pass, any other fail.
    data = b"print('x')\n"
    good = Reference("dir/x.py", hashlib.sha256(data).hexdigest())
    verify(data, good)
    try:
        verify(data + b"#", good)
        check("a tampered download is refused", False)
    except OracleError:
        pass
    check(
        "the pin is a commit and a SHA-256",
        re.fullmatch(r"[0-9a-f]{40}", PQ_LINT_COMMIT) is not None
        and all(
            re.fullmatch(r"[0-9a-f]{64}", r.sha256) is not None
            and PQ_LINT_COMMIT in r.url
            and r.url.startswith("https://raw.githubusercontent.com/")
            for r in (PQ_LINT, LIVE_CASES)
        ),
    )
    with tempfile.TemporaryDirectory() as tmp:
        checkout = pathlib.Path(tmp)
        (checkout / "dir").mkdir()
        (checkout / good.path).write_bytes(data)
        check("a checkout's file is read", fetch(good, checkout) == checkout / good.path)
        (checkout / good.path).write_bytes(data + b"#")
        try:
            fetch(good, checkout)
            check("a checkout at another commit is refused", False)
        except OracleError:
            pass

    # The comparison.
    missed, extra, note, _ = compare([finding("E_NULL_EQ")], {"s1ql_null_comparison"})
    check("an agreement", not missed and not extra and note is None)
    missed, extra, _, _ = compare([finding("E_NULL_EQ")], set())
    check("the engine misses an error", missed == {"s1ql_null_comparison": {"E_NULL_EQ"}})
    missed, extra, _, _ = compare([], {"s1ql_bare_star"})
    check("the engine reports one more", extra == {"s1ql_bare_star": {""}} and not missed)
    missed, extra, _, _ = compare(
        [finding("E_BARE_NEGATION"), finding("E_NOT_IN")], {"s1ql_unparenthesised_negation"}
    )
    check("two rules, one code", not missed and not extra)
    missed, extra, _, _ = compare([finding("W_REGEX_DOT", "warning")], set())
    check("a warning is not compared", not missed and not extra)
    missed, extra, note, _ = compare(
        [finding("E_EVENTS_PIPE"), finding("E_NULL_EQ")], {PIPE, "s1ql_bare_star"}
    )
    check(
        "a file with a pipe is compared on the pipe alone",
        not missed and not extra and note == "pipe",
    )
    missed, extra, _, _ = compare([finding("E_EVENTS_PIPE")], {PARSE})
    check("a pipe the engine does not report is a difference", PIPE in missed)
    missed, extra, note, _ = compare([finding("E_BARE_STAR")], {PARSE})
    check(
        "an unparsed file is outside the comparison",
        not missed and not extra and note == "unparsed",
    )
    missed, extra, _, _ = compare([finding("E_BACKSLASH_QUOTE")], set())
    check("an unterminated string the engine accepts is a difference", PARSE in missed)
    missed, extra, _, _ = compare([finding("E_BACKSLASH_QUOTE")], {PARSE})
    check("an unterminated string is the engine's parse error", not missed and not extra)
    missed, extra, _, _ = compare([finding("E_HEAD"), finding("E_SUBQUERY_TOO_LONG")], set())
    check("pipeline and Tide-only rules are not compared", not missed and not extra)
    missed, extra, _, _ = compare([], {"s1ql_regex_too_long"})
    check("an engine-only error is not compared", not missed and not extra)
    try:
        compare([finding("E_NEW_RULE")], set())
        check("an unplaced rule fails", False)
    except OracleError:
        pass

    check(
        "agreement is recorded",
        compare([finding("E_NOT_STAR")], {"s1ql_not_star"})[3] == {"s1ql_not_star"}
        and compare([finding("E_BACKSLASH_QUOTE")], {PARSE})[3] == {PARSE},
    )
    check("a rule no file exercises is found", unexercised_codes({PIPE}) != [])
    check("every rule exercised passes", unexercised_codes(set(RULES.values())) == [])

    # The ledger and the catalogue.
    check(
        "the maps are disjoint",
        not (set(RULES) & PIPELINE) and not (set(RULES) & TIDE_ONLY) and not (PIPELINE & TIDE_ONLY),
    )
    check("every code is an s1ql code", all(c.startswith("s1ql_") for c in RULES.values()))
    check("a hunt's rules are placed once", not set(SEARCH_RULES) & set(SEARCH_OUT))
    check(
        "a rule moved to a hunt was a pipeline's",
        set(SEARCH_RULES) - set(RULES) <= PIPELINE
        and set(SEARCH_OUT) - PIPELINE - TIDE_ONLY == {"E_EVENTS_PIPE", "E_SHORTCUT_FIELD"},
    )
    catalogue = dict.fromkeys((*RULES, *PIPELINE, *TIDE_ONLY), "error")
    check("a full catalogue is placed", not check_catalogue(catalogue))
    check("a new error rule is found", bool(check_catalogue({**catalogue, "E_NEW": "error"})))
    check(
        "a removed rule is found",
        bool(check_catalogue({k: v for k, v in catalogue.items() if k != "E_HEAD"})),
    )
    unlisted, stale = judge(
        [("a.s1ql", {"s1ql_bare_star": {"E_BARE_STAR"}}, {})],
        {("a.s1ql", "s1ql_bare_star"): "listed", ("b.s1ql", "s1ql_backtick"): "gone"},
    )
    check("a listed difference passes and a gone one is stale", not unlisted and len(stale) == 1)
    unlisted, stale = judge([("a.s1ql", {}, {"s1ql_not_star": {""}})], {})
    check("an unlisted difference is reported", len(unlisted) == 1 and not stale)
    with tempfile.TemporaryDirectory() as tmp:
        bad = pathlib.Path(tmp) / "exceptions.toml"
        bad.write_text('[[s1ql]]\nid = "x"\ncode = "s1ql_bare_star"\npaths = ["a"]\n')
        try:
            ledger(bad)
            check("an entry without a reason is refused", False)
        except OracleError:
            pass
        good_case = '[[s1ql]]\nid = "x"\nreason = "r"\ncases = ["some-case"]\n'
        bad.write_text(good_case)
        check("a live case is listed by its id", ledger(bad) == {("live:some-case", REFUSED): "x"})
        for name, text in (
            ("a path without a code", good_case.replace("cases", "paths")),
            ("paths and cases in one entry", good_case + 'paths = ["a"]\n'),
            ("an unknown code", good_case + 'code = "s1ql_nothing"\n'),
        ):
            bad.write_text(text)
            try:
                ledger(bad)
                check(f"{name} is refused", False)
            except OracleError:
                pass
    listed = ledger()  # the repository's own entries are well formed
    check(
        "every listed file exists",
        all(p.startswith("live:") or (ROOT / p).is_file() for p, _ in listed),
    )

    # The search profile.
    probe = "crates/x/search/head.powerquery"
    missed, extra, both = compare_search(probe, [finding("E_HEAD")], {"s1ql_unknown_command"})
    check("a search agreement", not missed and not extra and both == {"E_HEAD"})
    missed, extra, both = compare_search(probe, [finding("E_HEAD")], {PARSE})
    check(
        "a probe the engine does not parse is a difference",
        set(missed) == {"s1ql_unknown_command"} and set(extra) == {PARSE} and not both,
    )
    missed, extra, both = compare_search(
        "x/union_position.powerquery", [finding("E_UNION_POSITION")], {"s1ql_command_position"}
    )
    check("three rules of one code are exercised one by one", both == {"E_UNION_POSITION"})
    missed, extra, _ = compare_search("x/engine_subquery_position.powerquery", [], set())
    check("an engine-only error that is gone is a difference", set(missed) != set())
    missed, extra, _ = compare_search(
        "x/engine_subquery_position__a.powerquery", [], {"s1ql_subquery_position"}
    )
    check("an engine-only error is no difference", not missed and not extra)
    try:
        compare_search(probe, [finding("E_SCHEDULED_NOLIMIT")], set())
        check("a scheduled rule's error on a hunt fails", False)
    except OracleError:
        pass
    check(
        "a probe's name says what it is for",
        expected_of("a/ok_x.powerquery") == (set(), None)
        and expected_of("a/dot_quote__let.powerquery") == ({"E_DOT_QUOTE"}, None)
        and expected_of("a/engine_dot_quote__x.powerquery") == (set(), "s1ql_dot_quote"),
    )
    names = {path: [finding(r) for r in expected_of(path)[0]] for path, _ in search_probes()}
    check("every probe is named, every rule has one", not check_probes(names))
    wrong = {**names, next(p for p in names if "/ok_" in p): [finding("E_HEAD")]}
    check("a probe pq_lint.py judges otherwise is found", len(check_probes(wrong)) == 1)
    check(
        "a rule with no probe is found",
        bool(check_probes({p: f for p, f in names.items() if "/head" not in p})),
    )

    # The live cases.
    cases_json = json.dumps(
        {
            "cases": [
                {"id": "no", "query": "a", "expect": {"error_contains": "x"}},
                {"id": "zero", "query": "b", "expect": {"compare": "count_lt", "with": "c"}},
            ]
        }
    )
    refused, ran, other = live_cases(cases_json)
    check(
        "a case and the query it is compared with",
        refused == ("no", "a", True) and ran == ("zero", "b", False) and other.ident == "zero#with",
    )
    check(
        "a refused case needs an error", compare_live(refused, [], set()) == ({REFUSED: set()}, {})
    )
    check("any error will do", compare_live(refused, [], {PARSE}) == ({}, {}))
    check("a case that ran has none", compare_live(ran, [], {PARSE}) == ({}, {PARSE: {""}}))
    check(
        "but the ones pq_lint.py reports",
        compare_live(ran, [finding("E_ANYCASE_EQ")], {"s1ql_anycase_eq"}) == ({}, {})
        and compare_live(ran, [finding("E_ANYCASE_EQ")], set())
        == ({"s1ql_anycase_eq": {"E_ANYCASE_EQ"}}, {}),
    )
    after_group = LiveCase("sq-after-group-rejected", "", True)
    check(
        "an engine-only code is held by its live case",
        compare_live(after_group, [], {"s1ql_subquery_position"}) == ({}, {})
        and set(compare_live(after_group, [], {PARSE})[0]) == {"s1ql_subquery_position"},
    )
    unlisted, stale = judge(
        [("live:a", {REFUSED: set()}, {}), ("live:b", {}, {PARSE: {""}})],
        {("live:a", REFUSED): "e"},
    )
    check("a live difference is listed by its case", len(unlisted) == 1 and not stale)
    check("the TOML to start from names the case", 'cases = ["b"]' in toml_for(unlisted))
    text = hunt("a = 'x\\'\n\n| limit 1\n")
    check(
        "a hunt holds the query's lines",
        "system: sentinel_one" in text and "          a = 'x\\'\n\n          | limit 1\n" in text,
    )

    # The corpus.
    check("the tag line is removed", strip_tag("// prod:x valid\na = 1\n") == "a = 1\n")
    check("the hunts of the corpus are found", len(search_fixtures()) >= 60)
    types = rule_types()
    check(
        "SOURCES.md says the type of the 12 bodies",
        len(types) == 12 and set(types.values()) == {"events", "correlation"},
    )
    cases = corpus()
    check(
        "the corpus is found",
        len(cases) >= 80 and all(t in ("events", "correlation") for *_, t in cases),
    )
    check(
        "a correlation twin is a correlation file",
        any(
            p.endswith("endpoint-recovery-tampering-subquery-2.broken.s1ql") and t == "correlation"
            for p, _, t in cases
        ),
    )
    check(
        "no fixture is read with its tag line",
        not any(q.startswith("// prod:") for _, q, _ in cases),
    )

    for failure in failures:
        print(f"self-test failed: {failure}")
    if not failures:
        print("s1ql oracle self-test: ok")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
