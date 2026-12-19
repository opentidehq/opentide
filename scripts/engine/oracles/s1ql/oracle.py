#!/usr/bin/env python3
"""S1QL oracle: the engine's verdicts against SentinelOne's `pq_lint.py`, file by file.

SentinelOne publishes no grammar and no parser. `pq_lint.py` (stdlib-only Python, AGPL-3.0,
version 1.2.3), the offline linter of SentinelOne's `ai-siem` repository, is the reference:
every one of its rules is a behaviour its authors measured on a live tenant (an HTTP 400 or 500,
a query that returns no rows, a rule that is accepted and never matches). It is the contract the
specification (`specs/languages/s1ql-1.0.md`, "The oracle") names, and the table of
`s1ql_*` diagnostics there pairs each `pq_lint.py` rule with the engine's code.

`pq_lint.py` is never vendored and never imported. It is fetched at run time from
raw.githubusercontent.com at one pinned commit, its SHA-256 checked before it runs (into
`.cache/`, not committed), and run as a child process: `python3 -I pq_lint.py --jsonl FILE
--type events` (or `--type correlation`). Nothing derived from it ships.

Corpus (each file one query):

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

A difference fails unless a ``[[s1ql]]`` entry of ``crates/testdata/oracles/exceptions.toml``
lists the file in ``paths`` with the engine's ``code`` (and the ``rule`` of `pq_lint.py` it
concerns) and a ``reason``; a listed pair that agrees fails as stale. The check refuses a pin
that moved: every error rule of `pq_lint.py --rules` must be in ``RULES``, ``PIPELINE`` or
``TIDE_ONLY``, and each of those must still exist.

Usage:
    python3 scripts/engine/oracles/s1ql/oracle.py [--binary target/debug/opentide-lsp] \\
        [--report report.json]
    python3 scripts/engine/oracles/s1ql/oracle.py --self-test      # no network, no binary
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

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORPUS = ROOT / "crates/testdata/corpus/s1ql"
EXTERNAL = ROOT / "crates/testdata/conformance/external/s1ql"
PROBES = ROOT / "crates/testdata/oracles/s1ql"
SOURCES = EXTERNAL / "SOURCES.md"
EXCEPTIONS = ROOT / "crates/testdata/oracles/exceptions.toml"
CACHE = HERE / ".cache"

#: Sentinel-One/ai-siem, the commit the specification pins (`pq_lint.py` 1.2.3).
PQ_LINT_REPO = "Sentinel-One/ai-siem"
PQ_LINT_COMMIT = "f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a"
PQ_LINT_PATH = "plugins/s1-secops-skills/skills/powerquery/scripts/pq_lint.py"
PQ_LINT_URL = f"https://raw.githubusercontent.com/{PQ_LINT_REPO}/{PQ_LINT_COMMIT}/{PQ_LINT_PATH}"
PQ_LINT_SHA256 = "562a304836e907d6e64e2272e2765c1a8ce8888cb062c272183f2c5f1d7d3ba4"
PQ_LINT_VERSION = "1.2.3"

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


class OracleError(Exception):
    """The oracle cannot run: the reference is wrong, missing, or answered nothing."""


def verify(data: bytes, expected: str = PQ_LINT_SHA256) -> None:
    """Refuse bytes whose SHA-256 is not the pinned one."""
    digest = hashlib.sha256(data).hexdigest()
    if digest != expected:
        raise OracleError(f"pq_lint.py: SHA-256 {digest}, expected {expected}")


def fetch_pq_lint(cache: pathlib.Path = CACHE) -> pathlib.Path:
    """`.cache/pq_lint.py` at the pinned commit, its hash checked (a cached copy too)."""
    target = cache / "pq_lint.py"
    if target.exists():
        try:
            verify(target.read_bytes())
            return target
        except OracleError:
            pass  # a stale or tampered cache: fetch again
    cache.mkdir(exist_ok=True)
    with urllib.request.urlopen(PQ_LINT_URL, timeout=60) as response:
        data = response.read()
    verify(data)
    target.write_bytes(data)
    return target


def run_pq_lint(script: pathlib.Path, queries: Sequence[str], rule_type: str) -> list[list[dict]]:
    """`pq_lint.py --type <rule_type>` on each query: its findings. A child process (the
    reference is never imported), in isolated mode, one JSON object per query."""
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
                "--type",
                rule_type,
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
    for rule, severity in sorted(rules.items()):
        if severity == "error" and rule not in placed:
            problems.append(f"{rule}: an error rule of pq_lint.py that RULES does not place")
    for rule in sorted(placed):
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
        text = strip_tag(path.read_text(encoding="utf-8"))
        out.append((path.relative_to(ROOT).as_posix(), text, "events"))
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
    rules = {f["rule"] for f in findings if f["severity"] == "error"}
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


def ledger(path: pathlib.Path = EXCEPTIONS) -> dict[tuple[str, str], str]:
    """`(path, engine code)` → the id of the `[[s1ql]]` entry that lists it."""
    doc = tomllib.loads(path.read_text(encoding="utf-8"))
    out: dict[tuple[str, str], str] = {}
    for entry in doc.get("s1ql", []):
        name = entry.get("id")
        if not name or not entry.get("reason") or not entry.get("paths"):
            raise OracleError(f"[[s1ql]] {name}: an id, a reason and paths are required")
        code = entry.get("code", "")
        rule = entry.get("rule", "")
        if code not in set(RULES.values()):
            raise OracleError(f"[[s1ql]] {name}: `code` is not an engine code ({code!r})")
        if rule and RULES.get(rule, code if rule in PIPELINE else None) != code:
            raise OracleError(f"[[s1ql]] {name}: `rule` {rule} is not a rule of {code}")
        for listed in entry["paths"]:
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
                    f"{path}: pq_lint.py reports {'/'.join(sorted(rules))}, "
                    f"the engine does not report {code}"
                )
        for code in sorted(extra):
            seen.add((path, code))
            if (path, code) not in listed:
                unlisted.append(f"{path}: the engine reports {code}, pq_lint.py does not")
    stale = [
        f"{path} {code} ({name}) agrees now: delete it from exceptions.toml"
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
        code = match.group(0) if match else "TODO"
        out.append(f'[[s1ql]]\nid = "TODO"\nreason = "TODO"\ncode = "{code}"\npaths = ["{path}"]\n')
    return "\n".join(out)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--binary", type=pathlib.Path, default=ROOT / "target/debug/opentide-lsp")
    ap.add_argument("--report", type=pathlib.Path)
    ap.add_argument("--self-test", action="store_true", help="check the oracle itself, offline")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    script = fetch_pq_lint()
    problems = check_catalogue(reference_rules(script))
    if problems:
        print("\n".join(problems))
        return 1
    cases = corpus()
    reference: dict[str, list[dict]] = {}
    for rule_type in ("events", "correlation"):
        chosen = [c for c in cases if c[2] == rule_type]
        found = run_pq_lint(script, [c[1] for c in chosen], rule_type)
        reference.update({c[0]: f for c, f in zip(chosen, found, strict=True)})
    with concurrent.futures.ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as pool:
        ours = list(pool.map(lambda case: engine_errors(args.binary, case[1]), cases))
    results = []
    notes: dict[str, int] = {}
    agreed: set[str] = set()
    for (path, _, _), engine in zip(cases, ours, strict=True):
        missed, extra, note, both = compare(reference[path], engine)
        if note:
            notes[note] = notes.get(note, 0) + 1
        agreed |= both
        results.append((path, missed, extra))
    unlisted, stale = judge(results, ledger())
    unexercised = unexercised_codes(agreed)
    differing = sum(1 for _, m, e in results if m or e)
    print(
        f"s1ql: {len(cases)} files against pq_lint.py {PQ_LINT_VERSION} "
        f"({PQ_LINT_COMMIT[:12]}), {len(cases) - differing} agree, {differing} differ "
        f"({len(unlisted)} unlisted); compared on the pipe alone: {notes.get('pipe', 0)}, "
        f"not parsed by the engine, outside the comparison: {notes.get('unparsed', 0)}"
    )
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
                        "sha256": PQ_LINT_SHA256,
                        "version": PQ_LINT_VERSION,
                    },
                    "files": len(cases),
                    "differ": differing,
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
    verify(data, hashlib.sha256(data).hexdigest())
    try:
        verify(data + b"#")
        check("a tampered download is refused", False)
    except OracleError:
        pass
    check(
        "the pin is a commit and a SHA-256",
        re.fullmatch(r"[0-9a-f]{40}", PQ_LINT_COMMIT) is not None
        and re.fullmatch(r"[0-9a-f]{64}", PQ_LINT_SHA256) is not None
        and PQ_LINT_COMMIT in PQ_LINT_URL
        and PQ_LINT_URL.startswith("https://raw.githubusercontent.com/"),
    )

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
    ledger()  # the repository's own entries are well formed

    # The corpus.
    check("the tag line is removed", strip_tag("// prod:x valid\na = 1\n") == "a = 1\n")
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
