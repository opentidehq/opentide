#!/usr/bin/env python3
"""Every short query of a language, through the engine and through the vendor's parser (#4791).

    short.py kql kuery lucene esql eql
    short.py spl                        (a running Splunk: splunk/start.sh)

The corpora and the fuzzers visit a grammar unevenly: `where not a` was refused through 1.4.1.
This writes out every sequence of up to `length` tokens of a small alphabet, one alphabet per
construct (`short.toml`, beside this file), and asks both sides about each. One process per side
reads the queries line by line, so a million take a few minutes. Splunk is asked over its REST API,
about a hundred queries a second, so its alphabets are smaller.

The two disagree when:

- the engine reports a syntax error (oracle.py's REJECT) on a query the vendor accepts, or
- the engine reports no error of any kind on a query the vendor refuses.

A disagreement passes only when a pattern under `short` in crates/testdata/oracles/exceptions.toml
matches it, in an entry whose `ours` is the engine's verdict on it. A pattern fails when it matches
no disagreement, and when it matches a query both sides accept: it says more than its reason does.

The shortest disagreements are printed: one that contains another is left out. A run fails when a
construct has no query the vendor accepts, and when it compared fewer than its minimum
(scripts/ci/minimums.toml).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import dataclasses
import itertools
import json
import os
import pathlib
import re
import subprocess
import sys
import tomllib
from collections.abc import Callable, Iterator

ROOT = pathlib.Path(__file__).resolve().parents[3]
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
sys.path.insert(0, str(ROOT / "scripts/ci"))
import oracle  # noqa: E402  (the references, their pins and what the engine's codes mean)
from compared import compared  # noqa: E402

CONSTRUCTS = pathlib.Path(__file__).resolve().parent / "short.toml"
LANGUAGES = ("eql", "esql", "kql", "kuery", "lucene", "spl")
#: How many of the shortest disagreements a run prints.
SHOWN = 40


@dataclasses.dataclass(frozen=True)
class Construct:
    """One alphabet: every sequence of 1 to `length` of its tokens, in each of its frames."""

    name: str
    tokens: tuple[str, ...]
    length: int
    join: str = " "
    frames: tuple[str, ...] = ("{}",)
    #: Only what the vendor's parser refuses is compared: it accepts more than the vendor runs.
    refusals_only: bool = False
    #: Only what the vendor accepts is compared: it also refuses what parses (Splunk checks the
    #: types of an `eval` and the arguments of each command).
    acceptances_only: bool = False

    def queries(self) -> Iterator[str]:
        for length in range(1, self.length + 1):
            for sequence in itertools.product(self.tokens, repeat=length):
                text = self.join.join(sequence)
                for frame in self.frames:
                    yield frame.replace("{}", text)


@dataclasses.dataclass(frozen=True)
class Known:
    """A pattern of exceptions.toml: queries on which the two are known to disagree."""

    entry: str
    ours: str
    pattern: re.Pattern[str]


@dataclasses.dataclass(frozen=True)
class Verdict:
    """What the two sides said of one query: the error of each, or None."""

    query: str
    ours_syntax: str | None
    ours_any: str | None
    theirs: str | None

    @property
    def disagreement(self) -> str | None:
        """The engine's side of a disagreement (`rejects` or `accepts`), or None."""
        if self.theirs is None:
            return "rejects" if self.ours_syntax is not None else None
        return "accepts" if self.ours_any is None else None


def constructs(language: str, path: pathlib.Path = CONSTRUCTS) -> list[Construct]:
    found = []
    for entry in tomllib.loads(path.read_text(encoding="utf-8")).get(language, []):
        construct = Construct(
            name=entry["name"],
            tokens=tuple(entry["tokens"]),
            length=entry["length"],
            join=entry.get("join", " "),
            frames=tuple(entry.get("frames", ("{}",))),
            refusals_only=entry.get("refusals_only", False),
            acceptances_only=entry.get("acceptances_only", False),
        )
        for text in (*construct.tokens, *construct.frames, construct.join):
            if "\n" in text:
                sys.exit(f"[[{language}]] {construct.name}: a query is one line")
        if any("{}" not in frame for frame in construct.frames):
            sys.exit(f"[[{language}]] {construct.name}: a frame has no {{}}")
        found.append(construct)
    return found


def known(language: str, path: pathlib.Path = oracle.EXCEPTIONS) -> list[Known]:
    found = []
    for entry in tomllib.loads(path.read_text(encoding="utf-8")).get(language, []):
        patterns = entry.get("short", [])
        if patterns and entry.get("ours") not in ("accepts", "rejects"):
            sys.exit(f"[[{language}]] {entry.get('id')}: `short` needs `ours`, accepts or rejects")
        found += [Known(entry["id"], entry["ours"], re.compile(p)) for p in patterns]
    return found


def lines(command: list[str], queries: list[str]) -> list[str]:
    """The command's answer to each query, one line each; the queries are shared among
    as many processes as there are processors."""

    def ask(part: list[str]) -> list[str]:
        run = subprocess.run(
            command,
            input="\n".join(part) + "\n",
            capture_output=True,
            encoding="utf-8",
            check=False,
        )
        answers = run.stdout.splitlines()
        if run.returncode != 0 or len(answers) != len(part):
            sys.exit(
                f"{command[0]} answered {len(answers)} of {len(part)} queries and exited "
                f"{run.returncode}: {run.stderr.strip()[-2000:]}"
            )
        return answers

    size = -(-len(queries) // (os.cpu_count() or 1))
    parts = [queries[i : i + size] for i in range(0, len(queries), size)]
    with concurrent.futures.ThreadPoolExecutor(max(1, len(parts))) as pool:
        return [answer for answers in pool.map(ask, parts) for answer in answers]


def engine(language: str) -> list[str]:
    """The command that answers for the engine (crates/opentide-analysis/examples/verdicts.rs)."""
    run = subprocess.run(
        [
            *("cargo", "build", "--quiet", "--message-format=json"),
            *("-p", "opentide-analysis", "--example", "verdicts"),
        ],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    )
    built = [json.loads(line).get("executable") for line in run.stdout.splitlines()]
    return [next(path for path in built if path), language]


def splunk(queries: list[str]) -> list[str]:
    """Splunk's answer to each query, as `lines` gives a vendor's."""
    server = oracle.Splunk()
    server.wait(600)
    for macro in tomllib.loads(oracle.MACROS.read_text(encoding="utf-8"))["macros"]:
        server.define_macro(macro["name"], macro.get("args", []), macro["definition"])

    def ask(query: str) -> str:
        # Splunk runs authored text as if it began with `search` (docs/engine/spl/README.md).
        errors = server.parse(query if query.startswith("|") else f"search {query}")
        return f"ERR\t{' '.join(errors[0].split())}" if errors else "OK"

    with concurrent.futures.ThreadPoolExecutor(16) as pool:
        return list(pool.map(ask, queries))


def reference(language: str) -> list[str]:
    """The command that answers for the vendor."""
    if language == "kql":
        return oracle.kusto_command("lines")
    return [*oracle.elastic_runner(language), "-"]


def verdicts(language: str, queries: list[str]) -> list[Verdict]:
    ours = lines(engine(language), queries)
    theirs = splunk(queries) if language == "spl" else lines(reference(language), queries)
    found = []
    for query, our, their in zip(queries, ours, theirs, strict=True):
        diagnostics = [
            {"severity": severity, "code": code, "message": message}
            for severity, code, message in json.loads(our)
        ]
        syntax = oracle.rejected_by_ours(language, diagnostics)
        errors = [f"{d['code']}: {d['message']}" for d in diagnostics if d["severity"] == "error"]
        word, _, message = their.partition("\t")
        if word not in ("OK", "ERR"):
            sys.exit(f"{oracle.REFERENCE[language]} answered {their!r} on {query!r}")
        found.append(
            Verdict(
                query,
                syntax[0] if syntax else None,
                (syntax or errors or [None])[0],
                None if word == "OK" else message or "error",
            )
        )
    return found


def shortest(found: list[Verdict]) -> list[Verdict]:
    """The disagreements that contain no shorter one with the same side."""
    kept: list[Verdict] = []
    for verdict in sorted(found, key=lambda v: (len(v.query), v.query)):
        if not any(
            k.query in verdict.query and k.disagreement == verdict.disagreement for k in kept
        ):
            kept.append(verdict)
    return kept


def judge(language: str, found: list[Verdict], patterns: list[Known]) -> list[str]:
    """What fails the run: the shortest disagreements no pattern lists, and the patterns that
    list nothing or too much."""
    vendor = oracle.REFERENCE[language]
    differ: list[Verdict] = []
    used: set[Known] = set()
    broad: dict[Known, str] = {}
    for verdict in found:
        side = verdict.disagreement
        if side is None and verdict.theirs is not None:
            continue
        matching = [p for p in patterns if p.pattern.search(verdict.query)]
        if side is None:
            for pattern in matching:
                broad[pattern] = min(broad.get(pattern, verdict.query), verdict.query, key=len)
            continue
        listing = [p for p in matching if p.ours == side]
        used.update(listing)
        if not listing:
            differ.append(verdict)
    errors = [
        f"exception {p.entry}: `{p.pattern.pattern}` also matches a query both accept: {query}"
        for p, query in broad.items()
    ]
    short = shortest(differ)
    for verdict in short[:SHOWN]:
        errors.append(
            f"{verdict.query}: ours accepts, {vendor} rejects ({verdict.theirs})"
            if verdict.disagreement == "accepts"
            else f"{verdict.query}: ours rejects ({verdict.ours_syntax}), {vendor} accepts"
        )
    if differ:
        errors.append(
            f"{len(differ)} unlisted disagreements, {len(short)} of them the shortest of their "
            f"kind; {min(len(short), SHOWN)} shown"
        )
    errors += [
        f"exception {p.entry}: `{p.pattern.pattern}` matches no disagreement; remove it"
        for p in patterns
        if p not in used
    ]
    return errors


def check(
    language: str,
    alphabet: list[Construct],
    patterns: list[Known],
    ask: Callable[[str, list[str]], list[Verdict]] = verdicts,
) -> tuple[int, list[str]]:
    """How many queries were compared, and what fails."""
    by_construct = {c.name: list(dict.fromkeys(c.queries())) for c in alphabet}
    queries = list(dict.fromkeys(q for found in by_construct.values() for q in found))
    found = ask(language, queries)
    accepted = {v.query for v in found if v.theirs is None}
    accepts = {q for c in alphabet if not c.refusals_only for q in by_construct[c.name]}
    refuses = {q for c in alphabet if not c.acceptances_only for q in by_construct[c.name]}
    judged = [v for v in found if v.query in (accepts if v.theirs is None else refuses)]
    errors = judge(language, judged, patterns)
    for name, texts in by_construct.items():
        taken = sum(q in accepted for q in texts)
        print(f"{language} {name}: {len(texts)} queries, {taken} of them accepted by the vendor")
        if not taken:
            errors.append(f"{name}: {oracle.REFERENCE[language]} accepts none of its queries")
    differ = sum(v.disagreement is not None for v in judged)
    print(f"{oracle.REFERENCE[language]}: {len(found)} short {language} queries, {differ} differ")
    return len(found), errors


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("languages", nargs="+", choices=LANGUAGES)
    failed = False
    for language in parser.parse_args().languages:
        count, errors = check(language, constructs(language), known(language))
        for error in errors:
            print(f"error: {language}: {error}", file=sys.stderr)
        failed |= bool(errors)
        compared(f"oracle.{language}.short", count)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
