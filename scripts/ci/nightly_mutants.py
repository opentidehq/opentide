"""Mutation testing of each night's new code (mutants.yml).

The workflow runs cargo-mutants on the Rust lines that changed since the last
night it tested, never on the whole workspace, and files an issue for each
survivor nobody has reported yet. Nothing here runs on a pull request.

    plan    The base (the commit the last night tested, from its `mutants-state`
            artifact; without one, the last commit a day before the head), the
            diff base..head of the `.rs` files (a file an earlier night did not
            finish, from that night's base) without the lines
            that only moved, and its mutants (`cargo mutants --list`). The night
            takes the whole files that fit its shards, those that waited for days
            first (in half of them), then tonight's, and leaves the others to the
            next. The shards are cut by each package's measured cost per mutant (the
            last night's `costs`, else SEED_SECONDS): a package that needs more than
            one shard's time gets shards of its own
            (`--package P --shard k/n`), the others share shards. Writes the diff,
            `bases.json`, `planned.json`, `deferred.json`, `shards.json` and
            `costs.json` to --out and its outputs to GITHUB_OUTPUT. A state it
            cannot read fails it.
    shard-args
            One shard's arguments for cargo-mutants (`--package`, `--shard`),
            one a line, from the plan's `shards.json`.
    exclude-args
            The `--exclude-re` arguments that keep the proved functions out of
            the night's mutants, one a line (below, "Proved code"); the plan
            and every shard pass them, so the plan counts what the shards run.
            With `--select`, the `--re` arguments that keep only them in: the
            spec-gap night (below).
    report  Reads the shards' `mutants.out` folders, drops the survivors whose
            code the Linux test build does not compile (behind a `cfg` for
            another platform or a feature off by default, or in a module
            declared under one) and those an issue already holds (a hidden key
            per survivor: its file, function and description, not its line),
            groups the rest by the pull request that wrote their line (git
            blame) and files one issue per group (`--file-issues`). Writes
            `state.json`, the next night's base, the files to carry (those with a
            planned mutant no shard tested, and the plan's deferred ones) and each
            package's cost per mutant (the plan's, updated with the night's
            measurements), unless no shard reported.

The spec-gap night (`plan --kind spec`, `report --kind spec`, #4122) is the same
machinery on the other side of that line: cargo-mutants on the proved functions only,
with `cargo xtask verify -p <crate>` ahead of the tests (scripts/ci/mutants-spec-cargo.sh),
so that a mutant the proof rejects is caught and one that still verifies AND passes the
package's tests is a spec gap: the contract says too little about the code. It has its
own base (`spec-gaps-state`), shards and report, and files issues labelled `mutants`
titled "Spec gap", with their own hidden marker.

Survivors never fail the workflow: only an error of this script or of a shard
does.

Environment: ``GITHUB_REPOSITORY``, ``GH_TOKEN`` for the gh command line,
``BASE_BRANCH`` (default ``development``), ``GITHUB_SERVER_URL``,
``GITHUB_RUN_ID``, ``GITHUB_OUTPUT`` and ``GITHUB_STEP_SUMMARY``.

The standard library only.
"""

from __future__ import annotations

import argparse
import bisect
import hashlib
import json
import math
import os
import re
import subprocess
import sys
import tomllib
from collections import Counter
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from fnmatch import fnmatch
from functools import cache
from pathlib import Path
from typing import Any

#: The artifact the report leaves for the next night: the commit it tested, and
#: the files it did not finish, with the base they were diffed from (they are
#: diffed from it again).
STATE_ARTIFACT = "mutants-state"  # TESTS.state_artifact
STATE_FILE = "state.json"
STATE_SCHEMA = 2
#: The plan's record of the base each carried file was diffed from.
BASES_FILE = "bases.json"
#: The plan's mutants, their names by file, and the files it left to the next night, each with
#: its base.
PLANNED_FILE = "planned.json"
DEFERRED_FILE = "deferred.json"
#: The days after which a carried file goes before the night's own, in half its shards: the
#: largest never fit behind them.
FIRST_DAYS = 4
#: The days after which it is late: it takes the room the others leave, and one issue names it.
LATE_DAYS = 7
#: The label of every issue this files; its hidden keys are the ones already reported.
LABEL = "mutants"


@dataclass(frozen=True)
class Kind:
    """One of the nightly's two mutation runs: what its base, its shards' artifacts and its
    issues are called."""

    #: `plan --kind` and `report --kind`.
    name: str
    #: The artifact holding its next night's base.
    state_artifact: str
    #: Its shards' artifacts are `<prefix>-<index>`.
    shard_prefix: str
    #: The hidden marker of its issues: `<!-- NAME: key key -->`.
    marker: str
    #: The title of its one issue on late files, by which the next night finds it.
    late_title: str

    @property
    def pattern(self) -> re.Pattern[str]:
        """The marker as `known_keys` reads it."""
        return re.compile(rf"<!-- {re.escape(self.marker)}: ([0-9a-f ]+) -->")


#: The tests' night: the unproved code, killed by the package's tests.
TESTS = Kind("tests", "mutants-state", "mutants-shard", "mutants-keys",
             "Mutation testing: files no night has finished")  # fmt: skip
#: The spec-gap night: the proved code, killed by the proof or by the tests.
SPEC = Kind("spec", "spec-gaps-state", "spec-shard", "spec-gap-keys",
            "Spec gaps: files no night has finished")  # fmt: skip
KINDS = {kind.name: kind for kind in (TESTS, SPEC)}
#: The time a shard's mutants are planned to take, in seconds: mutants.yml's
#: 100-minute box (MUTANTS_MINUTES), less 15 minutes for the build and the
#: baseline (an `opentide-cli` shard's took 10), less 15% for the estimate's error.
BOX_MINUTES = 100
SHARD_SECONDS = (BOX_MINUTES - 15) * 60 * 85 // 100
#: Seconds per mutant (build and test, unviable ones included) by package, as run
#: 47460346599 measured them on the nightly's runners: the costs the plan uses for
#: a package until a night's report has measured it.
SEED_SECONDS: dict[str, float] = {
    "opentide-analysis": 35.1, "opentide-cassette": 15.4, "opentide-cli": 76.9,
    "opentide-compile": 16.6, "opentide-connectors": 34.6, "opentide-core": 4.7,
    "opentide-cql": 117.9, "opentide-datadog": 2.3, "opentide-dataset": 1.2,
    "opentide-ecs": 3.1, "opentide-eql": 8.2, "opentide-esql": 8.2,
    "opentide-exabeam": 6.9, "opentide-falco": 36.9, "opentide-highlight": 4.2,
    "opentide-kql": 23.8, "opentide-kuery": 2.2, "opentide-lsp": 38.0,
    "opentide-lucene": 51.1, "opentide-parse": 9.3, "opentide-schema": 33.9,
    "opentide-spl": 27.9, "opentide-workspace": 20.9, "opentide-yara": 5.1,
    "opentide-yaral": 7.8,
}  # fmt: skip
#: The cost of a package nothing has measured: above most packages' (a guess too
#: high only costs a shard; one too low loses mutants to the box).
DEFAULT_SECONDS = 40.0
#: How many earlier mutants a package's cost weighs as at most against a night's
#: measurement, so that a package that got slower is planned for within days.
COST_HISTORY = 100
#: How many mutants a seed (or DEFAULT_SECONDS) and a cost measured on a few
#: mutants weigh as at least: a night that reached two fast unviable mutants of a
#: slow package must not plan it as fast.
SEED_WEIGHT = 20
#: The plan's shards and the costs it used, for the shards and the report.
SHARDS_FILE = "shards.json"
COSTS_FILE = "costs.json"
#: The most shards a kind runs in a night, all at once.
MAX_SHARDS = 16
#: How far back the base goes without a state: one night.
FALLBACK_HOURS = 24
#: The most issues a night files; the other groups go into one more issue.
MAX_ISSUES = 10
#: The most late files the issue on them lists.
LATE_ROWS = 200
#: More new survivors than this in one night is a sign of a broken run (a test
#: suite that stopped running, a build without tests): one issue says so.
MAX_NEW = 300
#: The exit statuses of a shard that reported: cargo-mutants' success (0),
#: missed mutants (2), timeouts (3), the time box's interruption (124) and a
#: kill (137: ten minutes after the interruption, or the kernel's): each leaves
#: the outcomes it reached, and the rest are carried to the next night.
REPORTED = {0, 2, 3, 124, 137}
#: The outcome files of `mutants.out`, one mutant name a line.
OUTCOMES = ("caught", "missed", "timeout", "unviable")
#: The marker each issue carries: its survivors' keys, separated by spaces.
KEY_MARKER = re.compile(r"<!-- mutants-keys: ([0-9a-f ]+) -->")
#: A mutant's name: `<file>:<line>:<column>: <description>`.
NAME = re.compile(r"^(?P<file>.+?):(?P<line>\d+):(?P<column>\d+): (?P<description>.+)$")
#: A squash merge's subject ends with its pull request's number.
SQUASH = re.compile(r"\(#(\d+)\)\s*$")

Run = Callable[..., str]


def run(*argv: str, cwd: Path | None = None, stdin: str | None = None) -> str:
    """Run a command and return its standard output."""
    return subprocess.run(
        list(argv), check=True, capture_output=True, text=True, cwd=cwd, input=stdin
    ).stdout


def gh(*argv: str, cwd: Path | None = None, stdin: str | None = None) -> str:
    """Run `gh` with `argv` (`api ...`, `run download ...`) and return its standard output.

    The callers name the subcommand, not the program: `run` alone would look
    for an executable called `api`.
    """
    return run("gh", *argv, cwd=cwd, stdin=stdin)


# --- Mutants -------------------------------------------------------------------


@dataclass(frozen=True)
class Mutant:
    """One mutant of cargo-mutants' `mutants.json` (or `--list --json`)."""

    name: str
    package: str
    file: str
    line: int
    function: str
    description: str
    diff: str = ""
    #: The last line of what the mutant replaces (a whole body spans the function's);
    #: 0 when the listing gives none, read as `line`.
    end_line: int = 0

    @classmethod
    def from_json(cls, entry: Mapping[str, Any]) -> Mutant:
        match = NAME.match(str(entry["name"]))
        if match is None:
            raise ValueError(f"not a mutant name: {entry['name']!r}")
        function = entry.get("function") or {}
        return cls(
            name=str(entry["name"]),
            package=str(entry.get("package", "")),
            file=str(entry.get("file") or match["file"]),
            line=int(entry.get("span", {}).get("start", {}).get("line") or match["line"]),
            function=str(function.get("function_name", "")),
            description=match["description"],
            diff=str(entry.get("diff", "")),
            end_line=int(entry.get("span", {}).get("end", {}).get("line") or 0),
        )


def keys(mutants: Iterable[Mutant]) -> dict[str, str]:
    """Each mutant's key, by name: its file, function and description, not its line.

    Two mutants alike but for their place (one `==` twice in a function) are
    told apart by their order among the file's mutants, which survives edits
    elsewhere: give it every mutant of the file (`cargo mutants --list -f`), not
    only those of a diff, or the order depends on which lines the night changed.
    """
    seen: dict[tuple[str, str, str], int] = {}
    found: dict[str, str] = {}
    for mutant in sorted(mutants, key=lambda m: (m.file, m.line, m.name)):
        identity = (mutant.file, mutant.function, mutant.description)
        occurrence = seen.get(identity, 0)
        seen[identity] = occurrence + 1
        text = "\n".join((*identity, str(occurrence)))
        found[mutant.name] = hashlib.sha256(text.encode()).hexdigest()[:16]
    return found


@dataclass
class Shard:
    """What one shard left: its mutants, their outcomes and its exit status."""

    index: int
    listed: list[Mutant]
    outcomes: dict[str, str]
    status: int | None
    #: Seconds each tested mutant took (build and test), by name.
    seconds: dict[str, float] = field(default_factory=dict)
    #: Seconds the build and baseline took.
    baseline: float = 0.0
    #: Tests (`<binary> <test>`) whose baseline failed once and passed on the re-run.
    flaky: list[str] = field(default_factory=list)

    @property
    def reported(self) -> bool:
        return self.status in REPORTED

    @property
    def unreached(self) -> list[Mutant]:
        return [m for m in self.listed if m.name not in self.outcomes]


def read_shard(folder: Path, index: int) -> Shard:
    """A shard's artifact: `status` (its exit status) and `mutants.out/`."""
    out = folder / "mutants.out"
    listed_path = out / "mutants.json"
    listed = (
        [Mutant.from_json(e) for e in json.loads(listed_path.read_text(encoding="utf-8"))]
        if listed_path.is_file()
        else []
    )
    outcomes: dict[str, str] = {}
    for outcome in OUTCOMES:
        path = out / f"{outcome}.txt"
        if path.is_file():
            for line in path.read_text(encoding="utf-8").splitlines():
                if line.strip():
                    outcomes[line.strip()] = outcome
    status_path = folder / "status"
    text = status_path.read_text(encoding="utf-8").strip() if status_path.is_file() else ""
    seconds, baseline = read_durations(out / "outcomes.json")
    flaky_path = folder / "flaky"
    flaky = flaky_path.read_text(encoding="utf-8").split("\n") if flaky_path.is_file() else []
    return Shard(index, listed, outcomes, int(text) if text.isdigit() else None, seconds, baseline,
                 [name.strip() for name in flaky if name.strip()])  # fmt: skip


def read_shards(root: Path, prefix: str, count: int) -> list[Shard]:
    """The shards' artifacts under `root`, each in its folder `<prefix>-<index>`, or in `root`
    itself when it is the only one (download-artifact puts a single match there)."""
    if count == 1 and not (root / f"{prefix}-0").is_dir():
        return [read_shard(root, 0)]
    return [read_shard(root / f"{prefix}-{index}", index) for index in range(count)]


def read_durations(path: Path) -> tuple[dict[str, float], float]:
    """Each mutant's seconds (its phases' durations) and the baseline's, from `outcomes.json`."""
    if not path.is_file():
        return {}, 0.0
    seconds: dict[str, float] = {}
    baseline = 0.0
    for outcome in json.loads(path.read_text(encoding="utf-8")).get("outcomes", []):
        spent = sum(float(p.get("duration") or 0) for p in outcome.get("phase_results", []))
        scenario = outcome.get("scenario")
        if scenario == "Baseline":
            baseline += spent
        elif isinstance(scenario, dict) and "Mutant" in scenario:
            seconds[str(scenario["Mutant"]["name"])] = spent
    return seconds, baseline


# --- Code the Linux test build does not compile --------------------------------

#: A build's `cfg` names, each with its values (None: a name with none, as `unix`).
Cfgs = Mapping[str, set[str] | None]

#: The `cfg` names and values true in the nightly's test build (x86_64 Linux,
#: glibc, the dev profile, `cfg(test)`: cargo-mutants runs the unit tests, so code
#: under `cfg(any(target_os = "wasi", test))` is tested). Anything else is false;
#: code under `cfg(not(test))` no test compiles.
LINUX: dict[str, set[str] | None] = {
    "unix": None,
    "test": None,
    "debug_assertions": None,
    "target_vendor": {"unknown"},
    "target_os": {"linux"},
    "target_family": {"unix"},
    "target_arch": {"x86_64"},
    "target_env": {"gnu"},
    "target_pointer_width": {"64"},
    "target_endian": {"little"},
    "target_has_atomic": {"8", "16", "32", "64", "ptr"},
    "panic": {"unwind"},
}

_TOKEN = re.compile(
    r'\s*(?:(?P<word>[A-Za-z_][A-Za-z0-9_]*)|(?P<string>"[^"]*")|(?P<punct>[(),=]))'
)


def evaluate_cfg(predicate: str, features: set[str], cfgs: Cfgs = LINUX) -> bool:
    """Whether a `cfg(...)` predicate holds on the runner with `features` on, in a build
    whose `cfg` names and values are `cfgs` (the nightly's test build by default)."""
    tokens: list[str] = []
    position = 0
    text = predicate.strip()
    while position < len(text):
        match = _TOKEN.match(text, position)
        if match is None or match.end() == position:
            raise ValueError(f"cannot read cfg({predicate})")
        tokens.append(match.group(match.lastgroup or "word"))
        position = match.end()
    index = 0

    def expression() -> bool:
        nonlocal index
        word = tokens[index]
        index += 1
        if word in {"all", "any", "not"} and index < len(tokens) and tokens[index] == "(":
            index += 1
            values: list[bool] = []
            while tokens[index] != ")":
                values.append(expression())
                if tokens[index] == ",":
                    index += 1
            index += 1
            if word == "all":
                return all(values)
            if word == "any":
                return any(values)
            return not values[0]
        if index < len(tokens) and tokens[index] == "=":
            value = tokens[index + 1].strip('"')
            index += 2
            if word == "feature":
                return value in features
            known = cfgs.get(word)
            return known is not None and value in known
        return word in cfgs and cfgs[word] is None

    result = expression()
    if index != len(tokens):
        raise ValueError(f"cannot read cfg({predicate})")
    return result


def _skip_literal(text: str, i: int) -> int:
    """The offset after the string, char literal or comment at `i` (or `i`, if none)."""
    if text.startswith("//", i):
        end = text.find("\n", i)
        return len(text) if end < 0 else end
    if text.startswith("/*", i):
        depth, j = 0, i
        while j < len(text):
            if text.startswith("/*", j):
                depth, j = depth + 1, j + 2
            elif text.startswith("*/", j):
                depth, j = depth - 1, j + 2
                if depth == 0:
                    return j
            else:
                j += 1
        return len(text)
    raw = re.match(r'b?r(#*)"', text[i : i + 260])
    if raw is not None and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
        closing = '"' + raw.group(1)
        end = text.find(closing, i + raw.end())
        return len(text) if end < 0 else end + len(closing)
    if text[i] == '"':
        j = i + 1
        while j < len(text) and text[j] != '"':
            j += 2 if text[j] == "\\" else 1
        return j + 1
    if text[i] == "'":
        # A char literal ('{', '\n', '\u{7b}'), not a lifetime ('a).
        literal = re.match(r"'(?:\\u\{[0-9a-fA-F]+\}|\\.|[^\\'])'", text[i : i + 12])
        if literal is not None:
            return i + literal.end()
    return i


def _closing(text: str, start: int) -> int:
    """The offset after the bracket that closes the one at `start`."""
    depth, i = 0, start
    while i < len(text):
        after = _skip_literal(text, i)
        if after != i:
            i = after
            continue
        if text[i] in "([{":
            depth += 1
        elif text[i] in ")]}":
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    return len(text)


#: The words an item starts with whose commas at depth 0 do not end it (`fn f<A, B>`).
_ITEMS = re.compile(
    r"\s*(?:pub(?:\s*\([^)]*\))?\s+)?(?:fn|impl|mod|struct|enum|trait|union|const|static|"
    r"type|unsafe|async|extern|use|let|macro_rules|default)\b"
)


def _item_end(text: str, start: int) -> int:
    """The end of the item or statement at `start`, its attributes and comments first.

    An item ends at its first `;` or at the `}` closing its first `{`; a field, a
    variant or a match arm also at a `,`; anything at the `}` of the block around it.
    """
    i = start
    while True:  # Attributes and comments before the item itself.
        while i < len(text) and text[i].isspace():
            i += 1
        after = _skip_literal(text, i)
        if after != i:
            i = after
        elif text.startswith("#[", i) or text.startswith("#![", i):
            i = _closing(text, text.index("[", i))
        else:
            break
    commas_end = _ITEMS.match(text, i) is None
    # `let a = if c { .. } else { .. };`: a statement ends at its `;` only.
    statement = re.match(r"\s*let\b", text[i : i + 8]) is not None
    depth = 0
    while i < len(text):
        after = _skip_literal(text, i)
        if after != i:
            i = after
            continue
        char = text[i]
        if char in "([{":
            depth += 1
        elif char in ")]}":
            depth -= 1
            if depth < 0:
                return i
            if depth == 0 and char == "}" and not statement:
                return i + 1
        elif depth == 0 and (char == ";" or (char == "," and commas_end)):
            return i + 1
        i += 1
    return len(text)


_CFG = re.compile(r"#(!?)\[\s*cfg\s*\(")


def _code_before(text: str, end: int) -> bool:
    """Whether anything but comments, whitespace and attributes precedes `end`."""
    i = 0
    while i < end:
        if text[i].isspace():
            i += 1
        elif text.startswith("//", i) or text.startswith("/*", i):
            i = _skip_literal(text, i)
        elif text.startswith("#![", i) or text.startswith("#[", i):
            i = _closing(text, text.index("[", i))
        else:
            return True
    return False


def gated_lines(source: str, features: set[str], cfgs: Cfgs = LINUX) -> list[tuple[int, int]]:
    """The line ranges (1-based, inclusive) under a `cfg` the build of `cfgs` drops."""
    ranges: list[tuple[int, int]] = []
    for match in _CFG.finditer(source):
        # Only an attribute at the start of its line: not one in a comment or a string.
        line_start = source.rfind("\n", 0, match.start()) + 1
        if source[line_start : match.start()].strip():
            continue
        open_paren = match.end() - 1
        close = _closing(source, open_paren)
        try:
            holds = evaluate_cfg(source[open_paren + 1 : close - 1], features, cfgs)
        except (ValueError, IndexError):
            continue
        if holds:
            continue
        if match.group(1):
            # #![cfg(...)] before any item gates the file; inside `mod x { }`, that
            # module, which this does not delimit: left in.
            if _code_before(source, match.start()):
                continue
            return [(1, max(len(source.splitlines()), 1))]
        end = _item_end(source, _closing(source, source.index("[", match.start())))
        first = source.count("\n", 0, match.start()) + 1
        ranges.append((first, source.count("\n", 0, max(end - 1, match.start())) + 1))
    return ranges


def default_features(metadata: Mapping[str, Any]) -> dict[str, set[str]]:
    """Each workspace package's features on by default (`cargo metadata --no-deps`)."""
    found: dict[str, set[str]] = {}
    for package in metadata.get("packages", []):
        table: Mapping[str, list[str]] = package.get("features", {})
        on: set[str] = set()
        pending = list(table.get("default", []))
        while pending:
            name = pending.pop()
            if name in on or "/" in name or name.startswith("dep:"):
                continue
            on.add(name)
            pending.extend(table.get(name, []))
        found[str(package["name"])] = on
    return found


def _gated_in(
    path: Path,
    features: set[str],
    cache: dict[Path, tuple[str, list[tuple[int, int]]]],
    cfgs: Cfgs = LINUX,
) -> tuple[str, list[tuple[int, int]]]:
    """A file's text and its gated line ranges, read once (a cache holds one `cfgs`)."""
    if path not in cache:
        source = path.read_text(encoding="utf-8", errors="replace") if path.is_file() else ""
        cache[path] = (source, gated_lines(source, features, cfgs))
    return cache[path]


def _module_gated(
    path: Path, read: Callable[[Path], tuple[str, Sequence[tuple[int, int]]]]
) -> bool | None:
    """Whether a `mod` declaration of the file, or of a module around it, is gated: in one of the
    line ranges `read` gives with a file's text. None when a declaration is not found.

    cargo-mutants follows every `mod name;` whatever its `cfg`, so the file of a
    module declared under `#[cfg(windows)]` is mutated, and nothing tests it.
    """
    current = path
    for _ in range(len(path.parts)):
        if current.name in {"lib.rs", "main.rs"}:
            return False
        nested = current.name == "mod.rs"
        name = current.parent.name if nested else current.stem
        folder = current.parent.parent if nested else current.parent
        declaration = re.compile(rf"\bmod\s+(?:r#)?{re.escape(name)}\s*;")
        candidates = [folder / "mod.rs", folder.with_suffix(".rs"), folder / "lib.rs",
                      folder / "main.rs"]  # fmt: skip
        parent = None
        for candidate in candidates:
            source, ranges = read(candidate)
            match = declaration.search(source)
            if match is None:
                continue
            line = source.count("\n", 0, match.start()) + 1
            if any(start <= line <= end for start, end in ranges):
                return True
            parent = candidate
            break
        if parent is None:
            return None
        current = parent
    return None


def is_gated(
    mutant: Mutant,
    root: Path,
    features: Mapping[str, set[str]],
    cache: dict[Path, tuple[str, list[tuple[int, int]]]] | None = None,
    cfgs: Cfgs = LINUX,
) -> bool:
    """Whether the mutant's line is code the runner's build of its package leaves out:
    under a false `cfg` in its file, or in a module declared under one. `cfgs` is that
    build's (the nightly's test build by default); a cache serves one `cfgs` only.

    The whole of what the mutant replaces must be gated: a body replaced whole starts
    at its first statement, which may be the only gated one (`#[cfg(test)] if .. { }`
    before the code every build runs)."""
    cache = {} if cache is None else cache
    on = features.get(mutant.package, set())
    path = root / mutant.file
    _, ranges = _gated_in(path, on, cache, cfgs)
    last = max(mutant.end_line, mutant.line)
    if any(start <= mutant.line and last <= end for start, end in ranges):
        return True
    return _module_gated(path, lambda file: _gated_in(file, on, cache, cfgs)) is True


# --- Plan ------------------------------------------------------------------------


def last_state(
    run_gh: Run, repo: str, branch: str, destination: Path, artifact: str = STATE_ARTIFACT
) -> dict[str, Any] | None:
    """The base branch's last reported night (its `state.json`), or None when it left none.

    An artifact that is listed but cannot be read is an error, not a missing
    state: falling back to a day then would skip the nights since that state.
    """
    listed = run_gh(
        "api",
        f"repos/{repo}/actions/artifacts?name={artifact}&per_page=30",
        "--jq",
        ".artifacts | map({id, expired, run: .workflow_run.id, "
        "branch: .workflow_run.head_branch, created: .created_at}) | .[] | @json",
    )
    artifacts = [json.loads(line) for line in listed.splitlines() if line.strip()]
    artifacts = [a for a in artifacts if a["branch"] == branch and not a["expired"]]
    if not artifacts:
        return None
    newest = max(artifacts, key=lambda a: a["created"])
    target = destination / str(newest["run"])
    run_gh(
        "run", "download", str(newest["run"]), "--repo", repo,
        "--name", artifact, "--dir", str(target),
    )  # fmt: skip
    state = json.loads((target / STATE_FILE).read_text(encoding="utf-8"))
    if state.get("schema") != STATE_SCHEMA or not re.fullmatch(r"[0-9a-f]{40}", state["sha"]):
        raise ValueError(f"{artifact} of run {newest['run']}: not a schema {STATE_SCHEMA} state")
    return state


def choose_base(
    state: str | None, head: str, git: Run, hours: int = FALLBACK_HOURS
) -> tuple[str | None, str]:
    """The base commit and why: the last night's, if it is behind `head`; else a day back."""
    if state is not None:
        try:
            git("git", "merge-base", "--is-ancestor", state, head)
            return state, "the last night's tested commit"
        except subprocess.CalledProcessError:
            pass
    stamp = int(git("git", "show", "-s", "--format=%ct", head).strip())
    before = git("git", "rev-list", "-1", f"--before={stamp - hours * 3600}", head).strip()
    reason = "no earlier night's state" if state is None else f"{state[:12]} is not behind the head"
    return (before or None), f"{reason}: the last commit {hours} h before the head"


def days_since(bases: Iterable[str], head: str, git: Run) -> dict[str, float]:
    """How many days before the head each base was committed."""
    stamps = {
        commit: int(git("git", "show", "-s", "--format=%ct", commit).strip())
        for commit in {head, *bases}
    }
    return {base: (stamps[head] - stamps[base]) / 86400 for base in bases}


def carried_files(
    pending: Mapping[str, str], last: str, head: str, git: Run
) -> tuple[dict[str, str], list[str]]:
    """The carried files still due, the oldest base first, each with its base, and those dropped.

    A file renamed since the `last` night is carried under its new name. One is dropped when it
    is gone or its base is no longer behind the head, never for its age.
    """
    names = git("git", "diff", "-M", "--diff-filter=R", "--name-status", last, head, "--", "*.rs")
    renamed = dict(line.split("\t")[1:] for line in names.splitlines())
    due: list[tuple[int, str, str]] = []
    dropped: list[str] = []
    for file, base in sorted(pending.items()):
        name = renamed.get(file, file)
        try:
            git("git", "merge-base", "--is-ancestor", base, head)
            git("git", "cat-file", "-e", f"{head}:{name}")
            when = int(git("git", "show", "-s", "--format=%ct", base).strip())
        except subprocess.CalledProcessError:
            dropped.append(file)
            continue
        due.append((when, name, base))
    return {name: base for _, name, base in sorted(due)}, dropped


# --- Moved lines -------------------------------------------------------------------

#: The letters and digits a run of added lines shares with removed ones to be a move and not a
#: coincidence (git's own bound for `--color-moved`).
MOVED = 20
_HUNK = re.compile(r"@@ -(\d+)(,0)?[,\d]* \+(\d+)(,0)?[,\d]* @@(.*)")
#: What opens lines that a night may not have mutated, or no test of it ran: an item under a `cfg`,
#: a test or a proof, and a macro's block (`verus! {`, `macro_rules! name {`).
_OPENS = re.compile(
    r"^[ \t]*(?:#\[\s*(?:cfg|cfg_attr|test|verus_\w+)\b|\w+!\s*\w*\s*\{)", re.MULTILINE
)


@dataclass
class Hunk:
    """One hunk of a file's diff: its first line on each side, its header's end and its body."""

    old: int
    new: int
    tail: str
    lines: list[str]

    def removed(self) -> Iterator[tuple[int, str]]:
        """The lines it removes: their number in the old file and their text, trimmed."""
        old = [line for line in self.lines if line[0] in " -"]
        return ((n, t[1:].strip()) for n, t in enumerate(old, self.old) if t[0] == "-")


def read_hunks(section: str) -> tuple[str, list[Hunk]]:
    """One file's diff as its header and its hunks."""
    header, *texts = re.split(r"^(?=@@ )", section, flags=re.MULTILINE)
    hunks: list[Hunk] = []
    for text in texts:
        first, *lines = text.removesuffix("\n").split("\n")
        match = _HUNK.fullmatch(first)
        if match is None:
            raise ValueError(f"not a hunk header: {first!r}")
        # A side with no line names the line before it.
        old, new = (int(match[i]) + (match[i + 1] is not None) for i in (1, 3))
        hunks.append(Hunk(old, new, match[5], lines))
    return header, hunks


def write_hunks(header: str, hunks: Sequence[Hunk]) -> str:
    """The diff of one file, its hunks counted again; empty when no line of it changed."""
    written: list[str] = []
    shift = 0
    for hunk in hunks:
        signs = [line[0] for line in hunk.lines]
        old, new = (signs.count(" ") + signs.count(sign) for sign in "-+")
        if "+" not in signs and "-" not in signs:
            continue
        written.append(
            f"@@ -{hunk.new - shift - (old == 0)},{old} +{hunk.new - (new == 0)},{new} @@"
            + "\n".join([hunk.tail, *hunk.lines])
            + "\n"
        )
        shift += new - old
    return header + "".join(written) if written else ""


def _letters(texts: Iterable[str]) -> int:
    return len(re.findall(r"[^\W_]", "".join(texts)))


def _in_doubt(text: str) -> list[tuple[int, int]]:
    """The line ranges (1-based, inclusive) of a source that may not have been tested code."""
    if re.search(r"^\s*#!\[\s*cfg\b", text, re.MULTILINE):
        return [(1, text.count("\n") + 1)]
    found: list[tuple[int, int]] = []
    end = 0
    while (opening := _OPENS.search(text, end)) is not None:
        end = max(_item_end(text, opening.start()), opening.end())
        found.append(
            (text.count("\n", 0, opening.start()) + 1, text.count("\n", 0, end) + 1),
        )
    return found


def _doubts(git: Run) -> Callable[[str, str], list[tuple[int, int]]]:
    """A function giving the ranges of a commit's file that may not have been tested code: all of
    it, when its module is declared in one or its declaration is not found."""

    @cache
    def files(commit: str) -> set[str]:
        return set(git("git", "ls-tree", "-r", "--full-tree", "--name-only", commit).splitlines())

    @cache
    def read(commit: str, path: Path) -> tuple[str, list[tuple[int, int]]]:
        name = path.as_posix()
        text = git("git", "show", f"{commit}:{name}") if name in files(commit) else ""
        return text, _in_doubt(text)

    @cache
    def ranges(commit: str, name: str) -> list[tuple[int, int]]:
        text, found = read(commit, Path(name))
        gated = _module_gated(Path(name), lambda path: read(commit, path))
        return found if gated is False else [(1, text.count("\n") + 1)]

    return ranges


def _crate(path: str) -> str | None:
    """The folder of the crate whose `src/` holds the file; None for a test, an example, a bench."""
    found = re.match(r"(.*?/)?src/", path)
    return (found[1] or "") if found else None


def without_moves(
    parts: Sequence[tuple[str, str]],
    head: str,
    doubts: Callable[[str, str], list[tuple[int, int]]],
    excluded: Sequence[str] = (),
) -> str:
    """The diffs of `parts` (each with the commit it starts from) to `head` as one, the lines that
    only moved turned into context, which cargo-mutants does not mutate: splitting a file is not
    new code (`git diff -M` knows only files moved whole).

    A run of added lines is a move when the night removed the same run elsewhere in the `src/` of
    the same crate (its tests are the ones that judged it), whatever its indentation. Each removed
    line pays for one added line, so a copy is new. In doubt a line is new: one that comes from, or
    goes to, a place where a night may not have tested it (`doubts`), and one of a file
    `.cargo/mutants.toml` excludes (`excluded`).

    Not git's `--color-moved`: it does not say where a run came from, and it cannot see one
    between a carried file and the rest, which are diffed from different commits.
    """
    sections = [(since, *read_hunks(text)) for since, diff in parts for text in cut(diff).values()]
    #: Each section's file at the head, its crate, and the texts each crate's files add.
    targets = [re.search(r"^\+\+\+ b/(.+)$", header, re.MULTILINE) for _, header, _ in sections]
    crates = [_crate(target[1]) if target else None for target in targets]
    texts: dict[str | None, set[str]] = {}
    for crate, (_, _, hunks) in zip(crates, sections, strict=True):
        texts.setdefault(crate, set()).update(
            line[1:].strip() for hunk in hunks for line in hunk.lines if line[0] == "+"
        )
    # The removed lines, trimmed, by section and number in the old file; and where each text was.
    gone: dict[tuple[int, int], str] = {}
    places: dict[tuple[str, str], list[tuple[int, int]]] = {}
    for at, (since, header, hunks) in enumerate(sections):
        source = re.search(r"^--- a/(.+)$", header, re.MULTILINE)
        crate = _crate(source[1]) if source else None
        if source is None or crate is None or any(fnmatch(source[1], g) for g in excluded):
            continue
        removed = [line for hunk in hunks for line in hunk.removed()]
        # Reading a file's items is slow: only one that shares enough lines to be a move's source.
        if _letters(text for _, text in removed if text in texts.get(crate, ())) < MOVED:
            continue
        doubtful = doubts(since, source[1])
        for number, text in removed:
            if not any(first <= number <= last for first, last in doubtful):
                gone[at, number] = text
                places.setdefault((crate, text), []).append((at, number))

    def shared(added: Sequence[str], start: int, at: int, number: int) -> int:
        """How many lines added from `start` on the night removed from line `number` on."""
        size = 0
        while gone.get((at, number + size)) == added[start + size]:
            size += 1
        return size

    for target, crate, hunk in (
        (target[1], crate, hunk)
        for target, crate, (_, _, hunks) in zip(targets, crates, sections, strict=True)
        if target is not None and crate is not None
        for hunk in hunks
    ):
        lines = hunk.lines
        # The added lines, trimmed; a newline, which no trimmed line equals, for any other.
        added = [line[1:].strip() if line[0] == "+" else "\n" for line in lines] + ["\n"]
        origin: dict[int, tuple[int, int]] = {}
        for start, text in enumerate(added):
            # A run starts at a line with a word in it: a `}` is in thousands of places.
            if start in origin or not re.search(r"\w", text):
                continue
            size, at, number = max(
                ((shared(added, start, *spot), *spot) for spot in places.get((crate, text), ())),
                default=(0, 0, 0),
            )
            if _letters(added[start : start + size]) >= MOVED:
                origin |= {start + n: (at, number + n) for n in range(size)}
                for n in range(size):
                    del gone[at, number + n]
        if origin and (doubtful := doubts(head, target)):
            number = hunk.new - 1
            for index, line in enumerate(lines):
                number += line[0] != "-"
                if any(first <= number <= last for first, last in doubtful):
                    origin.pop(index, None)
        for index, (at, number) in origin.items():
            # Beside a line it did not move with, a moved line stays new: code was put in, taken
            # out or put in another order there. An added line beside it says so itself.
            if all(
                origin.get(index + step, (at, number + step)) == (at, number + step)
                and (index + step in origin or lines[index + step][0] != " ")
                for step in (-1, 1)
                if 0 <= index + step < len(lines)
            ):
                lines[index] = " " + lines[index][1:]
    return "".join(write_hunks(header, hunks) for _, header, hunks in sections)


def cut(diff: str) -> dict[str, str]:
    """A diff by file (its path at the head, or the path it had), without the files it changes no
    line of."""
    files: dict[str, str] = {}
    for section in re.split(r"^(?=diff --git )", diff, flags=re.MULTILINE):
        header = section.split("\n@@ ", 1)[0]
        for path in re.findall(r"^(?:--- a|\+\+\+ b)/(.+)$", header, re.MULTILINE)[-1:]:
            files[path] = section
    return files


def excluded_globs(root: Path) -> list[str]:
    """The files `.cargo/mutants.toml` keeps out of every run."""
    settings = root / ".cargo" / "mutants.toml"
    if not settings.is_file():
        return []
    return tomllib.loads(settings.read_text(encoding="utf-8")).get("exclude_globs", [])


def night_diff(
    base: str, head: str, carried: Mapping[str, str], git: Run, excluded: Sequence[str] = ()
) -> str:
    """The `.rs` changes base..head, each carried file from its own, older base instead (`carried`
    names the oldest first), without the lines that only moved."""
    # -M: a moved file's unchanged lines are not new code. The whole diff from each base: git
    # sees a rename only with both names in it, and a line may have moved from any file.
    diff = ("git", "diff", "--no-ext-diff", "--no-color", "-M")
    changes = {
        since: cut(git(*diff, since, head, "--", "*.rs"))
        for since in dict.fromkeys([*carried.values(), base])
    }
    order = list(changes)
    doubts = _doubts(git)
    night = ""
    for at, since in enumerate(order):
        # A file an older night left has lines no night tested: moved from there, they are new.
        start = {file: order[min(at, order.index(own))] for file, own in carried.items()}
        parts = [
            (start.get(file, since), changes[start.get(file, since)].get(file, ""))
            for file in changes[since]
        ]
        sections = cut(without_moves(parts, head, doubts, excluded))
        night += "".join(
            text for file, text in sections.items() if carried.get(file, base) == since
        )
    return night


# --- Proved code -------------------------------------------------------------------

#: The workspace root, where `xtask/verus.toml` and `crates/` are.
ROOT = Path(__file__).resolve().parents[2]

_FN = re.compile(
    r"(?:pub(?:\s*\([^)]*\))?\s+)?(?:(?:const|async|unsafe|default)\s+|extern\s+(?:\"[^\"]*\"\s+)?)*"
    r"fn\s+(?P<name>[A-Za-z_]\w*)"
)
_IMPL = re.compile(r"(?:unsafe\s+)?impl\b")
_PROOF = re.compile(r"\bverus_(?:spec|verify)\b")
_MOD = re.compile(r"(?:pub(?:\s*\([^)]*\))?\s+)?mod\s+\w+\s*\{")


def _verifies(attrs: Sequence[str]) -> bool | None:
    """Whether the attributes put an item under Verus: `True` when its code is proved,
    `False` when it is trusted (`external`, `external_body`), `None` when they say nothing.

    `#[verus_spec(..)]` and `#[verus_verify]` are written outside `verus!`; inside it
    cargo-mutants mutates nothing, being inside a macro.
    """
    verdict: bool | None = None
    for attr in attrs:
        found = re.match(r"#\[\s*(verus_spec|verus_verify)\b(.*)\]\s*$", attr, re.DOTALL)
        if found is None:
            continue
        if found.group(1) == "verus_verify" and re.search(
            r"\bexternal(?:_body)?\b", found.group(2)
        ):
            return False
        verdict = True
    return verdict


def _owner(header: str) -> str:
    """The type an `impl` header is for: the last path segment before its generics."""
    header = re.sub(r"\bwhere\b.*", "", header, flags=re.DOTALL).strip()
    if header.startswith("<"):
        depth = 0
        for at, char in enumerate(header):
            depth += (char == "<") - (char == ">")
            if depth == 0:
                header = header[at + 1 :].strip()
                break
    if " for " in header:
        header = header.split(" for ", 1)[1]
    header = header.lstrip("&").removeprefix("mut ").strip()
    found = re.match(r"[\w:]+", header)
    return found.group(0).rsplit("::", 1)[-1] if found else ""


def _open_brace(text: str, start: int, end: int) -> int | None:
    """The offset of the first `{` at depth 0 in `text[start:end]`, outside literals."""
    depth, i = 0, start
    while i < end:
        after = _skip_literal(text, i)
        if after != i:
            i = after
            continue
        if text[i] in "([":
            depth += 1
        elif text[i] in ")]":
            depth -= 1
        elif text[i] == "{" and depth == 0:
            return i
        i += 1
    return None


def _proved_in(
    text: str, start: int, end: int, owner: str | None, proved_impl: bool | None
) -> list[tuple[str | None, str]]:
    """The proved functions among the items of `text[start:end]`, each with the type of
    its `impl` (`None` for a free function)."""
    found: list[tuple[str | None, str]] = []
    i = start
    while i < end:
        attrs: list[str] = []
        while i < end:  # Attributes and comments before the item itself.
            while i < end and text[i].isspace():
                i += 1
            if i >= end:
                break
            after = _skip_literal(text, i)
            if after != i:
                i = after
            elif text.startswith("#[", i) or text.startswith("#![", i):
                close = _closing(text, text.index("[", i))
                attrs.append(text[i:close])
                i = close
            else:
                break
        if i >= end:
            break
        item_end = min(_item_end(text, i), end)
        head = text[i:item_end]
        if function := _FN.match(head):
            says = _verifies(attrs)
            if says or (says is None and proved_impl):
                found.append((owner, function.group("name")))
        elif _IMPL.match(head):
            body = _open_brace(text, i, item_end)
            if body is not None:
                header = text[i:body].split("impl", 1)[1]
                found += _proved_in(text, body + 1, item_end - 1, _owner(header), _verifies(attrs))
        elif _MOD.match(head):
            body = text.index("{", i)
            found += _proved_in(text, body + 1, item_end - 1, None, None)
        i = max(item_end, i + 1)
    return found


def proved_functions(source: str) -> list[tuple[str | None, str]]:
    """The functions of `source` that Verus proves, as (type of their `impl`, name).

    A function is proved when it carries `#[verus_spec(..)]` or `#[verus_verify]`, or
    stands in an `impl` that carries `#[verus_verify]`, and neither says `external` or
    `external_body` (a trusted adapter is not proved: its tests are its check).
    """
    return sorted(
        set(_proved_in(source, 0, len(source), None, None)), key=lambda f: (f[0] or "", f[1])
    )


def verified_crates(root: Path) -> list[str]:
    """The crates `xtask/verus.toml` lists, none when the workspace has no such file."""
    pin = root / "xtask" / "verus.toml"
    if not pin.is_file():
        return []
    table = tomllib.loads(pin.read_text(encoding="utf-8"))
    return [str(name) for name in table["crates"]["verified"]]


def proved_exclusions(root: Path = ROOT) -> list[str]:
    """One `--exclude-re` pattern per file with proved functions, from the sources.

    Moving a proved function out of `verus!` into `#[verus_spec]` style (#4114) made it
    code cargo-mutants mutates, and a test cannot kill most of what it makes: the proof
    is the check there (a mutant that breaks it fails `cargo xtask verify`, one that does
    not is a hole in the contract: #4122, where Verus becomes the oracle). So the night
    mutates none of them. The list is read from the sources, never kept by hand, so that
    a function that gains a proof leaves the night and one that loses it comes back.
    """
    patterns: list[str] = []
    for name in verified_crates(root):
        crate = root / "crates" / name
        if not crate.is_dir():
            raise ValueError(f"xtask/verus.toml lists {name}, which has no directory under crates/")
        for file in sorted((crate / "src").rglob("*.rs")):
            source = file.read_text(encoding="utf-8")
            # Reading a file's items is slow: only one that names an attribute can have a proof.
            names = proved_functions(source) if _PROOF.search(source) else []
            if not names:
                continue
            owned = sorted({fn for owner, fn in names if owner is None})
            methods = sorted({(owner, fn) for owner, fn in names if owner is not None})
            where = [re.escape(fn) for fn in owned]
            where += [rf".*\b{re.escape(owner)}\b.*::{re.escape(fn)}" for owner, fn in methods]
            group = "|".join(where)
            relative = re.escape(file.relative_to(root).as_posix())
            # `replace f -> T with V` for a function with a result, `replace f with ()` for one
            # with none, and `.. in f` for what is mutated inside it.
            name = rf"(?:replace (?:{group})(?: -> | with \(\)$)|.* in (?:{group})$)"
            patterns.append(rf"^{relative}:\d+:\d+: {name}")
    return patterns


def exclusion_args(root: Path = ROOT) -> list[str]:
    """cargo-mutants' arguments that keep the proved functions out."""
    return [arg for pattern in proved_exclusions(root) for arg in ("--exclude-re", pattern)]


def selection_args(root: Path = ROOT) -> list[str]:
    """cargo-mutants' arguments that keep only the proved functions in (the spec-gap night).

    The same patterns as `exclusion_args`, passed as `--re`: cargo-mutants keeps a mutant
    whose name matches any of them. Empty when nothing is proved, and an empty selection
    selects every mutant, so a caller must not run cargo-mutants on it.
    """
    return [arg for pattern in proved_exclusions(root) for arg in ("--re", pattern)]


#: The seconds a spec-gap mutant is planned to take when its crate's proof budget is unknown:
#: `cargo xtask verify -p <crate>` (tests/bench/verus.toml) plus the crate's tests.
SPEC_DEFAULT_PROOF_SECONDS = 60.0


def spec_seeds(root: Path = ROOT) -> dict[str, float]:
    """Each verified crate's seconds per spec-gap mutant: its proof budget (the time of
    `cargo xtask verify -p <crate>` on CI's runner, tests/bench/verus.toml) and what a
    mutant of the tests' night costs it, since the tests run when the proof holds."""
    budgets: dict[str, Any] = {}
    path = root / "tests" / "bench" / "verus.toml"
    if path.is_file():
        budgets = tomllib.loads(path.read_text(encoding="utf-8")).get("budget", {})
    return {
        name: round(
            float(budgets.get(name, SPEC_DEFAULT_PROOF_SECONDS))
            + SEED_SECONDS.get(name, DEFAULT_SECONDS),
            1,
        )
        for name in verified_crates(root)
    }


# --- Shards by cost ----------------------------------------------------------------


@dataclass(frozen=True)
class ShardPlan:
    """One shard: its packages, its part of them (`--shard part/parts`) and its estimate."""

    packages: tuple[str, ...]
    part: int
    parts: int
    mutants: int
    seconds: float

    def to_json(self) -> dict[str, Any]:
        return {"packages": list(self.packages), "part": self.part, "parts": self.parts,
                "mutants": self.mutants, "seconds": round(self.seconds)}  # fmt: skip

    def arguments(self) -> list[str]:
        """cargo-mutants' arguments for this shard."""
        argv = [arg for package in self.packages for arg in ("--package", package)]
        return [*argv, "--shard", f"{self.part}/{self.parts}"] if self.parts > 1 else argv


def costs_from(
    measured: Mapping[str, Any], seeds: Mapping[str, float] = SEED_SECONDS
) -> dict[str, dict[str, float]]:
    """Each package's seconds per mutant: the seeds, overridden by what nights measured."""
    costs = {name: {"seconds": s, "mutants": 0.0} for name, s in seeds.items()}
    for name, cost in measured.items():
        costs[name] = {"seconds": float(cost["seconds"]), "mutants": float(cost["mutants"])}
    return costs


def cost_of(costs: Mapping[str, Mapping[str, float]], package: str) -> float:
    return float(costs[package]["seconds"]) if package in costs else DEFAULT_SECONDS


def pack(
    counts: Mapping[str, int], costs: Mapping[str, Mapping[str, float]], budget: float
) -> list[ShardPlan]:
    """Shards of at most `budget` seconds each, as estimated.

    A package over the budget gets `ceil(time / budget)` shards of its own; the
    rest share shards, the largest first, each into the first shard it fits.
    """
    estimates = sorted(
        ((count * cost_of(costs, name), name, count) for name, count in counts.items() if count),
        key=lambda e: (-e[0], e[1]),
    )
    shards: list[ShardPlan] = []
    shared: list[list[tuple[str, int, float]]] = []
    for seconds, name, count in estimates:
        if seconds > budget:
            parts = math.ceil(seconds / budget)
            shards += [
                ShardPlan((name,), part, parts, math.ceil(count / parts), seconds / parts)
                for part in range(parts)
            ]
            continue
        for members in shared:
            if sum(m[2] for m in members) + seconds <= budget:
                members.append((name, count, seconds))
                break
        else:
            shared.append([(name, count, seconds)])
    shards += [
        ShardPlan(
            tuple(m[0] for m in members), 0, 1, sum(m[1] for m in members),
            sum(m[2] for m in members),
        )
        for members in shared
    ]  # fmt: skip
    return shards


def plan_shards(
    counts: Mapping[str, int],
    costs: Mapping[str, Mapping[str, float]],
    budget: float = SHARD_SECONDS,
    cap: int = MAX_SHARDS,
) -> list[ShardPlan]:
    """The night's shards: each within `budget` when `cap` shards are enough, else as
    even as `cap` shards allow (each then holds more than its box reaches)."""
    shards = pack(counts, costs, budget)
    while len(shards) > cap:
        budget *= 1.05
        shards = pack(counts, costs, budget)
    return shards


def whole_files(
    listed: Sequence[Mapping[str, Any]],
    changed: Iterable[str],
    waited: Mapping[str, float],
    costs: Mapping[str, Mapping[str, float]],
) -> list[str]:
    """The files the night takes: whole ones, as many as its shards finish, and always one.

    First those that `waited` more than FIRST_DAYS, the oldest and then the largest first, or a
    large file would never be taken: in half the shards, or a busy week's would keep the night from
    all new code. Then those that changed since the last night, the cheapest first, so that new
    code is tested while its author remembers it; the other carried ones, the oldest first; and
    last the late ones (LATE_DAYS): on busy weeks something has to give way.
    """
    counts: dict[str, Counter[str]] = {}
    for mutant in listed:
        counts.setdefault(str(mutant["file"]), Counter())[str(mutant["package"])] += 1
    seconds = {
        file: sum(n * cost_of(costs, package) for package, n in packages.items())
        for file, packages in counts.items()
    }
    tonight = set(changed)

    def turn(file: str) -> tuple[int, float, float, str]:
        days = waited.get(file, 0.0)
        if days > LATE_DAYS:
            return 2, -days, seconds[file], file
        if days > FIRST_DAYS:
            return 1, -days, -seconds[file], file
        if file in tonight or file not in waited:
            return 0, 0.0, seconds[file], file
        return 1, -days, seconds[file], file

    order = sorted(counts, key=turn)
    waiting = [file for file in order if FIRST_DAYS < waited.get(file, 0.0) <= LATE_DAYS]
    taken: list[str] = []
    total: Counter[str] = Counter()
    for room, files in ((MAX_SHARDS // 2, waiting), (MAX_SHARDS, order)):
        for file in files:
            if file not in taken and (
                not taken or len(pack(total + counts[file], costs, SHARD_SECONDS)) <= room
            ):
                taken.append(file)
                total += counts[file]
    return taken


def measured_costs(
    planned: Mapping[str, Mapping[str, float]], shards: Sequence[Shard]
) -> dict[str, dict[str, float]]:
    """The plan's costs, updated with the seconds the night's mutants took.

    A package's earlier cost weighs as at most COST_HISTORY mutants, so a change
    in its cost shows within a few nights, and as at least SEED_WEIGHT, so a night
    that reached a few mutants does not replace a seed or a short history.
    """
    spent: dict[str, list[float]] = {}
    for shard in shards:
        packages = {m.name: m.package for m in shard.listed}
        for name, seconds in shard.seconds.items():
            if name in packages:
                spent.setdefault(packages[name], []).append(seconds)
    costs = {name: dict(cost) for name, cost in planned.items() if cost.get("mutants")}
    for package, times in spent.items():
        before = planned.get(package, {"seconds": DEFAULT_SECONDS, "mutants": 0.0})
        weight = max(min(float(before["mutants"]), COST_HISTORY), SEED_WEIGHT)
        seconds = (float(before["seconds"]) * weight + sum(times)) / (weight + len(times))
        costs[package] = {"seconds": round(seconds, 1),
                          "mutants": float(before["mutants"]) + len(times)}  # fmt: skip
    return costs


def shard_args(args: argparse.Namespace) -> int:
    shards = json.loads((args.plan / SHARDS_FILE).read_text(encoding="utf-8"))
    shard = shards[args.shard]
    plan_ = ShardPlan(tuple(shard["packages"]), shard["part"], shard["parts"],
                      shard["mutants"], shard["seconds"])  # fmt: skip
    sys.stdout.write("".join(f"{arg}\n" for arg in plan_.arguments()))
    return 0


def write_outputs(values: Mapping[str, str]) -> None:
    target = os.environ.get("GITHUB_OUTPUT")
    lines = "".join(f"{key}={value}\n" for key, value in values.items())
    if target:
        with open(target, "a", encoding="utf-8") as handle:
            handle.write(lines)
    else:
        sys.stdout.write(lines)


def summarise(text: str) -> None:
    sys.stdout.write(text)
    target = os.environ.get("GITHUB_STEP_SUMMARY")
    if target:
        with open(target, "a", encoding="utf-8") as handle:
            handle.write(text)


def plan(
    args: argparse.Namespace,
    run_gh: Run = gh,
    git: Run = run,
    cargo: Run = run,
    root: Path = ROOT,
) -> int:
    out: Path = args.out
    kind = KINDS[getattr(args, "kind", TESTS.name)]
    out.mkdir(parents=True, exist_ok=True)
    head = git("git", "rev-parse", "HEAD").strip()
    state = None
    if not args.no_state:
        state = last_state(
            run_gh,
            os.environ["GITHUB_REPOSITORY"],
            os.environ.get("BASE_BRANCH", "development"),
            out / "state",
            kind.state_artifact,
        )
    base, reason = choose_base(state["sha"] if state else None, head, git)
    carried: dict[str, str] = {}
    dropped: list[str] = []
    planned: dict[str, list[str]] = {}
    deferred: dict[str, str] = {}
    counts: Counter[str] = Counter()
    seeds = SEED_SECONDS if kind is TESTS else spec_seeds(root)
    costs = costs_from((state or {}).get("costs", {}), seeds)
    # The tests' night mutates all but the proved functions; the spec-gap night only those,
    # and with none proved an empty `--re` would select everything: it lists nothing.
    selection = exclusion_args(root) if kind is TESTS else selection_args(root)
    if base is not None:
        carried, dropped = carried_files((state or {}).get("pending", {}), base, head, git)
        # No night tested the lines of a dropped file: moved to another, they are new.
        diff = night_diff(base, head, carried, git, [*excluded_globs(root), *dropped])
        (out / "mutants.diff").write_text(diff, encoding="utf-8")
        if diff.strip() and (selection or kind is TESTS):
            listed = json.loads(
                cargo(
                    "cargo",
                    "mutants",
                    "--list",
                    "--json",
                    *selection,
                    "--in-diff",
                    str(out / "mutants.diff"),
                )
                or "[]"
            )
            for mutant in listed:
                if not mutant.get("package"):
                    raise ValueError(f"a mutant without a package: {mutant.get('name')!r}")
            changed = git("git", "diff", "--name-only", base, head, "--", "*.rs").splitlines()
            days = days_since(carried.values(), head, git)
            waited = {file: days[since] for file, since in carried.items()}
            taken = whole_files(listed, changed, waited, costs)
            planned = {f: [str(m["name"]) for m in listed if m["file"] == f] for f in taken}
            deferred = {
                f: carried.get(f, base) for f in sorted({str(m["file"]) for m in listed} - {*taken})
            }
            counts.update(str(m["package"]) for m in listed if m["file"] in planned)
            sections = cut(diff)
            (out / "mutants.diff").write_text("".join(sections[f] for f in taken), "utf-8")
    count = sum(counts.values())
    shards = plan_shards(counts, costs)
    for name, value in {
        BASES_FILE: carried,
        PLANNED_FILE: planned,
        DEFERRED_FILE: deferred,
        SHARDS_FILE: [s.to_json() for s in shards],
        COSTS_FILE: costs,
    }.items():
        (out / name).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    write_outputs(
        {
            "base": base or "",
            "head": head,
            "count": str(count),
            "shard-count": str(len(shards)),
            "shards": json.dumps(list(range(len(shards)))),
        }
    )
    window = f"{base[:12]}..{head[:12]}" if base else f"none..{head[:12]}"
    over = (
        f" `{next(iter(planned))}` alone needs more than the {MAX_SHARDS} shards' time boxes: each "
        "tests a random sample of its share, and the file is carried to the next night."
        if any(s.seconds > SHARD_SECONDS for s in shards)
        else ""
    )
    left = f" {len(deferred)} file(s) that do not fit are left to the next." if deferred else ""
    carry = f" {len(carried)} file(s) carried from earlier nights." if carried else ""
    if dropped:
        carry += f" Gone: {', '.join(f'`{file}`' for file in dropped)}."
    table = "".join(
        f"| {i} | {', '.join(f'`{p}`' for p in s.packages)} | "
        f"{f'{s.part + 1} of {s.parts}' if s.parts > 1 else 'all'} | {s.mutants} | "
        f"{round(s.seconds / 60)} |\n"
        for i, s in enumerate(shards)
    )
    if table:
        table = (
            "\n| Shard | Packages | Part | Mutants | Estimate (min) |\n|---|---|---|---|---|\n"
            + table
        )
    heading = "Mutants plan" if kind is TESTS else "Spec-gap mutants plan"
    summarise(
        f"## {heading}\n\nBase {window} ({reason}).{carry} {count} mutants in the changed "
        f"Rust lines of {len(planned)} file(s), {len(shards)} shard(s) planned by each package's "
        f"cost per mutant, {round(SHARD_SECONDS / 60)} minutes each at most.{left}{over}\n{table}"
    )
    return 0


# --- Report ----------------------------------------------------------------------


@dataclass
class Group:
    """The new survivors one pull request (or commit) brought."""

    title: str
    reference: str
    mutants: list[Mutant] = field(default_factory=list)


def known_keys(
    run_gh: Run,
    repo: str,
    label: str = LABEL,
    marker: re.Pattern[str] = KEY_MARKER,
    state: str = "all",
) -> set[str]:
    """The keys every issue labelled `label` (`mutants`) holds: open or closed, or `state`."""
    found: set[str] = set()
    page = 1
    while True:
        text = run_gh(
            "api",
            f"repos/{repo}/issues?labels={label}&state={state}&per_page=100&page={page}",
            "--jq",
            '.[] | .body // "" | @json',
        )
        bodies = [json.loads(line) for line in text.splitlines() if line.strip()]
        for body in bodies:
            for held in marker.findall(body):
                found.update(held.split())
        if len(bodies) < 100:
            return found
        page += 1


def file_keys(survivors: Sequence[Mutant], root: Path, cargo: Run) -> dict[str, str]:
    """The survivors' keys, counted over every mutant of their files at the head."""
    files = sorted({m.file for m in survivors})
    arguments = [argument for file in files for argument in ("-f", file)]
    listed = cargo("cargo", "mutants", "--list", "--json", *arguments, cwd=root)
    every = [Mutant.from_json(e) for e in json.loads(listed or "[]")]
    found = keys(m for m in every if m.file in files)
    missing = [m for m in survivors if m.name not in found]
    if missing:
        raise ValueError(f"not in the files' list of mutants: {missing[0].name}")
    return found


def group_by_origin(
    mutants: Sequence[Mutant],
    base: str,
    head: str,
    repo: str,
    git: Run,
    run_gh: Run,
    bases: Mapping[str, str],
) -> list[Group]:
    """The survivors grouped by the pull request that last wrote their line, since the night's
    base or, in a carried file, since its own (`bases`)."""
    windows = {
        since: set(git("git", "rev-list", f"{since}..{head}").split())
        for since in {base, *bases.values()}
    }
    groups: dict[str, Group] = {}
    pulls: dict[str, tuple[str, str]] = {}
    for mutant in mutants:
        blame = git("git", "blame", "--porcelain", "-L", f"{mutant.line},{mutant.line}", head,
                    "--", mutant.file)  # fmt: skip
        commit = blame.split(maxsplit=1)[0] if blame else ""
        if commit not in windows[bases.get(mutant.file, base)]:
            key, origin = "window", ("the night's changes", f"{base[:12]}..{head[:12]}")
        elif commit in pulls:
            key, origin = pulls[commit][0], pulls[commit]
        else:
            subject = git("git", "show", "-s", "--format=%s", commit).strip()
            number = SQUASH.search(subject)
            if number is None:
                found = run_gh("api", f"repos/{repo}/commits/{commit}/pulls",
                               "--jq", ".[0].number // empty").strip()  # fmt: skip
                number_text = found or None
            else:
                number_text = number.group(1)
            title = SQUASH.sub("", subject).strip()
            origin = (f"#{number_text}", title) if number_text else (commit[:12], title)
            pulls[commit] = origin
            key = origin[0]
        group = groups.setdefault(key, Group(title=origin[1], reference=origin[0]))
        group.mutants.append(mutant)
    return sorted(groups.values(), key=lambda g: (-len(g.mutants), g.reference))


def _row(mutant: Mutant, repo: str, head: str, server: str) -> str:
    link = f"{server}/{repo}/blob/{head}/{mutant.file}#L{mutant.line}"
    description = mutant.description.replace("|", "\\|").replace("`", "'")
    return f"| `{description}` | [{mutant.file}:{mutant.line}]({link}) | `{mutant.package}` |"


def _fenced(text: str, language: str) -> str:
    """A code block no backtick run inside `text` can close."""
    runs = [len(run) for run in re.findall(r"`+", text)]
    fence = "`" * max(3, max(runs, default=0) + 1)
    return f"{fence}{language}\n{text}\n{fence}"


def _code_span(text: str) -> str:
    """Text as an inline code span: no mention, link or Markdown in it is live."""
    return "`" + text.replace("`", "'").replace("\n", " ") + "`"


@dataclass(frozen=True)
class Wording:
    """What an issue says besides its table, for a report that is not the nightly's
    (the weekly replay's, `weekly_fuzz.py`): each field replaces the nightly's text."""

    #: The title, from the group and its count.
    title: Callable[[Group, int], str]
    #: The opening paragraph, from the group, its count and the context.
    intro: Callable[[Group, int, Mapping[str, str]], str]
    #: What to do with each survivor.
    advice: str
    #: The command that runs the group's mutants again.
    reproduce: Callable[[Group], str]
    #: The hidden marker's name: `<!-- NAME: key key -->`.
    marker: str = "mutants-keys"


def render_issue(
    group: Group,
    new_keys: Mapping[str, str],
    context: Mapping[str, str],
    limit: int = 60000,
    wording: Wording | None = None,
) -> tuple[str, str]:
    """The title and body of the issue for one group's survivors.

    The body holds the key of each survivor it lists, in one marker. Those past `limit` are
    counted, not listed, and stay unreported (`shown_keys`).
    """
    count = len(group.mutants)
    plural = "s" if count != 1 else ""
    if group.reference.startswith("#"):
        title = f"Mutation testing: {count} survivor{plural} in {group.reference}'s code"
    else:
        title = f"Mutation testing: {count} survivor{plural} in {group.reference}"
    origin = group.reference
    if group.title:
        origin += f" ({_code_span(group.title)})"
    if wording is not None:
        title = wording.title(group, count)
    intro = (
        f"The nightly's mutation testing ([run]({context['run_url']}), "
        f"{context['window']}) found {count} mutant{plural} of the code that {origin} "
        "wrote that the package's tests do not catch: each change below builds, and every "
        "test of the package still passes."
    )
    advice = (
        "For each one, either add the test that fails on it, or, if it cannot change "
        "behaviour (an equivalent mutant), say so here with the reason; an "
        "`exclude_re` in `.cargo/mutants.toml` keeps a recurring one out "
        "(`#[mutants::skip]` does not compile here: the workspace has no `mutants` "
        "dependency). The test belongs in the mutated package: cargo-mutants runs only "
        "its tests. The `mutants` skill (`.agents/skills/mutants/SKILL.md`) is the "
        "working loop; `docs/internal/test-strength.md` has the method."
    )
    if wording is not None:
        intro, advice = wording.intro(group, count, context), wording.advice
    marker = wording.marker if wording is not None else "mutants-keys"

    def body_of(shown: Sequence[Mutant]) -> str:
        """The body with these survivors' rows and keys, and no other's."""
        rows = [_row(m, context["repo"], context["head"], context["server"]) for m in shown]
        part = Group(group.title, group.reference, list(shown))
        files, packages = sorted({m.file for m in shown}), sorted({m.package for m in shown})
        command = "cargo mutants --in-place " + " ".join(
            [*(f"-p {p}" for p in packages), *(f"-f {f}" for f in files)]
        )
        if wording is not None:
            command = wording.reproduce(part)
        lines = [intro, "", advice, "", "| Mutant | Line | Package |", "|---|---|---|", *rows]
        if len(shown) < count:
            lines += ["", f"(The first {len(shown)} of {count}: the others do not fit. No issue "
                      "holds them, so the next run that finds them files them.)"]  # fmt: skip
        lines += ["", "Run them again:", "", _fenced(command, "sh")]
        held = " ".join(dict.fromkeys(new_keys[m.name] for m in shown))
        return "\n".join(lines) + f"\n\n<!-- {marker}: {held} -->\n"

    # A key says "reported": only a survivor whose row the issue shows has one.
    fits = bisect.bisect_right(
        range(1, count + 1), limit, key=lambda n: len(body_of(group.mutants[:n]))
    )
    shown = group.mutants[:fits]
    body = body_of(shown)
    diffs = [_fenced(m.diff.strip(), "diff") for m in shown if m.diff.strip()]
    if diffs:
        details = "\n\n<details><summary>The mutants' diffs</summary>\n\n" + "\n\n".join(diffs)
        details += "\n\n</details>"
        if len(body) + len(details) <= limit:
            text, tail = body.rsplit("\n\n<!-- ", 1)
            body = f"{text}{details}\n\n<!-- {tail}"
    return title, body


def _spec_title(group: Group, count: int) -> str:
    plural = "s" if count != 1 else ""
    where = f"{group.reference}'s code" if group.reference.startswith("#") else group.reference
    verb = "verify" if plural else "verifies"
    return f"Spec gap: {count} mutant{plural} of proved code in {where} {verb} and pass the tests"


def _spec_intro(group: Group, count: int, context: Mapping[str, str]) -> str:
    plural = "s" if count != 1 else ""
    origin = group.reference
    if group.title:
        origin += f" ({_code_span(group.title)})"
    return (
        f"The nightly's spec-gap run ([run]({context['run_url']}), {context['window']}) changed "
        f"{count} proved function{plural} that {origin} wrote and found each change below "
        "still verified (`cargo xtask verify -p <crate>` passes) and still passed every test of "
        "its package: the contract does not say what the code does."
    )


#: What an issue of the spec-gap night says besides its table.
SPEC_WORDING = Wording(
    title=_spec_title,
    intro=_spec_intro,
    advice=(
        "For each one, either strengthen the contract so that the mutant no longer verifies (an "
        "`ensures` that states the result, a `requires` the change would break, a loop "
        "`invariant` that pins the state), or add the test that fails on it, or, if it cannot "
        "change behaviour (an equivalent mutant), say so here with the reason; an `exclude_re` in "
        "`.cargo/mutants.toml` keeps a recurring one out. The `verus` skill "
        "(`.agents/skills/verus/SKILL.md`) is how a contract is written, the `mutants` skill "
        "(section on spec gaps) the working loop, and `docs/internal/test-strength.md` the method."
    ),
    reproduce=lambda group: (
        "# the proof first, then the package's tests, as the night runs them\n"
        'export OPENTIDE_REAL_CARGO="$(command -v cargo)"\n'
        'export CARGO="$PWD/scripts/ci/mutants-spec-cargo.sh"\n'
        "cargo-mutants mutants --in-place "
        + " ".join(f"-p {p}" for p in sorted({m.package for m in group.mutants}))
        + " "
        + " ".join(f"-f {f}" for f in sorted({m.file for m in group.mutants}))
    ),
    marker=SPEC.marker,
)


def ensure_label(
    run_gh: Run,
    repo: str,
    label: str = LABEL,
    description: str = "Surviving mutants the nightly's mutation testing found",
) -> None:
    """The `mutants` label, created when GitHub says it does not exist (404)."""
    try:
        run_gh("api", f"repos/{repo}/labels/{label}", "--jq", ".name")
    except subprocess.CalledProcessError as error:
        if "404" not in str(error.stderr or ""):
            raise
        payload = {"name": label, "color": "5319E7", "description": description}
        run_gh("api", "-X", "POST", f"repos/{repo}/labels", "--input", "-",
               stdin=json.dumps(payload))  # fmt: skip


def shown_keys(body: str, marker: re.Pattern[str]) -> set[str]:
    """The keys an issue's body holds: the survivors it lists."""
    return {key for held in marker.findall(body) for key in held.split()}


def file_issue(
    run_gh: Run, repo: str, title: str, body: str, labels: Sequence[str] = (LABEL,)
) -> str:
    """File the issue; the request goes on standard input (a body is too long for argv)."""
    payload = json.dumps({"title": title, "body": body, "labels": list(labels)})
    return run_gh(
        "api", "-X", "POST", f"repos/{repo}/issues", "--input", "-", "--jq", ".html_url",
        stdin=payload,
    ).strip()  # fmt: skip


def keep_late_issue(
    kind: Kind, late: Mapping[str, str], run_gh: Run, repo: str, run_url: str
) -> str:
    """The kind's one issue on the late files (each with its base): opened, edited in place, and
    closed when no file is late. A line for the summary; empty when there is nothing to say."""
    found = run_gh(
        "api", "--paginate", f"repos/{repo}/issues?labels={LABEL}&state=open&per_page=100",
        "--jq", f".[] | select(.title == {json.dumps(kind.late_title)}) | .number",
    ).split()  # fmt: skip
    if not late and not found:
        return ""
    rows = [f"| `{file}` | {base} |" for file, base in sorted(late.items())]
    more = [f"\nAnd {len(rows) - LATE_ROWS} more."] if len(rows) > LATE_ROWS else []
    body = "\n".join([
        f"No night has finished testing what these files changed since the commit beside them, "
        f"more than {LATE_DAYS} days ago ([last run]({run_url})). A night with room to spare takes "
        "them, the oldest first. Each night edits this list, and closes the issue when it is "
        "empty. To test one by hand (the `mutants` skill has the spec gaps' own command):", "",
        _fenced("git diff -M <since> HEAD -- <file> > late.diff\n"
                "cargo mutants --in-place --in-diff late.diff", "sh"), "",
        "| File | Since |", "|---|---|", *rows[:LATE_ROWS], *more, "",
    ])  # fmt: skip
    if not found:
        ensure_label(run_gh, repo)
        url = file_issue(run_gh, repo, kind.late_title, body)
        return f"\n[{len(late)} file(s) no night has finished]({url})."
    change = {"body": body} if late else {"state": "closed", "state_reason": "completed"}
    run_gh("api", "-X", "PATCH", f"repos/{repo}/issues/{found[0]}", "--input", "-",
           stdin=json.dumps(change))  # fmt: skip
    return f"\n{len(late)} file(s) no night has finished: #{found[0]}."


def flaky_baselines(
    names: Sequence[str], run_gh: Run, repo: str, run_url: str, file_issues: bool, known: bool
) -> list[str]:
    """The summary's "Flaky baseline" section; on development an issue a test, once.

    A baseline that failed and passed on its re-run is green, and a warning in a
    green log reaches no one: the test is an issue labelled `mutants` (the survivors'
    label; the key hashes the test's name, and only an open issue holds it).
    """
    if not names:
        return []
    lines = ["\n### Flaky baseline\n", "These tests failed the unmutated baseline and passed "
             "on its re-run; a flaky test is a bug to fix, not to hide:"]  # fmt: skip
    # Open issues only: a flake closed as fixed that returns is filed again (a survivor's
    # issue closed as equivalent stays closed: that is `known_keys`' default).
    held = known_keys(run_gh, repo, state="open") if file_issues or known else set()
    labelled = False
    for name in names:
        key = hashlib.sha256(f"flaky-baseline\n{name}".encode()).hexdigest()[:16]
        if key in held:
            lines.append(f"- `{name}` (already reported)")
        elif file_issues:
            if not labelled:
                ensure_label(run_gh, repo)
                labelled = True
            body = (f"The nightly's baseline failed `{name}` and passed it on a re-run "
                    f"({run_url}).\n\n"
                    "Find why it is nondeterministic (load, ordering, a race) and fix the test or "
                    "the code; close this issue once fixed.\n\n"
                    f"<!-- mutants-keys: {key} -->\n")  # fmt: skip
            url = file_issue(run_gh, repo, f"Flaky baseline: {name}", body)
            lines.append(f"- [`{name}`]({url})")
        else:
            lines.append(f"- `{name}` (not filed: `--file-issues` is off)")
    return lines


def merge_groups(groups: list[Group], limit: int) -> list[Group]:
    """At most `limit` groups: the smallest ones past it fold into one."""
    if len(groups) <= limit:
        return groups
    kept, rest = groups[: limit - 1], groups[limit - 1 :]
    other = Group(
        title=", ".join(g.reference for g in rest),
        reference=f"{len(rest)} more changes",
        mutants=[m for g in rest for m in g.mutants],
    )
    return [*kept, other]


def shard_times(shards: Sequence[Shard], plan_path: Path) -> list[str]:
    """A table of each shard's estimate (the plan's) and the time it took, in minutes."""
    planned = json.loads(plan_path.read_text(encoding="utf-8")) if plan_path.is_file() else []
    if not planned:
        return []
    rows = ["\n| Shard | Packages | Estimate (min) | Took (min) | Reached |",
            "|---|---|---|---|---|"]  # fmt: skip
    for shard in shards:
        if shard.index >= len(planned):
            continue
        entry = planned[shard.index]
        took = (shard.baseline + sum(shard.seconds.values())) / 60
        rows.append(
            f"| {shard.index} | {', '.join(entry['packages'])} | {round(entry['seconds'] / 60)} | "
            f"{round(took) if shard.reported else '—'} | "
            f"{len(shard.outcomes)} of {len(shard.listed)} |"
        )
    return rows


def read_plan(folder: Path, name: str) -> dict[str, Any]:
    """One of the plan's files by name; empty when the plan left none."""
    path = folder / name
    return json.loads(path.read_text(encoding="utf-8")) if path.is_file() else {}


def report(args: argparse.Namespace, run_gh: Run = gh, git: Run = run, cargo: Run = run) -> int:
    repo = os.environ["GITHUB_REPOSITORY"]
    server = os.environ.get("GITHUB_SERVER_URL", "https://github.com")
    run_url = f"{server}/{repo}/actions/runs/{os.environ.get('GITHUB_RUN_ID', '0')}"
    root: Path = args.root
    kind = KINDS[getattr(args, "kind", TESTS.name)]
    base, head = args.base, args.head
    shards = read_shards(args.shards, kind.shard_prefix, args.shard_count)
    missing = [s.index for s in shards if not s.reported]
    listed = [m for s in shards for m in s.listed]
    outcomes = {name: o for s in shards for name, o in s.outcomes.items()}
    counts = {o: sum(1 for v in outcomes.values() if v == o) for o in OUTCOMES}
    planned = read_plan(args.plan, PLANNED_FILE)
    # A shard that did not report leaves its mutants without an outcome too.
    unreached = {f: n for f, names in planned.items() if (n := len({*names} - outcomes.keys()))}
    deferred = read_plan(args.plan, DEFERRED_FILE)
    bases = read_plan(args.plan, BASES_FILE)
    pending = {file: bases.get(file, base) for file in unreached} | deferred
    window = f"{base[:12]}..{head[:12]}"
    title = "Mutants" if kind is TESTS else "Spec-gap mutants"
    lines = [
        f"## {title} {window}\n",
        f"{sum(map(len, planned.values()))} mutants planned in {args.shard_count} shard(s): "
        + ", ".join(f"{counts[o]} {o}" for o in OUTCOMES)
        + f", {sum(unreached.values())} not reached. {len(planned) - len(unreached)} file(s) "
        f"finished; {len(unreached)} unfinished and {len(deferred)} that did not fit are carried "
        "to the next night.",
    ]
    empty = [s.index for s in shards if s.reported and s.listed and not s.outcomes]
    if empty:
        lines.append(
            f"\nShard(s) {', '.join(map(str, empty))} reached no mutant: the build and the "
            "baseline took the whole time box."
        )
    if missing:
        lines.append(
            f"\nShard(s) {', '.join(map(str, missing))} did not report: "
            + (
                "their files are carried."
                if len(missing) < len(shards)
                else "the next night tests this window again (its base stays where it was)."
            )
        )
    lines += shard_times(shards, args.plan / SHARDS_FILE)
    lines += flaky_baselines(sorted({n for s in shards for n in s.flaky}), run_gh, repo, run_url,
                             args.file_issues, args.known)  # fmt: skip
    #: The files with a survivor no issue has room for: the next night finds it again.
    cramped: set[str] = set()
    survivors = [m for m in listed if outcomes.get(m.name) == "missed"]
    if survivors and base:
        metadata = json.loads(
            run("cargo", "metadata", "--no-deps", "--format-version", "1", cwd=root)
            if args.metadata is None
            else args.metadata.read_text(encoding="utf-8")
        )
        features = default_features(metadata)
        cache: dict[Path, tuple[str, list[tuple[int, int]]]] = {}
        gated = [m for m in survivors if is_gated(m, root, features, cache)]
        survivors = [m for m in survivors if m not in gated]
        all_keys = file_keys(survivors, root, cargo) if survivors else {}
        known = (
            known_keys(run_gh, repo, marker=kind.pattern)
            if args.file_issues or args.known
            else set()
        )
        new = [m for m in survivors if all_keys[m.name] not in known]
        survived = "survived" if kind is TESTS else "verified and passed the tests"
        lines.append(
            f"\n{len(survivors) + len(gated)} {survived}: {len(gated)} in code the Linux "
            f"test build leaves out (a `cfg`), {len(survivors) - len(new)} already "
            f"reported, {len(new)} new."
        )
        if new:
            groups = group_by_origin(new, base, head, repo, git, run_gh, bases)
            if len(new) > MAX_NEW:
                groups = [Group(title="", reference=window, mutants=new)]
                lines.append(
                    f"\nMore than {MAX_NEW} new survivors: one issue, as a broken run "
                    "(a suite that stopped running) is likelier than that many gaps."
                )
            groups = merge_groups(groups, MAX_ISSUES)
            context = {"run_url": run_url, "window": window, "repo": repo, "head": head,
                       "server": server}  # fmt: skip
            if args.file_issues:
                ensure_label(run_gh, repo)
            lines.append("")
            for group in groups:
                title, body = render_issue(
                    group, all_keys, context, wording=None if kind is TESTS else SPEC_WORDING
                )
                shown = shown_keys(body, kind.pattern)
                cramped |= {m.file for m in group.mutants if all_keys[m.name] not in shown}
                if args.file_issues:
                    url = file_issue(run_gh, repo, title, body)
                    lines.append(f"- [{title}]({url})")
                else:
                    lines.append(f"- {title} (not filed: `--file-issues` is off)")
                    if args.dry_run_dir is not None:
                        args.dry_run_dir.mkdir(parents=True, exist_ok=True)
                        name = re.sub(r"[^A-Za-z0-9]+", "-", group.reference).strip("-")
                        (args.dry_run_dir / f"{name}.md").write_text(
                            f"# {title}\n\n{body}", "utf-8"
                        )
        for mutant in gated:
            lines.append(f"- left out by a `cfg`: `{mutant.name}`")
    if cramped:
        lines.append(f"\nThe issues have no room for every survivor: {len(cramped)} file(s) with "
                     "one left out are tested again the next night.")  # fmt: skip
        pending |= {file: bases.get(file, base) for file in cramped}
    # Last: a night whose issues GitHub refused leaves no state, and the next one tests it again.
    if len(missing) < len(shards) or not shards:
        if args.file_issues:
            days = days_since(pending.values(), head, git)
            late = {file: since for file, since in pending.items() if days[since] > LATE_DAYS}
            lines.append(keep_late_issue(kind, late, run_gh, repo, run_url))
        args.state_dir.mkdir(parents=True, exist_ok=True)
        costs = measured_costs(read_plan(args.plan, COSTS_FILE), shards)
        state = {"schema": STATE_SCHEMA, "sha": head, "base": base, "pending": pending,
                 "costs": costs, "run": run_url}  # fmt: skip
        (args.state_dir / STATE_FILE).write_text(json.dumps(state, indent=2) + "\n", "utf-8")
    summarise("\n".join(lines) + "\n")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    planning = commands.add_parser("plan", help="the base, the diff and the shards")
    planning.add_argument("--out", type=Path, default=Path("mutants-plan"))
    planning.add_argument("--no-state", action="store_true", help="ignore the last night's state")
    planning.add_argument("--kind", choices=sorted(KINDS), default=TESTS.name,
                          help="the night: the tests' (default) or the spec gaps")  # fmt: skip
    excluding = commands.add_parser(
        "exclude-args", help="the arguments that keep proved functions out, one a line"
    )
    excluding.add_argument("--root", type=Path, default=ROOT)
    excluding.add_argument(
        "--select", action="store_true", help="`--re` arguments that keep only the proved ones in"
    )
    arguing = commands.add_parser("shard-args", help="one shard's arguments, one a line")
    arguing.add_argument("--plan", type=Path, default=Path("mutants-plan"))
    arguing.add_argument("--shard", type=int, required=True)
    reporting = commands.add_parser("report", help="merge the shards and file new survivors")
    reporting.add_argument("--shards", type=Path, required=True, help="the shards' artifacts")
    reporting.add_argument("--shard-count", type=int, required=True)
    reporting.add_argument("--plan", type=Path, default=Path("mutants-plan"),
                           help="the plan's folder (its bases.json)")  # fmt: skip
    reporting.add_argument("--base", required=True)
    reporting.add_argument("--head", required=True)
    reporting.add_argument("--root", type=Path, default=Path())
    reporting.add_argument("--state-dir", type=Path, default=Path("mutants-state"))
    reporting.add_argument("--metadata", type=Path, help="`cargo metadata --no-deps` output")
    reporting.add_argument("--kind", choices=sorted(KINDS), default=TESTS.name,
                           help="the night: the tests' (default) or the spec gaps")  # fmt: skip
    reporting.add_argument("--file-issues", action="store_true")
    reporting.add_argument("--known", action="store_true", help="read the known keys anyway")
    reporting.add_argument("--dry-run-dir", type=Path, help="write the issues here, unfiled")
    args = parser.parse_args(argv)
    if args.command == "plan":
        return plan(args)
    if args.command == "shard-args":
        return shard_args(args)
    if args.command == "exclude-args":
        chosen = selection_args(args.root) if args.select else exclusion_args(args.root)
        print("".join(f"{arg}\n" for arg in chosen), end="")
        return 0
    return report(args)


if __name__ == "__main__":
    sys.exit(main())
