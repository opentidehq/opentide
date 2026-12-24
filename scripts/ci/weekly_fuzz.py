"""The weekly fuzz checks (engine-fuzz-weekly.yml): the replay's mutation score, the differentials.

`nightly_fuzz.py` grows the corpus each night; this is what the week adds around
it (epic #2759, #2783). Nothing here runs on a pull request.

    mutants-plan   Lists each parser crate's mutants (`cargo mutants --list`), leaves
                   out those no fuzz target can reach (`UNREACHED`, and code under a
                   `cfg` the replay's build drops: `#[cfg(test)]`), draws a sample of
                   at most --per-crate of the rest (seeded by the ISO week,
                   so a rerun draws the same) and packs the sample into shards by
                   the nightly's packing (`nightly_mutants.pack`). Writes
                   `shards.json` to --out and the matrix to GITHUB_OUTPUT.
    mutants-args   One shard's arguments for cargo-mutants, one a line: the crates it
                   mutates, the package whose tests judge them (`opentide-fuzz`, its
                   replay) and one anchored regular expression for each mutant.
    mutants-report Reads the shards' `mutants.out` folders (as the nightly's report
                   does), lists the survivors in the summary and files one issue per
                   crate with survivors no issue holds yet (`--file-issues`), in the
                   nightly's format and with its dedupe keys, under a label of its own:
                   a mutant the unit tests miss and one the replay misses are
                   different gaps.
    corpus-runs    The runs of the nightly's newest `fuzz-corpus` artifact and of the one a
                   week older, which the other commands read.
    new-entries    The week's new corpus entries: those of the nightly's `fuzz-corpus`
                   that last week's does not hold, at most --per-target of each
                   language target, read as the targets read them (`fuzz-render`).
                   Writes `queries.jsonl` (every query input) and `feed/` (the
                   five languages the vendor oracles read) to --out.
    release        Fetches the last released `opentide` binary: the asset and the
                   SHA-256 `last_release.toml` pins, checked before it is made
                   executable.
    compare        Runs every query of `queries.jsonl` through the last release and
                   through the current binary (`validate query --json`) and lists
                   where they disagree, in acceptance or in diagnostic codes.
    summary        The two parts, and the vendor oracles' feed reports, as one
                   summary.

Environment: ``GITHUB_REPOSITORY``, ``GH_TOKEN`` for the gh command line,
``BASE_BRANCH`` (default ``development``), ``GITHUB_SERVER_URL``,
``GITHUB_RUN_ID``, ``GITHUB_OUTPUT`` and ``GITHUB_STEP_SUMMARY``.

The standard library only.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import contextlib
import datetime
import hashlib
import importlib
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any


def _sibling(name: str) -> Any:
    """A module of this folder (`scripts/ci` is not a package)."""
    here = str(Path(__file__).resolve().parent)
    sys.path.insert(0, here)
    try:
        return importlib.import_module(name)
    finally:
        sys.path.remove(here)


nm = _sibling("nightly_mutants")
nf = _sibling("nightly_fuzz")

Run = Callable[..., str]
run = nm.run
gh = nm.gh

#: The crates the mutation score covers: the parsers.
PARSER_CRATES = (
    "opentide-parse",
    "opentide-kql",
    "opentide-spl",
    "opentide-esql",
    "opentide-eql",
    "opentide-kuery",
    "opentide-lucene",
    "opentide-falco",
    "opentide-cql",
    "opentide-exabeam",
    "opentide-datadog",
    "opentide-yaral",
    "opentide-yara",
)
#: The package whose tests judge each mutant: the replay of the saved inputs.
TEST_PACKAGE = "opentide-fuzz"
#: The `cfg` names of the build that judges a mutant: the nightly's Linux build (`nm.LINUX`)
#: without `test`. `--test-package opentide-fuzz` builds the mutated parser crate as a plain
#: dependency of the harness, so the crate's `#[cfg(test)]` code is not compiled and its
#: `#[cfg(not(test))]` code is what runs. cargo-mutants skips an item under `#[cfg(test)]`
#: (a `mod tests`, a `fn`) itself, not a statement under one inside a function
#: (`opentide-yaral`'s `scan_at`, #3604): that is what this adds.
REPLAY_CFGS: dict[str, set[str] | None] = {k: v for k, v in nm.LINUX.items() if k != "test"}


@dataclass(frozen=True)
class Unreached:
    """Code of a parser crate that no fuzz target calls, so the replay can never catch a
    mutant of it: drawn, such a mutant only survives, and comes back every week (#3604's
    rows). The sample leaves it out; the nightly's `mutants`, judged by the crate's own
    tests, still mutates it."""

    #: The file, from the workspace root, as cargo-mutants names it.
    file: str
    #: The functions, as cargo-mutants names them (`function_name`: `parse_facts::conformance`);
    #: none is the whole file.
    functions: tuple[str, ...]
    #: Who calls it instead, and why no target does.
    reason: str

    def holds(self, mutant: Any) -> bool:
        """Whether `mutant` is in this code: its file, and one of the functions if any."""
        return mutant.file == self.file and (
            not self.functions or mutant.function in self.functions
        )


#: What the sample leaves out, each with its reason. Only code no target reaches: each
#: function was checked against every caller outside a test (`opentide-fuzz`'s targets and
#: generators, and the crates they call). Kept, because a target calls them: Kibana KQL's,
#: SPL's, ES|QL's, EQL's and Exabeam's `debug_kinds`, `debug_error_kinds` and
#: `debug_node_kinds` and Kibana KQL's `debug_parse` (the `gate` check,
#: `targets/lang/gate.rs`), so `opentide-parse`'s `debug_kinds`, `debug_error_kinds`,
#: `debug_tree` and `debug_errors` under them; each
#: `debug_lex` and `debug_roundtrip` (the lexeme tiling and the lossless tree, `targets/lang.rs`);
#: Datadog's `debug_syntax`.
#: A renamed function lapses its entry: `test_weekly_fuzz.py` fails on an entry whose file or
#: function no longer exists, and on one that a non-test caller in another crate reaches.
UNREACHED: tuple[Unreached, ...] = (
    Unreached(
        "crates/opentide-parse/src/conformance.rs",
        (),
        "the check of a tree against its grammar's `.ungram` (`check`, `Probe`, `Visits`, "
        "`assert_conforms`, `assert_accessors`): only each crate's `tests/ast_conformance.rs` "
        "calls it, through the wrappers below",
    ),
    Unreached(
        "crates/opentide-kql/src/inspect.rs",
        ("debug_parse", "accessor_visits"),
        "the tree snapshots (`tests/trees.rs`) and the conformance tests; the targets read "
        "KQL's tree through `inspect::tree` and `lex_spans`, and its conformance through "
        "`inspect::conformance` (the `conformance` check, `findings/kql.rs`, so the replay "
        "kills its mutants and the sample keeps it)",
    ),
    Unreached(
        "crates/opentide-eql/src/parser.rs",
        ("debug",),
        "the tree snapshots (`tests/trees.rs`, which includes the file by path); the crate "
        "itself does not call it",
    ),
    Unreached(
        "crates/opentide-lucene/src/lib.rs",
        ("debug_parse", "debug_kinds", "debug_error_kinds", "debug_node_kinds"),
        "the tree snapshots and `opentide-analysis`'s corpus gate (`tests/corpus_gate.rs`); "
        "the `gate` check does not hold Lucene",
    ),
    Unreached(
        "crates/opentide-lucene/src/parser.rs",
        ("debug",),
        "`debug_parse`'s body, which only the tree snapshots call",
    ),
    Unreached(
        "crates/opentide-falco/src/cst.rs",
        ("debug_parse",),
        "the tree snapshots",
    ),
    Unreached(
        "crates/opentide-falco/src/lib.rs",
        (
            "debug_operand",
            "debug_refusal",
            "debug_conformance",
            "debug_accessor_visits",
            "debug_kinds",
            "debug_error_kinds",
            "debug_node_kinds",
        ),
        "the crate's own integration tests (lowering, list expansion, output operands, "
        "verdicts, conformance) and the corpus gate; the targets read Falco through "
        "`analyze`, `debug_lex`, `debug_roundtrip`, and `debug_lower` and `debug_expansion` "
        "(the lowering and expansion oracles of `findings/falco.rs`, #4178)",
    ),
    Unreached(
        "crates/opentide-cql/src/lib.rs",
        ("debug_kinds", "debug_error_kinds", "debug_productions"),
        "the corpus gate and `#[cfg(test)]` code (the generators' census, the backtest's "
        "classifier test); the `gate` check does not hold CQL",
    ),
    Unreached(
        "crates/opentide-exabeam/src/lib.rs",
        ("debug_conformance", "debug_accessor_visits"),
        "the conformance tests; `debug_kinds`, `debug_error_kinds` and `debug_node_kinds` are "
        "kept (the `gate` check calls them)",
    ),
    Unreached(
        "crates/opentide-yara/src/lib.rs",
        ("paren_pairs",),
        "the crate's own range and long-run tests; the engine calls `cst::paren_pairs`, and "
        "the targets pair parentheses themselves (`findings/yara.rs`), apart from the code "
        "they check",
    ),
    Unreached(
        "crates/opentide-exabeam/src/parser.rs",
        ("debug_parse",),
        "the crate's own tests (the tree snapshots, the long runs)",
    ),
    Unreached(
        "crates/opentide-exabeam/src/highlight.rs",
        ("debug_read_captures",),
        "no caller in the workspace, test or not: dead code, its crate's to remove",
    ),
    Unreached(
        "crates/opentide-datadog/src/lib.rs",
        (
            "debug_kinds",
            "debug_error_kinds",
            "debug_node_kinds",
            "debug_grammar",
            "debug_roundtrip",
            "debug_errors",
            "debug_tree",
        ),
        "the crate's tests, the tree snapshots and the corpus gate; the targets read "
        "Datadog through `debug_syntax` and `debug_lex`",
    ),
    Unreached(
        "crates/opentide-yaral/src/lib.rs",
        (
            "debug_parse",
            "debug_kinds",
            "debug_error_kinds",
            "debug_node_kinds",
            "parse_facts::conformance",
            "parse_facts::accessor_visits",
        ),
        "the tree snapshots, the conformance tests and the corpus gate; the targets read "
        "YARA-L through `parse_facts::tree` and `lex_spans`",
    ),
    Unreached(
        "crates/opentide-yara/src/lib.rs",
        ("debug_parse", "debug_kinds", "debug_node_kinds"),
        "the tree snapshots and the corpus gate",
    ),
)


def unreached(
    mutant: Any,
    root: Path,
    features: Mapping[str, set[str]],
    cache: dict[Path, tuple[str, list[tuple[int, int]]]],
) -> str:
    """Why the replay can never catch `mutant`, or '' when it can: code the replay's build
    leaves out (a `cfg`, `#[cfg(test)]` included), or an entry of `UNREACHED`."""
    if nm.is_gated(mutant, root, features, cache, REPLAY_CFGS):
        return "a `cfg` the replay's build leaves out"
    for entry in UNREACHED:
        if entry.holds(mutant):
            return entry.reason
    return ""


#: Mutants drawn from each crate: a crate's sample must fit a shard's 100-minute box
#: (nightly.yml's MUTANTS_MINUTES), the build and baseline before it included. A mutant took
#: about 180 s in the first run's log (60 to 330 s of build, 120 s of replay), so 30 mutants
#: are 90 minutes and a bigger sample is a box the time ends. `--shuffle` makes what a box
#: reaches a sample, as the nightly's: not the alphabetically first files every week.
PER_CRATE = 30
#: Seconds a mutant of the replay takes (the crate and the harness rebuild, then the replay;
#: the first run's log: 60 to 330 of build and 120 of test): the plan's estimate.
REPLAY_SECONDS = 180.0
#: The label of the issues this files, and the hidden marker of their keys. Not the
#: nightly's `mutants`: its keys are survivors of a package's own tests.
LABEL = "fuzz-mutants"
KEY_MARKER = re.compile(r"<!-- fuzz-mutants-keys: ([0-9a-f ]+) -->")
#: Every issue also carries the fuzzing epic's label.
LABELS = ("area:fuzzing", LABEL)
#: The most new issues one run files, of each report, until the score is baselined; the rest
#: fold into the last one.
MAX_ISSUES = 3
#: The epic every issue names.
EPIC = "#2759"
SHARDS_FILE = "shards.json"
#: The branch whose nightly corpus a run on another branch reads when that branch has none.
DEFAULT_BRANCH = "development"

#: The query languages the fuzz targets read, and the extension `validate query --file`
#: reads each in (a language of `docs/cli/validate.md`).
QUERY_TARGETS = {
    "kql": "kql",
    "spl": "spl",
    "esql": "esql",
    "eql": "eql",
    "kuery": "kuery",
    "lucene": "lucene",
    "falco": "falco",
    "cql": "cql",
    "datadog": "datadog",
    "exabeam": "exabeam",
    "yara": "yar",
    "yaral": "yaral",
}
#: The targets the vendor oracles of `oracle.yml` read (Kusto.Language, Kibana's kuery
#: grammar, Lucene's QueryParser, YARA-X and Falco), and the extension of each one's feed.
VENDOR_TARGETS = {
    "kql": "kql",
    "kuery": "kuery",
    "lucene": "lucene",
    "yara": "yar",
    "falco": "falco",
}
#: New corpus entries read from each target in a week.
PER_TARGET = 400
#: The pinned release the comparison runs against.
PIN_FILE = Path(__file__).resolve().with_name("last_release.toml")


def write_outputs(values: Mapping[str, str]) -> None:
    nm.write_outputs(values)


def summarise(text: str) -> None:
    nm.summarise(text)


# --- The mutation score of the replay -------------------------------------------


def rust_regex(text: str) -> str:
    """`text` as a Rust regular expression that matches it exactly, whole.

    Only what the `regex` crate reads as an operator is escaped: a mutant's name has
    spaces, colons and arrows in it, which an escape would only make unreadable.
    """
    return "^" + re.sub(r"([\\.+*?()|\[\]{}^$#&~-])", r"\\\1", text) + "$"


def week_seed(today: datetime.date | None = None) -> str:
    """The ISO week, `2026-W49`: what a week's sample is seeded by."""
    year, week, _ = (today or datetime.datetime.now(datetime.UTC).date()).isocalendar()
    return f"{year}-W{week:02d}"


def sample(names: Sequence[str], count: int, seed: str) -> list[str]:
    """At most `count` of `names`, drawn by `seed` and returned in their order."""
    ordered = sorted(names)
    if len(ordered) <= count:
        return ordered
    return sorted(random.Random(seed).sample(ordered, count))


@dataclass(frozen=True)
class ReplayShard:
    """One shard: the mutants it runs, by crate."""

    names: dict[str, list[str]]
    seconds: float

    @property
    def crates(self) -> list[str]:
        return sorted(self.names)

    @property
    def mutants(self) -> int:
        return sum(len(v) for v in self.names.values())

    def to_json(self) -> dict[str, Any]:
        return {
            "crates": self.crates,
            "mutants": self.mutants,
            "seconds": round(self.seconds),
            "names": self.names,
        }

    @classmethod
    def from_json(cls, entry: Mapping[str, Any]) -> ReplayShard:
        return cls({k: list(v) for k, v in entry["names"].items()}, float(entry["seconds"]))

    def arguments(self) -> list[str]:
        """cargo-mutants' arguments: its crates, the replay as the judge, and its mutants."""
        argv: list[str] = []
        for crate in self.crates:
            argv += ["--package", crate]
        argv += ["--test-package", TEST_PACKAGE]
        for crate in self.crates:
            for name in self.names[crate]:
                argv += ["--re", rust_regex(name)]
        return argv


def plan_replay_shards(
    samples: Mapping[str, Sequence[str]],
    budget: float = nm.SHARD_SECONDS,
    cap: int = nm.MAX_SHARDS,
    seconds: float = REPLAY_SECONDS,
) -> list[ReplayShard]:
    """The sample packed into shards of the nightly's time: a crate that needs more than
    one gets slices of its sample (every k-th mutant), the rest share."""
    costs = {crate: {"seconds": seconds, "mutants": 0.0} for crate in samples}
    counts = {crate: len(names) for crate, names in samples.items()}
    planned = nm.plan_shards(counts, costs, budget, cap)
    shards: list[ReplayShard] = []
    for entry in planned:
        names: dict[str, list[str]] = {}
        for crate in entry.packages:
            ordered = list(samples[crate])
            names[crate] = ordered[entry.part :: entry.parts] if entry.parts > 1 else ordered
        shards.append(ReplayShard(names, entry.seconds))
    return shards


def list_mutants(crate: str, root: Path, cargo: Run) -> list[Any]:
    """Every mutant of `crate` (`cargo mutants --list --json`)."""
    listed = cargo("cargo", "mutants", "--list", "--json", "--package", crate, cwd=root)
    return [nm.Mutant.from_json(e) for e in json.loads(listed or "[]")]


def metadata_of(args: argparse.Namespace) -> Any:
    """`cargo metadata --no-deps`, or the file `--metadata` names."""
    if args.metadata is None:
        return json.loads(
            run("cargo", "metadata", "--no-deps", "--format-version", "1", cwd=args.root)
        )
    return json.loads(args.metadata.read_text(encoding="utf-8"))


def plan_mutants(args: argparse.Namespace, cargo: Run = run) -> int:
    crates = [c for c in args.crates.split(",") if c] if args.crates else list(PARSER_CRATES)
    unknown = sorted(set(crates) - set(PARSER_CRATES))
    if unknown:
        raise ValueError(f"not parser crates: {', '.join(unknown)}")
    seed = args.seed or week_seed()
    features = nm.default_features(metadata_of(args))
    cache: dict[Path, tuple[str, list[tuple[int, int]]]] = {}
    drawn: dict[str, list[str]] = {}
    lines = [
        f"### Replay mutants: sample of {args.per_crate} per crate (seed {seed})\n\n",
        "Left out: code no target can reach (a `cfg` the replay's build drops, "
        "`#[cfg(test)]` included, and `weekly_fuzz.UNREACHED`).\n\n",
        "| Crate | Mutants | Left out | Sampled |\n|---|---|---|---|\n",
    ]
    for crate in crates:
        listed = list_mutants(crate, args.root, cargo)
        if not listed:
            raise ValueError(f"{crate}: cargo mutants lists no mutant")
        names = [m.name for m in listed if not unreached(m, args.root, features, cache)]
        if not names:
            raise ValueError(f"{crate}: every mutant is left out as unreached")
        drawn[crate] = sample(names, args.per_crate, f"{seed}:{crate}")
        lines.append(
            f"| {crate} | {len(listed)} | {len(listed) - len(names)} | {len(drawn[crate])} |\n"
        )
    shards = plan_replay_shards(drawn)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / SHARDS_FILE).write_text(
        json.dumps([s.to_json() for s in shards], indent=1) + "\n", encoding="utf-8"
    )
    lines.append(
        f"\n{len(shards)} shard(s), about {round(max(s.seconds for s in shards) / 60)} "
        "minutes each.\n"
    )
    summarise("".join(lines))
    write_outputs(
        {
            "shard-count": str(len(shards)),
            "shards": json.dumps({"shard": list(range(len(shards)))}),
        }
    )
    return 0


def mutants_args(args: argparse.Namespace) -> int:
    shards = json.loads((args.plan / SHARDS_FILE).read_text(encoding="utf-8"))
    sys.stdout.write(
        "".join(f"{a}\n" for a in ReplayShard.from_json(shards[args.shard]).arguments())
    )
    return 0


def replay_wording(corpus_run: str) -> Any:
    """The issue text of a survivor of the replay (the nightly's, reworded)."""

    def title(group: Any, count: int) -> str:
        plural = "s" if count != 1 else ""
        return f"Fuzz replay mutation testing: {count} survivor{plural} in {group.reference}"

    def intro(group: Any, count: int, context: Mapping[str, str]) -> str:
        plural = "s" if count != 1 else ""
        return (
            "The weekly mutation testing of the fuzz replay "
            f"([run]({context['run_url']}), {epic()}) "
            f"found {count} mutant{plural} of `{group.reference}` that the replay does not catch: "
            "each change below builds, and every saved input of every target still passes, "
            f"the nightly's corpus (run {corpus_run or 'none'}) included. Each mutant is judged by "
            f"`cargo nextest run -p {TEST_PACKAGE} --test replay` and nothing else."
        )

    def reproduce(group: Any) -> str:
        crates = sorted({m.package for m in group.mutants})
        files = sorted({m.file for m in group.mutants})
        scope = (
            " ".join(f"--package {c}" for c in crates) + " " + " ".join(f"-f {f}" for f in files)
        )
        return (
            f"OPENTIDE_FUZZ_CORPUS=<the fuzz-corpus artifact of run {corpus_run or 'N'}> \\\n"
            f"  cargo mutants --in-place {scope} --test-package {TEST_PACKAGE} \\\n"
            "  -- --test replay"
        )

    advice = (
        "For each one, either grow what the replay holds so that it fails on it (a seed in "
        "`crates/opentide-fuzz/seeds/<target>/`, a known seed with its expected answer in "
        "`seeds/<target>/known/` for one check's verdict on one construct, an oracle in the "
        "target, a generator that reaches "
        "the code), or, if it cannot change behaviour (an equivalent mutant), say so here with "
        "the reason. A package's own unit tests may already catch it: this is the mutation score "
        "of the replay alone, the nightly's `mutants` issues are the unit tests'. "
        "The `mutants` skill (`.agents/skills/mutants/SKILL.md`) is the working loop."
    )
    return nm.Wording(
        title=title, intro=intro, advice=advice, reproduce=reproduce, marker="fuzz-mutants-keys"
    )


def epic() -> str:
    return f"part of {EPIC}"


def fold_groups(groups: list[Any], limit: int) -> list[Any]:
    """At most `limit` groups: the smallest fold into one issue that names its crates."""
    if len(groups) <= limit:
        return groups
    kept, rest = groups[: limit - 1], groups[limit - 1 :]
    other = nm.Group(
        title=", ".join(g.reference for g in rest),
        reference=f"{len(rest)} more crates",
        mutants=[m for g in rest for m in g.mutants],
    )
    return [*kept, other]


def group_by_crate(mutants: Sequence[Any]) -> list[Any]:
    """The survivors by crate, the most first."""
    groups: dict[str, Any] = {}
    for mutant in mutants:
        group = groups.setdefault(mutant.package, nm.Group(title="", reference=mutant.package))
        group.mutants.append(mutant)
    return sorted(groups.values(), key=lambda g: (-len(g.mutants), g.reference))


def shard_folder(root: Path, index: int) -> Path:
    """Where shard `index`'s artifact is: `replay-shard-<index>` under `root`, or `root` itself
    when it is the only one (download-artifact puts a single match straight into its path)."""
    named = root / f"replay-shard-{index}"
    if not named.is_dir() and (root / "mutants.out").is_dir():
        return root
    return named


def mutants_report(args: argparse.Namespace, run_gh: Run = gh, cargo: Run = run) -> int:
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    server = os.environ.get("GITHUB_SERVER_URL", "https://github.com")
    run_url = f"{server}/{repo}/actions/runs/{os.environ.get('GITHUB_RUN_ID', '0')}"
    shards = [nm.read_shard(shard_folder(args.shards, i), i) for i in range(args.shard_count)]
    missing = [s.index for s in shards if not s.reported]
    listed = [m for s in shards for m in s.listed]
    outcomes = {name: o for s in shards for name, o in s.outcomes.items()}
    counts = {o: sum(1 for v in outcomes.values() if v == o) for o in nm.OUTCOMES}
    unreached = [m for s in shards for m in s.unreached]
    detected = counts["caught"] + counts["timeout"]
    tested = detected + counts["missed"]
    score = f"{100 * detected / tested:.1f}%" if tested else "no mutant tested"
    lines = [
        "## Replay mutation score\n",
        f"{len(listed)} mutants sampled in {args.shard_count} shard(s): "
        + ", ".join(f"{counts[o]} {o}" for o in nm.OUTCOMES)
        + f", {len(unreached)} not reached in the time box. Score (caught and timed out of those "
        f"tested): **{score}**.",
    ]
    if missing:
        lines.append(f"\nShard(s) {', '.join(map(str, missing))} did not report.")
    by_crate: list[str] = []
    for crate in sorted({m.package for m in listed}):
        mine = [outcomes.get(m.name) for m in listed if m.package == crate]
        found = sum(1 for o in mine if o in ("caught", "timeout"))
        by_crate.append(f"| {crate} | {len(mine)} | {found} | {mine.count('missed')} |")
    if by_crate:
        lines += ["", "| Crate | Sampled | Detected | Survived |", "|---|---|---|---|", *by_crate]
    survivors = [m for m in listed if outcomes.get(m.name) == "missed"]
    if survivors:
        features = nm.default_features(metadata_of(args))
        cache: dict[Path, tuple[str, list[tuple[int, int]]]] = {}
        # The replay's build, not the nightly's test build: a survivor under
        # `#[cfg(not(test))]` is code the replay ran, and one under `#[cfg(test)]` is not.
        gated = [m for m in survivors if nm.is_gated(m, args.root, features, cache, REPLAY_CFGS)]
        survivors = [m for m in survivors if m not in gated]
        all_keys = nm.file_keys(survivors, args.root, cargo) if survivors else {}
        known = (
            nm.known_keys(run_gh, repo, LABEL, KEY_MARKER)
            if args.file_issues or args.known
            else set()
        )
        new = [m for m in survivors if all_keys[m.name] not in known]
        lines.append(
            f"\n{len(survivors) + len(gated)} survived: {len(gated)} in code the replay's build "
            f"leaves out (a `cfg`), {len(survivors) - len(new)} already reported, {len(new)} new."
        )
        if new:
            if len(new) > nm.MAX_NEW:
                groups = [nm.Group(title="", reference=f"{len(new)} crates' mutants", mutants=new)]
                lines.append(
                    f"\nMore than {nm.MAX_NEW} new survivors: one issue, as a broken replay "
                    "(a corpus that did not load) is likelier than that many gaps."
                )
            else:
                groups = fold_groups(group_by_crate(new), MAX_ISSUES)
            wording = replay_wording(args.corpus_run)
            context = {
                "run_url": run_url,
                "window": week_seed(),
                "repo": repo,
                "head": args.head,
                "server": server,
            }
            if args.file_issues:
                nm.ensure_label(run_gh, repo, LABEL, "Mutants the fuzz replay does not catch")
                ensure_epic_label(run_gh, repo)
            lines.append("")
            for group in groups:
                title, body = nm.render_issue(group, all_keys, context, wording=wording)
                if args.file_issues:
                    url = nm.file_issue(run_gh, repo, title, body, LABELS)
                    lines.append(f"- [{title}]({url})")
                else:
                    lines.append(f"- {title} (not filed: `--file-issues` is off)")
                    if args.dry_run_dir is not None:
                        args.dry_run_dir.mkdir(parents=True, exist_ok=True)
                        name = re.sub(r"[^A-Za-z0-9]+", "-", group.reference).strip("-")
                        (args.dry_run_dir / f"{name}.md").write_text(
                            f"# {title}\n\n{body}", "utf-8"
                        )
        lines.append("\n<details><summary>Every survivor</summary>\n")
        lines += [f"- `{m.name}`" for m in survivors]
        lines.append("\n</details>")
        lines += [f"- left out by a `cfg`: `{m.name}`" for m in gated]
    summarise("\n".join(lines) + "\n")
    return 0


def ensure_epic_label(run_gh: Run, repo: str) -> None:
    """`area:fuzzing`, as the nightly's crash issues carry it (created if it is missing)."""
    nf.ensure_labels(run_gh, repo)


# --- The canary ----------------------------------------------------------------

#: A mutant the replay is known to catch, which each shard runs before its sample: Kibana KQL's
#: `debug_lex` replaced by `vec![]`, which the target's lexeme-tiling check fails on (about 25 s of
#: replay, the saved corpus loaded or not). Not an entry point: `analyze -> Default::default()` and
#: `parse_tree -> 0` survive the `_saved` replay, as `cut -> ""` does. If it survives, the replay
#: is no judge in this run.
CANARY_PACKAGE = "opentide-kuery"
CANARY_FILE = "crates/opentide-kuery/src/lib.rs"
CANARY_FILTER = r"replace debug_lex -> .* with vec!\[\]$"
#: Seconds a mutant's tests may take: cargo-mutants' default with `--baseline skip` is 300 s,
#: and a replay that outgrows it would count as a timeout, which is a catch.
MUTANT_TIMEOUT = 900


def canary_arguments() -> list[str]:
    """cargo-mutants' arguments for the canary: its one mutant, judged as the sample is."""
    return ["--package", CANARY_PACKAGE, "--test-package", TEST_PACKAGE, "-f", CANARY_FILE,
            "--re", CANARY_FILTER]  # fmt: skip


def canary_args_command(_: argparse.Namespace) -> int:
    sys.stdout.write("".join(f"{a}\n" for a in canary_arguments()))
    return 0


def canary_check(args: argparse.Namespace) -> int:
    """Fails unless the canary's mutant was tested and caught."""
    out = args.out / "mutants.out"

    def lines(name: str) -> list[str]:
        path = out / f"{name}.txt"
        return (
            [x for x in path.read_text(encoding="utf-8").splitlines() if x.strip()]
            if path.is_file()
            else []
        )

    caught, missed = lines("caught") + lines("timeout"), lines("missed")
    if missed or not caught:
        what = f"survived: {missed[0]}" if missed else "was not tested (the filter matched nothing)"
        sys.stdout.write(f"::error::The canary mutant {what}: the replay is no judge in this run\n")
        return 1
    sys.stdout.write(f"The canary was caught: {caught[0]}\n")
    return 0


# --- The corpora the week reads ------------------------------------------------

#: How long before the current corpus the previous one is taken: a week's entries are
#: those the nightly grew since.
WEEK = datetime.timedelta(days=7)


def corpus_runs(
    run_gh: Run, repo: str, branch: str, now: datetime.datetime | None = None
) -> tuple[str, str]:
    """The runs of the newest `fuzz-corpus` artifact of `branch`, and of the newest one that
    is at least a week older (its entries are last week's): '' for each that is not kept.

    The nightly keeps its artifacts 30 days, so a week back is there unless the nightly
    stopped; then every entry of the current corpus is new.
    """
    listed = run_gh(
        "api",
        f"repos/{repo}/actions/artifacts?name={nf.CORPUS_ARTIFACT}&per_page=100",
        "--jq",
        ".artifacts | map({expired, run: .workflow_run.id, "
        "branch: .workflow_run.head_branch, created: .created_at}) | .[] | @json",
    )
    found = [json.loads(line) for line in listed.splitlines() if line.strip()]
    found = [a for a in found if a["branch"] == branch and not a["expired"]]
    if not found:
        return "", ""
    found.sort(key=lambda a: a["created"], reverse=True)
    newest = found[0]
    created = datetime.datetime.fromisoformat(newest["created"])
    older = [
        a
        for a in found[1:]
        if datetime.datetime.fromisoformat(a["created"]) <= created - WEEK
        and a["run"] != newest["run"]
    ]
    return str(newest["run"]), str(older[0]["run"]) if older else ""


def corpus_runs_command(args: argparse.Namespace, run_gh: Run = gh) -> int:
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    branch = os.environ.get("BASE_BRANCH", "development")
    current, previous = corpus_runs(run_gh, repo, branch)
    if not current and branch != DEFAULT_BRANCH:
        # A branch under test has no nightly of its own: development's corpus will do.
        current, previous = corpus_runs(run_gh, repo, DEFAULT_BRANCH)
    summarise(
        "### Corpora\n\n"
        + (
            f"The nightly's corpus: run {current}; last week's: "
            f"{'run ' + previous if previous else 'none kept, every entry counts as new'}.\n"
            if current
            else "No `fuzz-corpus` artifact on this branch: the replay has its seeds only "
            "and there is nothing to feed.\n"
        )
    )
    write_outputs({"corpus-run": current, "previous-run": previous})
    return 0


# --- The week's new corpus entries ---------------------------------------------


def file_hash(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def target_inputs(corpus: Path, target: str) -> list[Path]:
    """A target's saved inputs of a corpus: its `corpus/` folder if it has one, else its
    folder (the shape `merge` leaves and the shape of a run's)."""
    root = corpus / target
    grown = root / "corpus"
    base = grown if grown.is_dir() else root
    if not base.is_dir():
        return []
    return sorted(p for p in base.rglob("*") if p.is_file() and not p.name.startswith("."))


def new_inputs(
    corpus: Path, previous: Path | None, per_target: int, seed: str, targets: Sequence[str]
) -> dict[str, list[Path]]:
    """Each target's inputs that `previous` does not hold (by content), at most
    `per_target` of them, drawn by `seed`. Without a previous corpus, all are new."""
    found: dict[str, list[Path]] = {}
    for target in targets:
        held = (
            {file_hash(p) for p in target_inputs(previous, target)}
            if previous is not None
            else set()
        )
        fresh = [p for p in target_inputs(corpus, target) if file_hash(p) not in held]
        if len(fresh) > per_target:
            fresh = sorted(random.Random(f"{seed}:{target}").sample(fresh, per_target))
        if fresh:
            found[target] = fresh
    return found


def render(binary: Path, corpus: Path, files: Sequence[Path]) -> list[dict[str, Any]]:
    """`fuzz-render`'s rows for these files of `corpus`."""
    paths = "".join(f"{p.relative_to(corpus).as_posix()}\n" for p in files)
    done = subprocess.run(
        [str(binary), str(corpus)], input=paths, capture_output=True, text=True, check=True
    )
    return [json.loads(line) for line in done.stdout.splitlines() if line.strip()]


def feed_name(row: Mapping[str, Any]) -> str:
    """A feed file's name: the entry's hash, so the same input is the same file."""
    return f"{str(row['id'])[:16]}.{VENDOR_TARGETS[str(row['target'])]}"


def new_entries(args: argparse.Namespace) -> int:
    seed = args.seed or week_seed()
    previous = args.previous if args.previous and args.previous.is_dir() else None
    chosen = new_inputs(args.corpus, previous, args.per_target, seed, sorted(QUERY_TARGETS))
    rows: list[dict[str, Any]] = []
    for files in chosen.values():
        rows += render(args.render, args.corpus, files)
    rows = [r for r in rows if r.get("text", "").strip()]
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "queries.jsonl").write_text(
        "".join(json.dumps(r, sort_keys=True) + "\n" for r in rows), encoding="utf-8"
    )
    feed = args.out / "feed"
    if feed.exists():
        shutil.rmtree(feed)
    table = ["| Target | New entries | Rendered | Vendor feed |", "|---|---|---|---|"]
    for target in sorted(QUERY_TARGETS):
        mine = [r for r in rows if r["target"] == target]
        if target in VENDOR_TARGETS and mine:
            (feed / target).mkdir(parents=True, exist_ok=True)
            for row in mine:
                (feed / target / feed_name(row)).write_text(row["text"], encoding="utf-8")
        table.append(
            f"| {target} | {len(chosen.get(target, []))} | {len(mine)} | "
            f"{len(mine) if target in VENDOR_TARGETS else '—'} |"
        )
    summarise(
        f"### New corpus entries ({'against last week' if previous else 'no last week: all new'}, "
        f"seed {seed})\n\n" + "\n".join(table) + "\n"
    )
    return 0


# --- The last release ----------------------------------------------------------


@dataclass(frozen=True)
class Pin:
    """The release the comparison runs against: its tag, asset and the asset's SHA-256."""

    tag: str
    asset: str
    sha256: str


def read_pin(path: Path = PIN_FILE) -> Pin:
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    pin = Pin(str(data["tag"]), str(data["asset"]), str(data["sha256"]).lower())
    if not re.fullmatch(r"[0-9a-f]{64}", pin.sha256):
        raise ValueError(f"{path}: sha256 is not 64 hex digits")
    if pin.tag.lstrip("v") not in pin.asset:
        raise ValueError(f"{path}: the asset {pin.asset} is not the tag {pin.tag}'s")
    return pin


def verify(path: Path, expected: str) -> None:
    """Raises unless `path`'s SHA-256 is `expected`: a binary that was not checked never runs."""
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    if digest.hexdigest() != expected.lower():
        raise ValueError(f"{path.name}: SHA-256 {digest.hexdigest()}, the pin says {expected}")


def fetch_release(args: argparse.Namespace, run_gh: Run = gh) -> int:
    pin = read_pin(args.pin)
    repo = os.environ.get("GITHUB_REPOSITORY", "opentidehq/opentide")
    args.out.mkdir(parents=True, exist_ok=True)
    run_gh(
        "release",
        "download",
        pin.tag,
        "--repo",
        repo,
        "--pattern",
        pin.asset,
        "--dir",
        str(args.out),
        "--clobber",
    )
    binary = args.out / pin.asset
    verify(binary, pin.sha256)
    final = args.out / "opentide-release"
    binary.replace(final)
    final.chmod(0o755)
    latest = ""
    with contextlib.suppress(subprocess.CalledProcessError):
        latest = run_gh("api", f"repos/{repo}/releases/latest", "--jq", ".tag_name").strip()
    note = f"Last release pinned: {pin.tag} (`{pin.asset}`, SHA-256 `{pin.sha256[:16]}…` verified)."
    if latest and latest != pin.tag:
        sys.stdout.write(
            f"::notice::The last release pin is {pin.tag}, the latest release is {latest}: "
            "update scripts/ci/last_release.toml\n"
        )
        note += (
            f"\n\n> The latest release is {latest}: update `scripts/ci/last_release.toml` "
            "(tag, asset, sha256 from the release's SHA256SUMS)."
        )
    summarise(f"### Last release\n\n{note}\n")
    write_outputs({"tag": pin.tag, "latest": latest})
    return 0


# --- The comparison with the last release --------------------------------------


@dataclass(frozen=True)
class Outcome:
    """What one binary said of one query: the exit status and the findings' codes."""

    exit: int
    #: `severity:code`, each once.
    codes: frozenset[str]
    failure: str = ""

    @property
    def accepted(self) -> bool:
        return self.exit == 0

    @classmethod
    def read(cls, exit_status: int, stdout: str) -> Outcome:
        """From `validate query --json`: its `diagnostics`, or, when the command failed
        before it could check (a query that is not UTF-8), its `failure.code`."""
        try:
            document = json.loads(stdout)
        except ValueError:
            return cls(exit_status, frozenset(), "not json")
        if not isinstance(document, dict):
            return cls(exit_status, frozenset(), "not an object")
        found = (
            document.get("diagnostics") or (document.get("report") or {}).get("diagnostics") or []
        )
        codes = frozenset(
            f"{d.get('severity', '?')}:{d['code']}"
            for d in found
            if isinstance(d, dict) and "code" in d
        )
        failure = document.get("failure")
        return cls(
            exit_status, codes, str(failure.get("code", "")) if isinstance(failure, dict) else ""
        )


@dataclass(frozen=True)
class Difference:
    """One query the two binaries disagree on."""

    id: str
    target: str
    #: `acceptance` (one accepts, the other rejects) or `codes` (the same verdict, other findings).
    kind: str
    old: Outcome
    new: Outcome
    #: Codes only the last release reports / only the current one does, and whether the
    #: catalogs of the two versions explain every one (a code the current version added or
    #: dropped, a rename): such a difference is the change itself, not a disagreement.
    removed: frozenset[str] = frozenset()
    added: frozenset[str] = frozenset()
    explained: bool = False


def code_of(entry: str) -> str:
    return entry.split(":", 1)[1] if ":" in entry else entry


def compare_outcomes(
    row: Mapping[str, Any],
    old: Outcome,
    new: Outcome,
    old_catalog: frozenset[str],
    new_catalog: frozenset[str],
) -> Difference | None:
    """The difference between what the last release and the current binary say of a query,
    or None when they agree.

    They agree when both accept or both reject and report the same findings. Otherwise
    the codes that only one reports are checked against the two versions' catalogs
    (`opentide explain`): every code only the current version reports must be one the
    last release did not have (new), and every code only the last release reports one the
    current version no longer has (dropped or renamed). A difference those explain is the
    release's own change and `explained`; any other is a disagreement. A change of
    acceptance is explained when each code that made the rejecting side reject is explained.
    """
    removed = old.codes - new.codes
    added = new.codes - old.codes
    if old.accepted == new.accepted and not removed and not added and old.failure == new.failure:
        return None
    kind = "acceptance" if old.accepted != new.accepted else "codes"
    new_codes = {code_of(c) for c in added}
    gone_codes = {code_of(c) for c in removed}
    explained = (
        all(c not in old_catalog and c in new_catalog for c in new_codes)
        and all(c in old_catalog and c not in new_catalog for c in gone_codes)
        and (bool(new_codes) or bool(gone_codes))
    )
    return Difference(str(row["id"]), str(row["target"]), kind, old, new, removed, added, explained)


def catalog(
    binary: Path, call: Callable[..., subprocess.CompletedProcess[str]] | None = None
) -> frozenset[str]:
    """Every diagnostic code `binary` explains (`opentide --json explain`)."""
    call = call or _call
    done = call([str(binary), "--json", "explain"])
    try:
        document = json.loads(done.stdout)
    except ValueError:
        return frozenset()
    entries = document.get("codes", document) if isinstance(document, dict) else document
    found: set[str] = set()
    for entry in entries if isinstance(entries, list) else []:
        code = entry.get("code") if isinstance(entry, dict) else entry
        if isinstance(code, str):
            found.add(code)
    return frozenset(found)


def _call(
    argv: Sequence[str], cwd: Path | None = None, timeout: float = 120
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        list(argv), capture_output=True, text=True, check=False, cwd=cwd, timeout=timeout
    )


def validate_argv(binary: Path, path: Path, platform: str) -> list[str]:
    argv = [str(binary), "--json", "validate", "query", "--file", str(path)]
    return [*argv, "--platform", platform] if platform else argv


def check_query(
    binary: Path,
    row: Mapping[str, Any],
    scratch: Path,
    call: Callable[..., subprocess.CompletedProcess[str]] | None = None,
) -> Outcome:
    """One query through `validate query --json`, as a file of its language."""
    call = call or _call
    extension = QUERY_TARGETS[str(row["target"])]
    path = scratch / f"{str(row['id'])[:16]}.{extension}"
    path.write_text(str(row["text"]), encoding="utf-8")
    try:
        done = call(validate_argv(binary, path, str(row.get("platform", ""))), cwd=scratch)
    except subprocess.TimeoutExpired:
        return Outcome(124, frozenset(), "timeout")
    finally:
        path.unlink(missing_ok=True)
    return Outcome.read(done.returncode, done.stdout)


#: `Outcome.failure` of an answer that is no `--json` document.
UNREADABLE = ("not json", "not an object")


@dataclass
class Comparison:
    """A run's result: the queries compared and where the two versions differ."""

    total: int = 0
    by_target: dict[str, int] = field(default_factory=dict)
    differences: list[Difference] = field(default_factory=list)
    #: Queries each binary answered with something that is not `--json`'s document.
    unreadable_old: int = 0
    unreadable_new: int = 0

    @property
    def broken(self) -> str:
        """Which binary answered every query with no JSON ('' when neither did): the run
        compared nothing, and agreement would be silence."""
        if not self.total:
            return ""
        if self.unreadable_old == self.total:
            return "the last release"
        if self.unreadable_new == self.total:
            return "the current binary"
        return ""

    @property
    def disagreements(self) -> list[Difference]:
        return [d for d in self.differences if not d.explained]

    @property
    def explained(self) -> list[Difference]:
        return [d for d in self.differences if d.explained]


def compare_all(
    rows: Sequence[Mapping[str, Any]],
    old: Path,
    new: Path,
    scratch: Path,
    jobs: int = 4,
    call: Callable[..., subprocess.CompletedProcess[str]] | None = None,
) -> Comparison:
    # Each check runs in the scratch folder: a relative path to a binary would not be found there.
    old, new = old.resolve(), new.resolve()
    old_catalog, new_catalog = catalog(old, call), catalog(new, call)
    result = Comparison()

    def one(row: Mapping[str, Any]) -> tuple[Mapping[str, Any], Outcome, Outcome]:
        return row, check_query(old, row, scratch, call), check_query(new, row, scratch, call)

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        for row, before, after in pool.map(one, rows):
            result.total += 1
            target = str(row["target"])
            result.by_target[target] = result.by_target.get(target, 0) + 1
            result.unreadable_old += before.failure in UNREADABLE
            result.unreadable_new += after.failure in UNREADABLE
            found = compare_outcomes(row, before, after, old_catalog, new_catalog)
            if found is not None:
                result.differences.append(found)
    return result


def annotate(level: str, title: str, message: str) -> str:
    """A workflow command (`::warning title=...::...`) with its data escaped."""

    def escape(text: str, properties: bool = False) -> str:
        text = text.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
        return text.replace(":", "%3A").replace(",", "%2C") if properties else text

    return f"::{level} title={escape(title, True)}::{escape(message)}"


def describe(outcome: Outcome) -> str:
    verdict = "accepts" if outcome.accepted else f"rejects (exit {outcome.exit})"
    codes = ", ".join(f"`{c}`" for c in sorted(outcome.codes)) or "no findings"
    return f"{verdict}; {codes}" + (f"; {outcome.failure}" if outcome.failure else "")


def render_comparison(result: Comparison, tag: str, shown: int = 40) -> str:
    """The comparison as the summary shows it: counts, the disagreements, then the
    differences the two versions' code catalogs explain."""
    lines = [
        f"### Differential against {tag}\n",
        f"{result.total} queries through `validate query --json`: "
        f"{len(result.disagreements)} disagreement(s), {len(result.explained)} explained by "
        "codes the versions added, dropped or renamed.\n",
    ]
    for title, rows in (("Disagreements", result.disagreements), ("Explained", result.explained)):
        if not rows:
            continue
        lines += [
            f"\n#### {title}\n",
            "| Query | Target | Kind | Last release | Current |",
            "|---|---|---|---|---|",
        ]
        for d in rows[:shown]:
            lines.append(
                f"| `{d.id[:12]}` | {d.target} | {d.kind} | {describe(d.old)} | {describe(d.new)} |"
            )
        if len(rows) > shown:
            lines.append(f"\n({len(rows) - shown} more in `release-differential.json`.)")
    return "\n".join(lines) + "\n"


def compare_command(args: argparse.Namespace) -> int:
    rows = [
        json.loads(line)
        for line in args.queries.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    if args.limit:
        rows = rows[: args.limit]
    with tempfile.TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        result = compare_all(rows, args.old, args.new, scratch, args.jobs)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(
        json.dumps(
            {
                "tag": args.tag,
                "queries": result.total,
                "by_target": result.by_target,
                "disagreements": [difference_json(d) for d in result.disagreements],
                "explained": [difference_json(d) for d in result.explained],
            },
            indent=1,
        )
        + "\n",
        encoding="utf-8",
    )
    summarise(render_comparison(result, args.tag))
    for d in result.disagreements:
        sys.stdout.write(
            annotate("warning", f"Differential against {args.tag}: {d.target}",
                     f"{d.id[:12]}: last release {describe(d.old)}; current {describe(d.new)}")
            + "\n"
        )  # fmt: skip
    if result.broken:
        sys.stdout.write(
            f"::error::{result.broken} answered every one of the {result.total} queries with "
            "something that is not JSON: nothing was compared\n"
        )
        return 1
    return 0


def difference_json(d: Difference) -> dict[str, Any]:
    return {
        "id": d.id,
        "target": d.target,
        "kind": d.kind,
        "removed": sorted(d.removed),
        "added": sorted(d.added),
        "old": describe(d.old),
        "new": describe(d.new),
    }


# --- The vendor feed's reports and the one summary -----------------------------


#: The repository: where the oracles' ledger is.
REPO_ROOT = Path(__file__).resolve().parents[2]
EXCEPTIONS = Path("crates/testdata/oracles/exceptions.toml")
#: A corpus fixture's tag line (`// prod:...`), which is no part of the query.
FIXTURE_TAG = re.compile(r"\A(//|```|#) prod:[^\n]*\n")


def normalise(text: str) -> str:
    """A query as the ledger compares it: its words, whatever the spacing."""
    return " ".join(text.split())


def ledger_texts(root: Path = REPO_ROOT) -> dict[str, set[str]]:
    """The queries `exceptions.toml` already lists, by language: the text of each file a
    `[[language]]` entry names in `paths` (a query inside a Tide rule, `file#field`, is not read).
    A disagreement on one of them is known: the oracles' ledger holds it and its reason."""
    data = tomllib.loads((root / EXCEPTIONS).read_text(encoding="utf-8"))
    found: dict[str, set[str]] = {}
    for language, entries in data.items():
        if not isinstance(entries, list):
            continue
        for entry in entries:
            for listed in entry.get("paths", []) if isinstance(entry, dict) else []:
                path = root / str(listed).split("#", 1)[0]
                if "#" in str(listed) or not path.is_file():
                    continue
                text = FIXTURE_TAG.sub("", path.read_text(encoding="utf-8", errors="replace"), 1)
                found.setdefault(language, set()).add(normalise(text))
    return found


@dataclass(frozen=True)
class ListedClass:
    """A class of disagreement an `exceptions.toml` entry lists: the engine's verdict (`ours`,
    `accepts` or `rejects`) together with a diagnostic code it reported (any severity). The
    entry's `reason` says why the engine and the reference differ on every such query."""

    id: str
    ours: str
    codes: frozenset[str]


def ledger_classes(root: Path = REPO_ROOT) -> dict[str, list[ListedClass]]:
    """The classes `exceptions.toml` lists, by language: an entry with `codes` (a list of
    diagnostic codes) and `ours` (`accepts` or `rejects`) next to its `paths` or `names`."""
    data = tomllib.loads((root / EXCEPTIONS).read_text(encoding="utf-8"))
    found: dict[str, list[ListedClass]] = {}
    for language, entries in data.items():
        if not isinstance(entries, list):
            continue
        for entry in entries:
            if not isinstance(entry, dict) or "codes" not in entry:
                continue
            ours = str(entry.get("ours", ""))
            codes = entry["codes"]
            if ours not in ("accepts", "rejects") or not isinstance(codes, list) or not codes:
                raise ValueError(
                    f"[[{language}]] {entry.get('id')}: `codes` needs a list of codes and "
                    "`ours` of `accepts` or `rejects`"
                )
            found.setdefault(language, []).append(
                ListedClass(str(entry.get("id")), ours, frozenset(map(str, codes)))
            )
    return found


def class_of(row: Mapping[str, str], listed: Sequence[ListedClass]) -> ListedClass | None:
    """The listed class a disagreement belongs to: the engine's verdict is the entry's, and it
    reported one of the entry's codes on the query."""
    verdict = row["ours"].split()[0] if row["ours"].split() else ""
    codes = {c for c in row.get("codes", "").split(",") if c}
    return next((c for c in listed if c.ours == verdict and c.codes & codes), None)


def split_known(
    report: Mapping[str, Any],
    feed: Path | None,
    ledger: Mapping[str, set[str]],
    classes: Mapping[str, Sequence[ListedClass]] | None = None,
) -> tuple[list[dict[str, str]], list[dict[str, str]]]:
    """A report's disagreements as (new, known): known when the fed query is in the ledger, or
    when it belongs to a class `exceptions.toml` lists (a known row of a class has its `class`)."""
    new: list[dict[str, str]] = []
    known: list[dict[str, str]] = []
    listed = ledger.get(report["language"], set())
    listed_classes = (classes or {}).get(report["language"], [])
    for row in report["disagreements"]:
        path = (feed / report["language"] / row["id"]) if feed else None
        text = path.read_text(encoding="utf-8", errors="replace") if path and path.is_file() else ""
        if text and normalise(text) in listed:
            known.append(row)
        elif (klass := class_of(row, listed_classes)) is not None:
            known.append({**row, "class": klass.id})
        else:
            new.append(row)
    return new, known


def read_reports(folder: Path) -> list[dict[str, Any]]:
    """The oracles' feed reports under `folder`, by file name."""
    return [
        json.loads(path.read_text(encoding="utf-8"))
        for path in sorted(folder.glob("**/oracle-feed-*.json"))
    ]


def vendor_rows(
    folder: Path,
    feed: Path | None = None,
    ledger: Mapping[str, set[str]] | None = None,
    classes: Mapping[str, Sequence[ListedClass]] | None = None,
) -> list[str]:
    """The summary's lines for the oracles' feed reports (`oracle-feed-<language>.json`):
    each disagreement new, or `known (ledger)` when `exceptions.toml` lists that query."""
    reports = read_reports(folder)
    if not reports:
        return ["### Vendor differentials\n", "No oracle reported."]
    lines = [
        "### Vendor differentials\n",
        "| Language | Reference | Queries | New disagreements | Known (ledger) |",
        "|---|---|---|---|---|",
    ]
    split = [split_known(r, feed, ledger or {}, classes) for r in reports]
    for report, (new, known) in zip(reports, split, strict=True):
        lines.append(
            f"| {report['language']} | {report['reference']} | {report['queries']} | "
            f"{len(new)} | {len(known)} |"
        )
    for report, (new, known) in zip(reports, split, strict=True):
        rows = [
            *((r, "new") for r in new),
            *(
                (r, f"known (class {r['class']})" if "class" in r else "known (ledger)")
                for r in known
            ),
        ]
        if rows:
            lines += [
                "",
                f"#### {report['language']} against {report['reference']}",
                "",
                "| Entry | Engine | Reference | |",
                "|---|---|---|---|",
            ]
            for row, status in rows[:40]:
                lines.append(f"| `{row['id']}` | {row['ours']} | {row['theirs']} | {status} |")
            if len(rows) > 40:
                lines.append(f"\n({len(rows) - 40} more in the report.)")
    return lines


def summary_command(
    args: argparse.Namespace,
    ledger: Mapping[str, set[str]] | None = None,
    classes: Mapping[str, Sequence[ListedClass]] | None = None,
) -> int:
    ledger = ledger_texts() if ledger is None else ledger
    classes = ledger_classes() if classes is None else classes
    lines = vendor_rows(args.reports, args.feed, ledger, classes) if args.reports else []
    summarise("\n".join(lines) + "\n")
    for report in read_reports(args.reports) if args.reports else []:
        for row in split_known(report, args.feed, ledger, classes)[0]:
            sys.stdout.write(
                annotate("warning", f"{report['language']} against {report['reference']}",
                         f"{row['id']}: ours {row['ours']}; {report['reference']} {row['theirs']}")
                + "\n"
            )  # fmt: skip
    return 0


# --- Issues for the differentials' findings ------------------------------------

#: The label of those issues, and the hidden marker of their keys (a key is the hash of a
#: finding's signature, so a signature is filed once, open or closed).
DIFF_LABEL = "fuzz-differential"
DIFF_MARKER = re.compile(r"<!-- fuzz-differential-keys: ([0-9a-f ]+) -->")
DIFF_LABELS = ("area:fuzzing", DIFF_LABEL)


@dataclass
class Finding:
    """The entries of one reference that disagree with the engine the same way."""

    reference: str
    signature: str
    #: (entry id, what the engine said, what the reference said, the query).
    entries: list[tuple[str, str, str, str]] = field(default_factory=list)

    @property
    def key(self) -> str:
        return hashlib.sha256(self.signature.encode()).hexdigest()[:16]

    @property
    def minimal(self) -> tuple[str, str, str, str]:
        """The shortest query: the smallest reproduction."""
        return min(self.entries, key=lambda e: (len(e[3]), e[0]))


def vendor_signature(language: str, ours: str, theirs: str) -> str:
    """A vendor disagreement's signature: the language, the engine's verdict and codes (not
    the message, which names the query's own words) and the reference's verdict."""
    return f"{language}|{ours.split(':')[0].strip()}|{theirs.split()[0] if theirs.split() else ''}"


def release_signature(row: Mapping[str, Any]) -> str:
    return (f"release|{row['target']}|{row['kind']}|+{','.join(sorted(row['added']))}"
            f"|-{','.join(sorted(row['removed']))}")  # fmt: skip


def findings_of(
    reports: Path | None,
    feed: Path | None,
    release: Path | None,
    queries: Path | None,
    ledger: Mapping[str, set[str]] | None = None,
    classes: Mapping[str, Sequence[ListedClass]] | None = None,
) -> list[Finding]:
    """The disagreements of the oracles' reports and of the release comparison, by signature."""
    found: dict[str, Finding] = {}
    for report in read_reports(reports) if reports and reports.is_dir() else []:
        language = report["language"]
        # A disagreement the oracles' ledger lists, by query or by class, is known, and never filed.
        new = split_known(
            report,
            feed,
            ledger_texts() if ledger is None else ledger,
            ledger_classes() if classes is None else classes,
        )[0]
        for row in new:
            path = (feed / language / row["id"]) if feed else None
            text = (
                path.read_text(encoding="utf-8", errors="replace")
                if path and path.is_file()
                else ""
            )
            signature = vendor_signature(language, row["ours"], row["theirs"])
            finding = found.setdefault(signature, Finding(report["reference"], signature))
            finding.entries.append((row["id"], row["ours"], row["theirs"], text))
    if release and release.is_file():
        document = json.loads(release.read_text(encoding="utf-8"))
        texts: dict[str, str] = {}
        if queries and queries.is_file():
            for line in queries.read_text(encoding="utf-8").splitlines():
                if line.strip():
                    row = json.loads(line)
                    texts[str(row["id"])] = str(row["text"])
        for row in document.get("disagreements", []):
            signature = release_signature(row)
            finding = found.setdefault(
                signature, Finding(f"the last release {document['tag']}", signature)
            )
            finding.entries.append((row["id"], row["new"], row["old"], texts.get(row["id"], "")))
    return sorted(found.values(), key=lambda f: (-len(f.entries), f.signature))


def render_finding(
    finding: Finding, run_url: str, extra: Sequence[Finding] = ()
) -> tuple[str, str]:
    """The title and body of the issue for a finding (and the signatures folded into it)."""
    everything = [finding, *extra]
    entry_id, ours, theirs, text = finding.minimal
    count = len(finding.entries)
    kind = "the current binary and" if finding.signature.startswith("release") else "the engine and"
    if extra:
        title = f"Fuzz differential: {len(everything)} more signatures"
    else:
        title = f"Fuzz differential: {kind} {finding.reference} disagree ({finding.signature})"
    lines = [
        f"The weekly fuzz differentials ([run]({run_url}), part of {EPIC}) found entries of the "
        f"nightly's corpus on which {kind} {finding.reference} disagree, with the signature "
        f"`{finding.signature}` ({count} entr{'y' if count == 1 else 'ies'}).",
        "",
        f"The shortest, `{entry_id}`:",
        "",
        nm._fenced(text.strip() or "(the query is not in the run's artifacts)", ""),
        "",
        f"- the current side: {nm._code_span(ours)}",
        f"- {finding.reference}: {nm._code_span(theirs)}",
        "",
        "Either the engine is wrong, or the difference is one to list "
        "(`crates/testdata/oracles/exceptions.toml` for a vendor, the release's own change for "
        "the last release). The run's artifacts hold every entry.",
    ]
    if extra:
        lines += [
            "",
            "Also in this run:",
            *[f"- `{f.signature}` ({len(f.entries)})" for f in extra],
        ]
    keys = " ".join(f.key for f in everything)
    return title, "\n".join(lines) + f"\n\n<!-- fuzz-differential-keys: {keys} -->\n"


def differential_report(args: argparse.Namespace, run_gh: Run = gh) -> int:
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    server = os.environ.get("GITHUB_SERVER_URL", "https://github.com")
    run_url = f"{server}/{repo}/actions/runs/{os.environ.get('GITHUB_RUN_ID', '0')}"
    findings = findings_of(args.reports, args.feed, args.release_report, args.queries)
    known = (
        nm.known_keys(run_gh, repo, DIFF_LABEL, DIFF_MARKER)
        if args.file_issues or args.known
        else set()
    )
    new = [f for f in findings if f.key not in known]
    lines = [
        f"### Differential issues: {len(findings)} signature(s), "
        f"{len(findings) - len(new)} already reported, {len(new)} new\n"
    ]
    issues = [(f, []) for f in new[:MAX_ISSUES]]
    if len(new) > MAX_ISSUES:
        # The ones past the cap fold into the last issue.
        folded = new[MAX_ISSUES - 1 :]
        issues = [*issues[: MAX_ISSUES - 1], (folded[0], folded[1:])]
    if issues and args.file_issues:
        nm.ensure_label(
            run_gh, repo, DIFF_LABEL, "Disagreements the weekly fuzz differentials found"
        )
        ensure_epic_label(run_gh, repo)
    for finding, extra in issues:
        title, body = render_finding(finding, run_url, extra)
        if args.file_issues:
            lines.append(f"- [{title}]({nm.file_issue(run_gh, repo, title, body, DIFF_LABELS)})")
        else:
            lines.append(f"- {title} (not filed: `--file-issues` is off)")
    summarise("\n".join(lines) + "\n")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    p = commands.add_parser("mutants-plan", help="the sample and its shards")
    p.add_argument("--out", type=Path, default=Path("replay-plan"))
    p.add_argument("--root", type=Path, default=Path())
    p.add_argument("--per-crate", type=int, default=PER_CRATE)
    p.add_argument("--crates", default="", help="comma-separated parser crates (default: all)")
    p.add_argument("--seed", default="", help="the sample's seed (default: the ISO week)")
    p.add_argument("--metadata", type=Path, help="`cargo metadata` (default: run it)")
    p = commands.add_parser("mutants-args", help="one shard's arguments, one a line")
    p.add_argument("--plan", type=Path, default=Path("replay-plan"))
    p.add_argument("--shard", type=int, required=True)
    p = commands.add_parser(
        "mutants-report", help="the score, and an issue per crate with survivors"
    )
    p.add_argument("--shards", type=Path, required=True)
    p.add_argument("--shard-count", type=int, required=True)
    p.add_argument("--plan", type=Path, default=Path("replay-plan"))
    p.add_argument("--head", default="")
    p.add_argument("--corpus-run", default="")
    p.add_argument("--root", type=Path, default=Path())
    p.add_argument("--metadata", type=Path)
    p.add_argument("--file-issues", action="store_true")
    p.add_argument("--known", action="store_true", help="read the known keys anyway")
    p.add_argument("--dry-run-dir", type=Path)
    commands.add_parser("corpus-runs", help="the runs of this week's and last week's corpus")
    p = commands.add_parser("new-entries", help="the week's new corpus entries, rendered")
    p.add_argument("--corpus", type=Path, required=True)
    p.add_argument("--previous", type=Path)
    p.add_argument("--render", type=Path, required=True, help="the fuzz-render binary")
    p.add_argument("--out", type=Path, default=Path("fuzz-feed"))
    p.add_argument("--per-target", type=int, default=PER_TARGET)
    p.add_argument("--seed", default="")
    p = commands.add_parser("release", help="fetch the pinned last release and check its SHA-256")
    p.add_argument("--out", type=Path, default=Path("release-bin"))
    p.add_argument("--pin", type=Path, default=PIN_FILE)
    p = commands.add_parser(
        "compare", help="the queries through the last release and the current binary"
    )
    p.add_argument("--queries", type=Path, required=True)
    p.add_argument("--old", type=Path, required=True)
    p.add_argument("--new", type=Path, required=True)
    p.add_argument("--tag", default="the last release")
    p.add_argument("--out", type=Path, default=Path("release-differential.json"))
    p.add_argument("--limit", type=int, default=0)
    p.add_argument("--jobs", type=int, default=4)
    p = commands.add_parser("canary-args", help="the canary mutant's arguments, one a line")
    p = commands.add_parser("canary-check", help="fail unless the canary was caught")
    p.add_argument("--out", type=Path, default=Path("replay-canary"))
    p = commands.add_parser("differential-report", help="an issue per signature of a finding")
    p.add_argument("--reports", type=Path, help="the oracles' feed reports")
    p.add_argument("--feed", type=Path, help="the vendor feed (the queries)")
    p.add_argument("--release-report", type=Path, help="release-differential.json")
    p.add_argument("--queries", type=Path, help="queries.jsonl")
    p.add_argument("--file-issues", action="store_true")
    p.add_argument("--known", action="store_true", help="read the known keys anyway")
    p = commands.add_parser("summary", help="the vendor feed's reports, in the summary")
    p.add_argument("--reports", type=Path)
    p.add_argument("--feed", type=Path, help="the vendor feed (the queries)")
    args = parser.parse_args(argv)
    handlers: dict[str, Callable[[argparse.Namespace], int]] = {
        "mutants-plan": plan_mutants,
        "mutants-args": mutants_args,
        "mutants-report": mutants_report,
        "corpus-runs": corpus_runs_command,
        "new-entries": new_entries,
        "release": fetch_release,
        "compare": compare_command,
        "canary-args": canary_args_command,
        "canary-check": canary_check,
        "differential-report": differential_report,
        "summary": summary_command,
    }
    return handlers[args.command](args)


if __name__ == "__main__":
    sys.exit(main())
