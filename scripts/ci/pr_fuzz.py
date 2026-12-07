"""The pull request's fuzzing: only the targets a change reaches (ci.yml's `fuzz-pr-*` jobs, #2766).

`cargo xtask fuzz` (ADR 0020) does the fuzzing and `nightly_fuzz.py` runs a shard of it; this
script decides what a pull request fuzzes, and what a crash it finds means.

    select    Reads the paths the change touches (`--base`/`--head`, or `--paths` for a dry
              run that touches nothing), maps them to workspace crates, and the crates to the
              targets that exercise them (`xtask/fuzz.toml`'s `crates`, followed through the
              dependency graph). Prints the selection as JSON and, with `--out`, writes the
              plan the shards run (the nightly's `shards.json` format).
    classify  Reads the shards' triage and fails when a crash is new: not a known class
              (`crates/opentide-fuzz/known.toml`) and not an open `area:fuzzing` issue's, and
              (with `--baseline`, the nightly's engine binary) not one the base branch's own
              engine crashes on too: the change did not make it, so it is reported, not failed
              on (#2976).

What is selected, in order of rule:

* Docs, tests, workflows and anything outside the fuzzed crates: nothing.
* The harness (`crates/opentide-fuzz/src`, the engine, `xtask/src/fuzz`, `xtask/fuzz.toml`,
  this script), `Cargo.lock` and the toolchain: every target, for a short run.
* A change in a crate the harness depends on that no target names: every target, short.
* A `seeds/<target>` or `regressions/<target>` change: that target.
* Otherwise the targets whose crates the change touches, the ones that reach the most changed
  lines first, at most MAX_TARGETS; the rest wait for the nightly and are named in the summary.

The reach maps of #2763 are not here yet (#2889): a target's reach is the crates `fuzz.toml`
lists and what they depend on, and "lines" are the lines the diff changes in those crates.

The standard library only; `changes.py`'s graph (`cargo metadata --no-deps`) for the crates.
"""

from __future__ import annotations

import argparse
import fnmatch
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import tomllib
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from types import ModuleType
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def _load(name: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, HERE / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules.setdefault(name, module)
    spec.loader.exec_module(module)
    return module


changes = _load("changes")
nightly = _load("nightly_fuzz")

# --- The budget ------------------------------------------------------------------------------

#: Targets a change fuzzes at most, and the runners they spread over: one target a runner, so a
#: targeted run is a build and MINUTES of fuzzing on each (the build is cached by the crates it
#: instruments, ci.yml's `fuzz-pr`).
MAX_TARGETS = 8
SHARDS = 8
#: One target's run: cores and minutes. At most 8 runners x 2 cores x 2 minutes of fuzzing (3 made
#: a shard 10-13 minutes with the build, #2978; the bar is 12 at the 90th percentile).
CORES = 2
MINUTES = 2.0
#: The harness changed: every target (about 50), 30 seconds each, over the same 8 runners (6 each).
#: This tier is not held to the targeted run's time.
FULL_MINUTES = 0.5
#: Crash kinds the PR tier reports as a warning and does not fail on: a run that was too slow or
#: too big on a shared 2-core runner is not a fault of the change (the nightly still files them).
WARN_KINDS = frozenset({"timeout", "out-of-memory"})
#: The nightly's engine binary (engine-fuzz.yml uploads it as this artifact; the file is named
#: ENGINE_BINARY): the base branch's own build, which a new crash's input is replayed against.
ENGINE_ARTIFACT = "fuzz-engine"
ENGINE_BINARY = "opentide-fuzz-engine"
#: Seconds one replay may take (the engine's own limit on an input is far lower): a hung
#: replay is a crash of the base branch's engine, as a hang of the input is.
REPLAY_SECONDS = 60
#: What replaying an input on the base branch's engine says.
CRASHES, PASSES, UNUSABLE = "crashes", "passes", "unusable"

#: Paths that change what every target runs on.
HARNESS = (
    "crates/opentide-fuzz/src/*",
    "crates/opentide-fuzz/Cargo.toml",
    "crates/opentide-fuzz-engine/*",
    "xtask/src/fuzz/*",
    "xtask/fuzz.toml",
    "scripts/ci/pr_fuzz.py",
    "scripts/ci/nightly_fuzz.py",
    "Cargo.lock",
    "Cargo.toml",
    "rust-toolchain.toml",
)
#: The crates that read each directory of `data/catalogs/` (through `opentide_dataset::text!` in
#: their `src/` and their build scripts): the language catalogs are the language's crate and
#: `opentide-highlight`, whose `function_names` reads every `<lang>/functions.toml`. A directory
#: not named here is read by a crate this table does not know: every target runs.
CATALOG_READERS = {
    **{
        lang: (f"opentide-{lang}", "opentide-highlight")
        for lang in (
            "cql",
            "datadog",
            "eql",
            "esql",
            "exabeam",
            "falco",
            "kql",
            "spl",
            "yara",
            "yaral",
        )
    },
    "ecs": ("opentide-ecs",),
    "carbon_black": ("opentide-lucene",),
    "bitdefender": ("opentide-analysis", "opentide-schema"),
    "tide": ("opentide-analysis", "opentide-highlight", "opentide-schema"),
    "tz": ("opentide-schema",),
}
#: Other data the engines compile in: the crate that reads it.
DATA = {"highlights/*": ("opentide-highlight",)}


def data_readers(path: str) -> tuple[str, ...] | None:
    """The crates that read a data file; None: a catalog directory no crate is known to read."""
    parts = path.split("/")
    if parts[:2] == ["data", "catalogs"]:
        return CATALOG_READERS.get(parts[2]) if len(parts) > 3 else None
    for pattern, readers in DATA.items():
        if changes._matches(path, pattern):
            return readers
    return ()


#: Crates that hand their input to many engines (analysis), or run many crates' code (the
#: command line, the connectors): a target that names one reaches it, not everything below it,
#: unless the target is `deep` (the command line's own targets).
DISPATCHERS = frozenset({"opentide-analysis", "opentide-cli", "opentide-connectors"})
#: Workspace crates that are never the code under test.
TOOLING = frozenset({"opentide-fuzz", "opentide-fuzz-engine", "xtask", "xtask-verus"})
SAVED = ("seeds", "regressions")


# --- Reading the repository ------------------------------------------------------------------


@dataclass(frozen=True)
class Target:
    name: str
    klass: str
    crates: tuple[str, ...] | None
    deep: bool = False


def read_targets(path: Path) -> dict[str, Target]:
    """Each target of `xtask/fuzz.toml`, with the crates it names (None: it names none)."""
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    out: dict[str, Target] = {}
    for name, entry in data["target"].items():
        crates = entry.get("crates")
        out[name] = Target(
            name,
            entry["class"],
            tuple(crates) if crates is not None else None,
            bool(entry.get("deep", False)),
        )
    return out


def forward_graph(rdeps: Mapping[str, set[str]]) -> dict[str, set[str]]:
    """Each crate's dependencies: `changes.workspace_graph` gives the reverse."""
    deps: dict[str, set[str]] = {crate: set() for crate in rdeps}
    for crate, parents in rdeps.items():
        for parent in parents:
            deps.setdefault(parent, set()).add(crate)
    return deps


def closure(
    roots: Iterable[str], deps: Mapping[str, set[str]], follow_dispatchers: bool
) -> set[str]:
    """The roots and what they depend on; a dispatcher's dependencies only when asked."""
    seen: set[str] = set()
    stack = [c for c in roots if c in deps]
    while stack:
        crate = stack.pop()
        if crate in seen:
            continue
        seen.add(crate)
        if crate in DISPATCHERS and not follow_dispatchers:
            continue
        stack.extend(deps.get(crate, ()))
    return seen


def reach(target: Target, deps: Mapping[str, set[str]]) -> set[str] | None:
    """The workspace crates a target exercises (None: it names no crate)."""
    if target.crates is None:
        return None
    return closure(target.crates, deps, target.deep)


# --- The selection ---------------------------------------------------------------------------


@dataclass
class Selection:
    mode: str = "none"  # none | targets | all
    reasons: list[str] = field(default_factory=list)
    crates: list[str] = field(default_factory=list)
    targets: list[str] = field(default_factory=list)
    waiting: list[str] = field(default_factory=list)
    reached: str = ""  # the changed crates the selected targets reach (the summary names them)
    lines: dict[str, int] = field(default_factory=dict)

    @property
    def minutes(self) -> float:
        return FULL_MINUTES if self.mode == "all" else MINUTES

    def as_json(self) -> dict[str, Any]:
        return {
            "mode": self.mode,
            "reasons": self.reasons,
            "changed_crates": self.crates,
            "targets": self.targets,
            "waiting_for_the_nightly": self.waiting,
            "reached_crates": self.reached,
            "lines_reached": self.lines,
            "budget": {
                "cores": CORES,
                "minutes_per_target": self.minutes,
                "max_targets": MAX_TARGETS,
                "runners": SHARDS,
            },
        }


def parse_path(entry: str) -> tuple[str, int]:
    """`path` or `path:N`, the lines it changes (default 1)."""
    path, sep, count = entry.rpartition(":")
    if sep and count.isdigit():
        return path, int(count)
    return entry, 1


def saved_target(path: str) -> str | None:
    """The target a `seeds/<target>/...` or `regressions/<target>/...` file belongs to."""
    parts = path.split("/")
    if len(parts) >= 5 and parts[:2] == ["crates", "opentide-fuzz"] and parts[2] in SAVED:
        return parts[3]
    return None


def select(
    changed: Iterable[tuple[str, int]],
    targets: Mapping[str, Target],
    metadata: Mapping[str, Any],
) -> Selection:
    """What a change with these (path, changed lines) fuzzes."""
    dirs, rdeps = changes.workspace_graph(metadata)
    deps = forward_graph(rdeps)
    reaches = {name: reach(t, deps) for name, t in targets.items()}
    named: set[str] = set()
    for r in reaches.values():
        named |= r or set()
    fuzzed = closure(["opentide-fuzz"], deps, True) - TOOLING

    out = Selection()
    everything = False
    saved: dict[str, int] = {}
    lines: dict[str, int] = {}
    for path, count in changed:
        if any(changes._matches(path, p) for p in HARNESS):
            everything = True
            out.reasons.append(f"{path}: the harness or the toolchain")
            continue
        owner_target = saved_target(path)
        if owner_target is not None:
            if owner_target in targets:
                saved[owner_target] = saved.get(owner_target, 0) + count
                out.reasons.append(f"{path}: a saved input of {owner_target}")
            continue
        if any(fnmatch.fnmatchcase(path, p) for p in changes.NOT_SHIPPED):
            continue  # docs, tests, benches, examples
        readers = data_readers(path)
        if readers is None:
            everything = True
            out.reasons.append(f"{path}: a catalog no crate is known to read")
            continue
        crates = readers
        if not crates:
            owner = changes.owning_crate(path, dirs)
            crates = (owner,) if owner else ()
        for crate in crates:
            if crate not in fuzzed:
                continue  # not code under test
            lines[crate] = lines.get(crate, 0) + count
            out.reasons.append(f"{path}: {crate}")
    out.crates = sorted(lines)
    unnamed = sorted(c for c in lines if c not in named)
    if everything or unnamed:
        out.reasons += [f"{c}: no target names it" for c in unnamed]
        out.mode = "all"
        out.targets = sorted(targets)
        return out

    # The targets that name a changed crate themselves first, then most changed lines, then the
    # narrower ones (a parser's target before the command line's, which reaches it too).
    scored = dict(saved)
    direct: dict[str, int] = {}
    for name, r in reaches.items():
        hit = sum(n for c, n in lines.items() if r is None or c in r)
        if hit:
            scored[name] = scored.get(name, 0) + hit
        named_here = set(targets[name].crates or ())
        direct[name] = sum(n for c, n in lines.items() if c in named_here)
    width = {n: len(r) if r is not None else 10**6 for n, r in reaches.items()}
    ordered = sorted(scored, key=lambda n: (-direct.get(n, 0), -scored[n], width.get(n, 0), n))
    out.targets = ordered[:MAX_TARGETS]
    out.waiting = ordered[MAX_TARGETS:]
    out.lines = {n: scored[n] for n in out.targets}
    if out.targets:
        out.mode = "targets"
        touched: set[str] = set()
        for name in out.targets:
            r = reaches[name]
            touched |= set(lines) if r is None else set(lines) & r
        out.reached = ",".join(sorted(touched))
    return out


# --- The plan the shards run -----------------------------------------------------------------


def shards_for(selection: Selection) -> list[dict[str, Any]]:
    """The nightly's shard format: targets dealt over the runners, the most reaching first."""
    count = min(SHARDS, len(selection.targets))
    shards: list[dict[str, Any]] = []
    for index in range(count):
        mine = selection.targets[index::count]
        fuzzing = len(mine) * selection.minutes
        shards.append(
            {
                "name": str(index + 1),
                # `nightly_fuzz.py shard` keeps each target's figures under its class (a KeyError
                # without one: every shard of the PR tier died after its first target, #2978).
                # The PR tier keeps no corpus (nothing is committed or carried): no `cmin`, which
                # took 140-280 s after a 120 s run (#2978).
                "cmin": False,
                "class": "pr",
                "class_minutes": selection.minutes,
                "floors": {},
                "targets": mine,
                "cores": CORES,
                "minutes": selection.minutes,
                "plateau_minutes": None,
                # The fuzzing, plus a cold build and the triage: a hang past it is a failure.
                "timeout": int(fuzzing) + 25,
            }
        )
    return shards


def summary(selection: Selection) -> str:
    if selection.mode == "none":
        return "### PR fuzzing\n\nThe change touches no fuzzed code: nothing to run.\n"
    lines = [
        "### PR fuzzing\n\n",
        f"Mode: **{selection.mode}**: {len(selection.targets)} target(s), "
        f"{CORES} cores x {selection.minutes:g} min each on up to {SHARDS} runners.\n\n",
        f"Changed crates the targets reach: `{selection.reached or 'none'}`; the engine is built "
        "with every crate instrumented, as the nightly's is, so the compiler cache serves it.\n\n",
    ]
    lines += [f"- `{t}`\n" for t in selection.targets]
    if selection.waiting:
        lines.append(
            f"\nLeft for the nightly (more than {MAX_TARGETS} targets reach the change): "
            + ", ".join(f"`{t}`" for t in selection.waiting)
            + "\n"
        )
    return "".join(lines)


def changed_lines(base: str, head: str) -> list[tuple[str, int]]:
    """(path, changed lines) of `base...head`, as git counts them."""
    result = subprocess.run(
        ["git", "diff", "--no-renames", "--numstat", f"{base}...{head}"],
        cwd=ROOT,
        check=False,
        capture_output=True,
        text=True,
    )
    if result.returncode != 0:
        # Git cannot tell: fail open, as changes.py does (every target, briefly).
        return [("Cargo.lock", 1)]
    out: list[tuple[str, int]] = []
    for line in result.stdout.splitlines():
        added, removed, path = line.split("\t", 2)
        count = (int(added) if added.isdigit() else 1) + (int(removed) if removed.isdigit() else 0)
        out.append((path, max(count, 1)))
    return out


def select_command(args: argparse.Namespace) -> int:
    targets = read_targets(args.config)
    if args.metadata is not None:
        metadata = json.loads(args.metadata.read_text(encoding="utf-8"))
    else:
        metadata = changes.cargo_metadata()
    changed = (
        [parse_path(p) for p in args.paths]
        if args.paths is not None
        else changed_lines(args.base, args.head)
    )
    selection = select(changed, targets, metadata)
    shards = shards_for(selection)
    result = selection.as_json() | {"shards": shards}
    print(json.dumps(result, indent=2))
    if args.dry_run:
        return 0
    if args.out is not None:
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "shards.json").write_text(json.dumps(shards), encoding="utf-8")
        (args.out / "selection.json").write_text(json.dumps(result, indent=2), encoding="utf-8")
    matrix = {"include": [{"shard": s["name"], "timeout": s["timeout"]} for s in shards]}
    nightly.write_outputs(
        {
            "any": "true" if shards else "false",
            "shards": json.dumps(matrix, separators=(",", ":")),
            "corpus-run": nightly_corpus_run(),
            "engine-run": nightly_corpus_run(ENGINE_ARTIFACT),
        }
    )
    nightly.summarise(summary(selection))
    return 0


def nightly_corpus_run(artifact: str = nightly.CORPUS_ARTIFACT) -> str:
    """The run of the newest `artifact` on the base branch ('' when none or unreadable)."""
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    if not repo or not os.environ.get("GH_TOKEN"):
        return ""
    try:
        return nightly.corpus_run(
            nightly.gh, repo, os.environ.get("BASE_BRANCH", "development"), artifact
        )
    except (subprocess.CalledProcessError, OSError):
        return ""  # the seeds and regressions alone start the run


# --- What a crash means ----------------------------------------------------------------------


def known_classes(path: Path) -> set[tuple[str, str]]:
    """(target, code) of each `[[class]]` of `known.toml`: a failure the harness tolerates."""
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    return {(row["target"], row["code"]) for row in data.get("class", [])}


def classify_crashes(
    crashes: Sequence[Any], classes: set[tuple[str, str]], open_issues: Mapping[str, int]
) -> tuple[list[Any], list[tuple[Any, str]]]:
    """(new crashes, known ones with why): a new one fails the job."""
    new: list[Any] = []
    known: list[tuple[Any, str]] = []
    for crash in crashes:
        if crash.key in open_issues:
            known.append((crash, f"open issue #{open_issues[crash.key]}"))
            continue
        code = next(
            (c for (t, c) in sorted(classes) if t == crash.target and c in crash.message), None
        )
        if code is not None:
            known.append((crash, f"known class `{code}`"))
        else:
            new.append(crash)
    return new, known


def replay_verdict(returncode: int, signature_written: bool) -> str:
    """What one `opentide-fuzz-engine probe` run says of an input.

    `probe` exits 0 for an input that passes, 2 when it could not run (an unknown target, an
    unreadable input), and otherwise ends in the failure it found: a signature file (a panic, a
    limit), or only a status (a stack overflow, a signal, an abort). Only a failure the base
    branch's engine really has makes a crash inherited; a run that did not happen proves nothing.
    """
    if signature_written:
        return CRASHES
    if returncode == 0:
        return PASSES
    if returncode == 2:
        return UNUSABLE
    return CRASHES


def replay_on_baseline(
    binary: Path, crash: Any, run: Any = subprocess.run, seconds: float = REPLAY_SECONDS
) -> tuple[str, str]:
    """(verdict, detail): the crash's minimised input run on the base branch's engine."""
    if not crash.minimised.is_file():
        return UNUSABLE, f"no input at {crash.minimised.name}"
    with tempfile.TemporaryDirectory() as scratch:
        sidecar = Path(scratch) / "signature.json"
        try:
            done = run(
                [
                    str(binary),
                    "probe",
                    crash.target,
                    str(crash.minimised),
                    "--sidecar",
                    str(sidecar),
                ],
                check=False,
                capture_output=True,
                text=True,
                timeout=seconds,
            )
        except subprocess.TimeoutExpired:
            return CRASHES, f"no end after {seconds:g} s"
        except OSError as error:
            return UNUSABLE, f"the engine did not start: {error}"
        written = sidecar.is_file()
        verdict = replay_verdict(done.returncode, written)
        if verdict == UNUSABLE:
            tail = (done.stderr or "").strip().splitlines()[-1:] or ["exit status 2"]
            return verdict, tail[0][:200]
        if verdict == PASSES:
            return verdict, "the input passes"
        if written:
            try:
                found = json.loads(sidecar.read_text(encoding="utf-8"))
                message = str(found.get("message", ""))[:160]
                return verdict, f"{found.get('kind', 'failure')}: {message}"
            except (ValueError, OSError, AttributeError):
                pass
        return verdict, f"exit status {done.returncode}"


def split_by_baseline(
    new: Sequence[Any], replay: Any
) -> tuple[list[Any], list[tuple[Any, str]], list[tuple[Any, str]]]:
    """(introduced, inherited, unchecked) of the new crashes, by `replay(crash) -> (verdict, why)`.

    Inherited: the base branch's engine crashes on the input too, so the change did not make it.
    Introduced: it passes there. A replay that could not run leaves the crash introduced (so it
    fails: nothing is excused without proof), and its reason is listed in `unchecked`.
    """
    introduced: list[Any] = []
    inherited: list[tuple[Any, str]] = []
    unchecked: list[tuple[Any, str]] = []
    for crash in new:
        verdict, why = replay(crash)
        if verdict == CRASHES:
            inherited.append((crash, why))
            continue
        introduced.append(crash)
        if verdict == UNUSABLE:
            unchecked.append((crash, why))
    return introduced, inherited, unchecked


def classify_command(args: argparse.Namespace, run_gh: Any = nightly.gh) -> int:
    crashes = nightly.read_triage(args.triage)
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    issues: dict[str, int] = {}
    if crashes and repo:
        try:
            issues = nightly.known_issues(run_gh, repo)
        except (subprocess.CalledProcessError, OSError) as error:
            # Unreadable issues never make a crash known: it counts as new.
            sys.stdout.write(f"::warning::open issues unreadable: {str(error)[:200]}\n")
    new, known = classify_crashes(crashes, known_classes(args.known), issues)
    slow = [c for c in new if c.kind in WARN_KINDS]
    new = [c for c in new if c.kind not in WARN_KINDS]
    inherited: list[tuple[Any, str]] = []
    unchecked: list[tuple[Any, str]] = []
    baseline = getattr(args, "baseline", None)
    if new and baseline is not None and Path(baseline).is_file():
        new, inherited, unchecked = split_by_baseline(
            new, lambda crash: replay_on_baseline(Path(baseline), crash)
        )
    elif new:
        sys.stdout.write("::notice::no nightly engine to replay a new crash on: it fails\n")
    lines = [
        f"### PR fuzzing crashes: {len(new)} new, {len(known)} known, "
        f"{len(inherited)} already on the base branch\n\n"
    ]
    for crash in slow:
        lines.append(
            f"- warning (`{crash.kind}`, does not fail the PR tier): `{crash.target}`: "
            f"{nightly.title_of(crash)}\n"
        )
        sys.stdout.write(
            f"::warning::fuzz target {crash.target}: {crash.kind} (not a failure here; "
            "the nightly files it)\n"
        )
    for crash, why in inherited:
        lines.append(
            f"- reported, not failed on (the base branch's engine crashes on this input too: "
            f"{why}): `{crash.target}`: {nightly.title_of(crash)}\n"
        )
        sys.stdout.write(
            f"::warning::fuzz target {crash.target}: {nightly.title_of(crash)} (the base "
            "branch's engine crashes on this input too; not this change's)\n"
        )
    for crash, why in unchecked:
        lines.append(f"- not replayed on the base branch's engine (`{crash.target}`): {why}\n")
    for crash, why in known:
        lines.append(f"- known ({why}): `{crash.target}`: {nightly.title_of(crash)}\n")
    for crash in new:
        lines.append(
            f"- **new** `{crash.target}`: {nightly.title_of(crash)}\n\n"
            f"  Replay from a checkout, with the input of the `fuzz-pr-triage-*` artifact "
            f"(`{crash.minimised.name}`): `mkdir -p repro/{crash.target} && cp "
            f"{crash.minimised.name} repro/{crash.target}/input && "
            f"cargo xtask fuzz replay {crash.target} --dir repro`\n"
        )
        sys.stdout.write(
            f"::error::fuzz target {crash.target} crashed: {nightly.title_of(crash)}\n"
        )
    nightly.summarise("".join(lines))
    return 1 if new else 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    selecting = commands.add_parser("select", help="the targets a change reaches")
    selecting.add_argument("--config", type=Path, default=ROOT / "xtask" / "fuzz.toml")
    selecting.add_argument("--base", default="")
    selecting.add_argument("--head", default="HEAD")
    selecting.add_argument(
        "--paths", nargs="*", help="changed paths (`path` or `path:lines`) in place of a diff"
    )
    selecting.add_argument("--metadata", type=Path, help="cargo metadata JSON (default: run it)")
    selecting.add_argument("--dry-run", action="store_true", help="print the selection, write none")
    selecting.add_argument("--out", type=Path, help="write shards.json and selection.json here")
    classifying = commands.add_parser("classify", help="fail on a crash that is new")
    classifying.add_argument("--triage", type=Path, required=True)
    classifying.add_argument(
        "--known", type=Path, default=ROOT / "crates" / "opentide-fuzz" / "known.toml"
    )
    classifying.add_argument(
        "--baseline",
        type=Path,
        help="the nightly's engine binary: a new crash it also has is reported, not failed on",
    )
    args = parser.parse_args(argv)
    if args.command == "select":
        if args.paths is None and not args.base:
            parser.error("select needs --base (a diff) or --paths")
        return select_command(args)
    return classify_command(args)


if __name__ == "__main__":
    sys.exit(main())
