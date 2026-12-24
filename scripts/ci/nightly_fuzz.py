"""The nightly's fuzzing on the Rust engine (engine-fuzz.yml), by target class.

`cargo xtask fuzz` (ADR 0020) does the fuzzing; this script is what the
workflow adds around it. Nothing here runs on a pull request.

    plan    Reads `xtask/fuzz.toml` (each target's class: cores, minutes,
            plateau; `crates/opentide-fuzz/tests/classes.rs` holds its targets
            to the harness's), takes all of them (or the ones `--only`
            selects), and packs
            them into shards of at most SHARD_MINUTES of wall time each, a class
            at a time. Writes `shards.json` to --out and the matrix to
            GITHUB_OUTPUT. It also names the run whose `fuzz-corpus` artifact the
            shards start from (the newest on the base branch that is still kept;
            none on the first night).
    shard   Runs one shard's targets, one after the other: `cargo xtask fuzz
            run` (started from the carried corpus, besides the target's seeds and
            regressions), `cmin` to the corpus it keeps, and `triage --json` of
            the crashes. A crash does not fail the shard (it is what the night
            is for); a run that could not complete does, after the others ran.
    merge   Puts the shards' minimised corpora together, and, for a target no
            shard produced this night, carries the last night's forward, so a
            failed shard never loses a corpus. The result is the next night's
            `fuzz-corpus` artifact. The grown corpus is never committed.
            With `--weekly` it plans the weekly deep run instead (#2782): the
            six `deep` targets of this week's row of `xtask/fuzz.toml`'s
            `[weekly] rotation` and the `weekly.long` targets, one shard each.
    report  Reads the shards' triage files and opens one issue per fault
            no open issue holds (a hidden marker in the body): the crashes of a
            target that fail the same check, or panic at the same place, are one.
            It has the signature, the target, the reproducer and the input as
            base64, and the same of the fault's other crashes,
            labelled `area:fuzzing` and `bug`. `--dry-run` prints the issues it
            would file and files nothing; `--file-issues` files them.
    reach   Replays the merged corpus under `cargo llvm-cov` (`cargo xtask
            coverage fuzz`, #2763), holds the per-crate reach to the floors and the
            ratchet of `xtask/coverage.toml`'s `[fuzz]` table (`coverage gate
            --fuzz`, with the last night's `reach.json` as `--previous`), and puts the
            gate's table and a per-target summary in the step summary. `reach.json`
            and `reach-by-target/` are the `fuzz-reach` artifact. The replay runs the
            corpus's inputs, so its job holds no write token. `--dry-run` prints the
            commands and runs none.

Environment: ``GITHUB_REPOSITORY``, ``GH_TOKEN`` for the gh command line,
``BASE_BRANCH`` (default ``development``), ``GITHUB_SERVER_URL``,
``GITHUB_RUN_ID``, ``GITHUB_OUTPUT`` and ``GITHUB_STEP_SUMMARY``.

The standard library only.
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tomllib
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from datetime import UTC, datetime
from pathlib import Path
from typing import Any

#: The artifact the merge leaves for the next night: the minimised corpus,
#: `<target>/<input>` files.
CORPUS_ARTIFACT = "fuzz-corpus"
#: The artifact of the reach job: `reach.json` and `reach-by-target/<target>.json`.
REACH_ARTIFACT = "fuzz-reach"
#: What a crash issue carries: both labels exist in the repository.
LABELS = ("area:fuzzing", "bug")
#: The epic every issue names.
EPIC = "#2759"
#: The most wall minutes of fuzzing one shard holds: 300 core-minutes on a
#: runner of 4 cores (the epic's shard), and its time box leaves room for the
#: build, `cmin` and `triage`.
SHARD_MINUTES = 75
#: The hidden marker that carries a signature in an issue.
MARKER = re.compile(r"<!-- fuzz-signature: ([0-9a-f]{16}) -->")


def marker_of(body: str, pattern: re.Pattern[str] = MARKER) -> str | None:
    """The signature key on the body's last line, or None.

    Only the last line: the fenced message above it is the target's own text, which
    could hold a marker of another crash.
    """
    lines = body.rstrip().splitlines()
    found = pattern.fullmatch(lines[-1].strip()) if lines else None
    return found.group(1) if found else None


#: An input above this many bytes is not inlined in an issue (a body is 65,536
#: characters at most); it is an artifact of the run.
INLINE_BYTES = 12_000
#: The most characters of a signature and of a panic message in an issue (an assertion
#: prints the whole input).
SIGNATURE_CHARS = 500
MESSAGE_CHARS = 2_000
LOCATION_CHARS = 200
#: The most other crashes of a fault an issue or a comment shows, and the most of the
#: message and the input (base64) of each.
OTHERS = 10
OTHER_MESSAGE_CHARS = 500
OTHER_INPUT_CHARS = 1_000
#: The check a crash's message names first: the harness's `[check] …`, or, for a
#: rewritten query, `[rewrite/finding's code] …`.
CHECK = re.compile(r"\[([a-z0-9_]+)(?:/[a-z0-9_]+)?\] ")
#: The title's longest message.
TITLE_MESSAGE = 90

Run = Callable[..., str]


def run(*argv: str, cwd: Path | None = None, stdin: str | None = None) -> str:
    """Run a command and return its standard output."""
    return subprocess.run(
        list(argv), check=True, capture_output=True, text=True, cwd=cwd, input=stdin
    ).stdout


def gh(*argv: str, cwd: Path | None = None, stdin: str | None = None) -> str:
    """Run `gh` with `argv` (`api ...`) and return its standard output."""
    return run("gh", *argv, cwd=cwd, stdin=stdin)


# --- The classes and the plan --------------------------------------------------


@dataclass(frozen=True)
class FuzzClass:
    """One class of `xtask/fuzz.toml`: how a target of it is run."""

    name: str
    cores: int
    minutes: float
    plateau_minutes: float | None
    #: Inputs a run of the class should run in its time (#2890); `None`: no floor.
    floor_inputs: int | None = None


def read_classes(path: Path) -> tuple[dict[str, FuzzClass], dict[str, str]]:
    """The classes and each target's class from `xtask/fuzz.toml`."""
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    classes: dict[str, FuzzClass] = {}
    for name, entry in data["class"].items():
        classes[name] = FuzzClass(
            name,
            int(entry["cores"]),
            float(entry["minutes"]),
            float(entry["plateau_minutes"]) if "plateau_minutes" in entry else None,
            int(entry["floor_inputs"]) if "floor_inputs" in entry else None,
        )
    targets: dict[str, str] = {}
    for name, entry in data["target"].items():
        if entry["class"] not in classes:
            raise ValueError(f"target {name}: no class {entry['class']!r}")
        targets[name] = entry["class"]
    return classes, targets


def read_floors(path: Path) -> dict[str, int]:
    """Each target's floor in inputs: its own `floor_inputs`, else its class's (#2890).

    A target whose class has no floor and none of its own is left out.
    """
    classes, class_of = read_classes(path)
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    floors: dict[str, int] = {}
    for name, cls_name in class_of.items():
        own = data["target"][name].get("floor_inputs")
        floor = int(own) if own is not None else classes[cls_name].floor_inputs
        if floor is not None:
            floors[name] = floor
    return floors


def pack(minutes_by_target: Mapping[str, float], limit: float = SHARD_MINUTES) -> list[list[str]]:
    """First-fit packing of one class's targets into shards of at most `limit` minutes.

    A target longer than the limit gets a shard of its own.
    """
    shards: list[tuple[float, list[str]]] = []
    for target, minutes in sorted(minutes_by_target.items(), key=lambda kv: (-kv[1], kv[0])):
        for index, (used, names) in enumerate(shards):
            if used + minutes <= limit:
                shards[index] = (used + minutes, [*names, target])
                break
        else:
            shards.append((minutes, [target]))
    return [sorted(names) for _, names in shards]


def plan_shards(
    classes: Mapping[str, FuzzClass],
    class_of: Mapping[str, str],
    targets: Sequence[str],
    minutes: float | None = None,
    floors: Mapping[str, int] | None = None,
) -> list[dict[str, Any]]:
    """The shards for `targets`, each with its class's settings and its targets' floors.

    Every target must have a class (the harness grows targets, `xtask/fuzz.toml`
    must grow with it). `minutes` overrides the class's time for a manual run.
    """
    missing = sorted(set(targets) - set(class_of))
    if missing:
        raise ValueError(
            f"no class in xtask/fuzz.toml for: {', '.join(missing)}: add each under [target.*]"
        )
    floors = floors or {}
    shards: list[dict[str, Any]] = []
    for name, cls in classes.items():
        own = {t: (minutes if minutes is not None else cls.minutes) for t in targets
               if class_of[t] == name}  # fmt: skip
        for part, names in enumerate(pack(own), start=1):
            shards.append(
                {
                    "name": f"{name}-{part}",
                    "class": name,
                    "targets": names,
                    "cores": cls.cores,
                    "minutes": minutes if minutes is not None else cls.minutes,
                    "plateau_minutes": cls.plateau_minutes,
                    "class_minutes": cls.minutes,
                    "floors": {t: floors[t] for t in names if t in floors},
                }
            )
    return shards


@dataclass(frozen=True)
class Weekly:
    """`[weekly]` of `xtask/fuzz.toml`: the deep rotation and the long targets."""

    rotation: list[list[str]]
    deep_cores: int
    deep_minutes: float
    long_targets: list[str]
    long_cores: int
    long_minutes: float


def read_weekly(path: Path) -> Weekly:
    """The weekly run's settings from `xtask/fuzz.toml`."""
    data = tomllib.loads(path.read_text(encoding="utf-8"))["weekly"]
    return Weekly(
        [list(row) for row in data["rotation"]],
        int(data["deep"]["cores"]),
        float(data["deep"]["minutes"]),
        list(data["long"]["targets"]),
        int(data["long"]["cores"]),
        float(data["long"]["minutes"]),
    )


def week_of(today: datetime | None = None) -> int:
    """Weeks since the epoch (a Thursday: the rows turn over on Thursdays, UTC)."""
    now = today or datetime.now(UTC)
    return (now - datetime(1970, 1, 1, tzinfo=UTC)).days // 7


def plan_weekly(
    weekly: Weekly,
    class_of: Mapping[str, str],
    week: int,
    minutes: float | None = None,
    only: Sequence[str] = (),
) -> list[dict[str, Any]]:
    """The weekly shards of `week`: one per target, never cut short (no plateau).

    The row is `week` modulo the rotation's length; `minutes` replaces both times for a
    manual run, `only` keeps the named targets.
    """
    row = weekly.rotation[week % len(weekly.rotation)]
    wanted = [(t, "deep", weekly.deep_cores, weekly.deep_minutes) for t in row] + [
        (t, "long", weekly.long_cores, weekly.long_minutes) for t in weekly.long_targets
    ]
    missing = sorted({t for t, *_ in wanted} - set(class_of))
    if missing:
        raise ValueError(f"no class in xtask/fuzz.toml for: {', '.join(missing)}")
    return [
        {
            "name": f"weekly-{target}",
            "class": kind,
            "targets": [target],
            "cores": cores,
            "minutes": minutes if minutes is not None else time,
            "plateau_minutes": None,
        }
        for target, kind, cores, time in wanted
        if not only or target in only
    ]


def select_targets(listed: Sequence[str], only: str) -> list[str]:
    """`listed`, or the comma- or space-separated names of `only` (each must exist)."""
    wanted = [name for name in re.split(r"[,\s]+", only.strip()) if name]
    if not wanted:
        return sorted(listed)
    unknown = sorted(set(wanted) - set(listed))
    if unknown:
        raise ValueError(f"not fuzz targets: {', '.join(unknown)}")
    return sorted(set(wanted))


def corpus_run(run_gh: Run, repo: str, branch: str, artifact: str = CORPUS_ARTIFACT) -> str:
    """The id of the run holding the newest kept `artifact` of `branch`, or ''."""
    listed = run_gh(
        "api",
        f"repos/{repo}/actions/artifacts?name={artifact}&per_page=30",
        "--jq",
        ".artifacts | map({expired, run: .workflow_run.id, "
        "branch: .workflow_run.head_branch, created: .created_at}) | .[] | @json",
    )
    found = [json.loads(line) for line in listed.splitlines() if line.strip()]
    found = [a for a in found if a["branch"] == branch and not a["expired"]]
    if not found:
        return ""
    return str(max(found, key=lambda a: a["created"])["run"])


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


#: Minutes a shard's job may take besides its fuzzing: the engine's build (cold, about 10),
#: `cmin` and `triage` after each target, the artifacts.
OVERHEAD_MINUTES = 60


def timeout_minutes(shard: Mapping[str, Any]) -> int:
    """The job's time box: the shard's fuzzing, and the overhead, so a long `minutes` fits."""
    return math.ceil(len(shard["targets"]) * float(shard["minutes"])) + OVERHEAD_MINUTES


def plan(args: argparse.Namespace, run_gh: Run = gh) -> int:
    classes, class_of = read_classes(args.config)
    # `crates/opentide-fuzz/tests/classes.rs` holds fuzz.toml to the harness's targets.
    listed = (
        args.targets_file.read_text(encoding="utf-8").split() if args.targets_file
        else sorted(class_of)
    )  # fmt: skip
    minutes = float(args.minutes) if str(args.minutes).strip() else None
    week = int(args.week) if str(args.week).strip() else week_of()
    if args.weekly:
        only = select_targets(listed, args.only) if args.only.strip() else []
        shards = plan_weekly(read_weekly(args.config), class_of, week, minutes, only)
        targets = [t for s in shards for t in s["targets"]]
    else:
        targets = select_targets(listed, args.only)
        shards = plan_shards(classes, class_of, targets, minutes, read_floors(args.config))
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "shards.json").write_text(json.dumps(shards, indent=2) + "\n", encoding="utf-8")
    previous = ""
    if not args.no_corpus:
        repo = os.environ["GITHUB_REPOSITORY"]
        previous = corpus_run(run_gh, repo, os.environ.get("BASE_BRANCH", "development"))
    matrix = {"include": [{"shard": s["name"], "timeout": timeout_minutes(s)} for s in shards]}
    write_outputs(
        {
            "shards": json.dumps(matrix, separators=(",", ":")),
            "shard-count": str(len(shards)),
            "target-count": str(len(targets)),
            "corpus-run": previous,
        }
    )
    rows = "".join(
        f"| {s['name']} | {', '.join(s['targets'])} | {s['cores']} | {s['minutes']:g} |\n"
        for s in shards
    )
    rotation = ""
    if args.weekly:
        rows_of = read_weekly(args.config).rotation
        current = week % len(rows_of)
        lines = [
            f"- **{n + 1}: {', '.join(row)}**" if n == current else f"- {n + 1}: {', '.join(row)}"
            for n, row in enumerate(rows_of)
        ]
        rotation = (
            f"Weekly rotation, week {current + 1} of {len(rows_of)} "
            "(the row this run fuzzes in bold):\n\n" + "\n".join(lines) + "\n\n"
        )
    summarise(
        f"### Fuzz plan{' (weekly)' if args.weekly else ''}: {len(targets)} targets in "
        f"{len(shards)} shards\n\n{rotation}"
        f"Corpus carried from run: {previous or 'none (the seeds only)'}\n\n"
        f"| Shard | Targets | Cores | Minutes each |\n|---|---|---|---|\n{rows}"
    )
    return 0


# --- A shard -------------------------------------------------------------------


#: A built xtask to run in place of `cargo xtask`, which compiles xtask first (about 200 s on a
#: runner, every command; #2978).
XTASK_BINARY_VAR = "OPENTIDE_XTASK"


def xtask(*argv: str) -> list[str]:
    binary = os.environ.get(XTASK_BINARY_VAR)
    if binary:
        return [binary, "fuzz", *argv]
    return ["cargo", "xtask", "fuzz", *argv]


def shard_commands(
    shard: Mapping[str, Any], target: str, work: Path, carried: Path | None
) -> dict[str, list[str]]:
    """The commands that fuzz one target of a shard (`run`, `cmin`, `triage`)."""
    out = work / "out" / target
    command = xtask(
        "run", target, "--cores", str(shard["cores"]), "--minutes", f"{shard['minutes']:g}",
        "--out", str(out),
    )  # fmt: skip
    if shard.get("plateau_minutes") is not None:
        command += ["--plateau-minutes", f"{shard['plateau_minutes']:g}"]
    if carried is not None and (carried / target).is_dir():
        command += ["--seeds", str(carried / target)]
    return {
        "run": command,
        "cmin": xtask(
            "cmin", target, "--dir", str(out / "corpus"), "--out", str(work / "corpus" / target)
        ),
        "triage": xtask(
            "triage", str(out), "--target", target, "--json", "--out", str(work / "triage" / target)
        ),
    }


def shard(args: argparse.Namespace, call: Callable[..., int] | None = None) -> int:
    """Run one shard's targets. `call(argv, stdout_path=None)` returns an exit code."""
    shards = json.loads((args.plan / "shards.json").read_text(encoding="utf-8"))
    chosen = next(s for s in shards if s["name"] == args.shard)
    carried = args.carried if args.carried and args.carried.is_dir() else None
    runner = call or _call
    # Uploaded with the triage, so that the report finds a folder when a shard ran, crash
    # or not: without one, the triage was lost (`report`).
    (args.work / "triage").mkdir(parents=True, exist_ok=True)
    (args.work / "triage" / f"{args.shard}.ran").write_text("", encoding="utf-8")
    failed: list[str] = []
    for target in chosen["targets"]:
        commands = shard_commands(chosen, target, args.work, carried)
        out = args.work / "out" / target
        sys.stdout.write(f"::group::fuzz {target}\n")
        code = runner(commands["run"])
        sys.stdout.write("::endgroup::\n")
        crashed = (out / "crashes").is_dir() and any((out / "crashes").iterdir())
        # 0: nothing failed; 1: a crash was kept; 2: the run did not complete. A target that
        # crashes again after each restart uses them up and exits 2 with its crash kept: that
        # is a finding, not a failure of the night.
        if code not in (0, 1) and not crashed:
            failed.append(f"{target}: run exited {code}")
        keep_stats(chosen, target, out, args.work)
        corpus = out / "corpus"
        if corpus.is_dir() and any(corpus.iterdir()) and runner(commands["cmin"]) != 0:
            # The unminimised corpus is better than none.
            failed.append(f"{target}: cmin failed")
            shutil.copytree(corpus, args.work / "corpus" / target, dirs_exist_ok=True)
        if crashed:
            (args.work / "triage").mkdir(parents=True, exist_ok=True)
            report_path = args.work / "triage" / f"{target}.json"
            if runner(commands["triage"], stdout_path=report_path) != 0:
                failed.append(f"{target}: triage failed")
    for line in failed:
        sys.stdout.write(f"::error::{line}\n")
    return 1 if failed else 0


def keep_stats(shard: Mapping[str, Any], target: str, out: Path, work: Path) -> None:
    """Copy the run's `stats/summary.json` to `<work>/stats/<target>.json`, with floor and time."""
    try:
        figures = json.loads((out / "stats" / "summary.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return  # no figures (the run did not get that far): the table says so
    if not isinstance(figures, dict):
        return
    figures.update(
        target=target,
        class_=shard["class"],
        minutes=shard.get("class_minutes", shard["minutes"]),
        run_minutes=shard["minutes"],
        floor_inputs=shard.get("floors", {}).get(target),
    )
    (work / "stats").mkdir(parents=True, exist_ok=True)
    (work / "stats" / f"{target}.json").write_text(json.dumps(figures) + "\n", encoding="utf-8")


def _call(argv: Sequence[str], stdout_path: Path | None = None) -> int:
    if stdout_path is None:
        return subprocess.run(list(argv), check=False).returncode
    with open(stdout_path, "w", encoding="utf-8") as handle:
        return subprocess.run(list(argv), check=False, stdout=handle).returncode


# --- The corpus ----------------------------------------------------------------


def merge(args: argparse.Namespace) -> int:
    """The next night's corpus: each target's from its shard, else from the last night."""
    out: Path = args.out
    if out.exists():
        shutil.rmtree(out)
    out.mkdir(parents=True)
    # Each shard's artifact is a folder of target folders.
    fresh: dict[str, Path] = {}
    for artifact in sorted(p for p in args.shards.iterdir() if p.is_dir()):
        for corpus in sorted(p for p in artifact.iterdir() if p.is_dir()):
            fresh[corpus.name] = corpus
    carried = {p.name: p for p in args.previous.iterdir() if p.is_dir()} if (
        args.previous and args.previous.is_dir()
    ) else {}  # fmt: skip
    rows = []
    for target in sorted(set(fresh) | set(carried)):
        source, origin = (
            (fresh[target], "this night") if target in fresh else (carried[target], "carried")
        )
        shutil.copytree(source, out / target)
        count = sum(1 for f in (out / target).iterdir() if f.is_file())
        rows.append(f"| {target} | {count} | {origin} |\n")
    summarise(
        f"### Fuzz corpus: {len(rows)} targets\n\n| Target | Inputs | From |\n|---|---|---|\n"
        + "".join(rows)
    )
    return 0


# --- Throughput ----------------------------------------------------------------


@dataclass(frozen=True)
class Throughput:
    """One target's night: inputs, rate, edges, corpus and the floor (`stats/<target>.json`)."""

    target: str
    fuzz_class: str
    inputs: int
    seconds: float
    edges: int
    corpus: int
    floor_inputs: int | None
    #: Seconds a full run of the class lasts (not a manual run's `minutes`): the floor's time base.
    planned_seconds: float
    #: Inputs and seconds of the fuzzing loops alone, the load of the seeds and the corpus left
    #: out (a figures file from before the engine wrote them has none: the whole run counts).
    fuzz_inputs: int | None = None
    fuzz_seconds: float | None = None
    #: Seconds the run was given (`--minutes`), and why it ended (`time`, `plateau`, `restarts`).
    run_seconds: float = 0.0
    ended: str = ""

    @property
    def per_second(self) -> float:
        """Inputs a second while fuzzing: a slow start is not a slow target."""
        if self.fuzz_inputs is not None and self.fuzz_seconds is not None:
            return self.fuzz_inputs / self.fuzz_seconds if self.fuzz_seconds > 0 else 0.0
        return self.inputs / self.seconds if self.seconds > 0 else 0.0

    @property
    def floor_per_second(self) -> float | None:
        """The rate that reaches `floor_inputs` in a full run of the class."""
        if self.floor_inputs is None or self.planned_seconds <= 0:
            return None
        return self.floor_inputs / self.planned_seconds

    @property
    def mostly_loading(self) -> bool:
        """The loops ran under half the run's time, and no plateau cut the run short."""
        return (
            self.fuzz_seconds is not None
            and self.run_seconds > 0
            and self.ended != "plateau"
            and self.fuzz_seconds < self.run_seconds / 2
        )

    @property
    def too_slow(self) -> bool:
        floor = self.floor_per_second
        return floor is not None and self.per_second < floor


def read_throughput(folder: Path, problems: list[str] | None = None) -> list[Throughput]:
    """Every `*.json` under `folder` (the shards' `stats` artifacts), by target.

    A file that cannot be read, is not JSON or lacks a key is left out and named in `problems`
    (as `<file>: why`): the table reports it, it never stops the others.
    """
    rows: list[Throughput] = []
    for path in sorted(folder.rglob("*.json")) if folder.is_dir() else []:
        try:
            raw = json.loads(path.read_text(encoding="utf-8"))
            floor = raw.get("floor_inputs")
            rows.append(
                Throughput(
                    target=str(raw["target"]),
                    fuzz_class=str(raw.get("class_", "")),
                    inputs=int(raw["executions"]),
                    seconds=float(raw["seconds"]),
                    edges=int(raw.get("edges", 0)),
                    corpus=int(raw.get("corpus", 0)),
                    floor_inputs=int(floor) if floor is not None else None,
                    planned_seconds=float(raw.get("minutes", 0)) * 60,
                    fuzz_inputs=int(raw["fuzz_executions"]) if "fuzz_executions" in raw else None,
                    fuzz_seconds=float(raw["fuzz_seconds"]) if "fuzz_seconds" in raw else None,
                    run_seconds=float(raw.get("run_minutes", 0)) * 60,
                    ended=str(raw.get("ended", "")),
                )
            )
        except (OSError, ValueError, KeyError, TypeError, AttributeError) as error:
            if problems is not None:
                problems.append(f"{path.name}: {type(error).__name__}: {error}")
    return sorted(rows, key=lambda row: row.target)


def render_throughput(
    rows: Sequence[Throughput],
    missing: Sequence[str] = (),
    problems: Sequence[str] = (),
) -> str:
    """The step summary: a table per target, the slow ones and the gaps named under it."""
    lines = [
        f"### Fuzz throughput: {len(rows)} targets\n\n",
        "| Target | Class | Inputs | Fuzzing s | Wall s | Inputs/s | Floor/s | Edges | Corpus |"
        " |\n",
        "|---|---|---|---|---|---|---|---|---|---|\n",
    ]
    for row in rows:
        floor = row.floor_per_second
        verdict = "no floor" if floor is None else "too slow" if row.too_slow else "ok"
        if row.mostly_loading:
            verdict += ", mostly loading"
        looped = "-" if row.fuzz_seconds is None else f"{row.fuzz_seconds:,.0f}"
        lines.append(
            f"| {row.target} | {row.fuzz_class} | {row.inputs:,} | {looped} | {row.seconds:,.0f} "
            f"| {row.per_second:,.0f} "
            f"| {'-' if floor is None else f'{floor:,.0f}'} | {row.edges:,} | {row.corpus:,} "
            f"| {verdict} |\n"
        )
    slow = [row for row in rows if row.too_slow]
    if slow:
        lines.append(f"\n**Too slow ({len(slow)}):** {', '.join(row.target for row in slow)}\n")
    if missing:
        lines.append(f"\n**No figures (the run did not finish?):** {', '.join(missing)}\n")
    if problems:
        lines.append("\n**Unreadable figures:**\n\n" + "".join(f"- {p}\n" for p in problems))
    return "".join(lines)


def _planned_targets(plan: Path | None) -> set[str]:
    if plan is None or not (plan / "shards.json").is_file():
        return set()
    shards = json.loads((plan / "shards.json").read_text(encoding="utf-8"))
    return {t for s in shards for t in s["targets"]}


def throughput(args: argparse.Namespace) -> int:
    """Write the table and warn for each target below its floor or mostly loading.

    Exit 1 when a target was not fuzzed: a planned one without figures, one that fuzzed for
    0 seconds, no figures at all, or a plan that cannot be read. A slow target only warns.
    """
    problems: list[str] = []
    rows = read_throughput(args.stats, problems)
    failed: list[str] = []
    try:
        planned = _planned_targets(args.plan)
    except (OSError, ValueError, KeyError, TypeError) as error:
        problems.append(f"the plan: {type(error).__name__}: {error}")
        planned = set()
    if args.plan is not None and not planned:
        failed.append("the plan names no target that can be read")
    seen = {row.target for row in rows}
    # An unreadable `<target>.json` is already in `problems`: not also missing.
    broken = {p.split(".json:", 1)[0] for p in problems if ".json:" in p}
    missing = sorted(planned - seen - broken)
    summarise(render_throughput(rows, missing, problems))
    for row in rows:
        if row.too_slow:
            sys.stdout.write(
                f"::warning title=Fuzz target too slow::{row.target} ran {row.per_second:,.0f} "
                f"inputs a second, below its floor of {row.floor_per_second:,.0f}\n"
            )
    for row in rows:
        if row.mostly_loading:
            sys.stdout.write(
                f"::warning title=Fuzz run mostly loading::{row.target} fuzzed "
                f"{row.fuzz_seconds:,.0f} s of {row.run_seconds:,.0f} s: the rest went to "
                "loading the corpus, so its rate rests on little fuzzing\n"
            )
    for problem in problems:
        sys.stdout.write(f"::warning title=Unreadable fuzz figures::{problem}\n")
    failed += [
        f"{target} left no figures: its run did not finish" for target in sorted(planned - seen)
    ]
    failed += [
        f"{row.target} fuzzed for 0 seconds"
        for row in rows
        if (row.seconds if row.fuzz_seconds is None else row.fuzz_seconds) <= 0
        # A crash while loading uses the restarts up: `report` files that crash.
        and row.ended != "restarts"
    ]
    if not rows and not planned:
        failed.append("no figures from any target")
    for line in failed:
        sys.stdout.write(f"::error title=Fuzz target not fuzzed::{line}\n")
    return 1 if failed else 0


# --- Crash issues --------------------------------------------------------------


@dataclass(frozen=True)
class Crash:
    """One triaged signature (an element of `triage --json`)."""

    signature: str
    kind: str
    target: str
    message: str
    location: str | None
    reproduces: bool
    minimised: Path

    @classmethod
    def from_json(cls, entry: Mapping[str, Any], base: Path) -> Crash:
        path = Path(entry["minimised"])
        # The file name is what survives an artifact's move.
        return cls(
            entry["signature"], entry["kind"], entry["target"], entry["message"],
            entry.get("location"), bool(entry.get("reproduces", True)), base / path.name,
        )  # fmt: skip

    @property
    def fault(self) -> str:
        """What failed, whatever the input was: the check the message names, else the
        place of the panic, else the signature.

        A signature holds the text around the failure, so one fault has as many as it
        has inputs: 14 of the 17 issues of 2026-12-24 were four faults.
        """
        if check := CHECK.match(self.message):
            return f"check {check[1]}"
        if self.kind == "panic" and self.location:
            return f"panic {self.location}"
        return self.signature

    @property
    def key(self) -> str:
        """The marker's value: 16 hex digits of the fault and the target."""
        return hashlib.sha256(f"{self.target}\0{self.fault}".encode()).hexdigest()[:16]


def read_triage(folder: Path, problems: list[str] | None = None) -> list[Crash]:
    """The crashes of every `triage/<target>.json` under `folder`, one per (target, signature):
    several can be one fault (`Crash.key`).

    A report that cannot be read (a shard stopped while writing it) or an entry without
    the fields of one is skipped with an `::error::` and named in `problems`, so one bad
    file hides no other crash and the caller can still fail.
    """

    def bad(what: str) -> None:
        sys.stdout.write(f"::error::{what}\n")
        if problems is not None:
            problems.append(what)

    found: dict[tuple[str, str], Crash] = {}
    for report in sorted(folder.glob("**/*.json")):
        try:
            text = report.read_text(encoding="utf-8").strip()
            data = json.loads(text) if text else None
        except (OSError, ValueError) as error:
            bad(f"{report}: not JSON ({error})")
            continue
        if not isinstance(data, list):
            # Below a target's folder: a crash's own `<name>.json` sidecar, not a report.
            if report.parent == folder:
                bad(f"{report}: not a triage report (empty, or not a list)")
            continue
        for entry in data:
            try:
                # The minimised input is written under `triage/<target>/` beside the report.
                crash = Crash.from_json(entry, report.parent / report.stem)
            except (KeyError, TypeError) as error:
                bad(f"{report}: an entry without {error}")
                continue
            found.setdefault((crash.target, crash.signature), crash)
    return list(found.values())


def known_issues(run_gh: Run, repo: str, pattern: re.Pattern[str] = MARKER) -> dict[str, int]:
    """The open issues labelled `area:fuzzing`: each marker's (of `pattern`) issue number."""
    found: dict[str, int] = {}
    page = 1
    while True:
        text = run_gh(
            "api",
            f"repos/{repo}/issues?labels=area:fuzzing&state=open&per_page=100&page={page}",
            "--jq",
            '.[] | select(.pull_request | not) | {number, body: (.body // "")} | @json',
        )
        issues = [json.loads(line) for line in text.splitlines() if line.strip()]
        for issue in issues:
            key = marker_of(issue["body"], pattern)
            if key:
                found.setdefault(key, issue["number"])
        if len(issues) < 100:
            return found
        page += 1


def known_keys(run_gh: Run, repo: str) -> set[str]:
    """The fault keys of every open issue labelled `area:fuzzing`."""
    return set(known_issues(run_gh, repo))


def comment_on(run_gh: Run, repo: str, number: int, text: str) -> None:
    run_gh(
        "api", "-X", "POST", f"repos/{repo}/issues/{number}/comments", "--input", "-",
        stdin=json.dumps({"body": text}),
    )  # fmt: skip


def capped(text: str, limit: int) -> str:
    """`text`, cut to `limit` characters with a note of how many were left out."""
    if len(text) <= limit:
        return text
    return f"{text[:limit]}\n... ({len(text) - limit} more characters left out)"


def title_of(crash: Crash) -> str:
    message = " ".join(crash.message.split())
    if len(message) > TITLE_MESSAGE:
        message = message[: TITLE_MESSAGE - 1] + "…"
    return f"fuzz({crash.target}): {crash.kind}: {message}"


def _fence(text: str, language: str = "") -> str:
    ticks = "`" * max(3, max((len(m) for m in re.findall(r"`+", text)), default=0) + 1)
    return f"{ticks}{language}\n{text}\n{ticks}"


def by_fault(crashes: Sequence[Crash]) -> list[list[Crash]]:
    """`crashes` with those of one fault together, those that reproduce first."""
    faults: dict[str, list[Crash]] = {}
    for crash in crashes:
        faults.setdefault(crash.key, []).append(crash)
    return [sorted(fault, key=lambda crash: not crash.reproduces) for fault in faults.values()]


def render_others(crashes: Sequence[Crash]) -> str:
    """The message and the input of each of `crashes`, the first `OTHERS` of them."""
    parts = []
    for crash in crashes[:OTHERS]:
        parts.append(_fence(capped(crash.message, OTHER_MESSAGE_CHARS)))
        data = crash.minimised.read_bytes() if crash.minimised.is_file() else b""
        encoded = base64.b64encode(data).decode()
        if data and len(encoded) <= OTHER_INPUT_CHARS:
            parts.append(f"Input, base64: `{encoded}`")
        else:
            name = crash.minimised.name.replace("`", "'")
            parts.append(f"The input is `{name}` in the run's `fuzz-triage-*` artifact.")
        if not crash.reproduces:
            parts.append("It passed on a second run: flaky or timing.")
    if len(crashes) > OTHERS:
        parts.append(f"{len(crashes) - OTHERS} more are in the run's `fuzz-triage-*` artifact.")
    return "\n\n".join(parts)


def render_issue(crash: Crash, run_url: str, others: Sequence[Crash] = ()) -> tuple[str, str]:
    """The title and the body of a fault's issue: its first crash, then the `others`."""
    data = crash.minimised.read_bytes() if crash.minimised.is_file() else None
    encoded = base64.b64encode(data).decode() if data is not None else ""
    wrapped = "\n".join(encoded[i : i + 76] for i in range(0, len(encoded), 76))
    if data is None:
        input_part = f"The input is in the run's `fuzz-triage-*` artifact: {run_url}"
    elif len(encoded) > INLINE_BYTES:
        input_part = (
            f"The minimised input is {len(data)} bytes, too long to inline: it is in the "
            f"run's `fuzz-triage-*` artifact ({run_url}), as `{crash.minimised.name}`."
        )
    else:
        input_part = f"The minimised input ({len(data)} bytes), base64:\n\n{_fence(wrapped)}\n"
    location = capped(crash.location or "", LOCATION_CHARS).replace("`", "'").replace("\n", " ")
    where = f"`{location}`" if crash.location else "none (not a panic)"
    reproduced = "yes" if crash.reproduces else "no (it passed on a second run: flaky or timing)"
    reproduce = (
        (
            f"mkdir -p repro/{crash.target}\n"
            f"base64 -d > repro/{crash.target}/input <<'EOF'\n{wrapped}\nEOF\n"
            f"cargo xtask fuzz replay {crash.target} --dir repro"
        )
        if data is not None and len(encoded) <= INLINE_BYTES
        else (
            f"# download the input from the run's artifact into repro/{crash.target}/input, then\n"
            f"cargo xtask fuzz replay {crash.target} --dir repro"
        )
    )
    also = (
        f"The same check or place failed on {len(others)} more inputs. They can still have "
        f"another cause, so replay each one:\n\n{render_others(others)}\n\n"
        if others
        else ""
    )
    body = f"""The nightly fuzzing found a failure no open issue holds.

| | |
|---|---|
| Target | `{crash.target}` |
| Kind | `{crash.kind}` |
| Location | {where} |
| Reproduced when minimised | {reproduced} |
| Run | {run_url} |

Signature (the grouping key of the engine's triage):

{_fence(capped(crash.signature, SIGNATURE_CHARS))}

Message:

{_fence(capped(crash.message, MESSAGE_CHARS))}

{input_part}
Reproduce (Linux, from a checkout):

{_fence(reproduce, "sh")}

{also}Fix it as the epic's findings rule says: a unit test that names the fault, the input moved to
`crates/opentide-fuzz/regressions/{crash.target}/`, and no entry for it left in `known.toml`.

Part of {EPIC}.

<!-- fuzz-signature: {crash.key} -->
"""
    return title_of(crash), body


def ensure_labels(run_gh: Run, repo: str) -> None:
    """`area:fuzzing` (created on a 404); `bug` is the repository's own."""
    try:
        run_gh("api", f"repos/{repo}/labels/{LABELS[0]}", "--jq", ".name")
    except subprocess.CalledProcessError as error:
        if "404" not in str(error.stderr or ""):
            raise
        payload = {"name": LABELS[0], "color": "BFD4F2", "description": "Fuzzing"}
        run_gh("api", "-X", "POST", f"repos/{repo}/labels", "--input", "-",
               stdin=json.dumps(payload))  # fmt: skip


def file_issue(run_gh: Run, repo: str, title: str, body: str) -> str:
    payload = json.dumps({"title": title, "body": body, "labels": list(LABELS)})
    return run_gh(
        "api", "-X", "POST", f"repos/{repo}/issues", "--input", "-", "--jq", ".html_url",
        stdin=payload,
    ).strip()  # fmt: skip


def report(args: argparse.Namespace, run_gh: Run = gh) -> int:
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    server = os.environ.get("GITHUB_SERVER_URL", "https://github.com")
    run_url = f"{server}/{repo}/actions/runs/{os.environ.get('GITHUB_RUN_ID', '')}"
    problems: list[str] = []
    crashes = read_triage(args.triage, problems)
    if not args.triage.is_dir():
        problems.append(f"{args.triage}: no triage folder, though the shards ran")
        sys.stdout.write(f"::error::{problems[-1]}\n")
    # A dry run never writes, whatever else is asked.
    filing = bool(args.file_issues) and not args.dry_run
    known = known_issues(run_gh, repo) if filing or args.known else {}
    faults = by_fault(crashes)
    new = [fault for fault in faults if fault[0].key not in known]
    lines = [
        f"### Fuzz crashes: {len(crashes)} signatures of {len(faults)} faults, {len(new)} new\n\n"
    ]
    failures = 0
    for first, *others in new:
        title, body = render_issue(first, run_url, others)
        if filing:
            try:
                ensure_labels(run_gh, repo)
                lines.append(f"- filed {file_issue(run_gh, repo, title, body)}: {title}\n")
            except subprocess.CalledProcessError as error:
                # One refused issue must not hide the crashes after it.
                failures += 1
                sys.stdout.write(f"::error::filing {title}: {str(error.stderr or error)[:300]}\n")
                lines.append(f"- could not file: {title}\n")
        else:
            lines.append(f"- would file: {title}\n")
            if args.dry_run:
                sys.stdout.write(f"\n===== {title}\n{body}\n")
    for fault in faults:
        crash = fault[0]
        if crash.key in known:
            number = known[crash.key]
            if filing:
                seen = f"Seen again in {run_url}, on:\n\n{render_others(fault)}"
                try:
                    comment_on(run_gh, repo, number, seen)
                except subprocess.CalledProcessError as error:
                    failures += 1
                    sys.stdout.write(f"::error::commenting on #{number}: {error}\n")
            lines.append(f"- known (#{number}): {title_of(crash)}\n")
    if problems:
        lines.append(
            "\n**Crashes may be lost, from triage that could not be read:**\n\n"
            + "".join(f"- {p}\n" for p in problems)
        )
    summarise("".join(lines))
    return 1 if failures or problems else 0


# --- Reach over the merged corpus ----------------------------------------------


def reach_commands(corpus: Path, out: Path, previous: Path | None) -> dict[str, list[str]]:
    """The two commands of the reach job: the replay, and the gate over its `reach.json`."""
    gate = ["cargo", "xtask", "coverage", "gate", "--fuzz", str(out / "reach.json")]
    if previous is not None:
        gate += ["--previous", str(previous)]
    return {
        "replay": [
            "cargo",
            "xtask",
            "coverage",
            "fuzz",
            "--corpus",
            str(corpus),
            "--out",
            str(out),
        ],
        "gate": gate,
    }


def target_rows(folder: Path) -> list[tuple[str, int, int, list[str]]]:
    """Per target of `reach-by-target/`: (name, files, lines reached, crates), by name.

    A map that cannot be read is skipped with an `::error::`: one bad file hides no other.
    """
    rows = []
    for path in sorted(folder.glob("*.json")):
        try:
            files = json.loads(path.read_text(encoding="utf-8"))["files"]
            lines = sum(last - first + 1 for ranges in files.values() for first, last in ranges)
        except (OSError, ValueError, KeyError, TypeError) as error:
            sys.stdout.write(f"::error::{path.name}: not a target's reach map ({error})\n")
            continue
        # `crates/<dir>/...`: the directory is the crate's; anything else is its own top level.
        crates = sorted({p.split("/")[1] if p.startswith("crates/") else p.split("/")[0]
                         for p in files})  # fmt: skip
        rows.append((path.stem, len(files), lines, crates))
    return rows


def target_summary(folder: Path) -> str:
    """The per-target reach as Markdown: files and lines each target's inputs reach."""
    rows = target_rows(folder)
    if not rows:
        return "### Fuzz reach per target\n\nNo target map was written.\n"
    body = "".join(
        f"| {name} | {files} | {lines} | {len(crates)} ({', '.join(crates)}) |\n"
        for name, files, lines, crates in rows
    )
    return (
        f"### Fuzz reach per target: {len(rows)} targets\n\n"
        "| Target | Files | Lines reached | Crates |\n|---|---:|---:|---|\n" + body
    )


def reach(args: argparse.Namespace, call: Callable[..., int] | None = None) -> int:
    """Replay the merged corpus, gate its reach, summarise. `call` as in `shard`.

    The gate runs whenever the replay wrote a `reach.json`, so a night that falls below
    a floor still leaves its files and its table. No previous `reach.json` (the first
    night, or an expired artifact) is a gate on the floors alone.
    """
    previous = args.previous.resolve() / "reach.json" if args.previous else None
    if previous is not None and not previous.is_file():
        previous = None
    # The replay's tests run from the harness crate's folder: a relative path would not be found.
    commands = reach_commands(args.corpus.resolve(), args.out.resolve(), previous)
    if args.dry_run:
        for name, command in commands.items():
            sys.stdout.write(f"{name}: {' '.join(command)}\n")
        return 0
    runner = call or _call
    args.out.mkdir(parents=True, exist_ok=True)
    sys.stdout.write("::group::replay the merged corpus\n")
    code = runner(commands["replay"])
    sys.stdout.write("::endgroup::\n")
    if code != 0 or not (args.out / "reach.json").is_file():
        sys.stdout.write(f"::error::coverage fuzz exited {code}: no reach to gate\n")
        return 1
    table = args.out / "gate.md"
    code = runner(commands["gate"], stdout_path=table)
    text = table.read_text(encoding="utf-8") if table.is_file() else ""
    summarise(
        text
        + "\n"
        + target_summary(args.out / "reach-by-target")
        + f"\nPrevious reach: {previous or 'none (the floors only)'}\n"
    )
    if code != 0:
        sys.stdout.write("::error::fuzz reach fell below a floor or the ratchet (table above)\n")
    return 1 if code != 0 else 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    planning = commands.add_parser("plan", help="the shards and the corpus to start from")
    planning.add_argument("--config", type=Path, default=Path("xtask/fuzz.toml"))
    planning.add_argument("--targets-file", type=Path,
                          help="targets, whitespace-separated (default: fuzz.toml's)")  # fmt: skip
    planning.add_argument("--only", default="", help="targets to fuzz (default: all)")
    planning.add_argument("--minutes", default="", help="minutes per target, over the class's")
    planning.add_argument("--out", type=Path, default=Path("fuzz-plan"))
    planning.add_argument("--weekly", action="store_true", help="plan the weekly deep run")
    planning.add_argument("--week", default="", help="the rotation's week (default: this one)")
    planning.add_argument("--no-corpus", action="store_true", help="do not look for a corpus")
    sharding = commands.add_parser("shard", help="fuzz one shard's targets")
    sharding.add_argument("--plan", type=Path, default=Path("fuzz-plan"))
    sharding.add_argument("--shard", required=True)
    sharding.add_argument("--work", type=Path, default=Path("fuzz-work"))
    sharding.add_argument("--carried", type=Path, help="the last night's corpus")
    merging = commands.add_parser("merge", help="the next night's corpus")
    merging.add_argument("--shards", type=Path, required=True)
    merging.add_argument("--previous", type=Path)
    merging.add_argument("--out", type=Path, default=Path("fuzz-corpus"))
    rating = commands.add_parser("throughput", help="inputs a second per target against its floor")
    rating.add_argument("--stats", type=Path, required=True, help="the shards' stats artifacts")
    rating.add_argument("--plan", type=Path, help="the plan, to name targets with no figures")
    reporting = commands.add_parser("report", help="open an issue per new fault")
    reporting.add_argument("--triage", type=Path, required=True)
    reporting.add_argument("--file-issues", action="store_true")
    reporting.add_argument("--dry-run", action="store_true", help="print the issues, file none")
    reporting.add_argument("--known", action="store_true", help="read open issues even so")
    reaching = commands.add_parser("reach", help="the merged corpus's reach and its gate")
    reaching.add_argument("--corpus", type=Path, required=True, help="the merged fuzz-corpus")
    reaching.add_argument("--previous", type=Path, help="the last night's fuzz-reach folder")
    reaching.add_argument("--out", type=Path, default=Path("fuzz-reach"))
    reaching.add_argument("--dry-run", action="store_true", help="print the commands, run none")
    args = parser.parse_args(argv)
    if args.command == "reach":
        return reach(args)
    if args.command == "plan":
        return plan(args)
    if args.command == "shard":
        return shard(args)
    if args.command == "merge":
        return merge(args)
    if args.command == "throughput":
        return throughput(args)
    return report(args)


if __name__ == "__main__":
    sys.exit(main())
