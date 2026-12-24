"""Whether what a pull request compiles is what the push's compiler cache holds.

    python3 scripts/ci/anchor_drift.py [--warn] [CRATE...]    # every crate by default

A drift exits 1. With ``--warn`` it is a warning and exits 0: it costs compile time, never a wrong
result, and a plain dependency bump can cause one, so ci.yml warns and nightly.yml fails.

The push builds the workspace's tests with ``--workspace`` and saves the compiler cache; a pull
request's shard builds a few crates with the anchor (`changes.ANCHOR`, crates/opentide-ci-anchor).
Cargo turns on only the features the chosen crates ask for, so a library whose features, or a
dependency's, the anchor does not hold is another library to sccache, and every shard compiles it.
This compares the two builds without building: cargo's unit graph names each compile with its
features, its profile and its dependencies, and a library a shard would compile that ``--workspace``
would not is a drift. Each crate is planned alone with the anchor: features only add up, so what
holds for one crate and for the workspace holds for every shard between them.

The fix is one line of crates/opentide-ci-anchor/Cargo.toml (its AGENTS.md): the library printed,
with the features the workspace gives it. A library the anchor no longer needs costs nothing.

``--unit-graph`` is unstable: RUSTC_BOOTSTRAP lets the pinned stable cargo print it. The standard
library only.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
from collections.abc import Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
import changes

ROOT = Path(__file__).resolve().parents[2]

#: Crates each host builds with features of its own (the WebAssembly module's facade has no command
#: line): the anchor would make every shard compile it. Nine pull requests in ten change what they
#: are built on, so the cache seldom serves them anyway. And the anchor, which has no code.
PER_HOST = ("opentide", "opentide-cli", changes.ANCHOR)

#: The profile ci.yml's `rust-tests` builds with. With line tables, cargo gives a library that only
#: build scripts use none, and one the target uses too its own: a crate alone would seem to drift.
PROFILE = {"CARGO_PROFILE_DEV_DEBUG": "0", "CARGO_PROFILE_DEV_STRIP": "debuginfo"}


@dataclass(frozen=True)
class Unit:
    """One compile of a unit graph, as far as a cache key sees it."""

    name: str
    features: tuple[str, ...]
    #: A library: sccache holds it (it holds no proc macro, build script, test or binary).
    library: bool
    #: The identities of the libraries, macros and build scripts it is built on.
    needs: tuple[str, ...]

    def __str__(self) -> str:
        return f"{self.name} [{', '.join(self.features)}]"


def package_name(pkg_id: str) -> str:
    """`name@version` of a package id: `path+file:///…/crates/NAME#1.2.3` or `…#NAME@1.2.3`."""
    location, _, fragment = pkg_id.partition("#")
    return fragment if "@" in fragment else f"{location.rsplit('/', 1)[-1]}@{fragment}"


def compiles(graph: Mapping[str, Any]) -> dict[str, Unit]:
    """Each unit by an identity that covers its features, its profile and all it is built on."""
    units: Sequence[Mapping[str, Any]] = graph["units"]
    known: dict[int, str] = {}

    def identity(index: int) -> str:
        if index not in known:
            unit = units[index]
            needs = [(d["extern_crate_name"], identity(d["index"])) for d in unit["dependencies"]]
            parts = [
                unit["pkg_id"],
                unit["target"]["name"],
                unit["target"]["kind"],
                unit["mode"],
                unit["platform"],
                sorted(unit["features"]),
                unit["profile"],
                sorted(needs),
            ]
            digest = hashlib.sha256(json.dumps(parts, sort_keys=True).encode())
            known[index] = digest.hexdigest()
        return known[index]

    return {
        identity(index): Unit(
            name=package_name(unit["pkg_id"]),
            features=tuple(sorted(unit["features"])),
            library=unit["mode"] == "build" and bool({"lib", "rlib"} & set(unit["target"]["kind"])),
            needs=tuple(identity(d["index"]) for d in unit["dependencies"]),
        )
        for index, unit in enumerate(units)
    }


def drift(push: Mapping[str, Unit], shard: Mapping[str, Unit]) -> set[tuple[str, str]]:
    """Why *shard* builds libraries that *push* does not: each compile whose features differ, beside
    the push's (PER_HOST's aside). What is built on such a compile is missed too, its own features
    alike, so each missed library is followed down to the needs that differ."""
    named: dict[str, list[Unit]] = {}
    for unit in push.values():
        named.setdefault(unit.name, []).append(unit)
    missed = [unit for key, unit in shard.items() if unit.library and key not in push]
    # Each missed library beside the most alike of the push's (which may build a package twice,
    # for the target and for the build scripts), then their needs, pair by pair.
    pending: list[tuple[Unit, Unit | None]] = []
    for unit in missed:
        same = {*unit.features, *unit.needs}
        alike = max(
            named.get(unit.name, []),
            key=lambda other, same=same: len(same & {*other.features, *other.needs}),
            default=None,
        )
        pending.append((unit, alike))
    causes: set[tuple[str, str]] = set()
    seen = set(pending)
    while pending:
        ours, theirs = pending.pop()
        if theirs is None or theirs.features != ours.features:
            if ours.name.split("@")[0] not in PER_HOST:
                causes.add((str(ours), str(theirs or "nothing of that name there")))
            continue
        needs = {push[key].name: push[key] for key in theirs.needs if key not in ours.needs}
        for key in ours.needs:
            if key not in theirs.needs:
                pair = (shard[key], needs.get(shard[key].name))
                if pair not in seen:
                    seen.add(pair)
                    pending.append(pair)
    return causes


def unit_graph(arguments: Sequence[str]) -> dict[str, Any]:
    """`cargo test --no-run`'s plan, as `cargo nextest run --no-run` builds it: nothing compiles."""
    command = ["cargo", "test", "--no-run", "--locked", "--unit-graph", "-Zunstable-options"]
    done = subprocess.run(
        [*command, *arguments],
        cwd=ROOT,
        env={**os.environ, **PROFILE, "RUSTC_BOOTSTRAP": "1"},
        check=False,
        capture_output=True,
        text=True,
    )
    if done.returncode != 0:
        raise SystemExit(f"cargo cannot plan {' '.join(arguments)}:\n{done.stderr}")
    return json.loads(done.stdout)


def annotation(causes: set[tuple[str, str]], level: str) -> str:
    """The run's annotation, on one line as GitHub reads it: what to change, and where."""
    lines = [
        "A pull request's shard compiles libraries that the push's cache holds with other "
        "features. Give each its features of the push in crates/opentide-ci-anchor/Cargo.toml "
        "(scripts/ci/anchor_drift.py; the crate's AGENTS.md says how):",
        *(f"{ours}: the push builds {theirs}" for ours, theirs in sorted(causes)),
    ]
    text = "%0A".join(line.replace("%", "%25") for line in lines)
    return f"::{level} file=crates/opentide-ci-anchor/Cargo.toml,title=The shards' anchor::{text}"


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("crates", nargs="*", metavar="CRATE", help="every crate by default")
    parser.add_argument("--warn", action="store_true", help="a drift is a warning, not a failure")
    args = parser.parse_args(argv)
    dirs, _ = changes.workspace_graph(changes.cargo_metadata())
    crates = args.crates or sorted(set(dirs) - {changes.ANCHOR})
    push = compiles(unit_graph(["--workspace", *changes.features(dirs).split()]))

    def shard(crate: str) -> dict[str, Unit]:
        built = changes.built_with(crate)
        packages = [word for name in built for word in ("-p", name)]
        return compiles(
            unit_graph([*packages, *changes.features(built, changes.SHARD_FEATURES).split()])
        )

    causes: set[tuple[str, str]] = set()
    with ThreadPoolExecutor(max_workers=4) as pool:
        for crate, planned in zip(crates, pool.map(shard, crates), strict=True):
            for ours, theirs in sorted(drift(push, planned)):
                causes.add((ours, theirs))
                print(f"{crate}: {ours}\n  the push builds {theirs}")
    if not causes:
        print(f"{len(crates)} crates: each library a shard builds is one the push built.")
        return 0
    print(annotation(causes, "warning" if args.warn else "error"))
    return 0 if args.warn else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
