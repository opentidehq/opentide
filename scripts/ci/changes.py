"""What a CI run must check: ci.yml's `changes` job (.github/AGENTS.md, "What runs where").

A pull request is checked where it changed: the files it touches map to the
jobs that test them, and a change in a workspace crate to that crate and every
crate that depends on it (its reverse dependencies, read from ``cargo
metadata``). A push to a base branch and Run workflow check everything. A
file this script does not know marks everything: an unknown path fails open,
never closed.

Usage (ci.yml sets the environment)::

    python scripts/ci/changes.py              # writes to $GITHUB_OUTPUT
    python scripts/ci/changes.py --explain    # the same, printed, for a person
    python scripts/ci/changes.py --features   # the workspace's test features alone
                                              # (nightly.yml's engine tests)

Environment:

- ``EVENT``: the event that started the run (``pull_request``, ``merge_group``, ``push``,
  ``workflow_dispatch``);
- ``BASE_SHA`` and ``HEAD_SHA``: a pull request's base and head commits (a merge group's: the
  base branch's tip and the group's commit, which holds the pull requests queued ahead);
- ``BASE_REF``, ``HEAD_REF`` and ``LABELS`` (a JSON list of label names): a
  pull request's base and head branches and labels, which say whether it is a
  release pull request (which checks everything here; its packages are
  release-check.yml's).

The standard library only: the job runs it before anything is installed.
"""

from __future__ import annotations

import fnmatch
import json
import math
import os
import subprocess
import sys
import tomllib
from collections.abc import Collection, Iterable, Mapping
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]

#: The areas a change can touch, each a job (or a set of jobs) of ci.yml.
AREAS = (
    "pylint",  # ruff, ty, the sdist: a Python file changed
    "ci",  # actionlint and tests/test_ci: a workflow or the CI contracts changed
    "skills",  # the agent skills' validation
    "rust",  # the build, the Rust tests, engine lint
    "python",  # the wheel and the Python job: the Python surface or a crate the wheel ships changed
    "docs",  # docs validation
    "node",  # the Node package
    "wasm",  # clippy on the wasm32 targets: the code compiles there
    "wasm_modules",  # the modules (browser, WASI server and command line), built and run
    "ts_packages",  # the TypeScript client's tests against the native servers
    "textmate",  # TextMate grammars
    "gitlab",  # GitLab CI lint
    "facade",  # the facade crate's every feature and semver checks
    "deny",  # cargo deny
    "licence",  # engine-lint's licence scan alone: NOTICE or LICENSE, copied into every package
)

#: Paths whose change marks everything: the toolchain, the lockfile, the
#: workspace's shared configuration, CI itself.
EVERYTHING = (
    "Cargo.lock",
    "Cargo.toml",
    "rust-toolchain.toml",
    ".cargo/*",
    ".config/*",
    "clippy.toml",
    "rustfmt.toml",
    ".github/workflows/*",
    ".github/actions/*",
    ".github/actionlint.yaml",
    "scripts/ci/*",
    "scripts/ci-local.sh",
)

#: The areas that build a package around the whole engine, seven to ten minutes each. A path of
#: EVERYTHING marks them only when it is one of these, or a Cargo.lock that changes a crate from a
#: registry (`locks_new_crates`). Of 1,000 failed pull request runs, these rules run them in every
#: one where they alone showed the cause (#5272).
PACKAGES = ("node", "wasm_modules", "ts_packages")
PACKAGE_INPUTS = (
    "Cargo.toml",
    "rust-toolchain.toml",
    ".cargo/*",
    ".github/workflows/ci.yml",
    ".github/actions/*",
)

#: Files inside one crate that another crate's tests read: a change to one marks that crate too
#: (and its reverse dependencies). xtask/fuzz.toml is held to the harness's targets by
#: crates/opentide-fuzz/tests/classes.rs, and xtask is no dependency of the harness.
PATH_CRATES: tuple[tuple[str, tuple[str, ...]], ...] = (("xtask/fuzz.toml", ("opentide-fuzz",)),)

#: (pattern, areas, crates) for the paths outside a workspace crate, first
#: match wins. ``crates`` is a tuple of package names, or ``ALL`` for every
#: crate of the workspace.
ALL = ("*",)
RULES: tuple[tuple[str, tuple[str, ...], tuple[str, ...]], ...] = (
    # Documentation: validated, with the docs tests that need no wheel; a
    # docs-only pull request runs nothing else (the push runs everything).
    ("docs/*", ("docs",), ()),
    ("README.md", ("docs",), ()),
    ("CONTRIBUTING.md", ("docs",), ()),
    ("AGENTS.md", ("docs",), ()),
    ("CLAUDE.md", ("docs",), ()),
    ("CHANGELOG.md", ("docs",), ()),
    # Changelog fragments: a docs test checks them (tests/test_docs/test_changelog_fragments.py).
    ("changelog.d/*", ("docs",), ()),
    # Agent skills: scripts/engine/validate-skills.sh.
    (".agents/*", ("skills",), ()),
    (".claude/*", ("skills",), ()),
    # GitLab CI lint's own inputs (with opentide-cli's renderer, below).
    # Its own tests (tests/test_scripts/test_install_gitlab_ci_linters.py) run in `python`.
    ("scripts/install-gitlab-ci-linters.sh", ("gitlab", "python"), ()),
    ("tests/test_ci/test_gitlab_pipeline_lint.py", ("gitlab", "pylint"), ()),
    # The CI contracts and the docs tests run without a wheel; the two docs
    # tests that run the command line and the SDK need it.
    ("tests/test_ci/*", ("ci", "pylint"), ()),
    ("tests/test_docs/test_docs_commands_golden.py", ("python", "docs", "pylint"), ()),
    ("tests/test_docs/test_sdk_snippets.py", ("python", "docs", "pylint"), ()),
    ("tests/test_docs/*", ("docs", "pylint"), ()),
    # The Python surface: the package, its tests, its build.
    ("src/opentide/data/*", ("python",), ALL),
    ("src/opentide/schemas/*", ("python",), ALL),
    ("src/opentide/_native/*", ("python", "pylint"), ALL),
    ("src/opentide/*", ("python", "pylint"), ()),
    ("tests/*.py", ("python", "pylint"), ()),
    # The throughput budgets: the `throughput` job alone (THROUGHPUT_PATHS).
    ("tests/bench/instructions.toml", (), ()),
    # Test data outside a crate: fixtures, corpora, cassettes, goldens, which
    # the crates' tests read as well.
    ("tests/*", ("python",), ALL),
    ("pyproject.toml", ("python", "pylint"), ()),
    ("uv.lock", ("python", "pylint"), ()),
    (".pre-commit-config.yaml", ("pylint",), ()),
    # The scripts a gate job runs: the docs job's.
    ("scripts/validate-docs.sh", ("docs",), ()),
    # The engine's scripts (the invariants, the WASI build, the release).
    # Its own tests (tests/test_scripts/test_build_wasm.py) run in `python`.
    ("scripts/engine/build-wasm.sh", ("wasm", "wasm_modules", "python"), ()),
    # What the `wasm` job runs besides the build: its smoke tests and packs.
    ("scripts/engine/wasm-smoke.mjs", ("wasm_modules",), ()),
    ("scripts/engine/wasi-run.mjs", ("wasm_modules",), ()),
    ("scripts/engine/check-npm-packs.mjs", ("wasm_modules",), ()),
    # The locks outside the workspace that `cargo deny` also reads (ci.yml, `deny`).
    ("scripts/engine/oracles/datadog/Cargo.*", ("deny",), ALL),
    ("scripts/engine/*.py", ("pylint",), ALL),
    ("scripts/engine/*", (), ALL),
    ("scripts/build/*", ("python", "pylint"), ()),
    ("scripts/*.py", ("python", "pylint"), ()),
    # The pinned verusfmt's installer: engine-lint's `verusfmt` step runs it.
    ("scripts/verusfmt-install.sh", ("ci", "rust"), ()),
    ("scripts/*.sh", ("ci",), ()),
    # What the engine compiles in, and its hosts.
    ("highlights/test/*", ("textmate",), ()),
    # (the highlights and the catalogs are compiled into the command line)
    ("highlights/*", ("textmate", "wasm", "python"), ALL),
    ("editors/*", ("textmate",), ()),
    ("packages/*", ("wasm_modules", "ts_packages"), ()),
    ("data/*", ("python",), ALL),
    # The WASI shims of memmap2 and filetime (vendor/README.md).
    ("vendor/*", ("deny", "wasm", "wasm_modules"), ALL),
    ("crates/testdata/*", (), ALL),
    ("crates/*.md", ("docs",), ()),
    ("deny.toml", ("deny",), ()),
    ("publishing/*", ("deny", "python"), ()),
    ("about.toml", ("deny",), ()),
    ("about.hbs", ("deny",), ()),
    ("licenses/*", ("deny",), ()),
    # LICENSE and NOTICE ship in every crate's package (`release.py vendor`),
    # which the licence scan reads, so a forbidden name added to NOTICE must fail
    # the pull request: the scan alone (`licence`), not clippy or the tests.
    ("LICENSE", ("licence",), ()),
    ("NOTICE", ("licence",), ()),
    (".gitignore", (), ()),
    (".gitattributes", (), ()),
    # .github/AGENTS.md and the rest: the CI contracts read them.
    (".github/*", ("ci",), ()),
)

#: The parser layer and the query-language crates. A change to one runs clippy on the wasm32 targets
#: (CRATE_PATHS), where a C dependency gained fails: the native build does not see it. Not the
#: reverse closure of opentide-wasm: the facade it depends on lists every crate, so that would run
#: it on every pull request. opentide-parse, ADR 0012's toolkit of the pure-Rust parsers, holds
#: their depth limits: a change to it builds and runs the modules too, whose stack is smaller.
PARSER_CRATES = (
    "opentide-parse",
    "opentide-cql",
    "opentide-datadog",
    "opentide-eql",
    "opentide-esql",
    "opentide-exabeam",
    "opentide-falco",
    "opentide-kql",
    "opentide-kuery",
    "opentide-lucene",
    "opentide-s1ql",
    "opentide-sigma",
    "opentide-spl",
    "opentide-yara",
    "opentide-yaral",
)

#: The workspace crates that define what the facade (crates/opentide)
#: re-exports. cargo semver-checks never sees those items through the facade
#: (#1911), so the `facade` job checks them in their own crates
#: (scripts/ci/facade_semver.py), and a change to their sources runs it. That
#: script fails a full run when the facade re-exports from a crate missing here.
FACADE_SOURCES = (
    "opentide-analysis",
    "opentide-cli",
    # Reached through `Platform::backtester()` (the `Backtester` trait names the
    # compile crate's backtest types), not by a re-export of its own.
    "opentide-compile",
    "opentide-connectors",
    "opentide-core",
    "opentide-highlight",
    "opentide-schema",
    "opentide-workspace",
)

#: The crates the PyPI package is: `opentide` is the Rust command line compiled
#: into `opentide._native`, and the Python suite (the console script, the MCP
#: server over stdio, the wheel's install tests) is what proves the shipped
#: package works. A change to one of these crates, or to any crate they depend
#: on, can change the binary's behaviour, so it runs the Python job (the owner's
#: decision, #1715). A crate the command line does not depend on (the
#: WebAssembly host, xtask) does not.
WHEEL_ROOTS = ("opentide-cli", "opentide-native")

#: Files inside a crate that are not part of what it ships: documentation and
#: the crate's own tests, benches and examples. They run the crate's Rust jobs,
#: not the wheel's.
NOT_SHIPPED = ("*.md", "*/tests/*", "*/benches/*", "*/examples/*")

#: Paths inside crates that run a specialised job. Only the paths a job is
#: about run it (a change below a crate runs that crate's reverse
#: dependencies' tests, not every job that builds it): the push to the base
#: branch runs every job.
CRATE_PATHS: tuple[tuple[str, tuple[str, ...]], ...] = (
    # The Python job is not listed here: a crate the wheel ships runs it
    # (WHEEL_ROOTS, `shipped_crates`).
    # A Python file inside a crate.
    ("*.py", ("pylint",)),
    # The facade's public API: every feature, rustdoc, cargo semver-checks.
    # A source crate's features (Cargo.toml) and build script decide which
    # of its items exist and what they are, as its sources do.
    ("crates/opentide/*", ("facade",)),
    *(
        (f"crates/{crate}/{part}", ("facade",))
        for crate in FACADE_SOURCES
        for part in ("src/*", "Cargo.toml", "build.rs")
    ),
    # The Node package.
    ("bindings/node/*", ("node",)),
    # The WebAssembly crate (the WASI and the browser build) and the WASI shims
    # of the crates that have one.
    # The browser module's exports are what lsp-worker and lsp-client load:
    # its change runs their tests too.
    ("crates/opentide-wasm/*", ("wasm", "wasm_modules", "ts_packages")),
    ("crates/*wasi*", ("wasm", "wasm_modules")),
    # The browser has no filesystem: only the clients' tests run the server and
    # the workspace it loads there (#4768).
    ("crates/opentide-lsp/src/*", ("ts_packages",)),
    ("crates/opentide-workspace/src/*", ("ts_packages",)),
    # The parser layer and the query languages: C they gain shows only on the WebAssembly targets
    # (ADR 0012), and the stack a deep parse needs only in the modules.
    ("crates/opentide-parse/*", ("wasm_modules",)),
    *((f"crates/{crate}/*", ("wasm",)) for crate in PARSER_CRATES),
    ("crates/opentide-cli/src/render/ci.rs", ("gitlab",)),
    ("crates/opentide-cli/src/commands/setup/*", ("gitlab",)),
    # The pipelines' templates, which `setup ci gitlab` renders.
    ("crates/opentide-compile/src/ci/*", ("gitlab",)),
    ("crates/*/Cargo.toml", ("deny",)),
    ("bindings/*/Cargo.toml", ("deny",)),
    ("xtask/Cargo.toml", ("deny",)),
    ("xtask/verus/Cargo.toml", ("deny",)),
)

#: Checks inside a job that run when their own inputs change (and on every
#: push and nightly), not with an area: `build`'s steps read them.
CHECKS: Mapping[str, tuple[str, ...]] = {
    # xtask vocab sync --check against opentidehq/specifications.
    "vocab": (
        "src/opentide/data/vocabulary/*.vocab.toml",
        "src/opentide/data/pins/*.toml",
        "data/specifications.lock.json",
        "xtask/src/vocab/sync.rs",
    ),
    # xtask spec-fields: the models' field descriptions against its tables,
    # and a spec for every platform of the registry.
    "fields": (
        "crates/opentide-schema/src/objects/*",
        "crates/opentide-schema/src/platforms.rs",
        # The commit of the specifications it reads.
        "data/specifications.lock.json",
        "xtask/src/spec_fields.rs",
    ),
    # `cargo xtask stubs --check` (the `stubs` job): the committed stubs of
    # opentide._native against the extension's introspection, generated from
    # the binding's classes, which wrap opentide-schema's models.
    "stubs": (
        "bindings/python/*",
        "crates/opentide-schema/*",
        "crates/opentide-schema-derive/*",
        "crates/opentide/*",
        "src/opentide/_native/*.pyi",
        "xtask/src/stubs.rs",
        "xtask/src/main.rs",
        "xtask/Cargo.toml",
    ),
    # xtask's tests that read files of the tree xtask is not built from (WIRING_TESTS), when xtask
    # is not affected itself: every crate's Rust (`unsafe_listing`, `engine_vocabulary`,
    # `folder_listings`, `lint_policy`, `masking`; xtask does not depend on opentide-fuzz-engine,
    # say), and the places each query language must be in, outside a crate (`language_wiring`).
    "wiring": (
        "*.rs",
        "scripts/engine/wasm-smoke.mjs",
        "scripts/engine/check-io-free.sh",
        "scripts/engine/oracles/README.md",
        "highlights/generated/*",
        "docs/engine/LANGUAGE.md",
        "docs/engine/THROUGHPUT.md",
        "packages/lsp-client/*",
        # The classes `check-languages` holds each language to.
        "xtask/fuzz.toml",
        "editors/*",
        "src/opentide/_native/__init__.pyi",
        "tests/bench/instructions.toml",
        "crates/testdata/corpus/*",
        # xtask's platform_docs test: the pages that restate the registry.
        "AGENTS.md",
        "docs/cli/new.md",
        "docs/cli/query.md",
        "docs/cli/setup.md",
        "docs/cli/validate-query.md",
        "docs/usage/concepts/platforms.md",
        # xtask's duties test: the pages its kept exceptions link to (and those above).
        "docs/cli/deploy.md",
        "docs/cli/diagnostics.md",
    ),
    # The website sync guard (the `docs` job): opentidehq/website's own
    # `pnpm check:upstream` on this tree. The site publishes docs/ and lists
    # every crate a release publishes from crates/*/Cargo.toml (a crate added,
    # removed or set to `publish = false`).
    "website": ("docs/*", "crates/*/Cargo.toml"),
    # `cargo xtask verify` (the `verify` job): the pin, the command (the
    # package xtask-verus, #2716), the proof budgets it holds each crate to
    # (#2718) and the script that installs Verus. A change to a verified
    # crate, or to a workspace crate below it, runs it too (`plan_for_paths`,
    # VERIFIED). xtask's own `verify` subcommand only calls xtask-verus.
    "verify": (
        "xtask/verus.toml",
        "xtask/verus/*",
        "tests/bench/verus.toml",
        "scripts/verus-install.sh",
    ),
}

#: The crates with Verus proofs, as xtask/verus.toml lists them: a change to a
#: file of one of them, or of a workspace crate one of them depends on (whose
#: reverse closure holds it), runs the `verify` job. Not a path that marks
#: every crate (data, fixtures, the engine's scripts): proofs read sources.
VERIFIED: tuple[str, ...] = tuple(
    tomllib.loads((ROOT / "xtask" / "verus.toml").read_text(encoding="utf-8"))["crates"]["verified"]
)

#: The facade's features, which the tests build with (the facade crate's job
#: builds every feature).
FEATURES: Mapping[str, str] = {
    "opentide": "opentide/analysis,opentide/cli,opentide/connectors,opentide/lsp,"
    "opentide/plugins,opentide/queries",
}

#: Built with each shard's crates: an unpublished crate with no code, whose dependencies turn on the
#: third-party features the push's `--workspace` build resolves with. A library's features are in
#: its cache key, so without it a shard compiles, for minutes, what the push's cache holds under
#: other features. scripts/ci/anchor_drift.py (a step of `engine-lint`) holds it to the workspace.
ANCHOR = "opentide-ci-anchor"

#: The crates that build opentide-analysis without the `queries` feature opentide-cli asks it for: a
#: shard of one turns it on through a feature of the anchor. Not one of its defaults, or every
#: shard would compile every query language.
SHARD_FEATURES: Mapping[str, str] = dict.fromkeys(
    ("opentide-analysis", "opentide-connectors", "opentide-lsp", "opentide-wasm"),
    f"{ANCHOR}/queries",
)

#: The Rust tests run in up to SHARDS jobs (ci.yml's `rust-tests`), each building and testing its
#: share of the affected crates: sccache caches no test binary, and the test targets' compiles are
#: most of a warm build. A shard costs about four minutes before its crates (the runner, the
#: restored cache, the dependencies); one more pays off past SHARD_MINUTES of crate work. More than
#: SHARDS leave most of a shard's time to that start.
SHARDS = 8
SHARD_MINUTES = 1.0
#: A crate whose tests are longer than a shard is to be: its test binaries run in up to this many
#: shards, each of them alone. A shard builds the binaries it runs, and only those.
SPLIT: Mapping[str, int] = {"opentide-cli": 3}
#: The binary of a split crate that reads the workspaces xtask generates: its shard builds xtask
#: too (ci.yml).
GENERATED = "opentide-cli::cli_snapshots"
_MEASURED: Mapping[str, Mapping[str, float]] = json.loads(
    (ROOT / "scripts" / "ci" / "shard-weights.json").read_text(encoding="utf-8")
)
#: Each crate's weight in minutes on a pull request, and on a push, which runs the slow tests too
#: (scripts/ci/shard_weights.py says how they are measured). A crate the file does not name weighs
#: DEFAULT_WEIGHT.
WEIGHTS = _MEASURED["minutes"]
PUSH_WEIGHTS = _MEASURED["push"]
DEFAULT_WEIGHT = 0.5
#: The same of each test binary of SPLIT's crates; one the file does not name weighs little.
BINARY_WEIGHTS: Mapping[str, float] = _MEASURED["binary_minutes"]
PUSH_BINARY_WEIGHTS: Mapping[str, float] = _MEASURED["binary_push"]
DEFAULT_BINARY_WEIGHT = 0.05


def balanced(weight: Mapping[str, float], count: int) -> list[list[str]]:
    """The names of *weight* in *count* parts of about equal weight: heaviest first, each into the
    lightest part. An empty part is left out."""
    parts: list[list[str]] = [[] for _ in range(count)]
    loads = [0.0] * count
    for name in sorted(weight, key=lambda n: (-weight[n], n)):
        lightest = loads.index(min(loads))
        parts[lightest].append(name)
        loads[lightest] += weight[name]
    return [sorted(part) for part in parts if part]


def shard_crates(
    crates: Iterable[str], weights: Mapping[str, float] | None = None, most: int | None = None
) -> list[list[str]]:
    """The affected crates in up to *most* shards (SHARDS) of about equal weight. Not the anchor:
    it has no test, and every shard builds it."""
    weights = WEIGHTS if weights is None else weights
    weight = {c: weights.get(c, DEFAULT_WEIGHT) for c in set(crates) - {ANCHOR}}
    count = max(
        1, min(most or SHARDS, len(weight), math.ceil(sum(weight.values()) / SHARD_MINUTES))
    )
    return balanced(weight, count)


def test_binaries(crate: str) -> list[str]:
    """The ids nextest gives the test binaries of a crate of `crates/`: its unit tests', and one
    for each `tests/*.rs` (a file with no entry there would run nowhere, so none is listed by
    hand)."""
    files = (ROOT / "crates" / crate / "tests").glob("*.rs")
    return [crate, *sorted(f"{crate}::{file.stem}" for file in files)]


def split_shards(crate: str, weights: Mapping[str, float]) -> list[dict[str, str]]:
    """The shards of one of SPLIT's crates: the cargo arguments that build each one's binaries, and
    the filter of its tests."""
    weight = {b: weights.get(b, DEFAULT_BINARY_WEIGHT) for b in test_binaries(crate)}
    shards = []
    for binaries in balanced(weight, SPLIT[crate]):
        # Cargo's `--lib --bins` are the unit tests, whose binaries have the crate's name.
        targets = ["--lib --bins"] if crate in binaries else []
        targets += [f"--test {b.split('::')[1]}" for b in binaries if b != crate]
        chosen = [rf"binary_id(={b})" for b in binaries if b != crate]
        if crate in binaries:
            chosen.append(rf"(package(={crate}) & not kind(test))")
        shards.append(
            {
                "targets": " ".join(targets),
                "filter": " | ".join(chosen),
                "generated": _bool(GENERATED in binaries),
                "doctests": _bool(crate in binaries),
            }
        )
    return shards


#: The proofs run in the fewest jobs (ci.yml's `verify`), up to PROOF_SHARDS, that each take about
#: PROOF_TARGET_SECONDS, or what the slowest crate takes where that one takes longer: such a crate
#: is a job of its own, and takes no other crate that would make that job longer than it. The
#: number of jobs is this plan's alone: ci.yml's matrix reads `proof_names`.
<<<<<<< HEAD
PROOF_SHARDS = 11
=======
PROOF_SHARDS = 10
>>>>>>> origin/development
PROOF_TARGET_SECONDS = 300.0
#: Each verified crate's proving time on CI's runner, and each part's of a crate that
#: xtask/verus.toml splits (`opentide-lower:1`). One the file does not name yet takes
#: DEFAULT_PROOF_SECONDS.
PROOF_SECONDS: Mapping[str, float] = tomllib.loads(
    (ROOT / "tests" / "bench" / "verus.toml").read_text(encoding="utf-8")
)["seconds"]
DEFAULT_PROOF_SECONDS = 30.0
#: How many parts the proof of each crate that does not fit one job is split in (xtask/verus.toml's
#: `[parts]` lists the modules of all but the last).
PROOF_PARTS: Mapping[str, int] = {
    crate: len(listed) + 1
    for crate, listed in tomllib.loads((ROOT / "xtask" / "verus.toml").read_text(encoding="utf-8"))
    .get("parts", {})
    .items()
}


def proof_time(seconds: Collection[float]) -> float:
    """About how long one machine proves crates that take *seconds*: the slowest one after all
    the others, which prove two at a time. Cargo starts the crates that most others need first,
    and the slowest are needed by few."""
    slowest = max(seconds, default=0.0)
    return slowest + (sum(seconds) - slowest) / 2


def proof_units(crate: str) -> list[str]:
    """What a job proves of *crate*: the crate, or each of its parts (`opentide-lower:1`)."""
    parts = PROOF_PARTS.get(crate, 1)
    return [crate] if parts == 1 else [f"{crate}:{number}" for number in range(1, parts + 1)]


def proof_arguments(unit: str) -> str:
    """`cargo xtask verify`'s arguments for *unit*: `-p opentide-lower --part 1` for a part."""
    crate, _, part = unit.partition(":")
    return f"-p {crate} --part {part}" if part else f"-p {crate}"


def proof_shards(crates: Iterable[str]) -> list[list[str]]:
    """The verified *crates* in as many shards as the target asks for, each in xtask/verus.toml's
    order: slowest first, each into the shard that is then done first. A crate split in parts
    gives one shard to each part (`opentide-lower:1`): a job proves its part alone, because the
    modules that select it are Verus's arguments for the one crate."""
    seconds: dict[str, float] = {}
    for crate in crates:
        units = proof_units(crate)
        for unit in units:
            seconds[unit] = PROOF_SECONDS.get(
                unit, PROOF_SECONDS.get(crate, DEFAULT_PROOF_SECONDS) / len(units)
            )
    order = {crate: index for index, crate in enumerate(VERIFIED)}

    def listed(unit: str) -> tuple[int, str]:
        return order[unit.partition(":")[0]], unit

    parts = [unit for unit in seconds if ":" in unit]
    whole = {unit: s for unit, s in seconds.items() if ":" not in unit}
    target = max([PROOF_TARGET_SECONDS, *whole.values()])
    shards: list[list[str]] = []
    for count in range(1, min(max(1, PROOF_SHARDS - len(parts)), len(whole)) + 1):
        shards = [[] for _ in range(count)]
        for crate in sorted(whole, key=lambda c: (-whole[c], c)):
            min(shards, key=lambda s: proof_time([whole[c] for c in (*s, crate)])).append(crate)
        if max(proof_time([whole[c] for c in shard]) for shard in shards) <= target:
            break
    alone = sorted(parts, key=lambda unit: (-seconds[unit], listed(unit)))
    return [[unit] for unit in alone] + [sorted(shard, key=listed) for shard in shards]


#: The tests of `CHECKS["wiring"]`, which a shard of their own runs when xtask is not affected.
WIRING_TESTS = (
    "duties",
    "engine_vocabulary",
    "folder_listings",
    "language_wiring",
    "lint_policy",
    "masking",
    "platform_docs",
    "unsafe_listing",
)

#: `cargo xtask throughput --check` (the `throughput` job) runs when a crate
#: the benches measure is affected (any crate the analysis or the modifiers are
#: built from), or when one of these, the benches, their budgets and the
#: command, changes.
THROUGHPUT_CRATES = ("opentide-analysis", "opentide-compile")
THROUGHPUT_PATHS = (
    "crates/opentide-analysis/benches/*",
    "crates/opentide-compile/benches/*",
    "tests/bench/instructions.toml",
    "xtask/src/throughput.rs",
    "xtask/src/parallel.rs",
    "xtask/src/lib.rs",
    "xtask/src/main.rs",
    "xtask/Cargo.toml",
)


@dataclass
class Plan:
    """What a run checks."""

    mode: str
    areas: set[str] = field(default_factory=set)
    crates: set[str] = field(default_factory=set)
    checks: set[str] = field(default_factory=set)
    reasons: list[str] = field(default_factory=list)
    #: The verified crates the `verify` job proves; `None` is every one
    #: (a push, or the pin or the command changed).
    proofs: set[str] | None = None

    def shards(self, members: list[str]) -> list[dict[str, str]]:
        """`rust-tests`' jobs: what each builds (its crates and the anchor, or some test binaries
        of one of SPLIT's crates) and the nextest filter of the tests it runs: its crates', or
        WIRING_TESTS in a job of their own when only they are needed of xtask. A full run's first
        job builds the whole workspace, to save the compiler cache every other run restores, and
        tests nothing."""
        full = self.mode == "full"
        out = []
        whole = {"targets": "", "generated": "false", "doctests": "true"}
        if full:
            out.append(
                {
                    **whole,
                    "name": "build",
                    "crates": "",
                    "packages": "--workspace",
                    "features": features(members),
                    "filter": "",
                }
            )
        split = [
            ([crate], shard)
            for crate in sorted(self.crates & set(SPLIT))
            for shard in split_shards(crate, PUSH_BINARY_WEIGHTS if full else BINARY_WEIGHTS)
        ]
        rest = self.crates - set(SPLIT) - {ANCHOR}
        tested = split + [
            (group, {**whole, "filter": " | ".join(f"package(={c})" for c in group)})
            for group in shard_crates(
                rest, PUSH_WEIGHTS if full else WEIGHTS, max(1, SHARDS - len(split))
            )
        ]
        if "wiring" in self.checks and "xtask" not in self.crates:
            tests = f"binary_id(/^xtask::({'|'.join(WIRING_TESTS)})$/)"
            tested.append((["xtask"], {**whole, "filter": tests}))
        for index, (group, shard) in enumerate(tested, 1):
            built = built_with(*group)
            out.append(
                {
                    **shard,
                    "name": f"{index}/{len(tested)}",
                    "crates": " ".join(group),
                    "packages": " ".join(f"-p {c}" for c in built),
                    "features": features(built, SHARD_FEATURES),
                }
            )
        return out

    def outputs(self, workspace: Iterable[str]) -> dict[str, str]:
        """The `changes` job's outputs."""
        members = sorted(workspace)
        crates = sorted(self.crates)
        rust = "rust" in self.areas or bool(crates)
        python = "python" in self.areas
        shards = self.shards(members)
        out = {
            "mode": self.mode,
            "crates": " ".join(crates),
            # The Rust tests' jobs (`rust-tests`): their names, which are its matrix (GitHub shows
            # a plain value beside the job's name), what each builds and runs, and the profile.
            "shard_names": json.dumps([shard["name"] for shard in shards]),
            "shards": json.dumps(
                {s["name"]: {k: v for k, v in s.items() if k != "name"} for s in shards}
            ),
            "profile": "ci" if self.mode == "full" else "pr",
            "rust": _bool(rust),
            "python": _bool(python),
            # The `_native` extension's build, for the Python jobs.
            "native": _bool(python or "gitlab" in self.areas),
            # The lint job: its steps read pylint, ci, skills and rust.
            "lint": _bool(rust or bool(self.areas & {"pylint", "ci", "skills"})),
        }
        for area in AREAS:
            if area not in {"rust", "python"}:
                out[area] = _bool(area in self.areas)
        for check in CHECKS:
            out[check] = _bool(check in self.checks)
        # The `verify` job's matrix (`1/3`), and what each of its jobs proves: `-p` each crate.
        proved = set(VERIFIED) if self.proofs is None else self.proofs
        proofs = proof_shards(proved) if "verify" in self.checks else []
        names = [f"{index}/{len(proofs)}" for index in range(1, len(proofs) + 1)]
        out["proof_names"] = json.dumps(names)
        out["proofs"] = json.dumps(
            {
                name: " ".join(proof_arguments(unit) for unit in shard)
                for name, shard in zip(names, proofs, strict=True)
            }
        )
        # The instruction counts change with any crate the analysis is built
        # from: opentide-analysis is in the reverse closure of each of them.
        out["throughput"] = _bool(
            "throughput" in self.checks or any(crate in crates for crate in THROUGHPUT_CRATES)
        )
        return out


def _bool(value: bool) -> str:
    return "true" if value else "false"


def built_with(*crates: str) -> list[str]:
    """What a shard of *crates* compiles: them and the anchor."""
    return sorted({*crates, ANCHOR})


def features(crates: Iterable[str], *more: Mapping[str, str]) -> str:
    """The `--features` argument of a build of *crates*: FEATURES', and *more*'s (a shard's:
    SHARD_FEATURES)."""
    chosen = {table[c]: None for table in (FEATURES, *more) for c in sorted(crates) if c in table}
    return f"--features {','.join(chosen)}" if chosen else ""


def _matches(path: str, pattern: str) -> bool:
    if pattern.endswith("/*"):
        return path.startswith(pattern[:-1])
    return fnmatch.fnmatchcase(path, pattern)


def workspace_graph(metadata: Mapping[str, Any]) -> tuple[dict[str, str], dict[str, set[str]]]:
    """Each member's directory (relative to the repository) and its reverse dependencies.

    Every kind of dependency counts (normal, dev, build): a crate whose tests
    use a changed crate is affected too.
    """
    root = str(metadata["workspace_root"]).rstrip("/") + "/"
    members = set(metadata["workspace_members"])
    dirs: dict[str, str] = {}
    rdeps: dict[str, set[str]] = {}
    packages = [p for p in metadata["packages"] if p["id"] in members]
    names = {p["name"] for p in packages}
    for package in packages:
        manifest = str(package["manifest_path"])
        dirs[package["name"]] = manifest.removeprefix(root).rsplit("/", 1)[0]
        rdeps.setdefault(package["name"], set())
    for package in packages:
        for dep in package["dependencies"]:
            if dep.get("path") and dep["name"] in names and dep["name"] != package["name"]:
                rdeps[dep["name"]].add(package["name"])
    return dirs, rdeps


def reverse_closure(crates: Iterable[str], rdeps: Mapping[str, set[str]]) -> set[str]:
    """The crates and everything that depends on them, transitively."""
    seen = set(crates)
    stack = list(seen)
    while stack:
        for parent in rdeps.get(stack.pop(), ()):
            if parent not in seen:
                seen.add(parent)
                stack.append(parent)
    return seen


def shipped_crates(rdeps: Mapping[str, set[str]]) -> set[str]:
    """The crates the wheel is built from: ``WHEEL_ROOTS`` and everything they
    depend on, transitively (the forward closure of the graph ``rdeps`` inverts)."""
    deps: dict[str, set[str]] = {}
    for crate, parents in rdeps.items():
        deps.setdefault(crate, set())
        for parent in parents:
            deps.setdefault(parent, set()).add(crate)
    seen = {root for root in WHEEL_ROOTS if root in deps}
    stack = list(seen)
    while stack:
        for dep in deps[stack.pop()]:
            if dep not in seen:
                seen.add(dep)
                stack.append(dep)
    return seen


def owning_crate(path: str, dirs: Mapping[str, str]) -> str | None:
    """The workspace member whose directory holds *path* (the deepest one)."""
    best: tuple[int, str] | None = None
    for name, directory in dirs.items():
        if (
            directory
            and path.startswith(directory + "/")
            and (best is None or len(directory) > best[0])
        ):
            best = (len(directory), name)
    return best[1] if best else None


def everything(plan: Plan, members: Iterable[str], reason: str, *, packages: bool = True) -> Plan:
    """Mark every area and every crate, and every proof. Without *packages*, not PACKAGES' areas."""
    plan.areas.update(area for area in AREAS if packages or area not in PACKAGES)
    plan.crates.update(members)
    plan.checks.update(CHECKS)
    plan.proofs = None
    plan.checks.add("throughput")
    plan.reasons.append(reason)
    return plan


def plan_for_paths(
    paths: Iterable[str],
    dirs: Mapping[str, str],
    rdeps: Mapping[str, set[str]],
    *,
    new_crates: bool = True,
) -> Plan:
    """What a pull request that changes *paths* must check. *new_crates*: whether a changed
    Cargo.lock changes a crate from a registry."""
    plan = Plan(mode="pr")
    members = list(dirs)
    changed: set[str] = set()
    # The crates a changed file belongs to (not those a rule marks).
    owned: set[str] = set()
    shipped = shipped_crates(rdeps)
    # The paths of EVERYTHING. The others are still read: they say which packages run.
    shared: list[str] = []
    for path in paths:
        if any(_matches(path, pattern) for pattern in EVERYTHING):
            if any(_matches(path, pattern) for pattern in PACKAGE_INPUTS) or (
                path == "Cargo.lock" and new_crates
            ):
                return everything(plan, members, f"{path}: shared configuration, everything runs")
            shared.append(path)
            continue
        for check, patterns in CHECKS.items():
            if any(_matches(path, pattern) for pattern in patterns):
                plan.checks.add(check)
        if any(_matches(path, pattern) for pattern in THROUGHPUT_PATHS):
            plan.checks.add("throughput")
        crate = owning_crate(path, dirs)
        if crate is not None:
            changed.add(crate)
            owned.add(crate)
            for pattern, extra in PATH_CRATES:
                if _matches(path, pattern):
                    changed.update(extra)
            plan.areas.add("rust")
            if crate in shipped and not any(fnmatch.fnmatchcase(path, p) for p in NOT_SHIPPED):
                plan.areas.add("python")
            for pattern, areas in CRATE_PATHS:
                if _matches(path, pattern):
                    plan.areas.update(areas)
            plan.reasons.append(f"{path}: crate {crate}")
            continue
        for pattern, areas, crates in RULES:
            if _matches(path, pattern):
                plan.areas.update(areas)
                if crates == ALL:
                    changed.update(members)
                else:
                    changed.update(crates)
                plan.reasons.append(f"{path}: {pattern}")
                break
        else:
            return everything(plan, members, f"{path}: no rule, everything runs")
    if shared:
        reason = f"{shared[0]}: shared configuration, everything but the packages' builds runs"
        return everything(plan, members, reason, packages=False)
    plan.crates = reverse_closure(changed, rdeps)
    affected = reverse_closure(owned, rdeps) & set(VERIFIED)
    if affected and "verify" not in plan.checks:
        # Only the verified crates whose own files or dependencies changed:
        # the others' proofs cannot have moved. The pin or the command
        # proves every one.
        plan.proofs = affected
    if affected:
        plan.checks.add("verify")
    if plan.crates:
        plan.areas.add("rust")
    return plan


def is_release_pr(base_ref: str, head_ref: str, labels: Iterable[str]) -> bool:
    """A pull request into development from a release/* branch, or one
    labelled `release`."""
    if "release" in labels:
        return True
    return base_ref == "development" and head_ref.startswith("release/")


def cargo_metadata() -> Mapping[str, Any]:
    """``cargo metadata --no-deps``: the members and their path dependencies,
    without resolving or fetching anything."""
    out = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--format-version", "1", "--offline"],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    )
    return json.loads(out.stdout)


def changed_paths(base: str, head: str) -> list[str] | None:
    """The files a pull request changes (base...head), or None when git cannot tell."""
    if not base or not head:
        return None  # nothing to diff: an empty answer would run nothing
    result = subprocess.run(
        ["git", "diff", "--no-renames", "--name-only", f"{base}...{head}"],
        cwd=ROOT,
        check=False,
        capture_output=True,
        text=True,
    )
    if result.returncode != 0:
        return None
    return [line for line in result.stdout.splitlines() if line]


def registry_crates(lock: str) -> set[tuple[str, str, str]]:
    """The crates of a Cargo.lock that are not the workspace's: name, version and checksum (or the
    commit, for one from git)."""
    return {
        (package["name"], package["version"], package.get("checksum", package["source"]))
        for package in tomllib.loads(lock).get("package", [])
        if "source" in package
    }


def locks_new_crates(base: str, head: str) -> bool:
    """Whether base...head changes a crate from a registry in Cargo.lock: added, removed or at
    another version. A crate of the workspace that depends on one more crate the lock already has
    changes none. True when git cannot tell."""
    locks = []
    try:
        fork = _git("merge-base", base, head).strip()
        for commit in (fork, head):
            locks.append(registry_crates(_git("show", f"{commit}:Cargo.lock")))
    except (subprocess.CalledProcessError, tomllib.TOMLDecodeError):
        return True
    return locks[0] != locks[1]


def _git(*args: str) -> str:
    return subprocess.run(
        ["git", *args], cwd=ROOT, check=True, capture_output=True, text=True
    ).stdout


def plan_run(env: Mapping[str, str], metadata: Mapping[str, Any]) -> Plan:
    """The plan for this run, from its environment."""
    dirs, rdeps = workspace_graph(metadata)
    members = list(dirs)
    event = env.get("EVENT", "")
    if event in ("pull_request", "merge_group"):
        # toJSON of a missing list is `null`; a merge group has no labels, and its base ref is
        # the full `refs/heads/<branch>`. The queue runs the gate on the group: a release pull
        # request ran its packages' check (release-check.yml) before it was queued.
        labels = json.loads(env.get("LABELS", "[]") or "[]") or []
        base_ref = env.get("BASE_REF", "").removeprefix("refs/heads/")
        release = is_release_pr(base_ref, env.get("HEAD_REF", ""), labels)
        base, head = env.get("BASE_SHA", ""), env.get("HEAD_SHA", "")
        paths = changed_paths(base, head)
        if paths is None:
            plan = everything(
                Plan(mode="pr"), members, "git cannot read the change: everything runs"
            )
        else:
            new_crates = "Cargo.lock" in paths and locks_new_crates(base, head)
            plan = plan_for_paths(paths, dirs, rdeps, new_crates=new_crates)
        if release:
            # A release pull request checks everything here; release-check.yml
            # builds and smoke-tests its packages on every OS.
            plan = everything(plan, members, "a release pull request: everything runs")
        return plan
    return everything(Plan(mode="full"), members, f"{event}: everything, Linux")


def all_features(metadata: Mapping[str, Any]) -> str:
    """The test features of the whole workspace (a full run's `features` output)."""
    dirs, _ = workspace_graph(metadata)
    return features(dirs)


def main(argv: list[str]) -> int:
    metadata = cargo_metadata()
    if "--features" in argv:
        line = f"features={all_features(metadata)}"
        print(line)
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as handle:
                handle.write(line + "\n")
        return 0
    plan = plan_run(os.environ, metadata)
    dirs, _ = workspace_graph(metadata)
    outputs = plan.outputs(dirs)
    lines = [f"{key}={value}" for key, value in outputs.items()]
    if "--explain" in argv or not os.environ.get("GITHUB_OUTPUT"):
        print("\n".join(plan.reasons[:200]))
        print("\n".join(lines))
    else:
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as handle:
            handle.write("\n".join(lines) + "\n")
        summary = os.environ.get("GITHUB_STEP_SUMMARY")
        if summary:
            with open(summary, "a", encoding="utf-8") as handle:
                handle.write("### What this run checks\n\n```\n" + "\n".join(lines) + "\n```\n")
                handle.write("\n<details><summary>Why</summary>\n\n```\n")
                handle.write("\n".join(plan.reasons[:500]) + "\n```\n</details>\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
