#!/usr/bin/env python3
"""Sigma oracle: the engine against pySigma 2.5.x, file by file.

pySigma (LGPL-2.1) is the conformance reference of the Sigma language
(opentidehq/specifications `specs/languages/sigma-1.0.md`, "The pySigma oracle").
It is installed in CI only (``oracle.yml``) and never ships: ``license-scan.sh``
fails a release artifact that holds it. The check:

    pySigma loads a file  <=>  the engine reports no error on it

on every rule of SigmaHQ/sigma (``rules*/``, at the commit pinned below) and on
every file of ``crates/testdata/conformance/sigma/`` (the specification's valid and
invalid fixtures, each named ``<name>.<dialect>[.warning].sigma``).

*pySigma loads a file* means ``SigmaCollection.from_yaml(text, collect_errors=True)``
reports no error, on the collection or on a rule, and every condition of every
detection parses against its identifiers (``SigmaCondition.parsed``, which pySigma
runs when a backend converts the rule: an unknown identifier, a pipe aggregation
and a selector that matches nothing are refused there). A YAML syntax error or any
other exception is a refusal too.

*The engine reports an error* means ``opentide-lsp analyze --language sigma`` prints
a diagnostic of severity ``error``, with ``--platform harfanglab`` for a fixture whose
name ends ``.harfanglab.sigma`` (any other file is read under the standard dialect).

A disagreement fails unless a ``[[sigma]]`` entry of
``crates/testdata/oracles/exceptions.toml`` lists its path, and a listed path that
agrees now fails too. An entry has an ``id``, a ``reason``, ``paths``, and ``check``:

- ``engine_stricter``: the engine reports an error and pySigma loads the file. The entry
  also lists ``error_codes``: every error code the engine reports on those files is one
  of them, so a new error on a listed file is not hidden.
- ``pysigma_stricter``: pySigma refuses the file and the engine reports no error
  (a warning, or nothing).

Paths are repository-relative for a fixture, ``sigmahq:<path under the checkout>`` for a
SigmaHQ rule.

Usage:
    python3 scripts/engine/oracles/sigma/oracle.py --sigma <SigmaHQ/sigma checkout> \\
        [--binary target/debug/opentide-lsp] [--report report.json]
    python3 scripts/engine/oracles/sigma/oracle.py --fixtures-only   # no checkout
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import pathlib
import subprocess
import sys
import tomllib
from importlib.metadata import version

ROOT = pathlib.Path(__file__).resolve().parents[4]

sys.path.insert(0, str(ROOT / "scripts/ci"))
from compared import compared  # noqa: E402

EXCEPTIONS = ROOT / "crates/testdata/oracles/exceptions.toml"
FIXTURES = ROOT / "crates/testdata/conformance/sigma"
#: The pySigma series the oracle is calibrated on (the specification names 2.5.0).
PYSIGMA_SERIES = "2.5."
#: SigmaHQ/sigma, the commit whose rules the specification's counts are of.
SIGMAHQ_COMMIT = "5ba74f214919cf937f1f1c37ea0044940913eca0"
CHECKS = ("engine_stricter", "pysigma_stricter")


def check_pins(sigma: pathlib.Path | None) -> None:
    found = version("pysigma")
    if not found.startswith(PYSIGMA_SERIES):
        sys.exit(f"pySigma {found} installed; the oracle is calibrated on {PYSIGMA_SERIES}x")
    if sigma is not None and (sigma / ".git").exists():
        head = subprocess.run(
            ["git", "-C", str(sigma), "rev-parse", "HEAD"],
            capture_output=True,
            text=True,
            check=True,
        ).stdout.strip()
        if head != SIGMAHQ_COMMIT:
            sys.exit(f"the SigmaHQ checkout is at {head}; the oracle pins {SIGMAHQ_COMMIT}")


def ledger() -> dict[str, dict]:
    """Path → its `[[sigma]]` entry."""
    out: dict[str, dict] = {}
    for entry in tomllib.loads(EXCEPTIONS.read_text()).get("sigma", []):
        if not entry.get("id") or not entry.get("reason") or entry.get("check") not in CHECKS:
            sys.exit(
                f"[[sigma]] {entry.get('id')}: needs an id, a reason and check = "
                + " or ".join(CHECKS)
            )
        if entry["check"] == "engine_stricter" and not entry.get("error_codes"):
            sys.exit(f"[[sigma]] {entry['id']}: engine_stricter lists the engine's error_codes")
        for path in entry.get("paths", []):
            out[path] = entry
    return out


def files(sigma: pathlib.Path | None) -> list[tuple[str, pathlib.Path]]:
    """(oracle path, file): the fixtures, then SigmaHQ's `rules*/` in path order."""
    out = [
        (p.relative_to(ROOT).as_posix(), p)
        for sub in ("valid", "invalid")
        for p in sorted((FIXTURES / sub).glob("*.sigma"))
    ]
    if sigma is not None:
        rules = sorted(p for d in sigma.glob("rules*") if d.is_dir() for p in d.rglob("*.yml"))
        out += [(f"sigmahq:{p.relative_to(sigma).as_posix()}", p) for p in rules]
    return out


def dialect(path: pathlib.Path) -> str | None:
    """The platform a fixture is read under: `<name>.<dialect>[.warning].sigma`."""
    parts = path.name.split(".")
    return "harfanglab" if path.suffix == ".sigma" and "harfanglab" in parts[1:-1] else None


def pysigma_errors(text: str) -> list[str]:
    """Why pySigma refuses `text`, as exception class names; empty when it loads."""
    from sigma.collection import SigmaCollection  # LGPL-2.1: CI only, never shipped

    try:
        collection = SigmaCollection.from_yaml(text, collect_errors=True)
        errors = list(collection.errors)
        for rule in collection.rules:
            errors.extend(getattr(rule, "errors", []))
            detection = getattr(rule, "detection", None)
            if detection is not None and not getattr(rule, "errors", []):
                # The conditions parse when a backend converts the rule, not at load.
                for condition in detection.parsed_condition:
                    condition.parsed  # noqa: B018 -- the access parses and raises
    except Exception as error:  # any refusal is the verdict
        return [type(error).__name__]
    return [type(error).__name__ for error in errors]


def engine(binary: pathlib.Path, path: pathlib.Path) -> tuple[bool, set[str], set[str]]:
    """Whether the engine reports an error, its error codes, and every code."""
    command = [str(binary), "analyze", "--language", "sigma"]
    if (platform := dialect(path)) is not None:
        command += ["--platform", platform]
    done = subprocess.run([*command, str(path)], capture_output=True, text=True, check=False)
    if done.returncode != 0:
        sys.exit(f"{path}: opentide-lsp exited {done.returncode}: {done.stderr.strip()}")
    found = json.loads(done.stdout or "[]")
    errors = {d["code"] for d in found if d["severity"] == "error"}
    return bool(errors), errors, {d["code"] for d in found}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sigma", type=pathlib.Path, help="a SigmaHQ/sigma checkout")
    ap.add_argument("--fixtures-only", action="store_true", help="the fixtures, no checkout")
    ap.add_argument("--binary", type=pathlib.Path, default=ROOT / "target/debug/opentide-lsp")
    ap.add_argument("--report", type=pathlib.Path)
    args = ap.parse_args()
    if args.sigma is None and not args.fixtures_only:
        if os.environ.get("OPENTIDE_ORACLE_REQUIRED"):
            sys.exit("pass --sigma <a SigmaHQ/sigma checkout> (or --fixtures-only)")
        print("sigma: no --sigma checkout, the fixtures alone")
    check_pins(args.sigma)
    known = ledger()
    todo = files(args.sigma)
    if not todo:
        sys.exit("no Sigma file found")

    def verdicts(item: tuple[str, pathlib.Path]):
        name, path = item
        text = path.read_text(encoding="utf-8", errors="surrogateescape")
        return name, pysigma_errors(text), engine(args.binary, path)

    failures: list[str] = []
    report: dict[str, dict] = {}
    agree = listed = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=os.cpu_count() or 2) as pool:
        results = list(pool.map(verdicts, todo))
    for name, theirs, (error, codes, every) in results:
        kind = None
        if error and not theirs:
            kind = "engine_stricter"
        elif theirs and not error:
            kind = "pysigma_stricter"
        entry = known.get(name)
        report[name] = {
            "pysigma": theirs,
            "engine_error": error,
            "engine_error_codes": sorted(codes),
            "engine_codes": sorted(every),
            "disagreement": kind,
        }
        said = f"pySigma {'refuses ' + str(sorted(set(theirs))) if theirs else 'loads'}, "
        said += f"engine {'error ' + str(sorted(codes)) if error else 'no error'}"
        if kind and not (entry and entry["check"] == kind):
            failures.append(f"{name}: {said}")
        elif kind:
            listed += 1
            extra = codes - set(entry.get("error_codes", codes))
            if extra:
                failures.append(
                    f"{name}: [[sigma]] {entry['id']} lists {entry['error_codes']}, "
                    f"the engine also reports {sorted(extra)}"
                )
        else:
            agree += 1
        if entry and not kind:
            failures.append(f"{name}: listed by [[sigma]] {entry['id']} but agrees now; delete it")
    for path, entry in known.items():
        if path not in report:
            failures.append(f"{path}: listed by [[sigma]] {entry['id']} but no such file")
    if args.report:
        args.report.write_text(json.dumps(report, indent=1) + "\n")
    rules = sum(1 for name in report if name.startswith("sigmahq:"))
    print(
        f"sigma: pySigma {version('pysigma')}; {len(report)} files ({rules} SigmaHQ rules, "
        f"{len(report) - rules} fixtures): {agree} agree, {listed} listed, "
        f"{len(failures)} failure(s)"
    )
    for failure in failures:
        print(f"  {failure}")
    if args.sigma is not None:
        compared("oracle.sigma.sigmahq", rules)
    compared("oracle.sigma.fixtures", len(report) - rules)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
