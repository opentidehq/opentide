#!/usr/bin/env python3
"""Vendor SentinelOne's public STAR rule bodies for the S1QL external corpus.

Reads a checkout of Sentinel-One/detection-as-code (MIT) at ``COMMIT`` and writes, into
``crates/testdata/conformance/external/s1ql/``:

- ``<rule>.s1ql``: the body of each rule of ``detections/**/*.yaml.example`` whose
  ``queryType`` is ``events`` (its ``s1ql`` member) or ``correlation`` (each
  ``correlationParams.subQueries[].subQuery``; the file is ``<rule>-subquery-<n>.s1ql``),
  unmodified: the YAML string as the rule holds it, one newline after it;
- ``<rule>.broken.s1ql``: the same body with one injected fault (``FAULTS``);
- ``FAULTS.toml``: each twin's fault and the code the engine must report for it;
- ``LICENSE.MIT-SentinelOne-detection-as-code.txt``: the repository's licence, unmodified.

Scheduled rules are not read: their bodies are PowerQuery, not a STAR filter expression.
``SOURCES.md`` is written by hand (it lists each body's source and ``queryLang``).

Usage:
    python -I scripts/engine/sync_s1ql_corpus.py --dac ../sentinel-one/dac [--check]

``--check`` regenerates in memory and exits 1 when a committed file differs.
Needs PyYAML.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "crates" / "testdata" / "conformance" / "external" / "s1ql"
REPOSITORY = "Sentinel-One/detection-as-code"
COMMIT = "f5b1adeae44be4a78df58b80a00641ca8b963ed1"
LICENSE_FILE = "LICENSE.MIT-SentinelOne-detection-as-code.txt"


def replace_once(old: str, new: str) -> Callable[[str], str]:
    """A fault that rewrites one place of the body; the run fails if the place is gone."""

    def apply(body: str) -> str:
        if body.count(old) != 1:
            raise SystemExit(f"fault target {old!r} is not in the body exactly once: {body!r}")
        return body.replace(old, new)

    return apply


def append(text: str) -> Callable[[str], str]:
    return lambda body: body + text


def drop_last(count: int) -> Callable[[str], str]:
    return lambda body: body[:-count]


# One fault per body, keyed by the file's stem. Each is a defect `pq_lint.py --type events`
# or the language's grammar names (specs/languages/s1ql-1.0.md), varied across the set.
FAULTS: dict[str, tuple[str, str, Callable[[str], str]]] = {
    "endpoint-recovery-tampering-subquery-1": (
        "unclosed-string",
        "s1ql_parse_error",
        drop_last(1),
    ),
    "endpoint-recovery-tampering-subquery-2": (
        "unparenthesised-negation",
        "s1ql_unparenthesised_negation",
        replace_once("AND src.process.cmdline contains", "AND NOT src.process.cmdline contains"),
    ),
    "endpoint-recovery-tampering-subquery-3": (
        "backtick",
        "s1ql_backtick",
        replace_once('contains " cl "', "contains ` cl `"),
    ),
    "full-example-correlation-rule-subquery-1": (
        "legacy-operator",
        "s1ql_legacy_operator",
        replace_once('contains "DownloadString"', 'ContainsCIS "DownloadString"'),
    ),
    "full-example-correlation-rule-subquery-2": (
        "pipe",
        "s1ql_pipe_in_rule",
        append(" | limit 10"),
    ),
    "ip-smb-sweep-then-rdp-subquery-1": (
        "not-star",
        "s1ql_not_star",
        append(" AND dst.ip.address != *"),
    ),
    "ip-smb-sweep-then-rdp-subquery-2": (
        "null-comparison",
        "s1ql_null_comparison",
        append(" AND dst.ip.address = null"),
    ),
    "full-example-events-rule": (
        "shortcut-field",
        "s1ql_shortcut_field",
        replace_once("src.process.name =", "#name ="),
    ),
    "temporary-outbound-rdp-watch": (
        "dangling-and",
        "s1ql_parse_error",
        append(" AND"),
    ),
    "adopted-legacy-rule": (
        "anycase-equals",
        "s1ql_anycase_eq",
        replace_once(
            'src.process.name = "powershell.exe"', 'src.process.name =:anycase "powershell.exe"'
        ),
    ),
    "rule1": (
        "unknown-function",
        "s1ql_unknown_function",
        replace_once("src.process.name =", "lowercase(src.process.name) ="),
    ),
    "rule2": (
        "indexed-array",
        "s1ql_indexed_array",
        replace_once('(src.process.name = "psexec.exe"', '(src.process.name[0] = "psexec.exe"'),
    ),
}


def toml_string(value: str) -> str:
    return json.dumps(value, ensure_ascii=False)


def head_commit(source: Path) -> str | None:
    try:
        out = subprocess.run(
            ["git", "-C", str(source), "rev-parse", "HEAD"],
            check=True,
            capture_output=True,
            text=True,
        )
    except (OSError, subprocess.CalledProcessError):
        return None
    return out.stdout.strip()


def read_bodies(dac: Path) -> list[tuple[str, str]]:
    """(file stem, body) of every STAR events and correlation body, in path order."""
    bodies: list[tuple[str, str]] = []
    for path in sorted((dac / "detections").rglob("*.yaml.example")):
        rule = yaml.safe_load(path.read_text(encoding="utf-8"))
        kind = rule.get("queryType")
        stem = path.name.removesuffix(".yaml.example")
        if kind == "events":
            bodies.append((stem, str(rule["s1ql"])))
        elif kind == "correlation":
            subs = rule["correlationParams"]["subQueries"]
            bodies.extend(
                (f"{stem}-subquery-{i}", str(s["subQuery"])) for i, s in enumerate(subs, 1)
            )
    return bodies


def faults_manifest(rows: list[tuple[str, str, str]]) -> str:
    out = [
        "# One entry per body in this directory: the fault injected into its `.broken.s1ql` twin",
        "# and the code the twin must report. The bodies are SentinelOne's, unmodified (MIT, see",
        "# SOURCES.md); the codes are the engine's, named in specs/languages/s1ql-1.0.md.",
        "",
    ]
    for stem, fault, code in rows:
        out += [
            "[[body]]",
            f"file = {toml_string(stem + '.s1ql')}",
            f"fault = {toml_string(fault)}",
            f"code = {toml_string(code)}",
            "",
        ]
    return "\n".join(out).rstrip("\n") + "\n"


def generate(dac: Path) -> dict[Path, str]:
    bodies = read_bodies(dac)
    stems = [stem for stem, _ in bodies]
    if set(stems) != set(FAULTS):
        raise SystemExit(
            f"bodies {sorted(set(stems) ^ set(FAULTS))} differ between the checkout and FAULTS"
        )
    outputs: dict[Path, str] = {}
    manifest: list[tuple[str, str, str]] = []
    for stem, body in bodies:
        fault, code, inject = FAULTS[stem]
        broken = inject(body)
        if broken == body:
            raise SystemExit(f"{stem}: the fault changed nothing")
        outputs[OUT / f"{stem}.s1ql"] = body + "\n"
        outputs[OUT / f"{stem}.broken.s1ql"] = broken + "\n"
        manifest.append((stem, fault, code))
    outputs[OUT / "FAULTS.toml"] = faults_manifest(manifest)
    outputs[OUT / LICENSE_FILE] = (dac / "LICENSE").read_text(encoding="utf-8")
    return outputs


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--dac", type=Path, required=True, help="a detection-as-code checkout")
    ap.add_argument("--check", action="store_true", help="compare with the committed files")
    args = ap.parse_args(argv)
    commit = head_commit(args.dac)
    if commit != COMMIT:
        print(f"{args.dac} is at {commit}, not the pinned {COMMIT}", file=sys.stderr)
        return 2
    outputs = generate(args.dac)
    stale = False
    for path, text in outputs.items():
        if args.check:
            current = path.read_text(encoding="utf-8") if path.exists() else ""
            if current != text:
                print(f"{path.relative_to(ROOT)} is out of date", file=sys.stderr)
                stale = True
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8", newline="\n")
    if not args.check:
        print(f"wrote {len(outputs)} files to {OUT.relative_to(ROOT)}")
    return 1 if stale else 0


if __name__ == "__main__":
    sys.exit(main())
