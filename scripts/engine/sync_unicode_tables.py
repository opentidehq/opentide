#!/usr/bin/env python3
"""Generate crates/opentide-unicode/src/tables.rs, Unicode's tables.

The detection MIR takes letter case, letters, digits, white space and word
boundaries from version 17.0.0 of the Unicode Character Database
(specs/mir.md, "Predicates"). Its proofs take these tables as given, so they
are generated, never edited.

Inputs (read as data, never executed):

- ``--ucd DIR``: a folder with the files of ``FILES`` below, from
  https://www.unicode.org/Public/17.0.0/ucd/. Their SHA-256 is checked.

Usage:
    python -I scripts/engine/sync_unicode_tables.py --ucd DIR [--check]

``--check`` exits 1 when the committed file differs. Standard library only.
The files are under the Unicode License v3 (data/catalogs/unicode/LICENSE.txt).
"""

from __future__ import annotations

import argparse
import hashlib
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "crates" / "opentide-unicode" / "src" / "tables.rs"
FILES = {
    "CaseFolding.txt": "ff8d8fefbf123574205085d6714c36149eb946d717a0c585c27f0f4ef58c4183",
    "DerivedCoreProperties.txt": "24c7fed1195c482faaefd5c1e7eb821c5ee1fb6de07ecdbaa64b56a99da22c08",
    "PropList.txt": "130dcddcaadaf071008bdfce1e7743e04fdfbc910886f017d9f9ac931d8c64dd",
    "SpecialCasing.txt": "efc25faf19de21b92c1194c111c932e03d2a5eaf18194e33f1156e96de4c9588",
    "UnicodeData.txt": "2e1efc1dcb59c575eedf5ccae60f95229f706ee6d031835247d843c11d96470c",
    "WordBreakProperty.txt": "72274cac1e6b919507db35655c3e175aa27274668a1ece95c28d2069f2ad9852",
    "emoji-data.txt": "2cb2bb9455cda83e8481541ecf5b6dfda66a3bb89efa3fa7c5297eccf607b72b",
}
BREAKS = {
    "CR": "Cr",
    "LF": "Lf",
    "Newline": "Newline",
    "Extend": "Extend",
    "ZWJ": "Zwj",
    "Regional_Indicator": "RegionalIndicator",
    "Format": "Format",
    "Katakana": "Katakana",
    "Hebrew_Letter": "HebrewLetter",
    "ALetter": "ALetter",
    "Single_Quote": "SingleQuote",
    "Double_Quote": "DoubleQuote",
    "MidNumLet": "MidNumLet",
    "MidLetter": "MidLetter",
    "MidNum": "MidNum",
    "Numeric": "Numeric",
    "ExtendNumLet": "ExtendNumLet",
    "WSegSpace": "WSegSpace",
}


def rows(text: str) -> list[list[str]]:
    """The fields of each line that is no comment."""
    lines = (line.split("#")[0].strip() for line in text.splitlines())
    return [[field.strip() for field in line.split(";")] for line in lines if line]


def span(field: str) -> tuple[int, int]:
    """The first and last code point of ``0041`` or ``0041..005A``."""
    first, _, last = field.partition("..")
    return int(first, 16), int(last or first, 16)


def merged(spans: list[tuple[int, int]]) -> list[tuple[int, int]]:
    """Spans in order, those that touch as one."""
    out: list[tuple[int, int]] = []
    for first, last in sorted(spans):
        if out and first <= out[-1][1]:
            raise SystemExit(f"U+{first:04X} is listed twice")
        if out and first == out[-1][1] + 1:
            out[-1] = (out[-1][0], last)
        else:
            out.append((first, last))
    return out


def with_property(text: str, name: str) -> list[tuple[int, int]]:
    """The spans of a property's characters."""
    found = merged([span(row[0]) for row in rows(text) if row[1] == name])
    if not found:
        raise SystemExit(f"no character has {name}")
    return found


def categories(text: str) -> dict[str, list[tuple[int, int]]]:
    """The spans of each general category of UnicodeData.txt."""
    found: dict[str, list[tuple[int, int]]] = {}
    start = 0
    for row in rows_of_data(text):
        point = int(row[0], 16)
        if row[1].endswith(", First>"):
            start = point
            continue
        first = start if row[1].endswith(", Last>") else point
        found.setdefault(row[2], []).append((first, point))
    return found


def rows_of_data(text: str) -> list[list[str]]:
    """UnicodeData.txt has no comments, and a `#` in a name."""
    return [line.split(";") for line in text.splitlines() if line]


def char(point: int) -> str:
    """A code point as a Rust character."""
    return f"'\\u{{{point:x}}}'"


def static(doc: str, name: str, kind: str, items: list[str]) -> list[str]:
    """A table, as rustfmt lays it out."""
    if len(items) == 1:
        return [f"/// {doc}", f"pub(crate) static {name}: &[{kind}] = &[{items[0]}];", ""]
    head = f"pub(crate) static {name}: &[{kind}] = &["
    return [f"/// {doc}", head, *(f"    {item}," for item in items), "];", ""]


def spans(doc: str, name: str, of: list[tuple[int, int]]) -> list[str]:
    return static(doc, name, "(char, char)", [f"({char(a)}, {char(b)})" for a, b in of])


def singles(doc: str, name: str, of: dict[int, int]) -> list[str]:
    return spans(doc, name, sorted(of.items()))


def several(doc: str, name: str, of: dict[int, str]) -> list[str]:
    texts = {a: "".join(f"\\u{{{int(p, 16):x}}}" for p in b.split()) for a, b in of.items()}
    items = [f'({char(a)}, "{b}")' for a, b in sorted(texts.items())]
    return static(doc, name, "(char, &str)", items)


def render(files: dict[str, str]) -> str:
    """The module."""
    folding = rows(files["CaseFolding.txt"])
    data = rows_of_data(files["UnicodeData.txt"])
    # A row with a condition or a language has a fifth field.
    special = [row for row in rows(files["SpecialCasing.txt"]) if len(row) == 5]
    kinds = categories(files["UnicodeData.txt"])
    breaks: list[tuple[int, int, str]] = []
    for name, word in BREAKS.items():
        breaks += [(a, b, word) for a, b in with_property(files["WordBreakProperty.txt"], name)]
    breaks.sort()
    core = files["DerivedCoreProperties.txt"]
    simple = {int(row[0], 16): int(row[2], 16) for row in folding if row[1] in ("C", "S")}
    # A mapping of SpecialCasing.txt that is the simple one is left out.
    lower = {int(row[0], 16): int(row[13], 16) for row in data if row[13]}
    upper = {int(row[0], 16): int(row[12], 16) for row in data if row[12]}

    def own(column: int, simple_of: dict[int, int]) -> dict[int, str]:
        mapped = {int(row[0], 16): row[column] for row in special}
        return {a: b for a, b in mapped.items() if b != f"{simple_of.get(a, a):04X}"}

    # A surrogate is no character.
    each = {k: merged(v) for k, v in kinds.items() if k != "Cs"}
    category = sorted((a, b, k) for k, of in each.items() for a, b in of)
    letters = merged([s for k, v in kinds.items() if k[0] == "L" for s in v])
    fold_full = {int(row[0], 16): row[2] for row in folding if row[1] == "F"}
    not_simple = "case of `SpecialCasing.txt` that is not the simple one."
    out = [
        "//! Unicode 17.0.0's tables, each in ascending order of its characters.",
        "//!",
        "//! Generated by scripts/engine/sync_unicode_tables.py; do not edit.",
        "//!",
        "//! Verus: out of scope (rule 3): data, trusted as published, tested against `std`",
        "",
        "use opentide_semantics::unicode::WordBreak;",
        "",
        *spans("General category L.", "LETTER", letters),
        *spans("General category Nd.", "DIGIT", merged(kinds["Nd"])),
        *spans("`White_Space`.", "SPACE", with_property(files["PropList.txt"], "White_Space")),
        *spans("`Cased`.", "CASED", with_property(core, "Cased")),
        *spans("`Case_Ignorable`.", "CASE_IGNORABLE", with_property(core, "Case_Ignorable")),
        *spans(
            "`Extended_Pictographic`.",
            "PICTOGRAPHIC",
            with_property(files["emoji-data.txt"], "Extended_Pictographic"),
        ),
        *spans("`Alphabetic`.", "ALPHABETIC", with_property(core, "Alphabetic")),
        *static(
            "`General_Category` by its short name, where it is not `Cn`.",
            "CATEGORY",
            "(char, char, (char, char))",
            [f"({char(a)}, {char(b)}, ('{k[0]}', '{k[1]}'))" for a, b, k in category],
        ),
        *singles("`CaseFolding.txt`, status C and S.", "FOLD", simple),
        *spans(
            "The same, by what each is folded to.",
            "UNFOLD",
            sorted((b, a) for a, b in simple.items()),
        ),
        *several("`CaseFolding.txt`, status F.", "FOLD_FULL", fold_full),
        *singles("`Simple_Lowercase_Mapping`.", "LOWER", lower),
        *several(f"The lower {not_simple}", "LOWER_FULL", own(1, lower)),
        *singles("`Simple_Uppercase_Mapping`.", "UPPER", upper),
        *several(f"The upper {not_simple}", "UPPER_FULL", own(3, upper)),
        *static(
            "`Word_Break`, where it is not `Other`.",
            "WORD_BREAK",
            "(char, char, WordBreak)",
            [f"({char(a)}, {char(b)}, WordBreak::{k})" for a, b, k in breaks],
        ),
    ]
    return "\n".join(out).rstrip() + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    parser.add_argument("--ucd", required=True, type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    files = {}
    for name, digest in FILES.items():
        raw = (args.ucd / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise SystemExit(f"{name} is not that of Unicode 17.0.0")
        files[name] = raw.decode("utf-8")
    rendered = render(files)
    if args.check:
        current = OUT.read_text(encoding="utf-8") if OUT.exists() else ""
        if current != rendered:
            print(f"{OUT.relative_to(ROOT)} is out of date", file=sys.stderr)
            return 1
        return 0
    OUT.write_text(rendered, encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
