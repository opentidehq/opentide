"""The table opentide.org/proofs reads, "Field schemas" in ``crates/AGENTS.md``, names real code."""

from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ROW = re.compile(
    r"^\| ([^|]+?) \| `(\w+)` \| `(opentide-\w+)((?:::\w+)*)` \| (.+) \|$", re.MULTILINE
)


def section() -> str:
    guide = (ROOT / "crates" / "AGENTS.md").read_text(encoding="utf-8")
    return guide.split("## Field schemas\n")[1].split("\n## ")[0]


def test_every_row_reads() -> None:
    rows = [line for line in section().splitlines() if line.startswith("| ") and "`" in line]
    assert rows
    assert len(ROW.findall(section())) == len(rows)


def test_the_code_of_every_schema_exists() -> None:
    for name, _, crate, path, _ in ROW.findall(section()):
        source = ROOT / "crates" / crate / "src"
        assert (source / "lib.rs").is_file(), name
        parts = [part for part in path.split("::") if part]
        item = parts.pop() if parts and parts[-1][0].isupper() else None
        file = source.joinpath(*parts).with_suffix(".rs") if parts else source / "lib.rs"
        if not file.is_file():
            file = source.joinpath(*parts, "mod.rs")
        assert file.is_file(), f"{name}: {crate}{path}"
        if item:
            struct = re.compile(rf"^pub struct {item}\b", re.MULTILINE)
            assert struct.search(file.read_text(encoding="utf-8")), f"{name}: {item}"


def test_the_ids_are_unique() -> None:
    ids = [row[1] for row in ROW.findall(section())]
    assert len(ids) == len(set(ids))
