"""Every path a scripts/engine/sync_*.py names below the repository root exists (#4637).

Seven scripts still wrote to the folders the engine had in its own repository (`catalogs/`,
`testdata/`), so running one left the real catalogue as it was. The paths are read from the source,
so no script runs and none of their vendor checkouts is needed.
"""

from __future__ import annotations

import ast
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = sorted((ROOT / "scripts" / "engine").glob("sync_*.py"))
# How a script spells the repository's root.
ROOTS = ("ROOT", "Path(__file__).resolve().parents[2]")


def path_of(node: ast.expr) -> str | None:
    """The path of `ROOT / "a" / "b"`, from the root; None for any other expression."""
    if ast.unparse(node) in ROOTS:
        return ""
    if (
        isinstance(node, ast.BinOp)
        and isinstance(node.op, ast.Div)
        and isinstance(node.right, ast.Constant)
        and isinstance(node.right.value, str)
        and (parent := path_of(node.left)) is not None
    ):
        return f"{parent}/{node.right.value}".lstrip("/")
    return None


def paths_in(source: str) -> set[str]:
    nodes = (node for node in ast.walk(ast.parse(source)) if isinstance(node, ast.expr))
    return {path for node in nodes if (path := path_of(node))}


@pytest.mark.parametrize("script", SCRIPTS, ids=lambda script: script.stem)
def test_every_path_of_a_sync_script_exists(script: Path) -> None:
    paths = paths_in(script.read_text(encoding="utf-8"))
    assert paths, "the script names no path below the root: teach path_of its spelling"
    assert [path for path in sorted(paths) if not (ROOT / path).exists()] == []


def test_a_folder_that_moved_is_found() -> None:
    assert paths_in('OUT = ROOT / "catalogs" / "tz"') == {"catalogs", "catalogs/tz"}
    assert not (ROOT / "catalogs").exists()
