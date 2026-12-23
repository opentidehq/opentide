"""Every path a scripts/engine/sync_*.py names below the repository root exists (#4637).

Seven scripts still wrote to the folders the engine had in its own repository (`catalogs/`,
`testdata/`), so running one left the real catalogue as it was. The paths are read from the source,
so no script runs and none of their vendor checkouts is needed. A path below a command-line
option (`args.out / "types.toml"`) is not read; the option's default folder is.
"""

from __future__ import annotations

import ast
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = sorted((ROOT / "scripts" / "engine").glob("sync_*.py"))
# How a script spells the repository's root.
ROOTS = ("ROOT", "Path(__file__).resolve().parents[2]")


def path_of(node: ast.expr, names: dict[str, str]) -> str | None:
    """The path of `ROOT / "a" / "b"`, from the root; None for any other expression.

    `names` holds the paths the module's own names stand for (`OUT = ROOT / "a"`).
    """
    if ast.unparse(node) in ROOTS:
        return ""
    if isinstance(node, ast.Name):
        return names.get(node.id)
    if (
        isinstance(node, ast.BinOp)
        and isinstance(node.op, ast.Div)
        and isinstance(node.right, ast.Constant)
        and isinstance(node.right.value, str)
        and (parent := path_of(node.left, names)) is not None
    ):
        return f"{parent}/{node.right.value}".lstrip("/")
    return None


def paths_in(source: str) -> set[str]:
    module = ast.parse(source)
    names: dict[str, str] = {}
    for statement in module.body:
        if (
            isinstance(statement, ast.Assign)
            and isinstance(statement.targets[0], ast.Name)
            and (path := path_of(statement.value, names))
        ):
            names[statement.targets[0].id] = path
    nodes = (node for node in ast.walk(module) if isinstance(node, ast.expr))
    return {path for node in nodes if (path := path_of(node, names))}


@pytest.mark.parametrize("script", SCRIPTS, ids=lambda script: script.stem)
def test_every_path_of_a_sync_script_exists(script: Path) -> None:
    paths = paths_in(script.read_text(encoding="utf-8"))
    assert paths, "the script names no path below the root: teach path_of its spelling"
    assert [path for path in sorted(paths) if not (ROOT / path).exists()] == []


def test_a_folder_that_moved_is_found() -> None:
    assert paths_in('OUT = ROOT / "catalogs" / "tz"') == {"catalogs", "catalogs/tz"}
    assert "catalogs/tz" in paths_in('OUT = ROOT / "catalogs"\nwrite(OUT / "tz")')
    assert not (ROOT / "catalogs").exists()
