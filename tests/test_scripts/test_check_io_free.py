"""``scripts/engine/check-io-free.sh`` on a small tree: what it does not measure fails it."""

from __future__ import annotations

import os
import re
import shutil
import subprocess
from pathlib import Path

import pytest
from tests.gate import require

SCRIPT = Path(__file__).resolve().parents[2] / "scripts" / "engine" / "check-io-free.sh"
IO_CRATES = re.search(r'io_crates="([^"]+)"', SCRIPT.read_text(encoding="utf-8")).group(1).split()


def crate(root: Path, name: str, source: str | None = "pub fn f() {}\n") -> Path:
    """A crate of the tree; without a *source* it has no ``src``."""
    folder = root / "crates" / name
    folder.mkdir(parents=True)
    (folder / "Cargo.toml").write_text("[package]\n", encoding="utf-8")
    if source is not None:
        (folder / "src").mkdir()
        (folder / "src" / "lib.rs").write_text(source, encoding="utf-8")
    return folder


def tree(root: Path) -> Path:
    """The named I/O crates, which read files, and one crate that does not."""
    for name in IO_CRATES:
        crate(root, name, "use std::fs;\n")
    crate(root, "opentide-pure")
    return root


def check(root: Path, **env: str) -> subprocess.CompletedProcess[str]:
    bash = shutil.which("bash")
    require(bool(bash), "bash", jobs=("ci.yml:python",))
    assert bash
    return subprocess.run(
        [bash, SCRIPT.as_posix(), root.as_posix()],
        capture_output=True,
        text=True,
        encoding="utf-8",
        env={**os.environ, **env},
        check=False,
        timeout=60,
    )


def test_a_clean_tree_passes(tmp_path: Path) -> None:
    result = check(tree(tmp_path))
    assert result.returncode == 0, result.stdout + result.stderr


def test_a_new_crate_that_reads_files_fails(tmp_path: Path) -> None:
    crate(tree(tmp_path), "opentide-new", 'fn f() { std::fs::read("a"); }\n')
    result = check(tmp_path)
    assert result.returncode == 1
    assert "std::fs found in opentide-new/src:" in result.stdout


def test_a_crate_without_src_is_not_measured_and_fails(tmp_path: Path) -> None:
    crate(tree(tmp_path), "opentide-moved", None)
    result = check(tmp_path)
    assert result.returncode == 1
    assert "opentide-moved has no src: it was not measured" in result.stdout


def test_a_name_of_no_crate_fails(tmp_path: Path) -> None:
    shutil.rmtree(tree(tmp_path) / "crates" / IO_CRATES[0])
    result = check(tmp_path)
    assert result.returncode == 1
    assert f"names {IO_CRATES[0]}, which has no crates/{IO_CRATES[0]}/src" in result.stdout


def test_a_tree_with_nothing_to_measure_fails(tmp_path: Path) -> None:
    shutil.rmtree(tree(tmp_path) / "crates" / "opentide-pure")
    result = check(tmp_path)
    assert result.returncode == 1
    assert "no crate was measured" in result.stdout


@pytest.mark.skipif(os.name == "nt", reason="the stand-in grep is a shell script")
def test_a_grep_that_fails_is_not_a_clean_crate(tmp_path: Path) -> None:
    stand_in = tmp_path / "bin" / "grep"
    stand_in.parent.mkdir()
    stand_in.write_text("#!/bin/sh\nexit 2\n", encoding="utf-8")
    stand_in.chmod(0o755)
    path = f"{stand_in.parent}{os.pathsep}{os.environ['PATH']}"
    result = check(tree(tmp_path / "tree"), PATH=path)
    assert result.returncode == 1
    assert "grep failed (2) on opentide-pure/src: it was not measured" in result.stdout
