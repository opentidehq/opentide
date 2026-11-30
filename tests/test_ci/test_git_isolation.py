"""The suite's test folders keep git off any checkout around them (tests/conftest.py).

With ``TMPDIR`` or ``--basetemp`` inside a checkout, a test folder with no
repository of its own used to find that checkout: ``opentide setup hooks``
then installed a hook into the ``.git/hooks`` every worktree of the clone
shares. The autouse fixture sets ``GIT_CEILING_DIRECTORIES`` at the temporary
folders; these tests hold it, the second with the suite's folders really
inside a checkout.
"""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
_GIT_ENV = {
    "GIT_CONFIG_NOSYSTEM": "1",
    "GIT_CONFIG_GLOBAL": os.devnull,
}


def test_git_finds_no_repository_above_a_test_folder(tmp_path: Path) -> None:
    """From a test's own folder git finds no repository: none is above the ceiling."""
    found = subprocess.run(
        ["git", "rev-parse", "--show-toplevel"],
        cwd=tmp_path,
        env={**os.environ, **_GIT_ENV},
        capture_output=True,
        text=True,
        check=False,
    )
    assert found.returncode != 0, found.stdout


def test_test_folders_inside_a_checkout_do_not_reach_it(tmp_path: Path) -> None:
    """The test above, run with the suite's folders inside a checkout, still passes."""
    outer = tmp_path / "outer"
    (outer / "tmp-env").mkdir(parents=True)
    subprocess.run(
        ["git", "init", "-q", str(outer)],
        env={**os.environ, **_GIT_ENV},
        check=True,
    )
    ran = subprocess.run(
        [
            sys.executable,
            "-m",
            "pytest",
            f"{Path(__file__)}::test_git_finds_no_repository_above_a_test_folder",
            f"--basetemp={outer / 'tmp'}",
            "--no-cov",
            "-p",
            "no:cacheprovider",
            "-q",
        ],
        cwd=ROOT,
        env={**os.environ, "TMPDIR": str(outer / "tmp-env")},
        capture_output=True,
        text=True,
        check=False,
    )
    assert ran.returncode == 0, ran.stdout + ran.stderr
