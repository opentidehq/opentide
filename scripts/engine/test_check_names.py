"""Tests for the lineage guard of scripts/engine/check-names.sh (#2197): a
comment in a crate's or xtask's sources that cites the retired Python CLI as
the reason for a behaviour fails, except in the files LINEAGE_PENDING lists,
and a listed file that no longer matches must come off the list.

    python3 -m unittest discover -s scripts/engine -p 'test_check_names.py'
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "check-names.sh"
GIT_ENV = {
    "GIT_CONFIG_GLOBAL": os.devnull,
    "GIT_CONFIG_SYSTEM": os.devnull,
    "GIT_AUTHOR_NAME": "t",
    "GIT_AUTHOR_EMAIL": "t@example.invalid",
    "GIT_COMMITTER_NAME": "t",
    "GIT_COMMITTER_EMAIL": "t@example.invalid",
}


# The script's list is empty once every crate is swept; the mechanism is tested
# on a copy of the script that lists this file.
PENDING = "crates/pending/src/lib.rs"


def with_pending(files: list[str]) -> str:
    """The script with LINEAGE_PENDING set to `files`."""
    text = SCRIPT.read_text(encoding="utf-8")
    listed = "".join(f"\n  {name}" for name in files)
    body = f"LINEAGE_PENDING=({listed}\n)" if files else "LINEAGE_PENDING=()"
    text, count = re.subn(r"LINEAGE_PENDING=\((?:[^)]*)\)", body, text, count=1)
    assert count == 1, "LINEAGE_PENDING not found"
    return text


class LineageGuardTest(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.root)
        (self.root / "scripts/engine").mkdir(parents=True)
        self.install([PENDING])
        subprocess.run(
            ["git", "init", "-q", str(self.root)],
            check=True,
            env={**os.environ, **GIT_ENV},
        )
        # What the script also reads, and every pending file as it stands.
        (self.root / "xtask").mkdir()
        self.write("crates/AGENTS.md", "")
        self.write(PENDING, "// as the Python does\n")

    def install(self, pending_files: list[str]) -> None:
        """Put the script in the scratch repository with its pending list."""
        (self.root / "scripts/engine/check-names.sh").write_text(
            with_pending(pending_files), encoding="utf-8"
        )

    def write(self, relative: str, text: str) -> None:
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def run_check(self) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            ["bash", str(self.root / "scripts/engine/check-names.sh")],
            capture_output=True,
            text=True,
            check=False,
        )

    def test_clean_sources_pass(self) -> None:
        self.write("crates/a/src/lib.rs", "//! States its own contract.\n")
        result = self.run_check()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("names ok", result.stdout)

    def test_new_lineage_phrases_fail(self) -> None:
        for phrase in (
            "// as the Python does",
            "// [Errno 2] No such file",
            "// raised as requests.HTTPError",
            "// match Python.",
            "// Python's `int()` takes it",
            "// the frozen Python models",
            "//! ported from the Python package's `sync_upstream`",
            "// The Python check read the docstrings",
            "// copied from Python",
        ):
            with self.subTest(phrase=phrase):
                self.write("crates/a/src/lib.rs", f"{phrase}\nfn f() {{}}\n")
                result = self.run_check()
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn("crates/a/src/lib.rs:1:", result.stdout)

    def test_the_oracle_and_py_files_still_fail(self) -> None:
        for phrase in ("// the oracle's wording", "// see `helper.py`"):
            with self.subTest(phrase=phrase):
                self.write("crates/a/src/lib.rs", f"{phrase}\n")
                self.assertEqual(self.run_check().returncode, 1)

    def test_a_guides_relative_link_is_read_from_the_root(self) -> None:
        self.write("crates/a/AGENTS.md", "The [plan](../../scripts/ci/plan.py).\n")
        result = self.run_check()
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("crates/a/AGENTS.md:1:../../scripts/ci/plan.py", result.stdout)
        self.write("scripts/ci/plan.py", "")
        subprocess.run(["git", "-C", str(self.root), "add", "scripts/ci/plan.py"], check=True)
        result = self.run_check()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_true_statements_about_python_pass(self) -> None:
        self.write(
            "crates/a/src/python.rs",
            "//! The Tide models as Python classes: a frozen `#[pyclass]`.\n"
            "//! A plugin's Python model is loaded by the host.\n",
        )
        result = self.run_check()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_only_sources_are_scanned(self) -> None:
        self.write("crates/a/tests/it.rs", "// match Python.\n")
        self.assertEqual(self.run_check().returncode, 0)

    def test_xtask_sources_are_scanned(self) -> None:
        self.write("xtask/src/vocab.rs", "//! ported from the Python package.\n")
        result = self.run_check()
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("xtask/src/vocab.rs:1:", result.stdout)

    def test_xtask_live_python_baseline_is_not_scanned(self) -> None:
        # The benchmarks hold the recorded medians of a pinned Python CLI release.
        phrase = "/// The baseline: the Python CLI at the frozen tag.\n"
        self.write("xtask/src/bench/mod.rs", phrase)
        result = self.run_check()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.write("xtask/src/corpus/cli.rs", phrase)
        result = self.run_check()
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("xtask/src/corpus/cli.rs:1:", result.stdout)

    def test_a_word_ending_in_ported_passes(self) -> None:
        self.write(
            "crates/a/src/lib.rs",
            '#![expect(missing_docs, reason = "imported from language-server")]\n',
        )
        result = self.run_check()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_pending_file_may_keep_its_phrase_until_swept(self) -> None:
        result = self.run_check()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_swept_pending_file_must_leave_the_list(self) -> None:
        self.write(PENDING, "// States the behaviour.\n")
        result = self.run_check()
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"{PENDING}: no longer cites", result.stdout)

    def test_an_empty_list_passes_clean_sources_and_still_fails_a_hit(self) -> None:
        # The list is empty once every crate is swept: it must still work
        # under `set -u` (an empty array is unbound before bash 4.4).
        self.install([])
        self.write(PENDING, "//! States its own contract.\n")
        result = self.run_check()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("names ok", result.stdout)
        self.write(PENDING, "// as the Python does\n")
        result = self.run_check()
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"{PENDING}:1:", result.stdout)

    def test_the_scripts_own_list_is_empty(self) -> None:
        self.assertIn("LINEAGE_PENDING=()", SCRIPT.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
