"""The changelog fragments waiting for the next release are well formed (#2028).

``changelog.d/`` and ``crates/changelog.d/`` hold one file per change;
``scripts/build/changelog.py`` folds them into ``## [Unreleased]`` in the release's notes PR.
A pull request that only adds a fragment runs this test (the docs job: no wheel); the unit
tests of the fold are ``tests/test_scripts/test_changelog.py``.
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def test_every_changelog_fragment_is_well_formed() -> None:
    spec = importlib.util.spec_from_file_location(
        "changelog_fragments", ROOT / "scripts" / "build" / "changelog.py"
    )
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    problems = module.problems(ROOT)
    assert not problems, "\n".join(problems)


def test_the_fragment_folders_explain_themselves() -> None:
    for folder in ("changelog.d", "crates/changelog.d"):
        readme = ROOT / folder / "README.md"
        assert readme.is_file(), f"{folder}/README.md: how to write a fragment"
