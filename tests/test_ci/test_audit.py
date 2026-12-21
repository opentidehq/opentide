"""The scheduled `cargo audit`'s exceptions per lock file (#4160, `scripts/engine/audit.py`).

`xtask/verusdoc/` keeps its own deny.toml (ci.yml's supply-chain job checks its lock with it), so
the daily audit reads that file's exceptions for that lock, and the root's for every other: it
once read the root's for all of them and filed the verusdoc exceptions as new advisories.
"""

from __future__ import annotations

import importlib.util
import subprocess
import sys
from pathlib import Path
from types import ModuleType

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts" / "engine" / "audit.py"


def _audit() -> ModuleType:
    spec = importlib.util.spec_from_file_location("audit", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _ignores(*args: str) -> list[str]:
    out = subprocess.run(
        [sys.executable, str(SCRIPT), "ignores", *args],
        check=True,
        capture_output=True,
        text=True,
    ).stdout.split()
    assert out[::2] == ["--ignore"] * (len(out) // 2)
    return out[1::2]


def test_a_lock_with_its_own_deny_toml_takes_its_exceptions() -> None:
    audit = _audit()
    assert audit.deny_toml_for("xtask/verusdoc/Cargo.lock") == ROOT / "xtask/verusdoc/deny.toml"
    own = audit.ignored_advisories((ROOT / "xtask/verusdoc/deny.toml").read_text(encoding="utf-8"))
    assert {"RUSTSEC-2025-0057", "RUSTSEC-2026-0097"} <= set(own)
    assert _ignores("xtask/verusdoc/Cargo.lock") == own


def test_every_other_lock_takes_the_roots_exceptions() -> None:
    audit = _audit()
    root = audit.ignored_advisories((ROOT / "deny.toml").read_text(encoding="utf-8"))
    for lock in ["Cargo.lock", "scripts/engine/oracles/datadog/Cargo.lock", None]:
        assert audit.deny_toml_for(lock) == ROOT / "deny.toml"
    assert _ignores("Cargo.lock") == root
    assert _ignores() == root


def test_the_workflow_asks_for_each_locks_exceptions() -> None:
    workflow = (ROOT / ".github/workflows/rust-audit.yml").read_text(encoding="utf-8")
    loop = workflow[workflow.index('for lock in "${locks[@]}"; do') :]
    assert 'audit.py ignores "${lock}"' in loop.split("done")[0]
