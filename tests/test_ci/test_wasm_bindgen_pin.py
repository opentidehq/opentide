"""The wasm-bindgen command line CI installs matches the crate in Cargo.lock.

wasm-bindgen refuses a module built by another version of its crate ("a
different bindgen format than this binary"), so the WebAssembly jobs pin the
command line (`wasm-bindgen@X` in ci.yml and release-pipeline.yml) to the
lock's `wasm-bindgen`. A lock refresh moved the crate to 0.2.130 while both
pins said 0.2.128, and the WebAssembly job failed (#3397): this test names the
mismatch where the lock changes.
"""

from __future__ import annotations

import re
import tomllib
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]

#: The workflows that install the wasm-bindgen command line.
WORKFLOWS = (".github/workflows/ci.yml", ".github/workflows/release-pipeline.yml")


def locked_version() -> str:
    """The version of the `wasm-bindgen` crate in the workspace's Cargo.lock."""
    lock = tomllib.loads((ROOT / "Cargo.lock").read_text(encoding="utf-8"))
    versions = {p["version"] for p in lock["package"] if p["name"] == "wasm-bindgen"}
    assert len(versions) == 1, f"Cargo.lock holds wasm-bindgen {sorted(versions)}"
    return versions.pop()


@pytest.mark.parametrize("workflow", WORKFLOWS)
def test_the_wasm_bindgen_pin_is_the_locked_crate(workflow: str) -> None:
    text = (ROOT / workflow).read_text(encoding="utf-8")
    pins = set(re.findall(r"wasm-bindgen@([0-9][0-9.]*)", text))
    assert pins, f"{workflow} installs no wasm-bindgen@<version>"
    assert pins == {locked_version()}, (
        f"{workflow} installs wasm-bindgen {sorted(pins)}, Cargo.lock has "
        f"{locked_version()}: move the pin with the lock"
    )
