"""uv.lock holds no Python package below its security floor.

filelock 4.2.1 fixes GHSA-v4x8-3wr5-3wq8 and sixteen other advisories, and
needs Python 3.11. pre-commit (through virtualenv and python-discovery) is
the only thing that takes filelock, so the dev group installs it on 3.11 and
later only: otherwise uv resolves a Python 3.10 fork that locks filelock
4.1.0. Dependabot reads every version in the lock, forks included.
"""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

if sys.version_info >= (3, 11):
    import tomllib
else:  # pragma: no cover - Python 3.10
    import tomli as tomllib

ROOT = Path(__file__).resolve().parents[2]

#: The first release of each package with its advisories fixed.
FLOORS = {
    "filelock": (4, 2, 1),
}


def _release(version: str) -> tuple[int, ...]:
    return tuple(int(part) for part in version.split(".")[:3])


def _locked() -> dict[str, list[str]]:
    lock = tomllib.loads((ROOT / "uv.lock").read_text(encoding="utf-8"))
    versions: dict[str, list[str]] = {}
    for package in lock["package"]:
        # The project itself (an editable build) has no version in the lock.
        if "version" in package:
            versions.setdefault(package["name"], []).append(package["version"])
    return versions


@pytest.mark.parametrize("name", sorted(FLOORS))
def test_every_locked_version_is_at_or_above_its_security_floor(name: str) -> None:
    locked = _locked()
    assert name in locked, f"{name} is no longer locked: drop its floor"
    below = [v for v in locked[name] if _release(v) < FLOORS[name]]
    assert not below, f"uv.lock holds {name} {below}, below {'.'.join(map(str, FLOORS[name]))}"
