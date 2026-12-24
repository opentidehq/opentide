"""``scripts/offline.py`` never starts its command where a network is reachable."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest

SCRIPT = Path(__file__).parents[2] / "scripts" / "offline.py"
ROUTES = Path("/proc/net/route")


@pytest.mark.skipif(
    not ROUTES.exists() or len(ROUTES.read_text(encoding="ascii").splitlines()) < 2,
    reason="needs a Linux host with a route",
)
def test_it_refuses_to_run_with_a_network(tmp_path: Path) -> None:
    ran = tmp_path / "ran"
    done = subprocess.run(
        [sys.executable, "-I", str(SCRIPT), "touch", str(ran)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert done.returncode == 1
    assert "this process has a network" in done.stderr
    assert not ran.exists()
