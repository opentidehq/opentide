"""``scripts/install-gitlab-ci-linters.sh``: the linters install without the release hosts (#2301).

The pinned SHA-256 is of the real release binaries, which a test cannot
reproduce, so the success path puts a stand-in ``shasum`` first on ``PATH``
that reports the pinned hash for any file; the mismatch path uses the real one. The mirror is a
``file://`` folder, so no network is touched.
"""

from __future__ import annotations

import os
import platform
import re
import shutil
import stat
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts" / "install-gitlab-ci-linters.sh"

pytestmark = pytest.mark.skipif(
    sys.platform == "win32" or shutil.which("bash") is None or shutil.which("curl") is None,
    reason="the script is bash and curl, run on Linux and macOS",
)

_ARCH = {"x86_64": "amd64", "aarch64": "arm64", "arm64": "arm64"}.get(platform.machine(), "")
_OS = {"Linux": "linux", "Darwin": "darwin"}.get(platform.system(), "")
ASSETS = (f"glint-v0.5.1-{_OS}-{_ARCH}", f"gitlab-ci-verify_{_OS}-{_ARCH}")


def _pinned() -> tuple[str, str]:
    """The script's pinned SHA-256 of glint and gitlab-ci-verify on this platform."""
    block = re.search(
        rf"{_OS}-{_ARCH}\)\s+glint_sha=\"(\w+)\"\s+verify_sha=\"(\w+)\"",
        SCRIPT.read_text(encoding="utf-8"),
    )
    assert block, "no pinned hashes for this platform"
    return block.group(1), block.group(2)


def _run(dest: Path, mirror: Path | None, *, report_pinned_hash: bool, tmp: Path):
    env = {
        name: value
        for name, value in os.environ.items()
        if name != "OPENTIDE_GITLAB_CI_LINTERS_MIRROR"
    }
    if mirror is not None:
        env["OPENTIDE_GITLAB_CI_LINTERS_MIRROR"] = mirror.as_uri()
    if report_pinned_hash:
        glint, verify = _pinned()
        stand_in = tmp / "bin"
        stand_in.mkdir()
        tool = stand_in / "shasum"
        tool.write_text(
            "#!/bin/sh\n"
            f'case "$3" in *glint*) echo "{glint}  $3";; *) echo "{verify}  $3";; esac\n',
            encoding="utf-8",
        )
        tool.chmod(tool.stat().st_mode | stat.S_IEXEC)
        env["PATH"] = f"{stand_in}{os.pathsep}{env['PATH']}"
    return subprocess.run(
        ["bash", str(SCRIPT), str(dest)],
        env=env,
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )


def _mirror(tmp: Path) -> Path:
    mirror = tmp / "mirror"
    mirror.mkdir()
    for asset in ASSETS:
        (mirror / asset).write_text("#!/bin/sh\n", encoding="utf-8")
    return mirror


@pytest.mark.skipif(not (_OS and _ARCH), reason="no pinned linters for this platform")
class TestMirror:
    def test_installs_from_a_mirror(self, tmp_path: Path) -> None:
        dest = tmp_path / "linters"
        done = _run(dest, _mirror(tmp_path), report_pinned_hash=True, tmp=tmp_path)
        assert done.returncode == 0, done.stderr
        for name in ("glint", "gitlab-ci-verify"):
            assert os.access(dest / name, os.X_OK)
        assert not list(dest.glob("*.partial"))

    def test_a_mirror_that_is_not_the_pinned_binary_fails_and_installs_nothing(
        self, tmp_path: Path
    ) -> None:
        dest = tmp_path / "linters"
        done = _run(dest, _mirror(tmp_path), report_pinned_hash=False, tmp=tmp_path)
        assert done.returncode == 1
        assert "is not the pinned" in done.stderr
        assert list(dest.iterdir()) == []

    def test_an_unreachable_mirror_says_how_to_go_offline(self, tmp_path: Path) -> None:
        dest = tmp_path / "linters"
        empty = tmp_path / "empty"
        empty.mkdir()
        done = _run(dest, empty, report_pinned_hash=False, tmp=tmp_path)
        assert done.returncode == 3
        assert "OPENTIDE_GITLAB_CI_LINTERS_MIRROR" in done.stderr
        assert list(dest.iterdir()) == []

    def test_a_populated_cache_needs_no_download(self, tmp_path: Path) -> None:
        dest = tmp_path / "linters"
        dest.mkdir()
        for name in ("glint", "gitlab-ci-verify"):
            tool = dest / name
            tool.write_text("#!/bin/sh\n", encoding="utf-8")
            tool.chmod(tool.stat().st_mode | stat.S_IEXEC)
        # The mirror is empty: a download would exit 3.
        empty = tmp_path / "empty"
        empty.mkdir()
        done = _run(dest, empty, report_pinned_hash=True, tmp=tmp_path)
        assert done.returncode == 0, done.stderr
