"""``scripts/install-gitlab-ci-linters.sh``: the linters install without the release hosts (#2301).

The pinned SHA-256 is of the real release binaries, which a test cannot
reproduce, so the success path puts a stand-in ``shasum`` first on ``PATH``
that reports the pinned hash for any file; the mismatch path uses the real one. The mirror is a
``file://`` folder, so no network is touched.
"""

from __future__ import annotations

import http.server
import os
import platform
import re
import shutil
import stat
import subprocess
import sys
import threading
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


def _run(dest: Path, mirror: Path | str | None, *, report_pinned_hash: bool, tmp: Path):
    env = {
        name: value
        for name, value in os.environ.items()
        if name != "OPENTIDE_GITLAB_CI_LINTERS_MIRROR"
    }
    if mirror is not None:
        env["OPENTIDE_GITLAB_CI_LINTERS_MIRROR"] = (
            mirror if isinstance(mirror, str) else mirror.as_uri()
        )
    env["NO_PROXY"] = "127.0.0.1"
    env["no_proxy"] = "127.0.0.1"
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


class _Wrong(http.server.BaseHTTPRequestHandler):
    """Answers every request with bytes that are not the pinned binary."""

    def do_GET(self) -> None:
        self.send_response(200)
        self.send_header("Content-Length", "3")
        self.end_headers()
        self.wfile.write(b"bad")

    def log_message(self, *args: object) -> None:
        pass


@pytest.mark.skipif(not (_OS and _ARCH), reason="no pinned linters for this platform")
class TestMirrorUrlIsRedacted:
    """A token in the mirror URL (userinfo or query) is in no message (#2301)."""

    SECRETS = ("s3cret", "tok123")

    def _assert_redacted(self, stderr: str, host: str) -> None:
        for secret in self.SECRETS:
            assert secret not in stderr, stderr
        assert host in stderr, stderr

    def test_a_fetch_that_fails(self, tmp_path: Path) -> None:
        # Port 1: nothing listens, so the connection is refused at once.
        mirror = "http://user:s3cret@127.0.0.1:1/dir?token=tok123"
        done = _run(tmp_path / "linters", mirror, report_pinned_hash=False, tmp=tmp_path)
        assert done.returncode == 3
        self._assert_redacted(done.stderr, "http://127.0.0.1:1/dir")

    def test_a_password_with_an_unencoded_at_sign_is_dropped_whole(self, tmp_path: Path) -> None:
        # The userinfo ends at the last `@` before the path: `tail9` is part of
        # the password, and must not be left in front of the host.
        mirror = "http://user:pre@tail9@127.0.0.1:1/dir"
        done = _run(tmp_path / "linters", mirror, report_pinned_hash=False, tmp=tmp_path)
        assert done.returncode == 3
        assert "tail9" not in done.stderr, done.stderr
        assert "pre@" not in done.stderr, done.stderr
        assert "http://127.0.0.1:1/dir" in done.stderr, done.stderr

    def test_a_download_that_is_not_the_pinned_binary(self, tmp_path: Path) -> None:
        server = http.server.HTTPServer(("127.0.0.1", 0), _Wrong)
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            mirror = f"http://user:s3cret@127.0.0.1:{server.server_port}/dir#tok123"
            done = _run(tmp_path / "linters", mirror, report_pinned_hash=False, tmp=tmp_path)
        finally:
            server.shutdown()
        assert done.returncode == 1
        assert "is not the pinned" in done.stderr
        self._assert_redacted(done.stderr, f"http://127.0.0.1:{server.server_port}/dir")
