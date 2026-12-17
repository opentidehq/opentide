"""Shared helpers for the stand-in tenants' own tests (stdlib only).

The stand-ins are single-file HTTP servers (``tests/cassettes/<name>/tenant.py``) that
print their port on their first stdout line. This module starts one, speaks plain
HTTP/JSON to it, and drives the real ``opentide`` binary against it from a throwaway
git workspace, so a test can walk a rule through its whole lifecycle.

Running the binary is opt in: set ``OPENTIDE_BIN`` to a built ``opentide`` (for example
``target/debug/opentide-cli``). Without it the CLI classes skip and the stand-in's own
unit tests still run: ``python3 -I -m unittest discover -s tests/cassettes -p 'test_*.py'``.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request
from collections.abc import Iterator
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Any

CASSETTES = Path(__file__).resolve().parent
FIXTURES = CASSETTES.parent / "fixtures"

#: The built ``opentide`` the CLI tests drive; unset means they skip.
OPENTIDE_BIN = os.environ.get("OPENTIDE_BIN") or None

GIT_IDENTITY = ["-c", "user.name=stand-in", "-c", "user.email=stand-in@example.invalid"]


@dataclass
class Reply:
    """One HTTP answer: the status, the decoded JSON body (or None) and the raw text."""

    status: int
    body: Any
    text: str


class StandIn:
    """A running stand-in tenant: its URL and a small JSON-over-HTTP client."""

    def __init__(self, name: str, env: dict[str, str] | None = None) -> None:
        self.name = name
        self.env = env or {}
        self.process: subprocess.Popen[str] | None = None
        self.url = ""

    def __enter__(self) -> StandIn:
        self.process = subprocess.Popen(
            [sys.executable, "-I", str(CASSETTES / self.name / "tenant.py")],
            stdout=subprocess.PIPE,
            text=True,
            env={**os.environ, **self.env},
        )
        assert self.process.stdout is not None
        self.url = f"http://127.0.0.1:{int(self.process.stdout.readline().strip())}"
        return self

    def __exit__(self, *_exc: object) -> None:
        if self.process is not None:
            self.process.kill()
            self.process.wait()
            if self.process.stdout is not None:
                self.process.stdout.close()

    def call(
        self,
        method: str,
        path: str,
        body: Any = None,
        headers: dict[str, str] | None = None,
        raw: bytes | None = None,
    ) -> Reply:
        """Sends one request; an HTTP error status is a Reply, not an exception."""
        data = raw if raw is not None else (None if body is None else json.dumps(body).encode())
        request = urllib.request.Request(
            self.url + path,
            data=data,
            method=method,
            headers={"Content-Type": "application/json", **(headers or {})},
        )
        try:
            with urllib.request.urlopen(request, timeout=30) as response:
                status, text = response.status, response.read().decode()
        except urllib.error.HTTPError as error:
            status, text = error.code, error.read().decode()
        try:
            decoded = json.loads(text) if text else None
        except ValueError:
            decoded = None
        return Reply(status, decoded, text)

    def reset(self) -> None:
        assert self.call("POST", "/__stand-in/reset").status == 200

    def state(self) -> Any:
        reply = self.call("GET", "/__stand-in/state")
        assert reply.status == 200, reply.text
        return reply.body

    def tamper(self, **body: Any) -> Reply:
        return self.call("POST", "/__stand-in/tamper", body)


@dataclass
class Run:
    """One ``opentide --json`` run: exit code, the decoded stdout document and stderr."""

    code: int
    doc: dict[str, Any]
    stdout: str
    stderr: str

    def __str__(self) -> str:
        """A short account for an assertion message (the full JSON can be megabytes)."""
        doc = self.doc
        failed = [
            r for r in doc.get("results", []) if r.get("status") not in ("deployed", "unchanged")
        ]
        bits = {k: doc.get(k) for k in ("status", "message", "failure") if doc.get(k)}
        return (
            f"exit {self.code} {bits} failed={failed[:3]} "
            f"stderr={self.stderr[-300:]!r} head={self.stdout[:200]!r}"
        )

    def summary(self, key: str) -> int:
        return int(self.doc.get("summary", {}).get(key, 0))


class Workspace:
    """A temp git workspace: one platform's TOML pointed at a stand-in, rule files, a CLI runner."""

    def __init__(self, platform: str, toml: str, env: dict[str, str]) -> None:
        self.platform = platform
        self.env = env
        self.root = Path(tempfile.mkdtemp(prefix=f"stand-in-{platform}-"))
        config = self.root / ".opentide" / "configurations" / "platforms"
        config.mkdir(parents=True)
        (config / f"{platform}.toml").write_text(toml)
        (self.root / "objects" / "rules").mkdir(parents=True)
        self.git("init", "-q")
        self.git("add", "-A")
        self.git(*GIT_IDENTITY, "commit", "-q", "--allow-empty", "-m", "config")

    def close(self) -> None:
        shutil.rmtree(self.root, ignore_errors=True)

    def git(self, *args: str) -> None:
        subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True)

    def write_rule(self, name: str, text: str) -> Path:
        path = self.root / "objects" / "rules" / name
        path.write_text(text)
        return path

    def copy_rule(self, source: Path, name: str | None = None) -> Path:
        return self.write_rule(name or source.name, source.read_text())

    def remove_rule(self, name: str) -> None:
        (self.root / "objects" / "rules" / name).unlink()

    def commit(self, message: str = "rules") -> None:
        self.git("add", "-A")
        self.git(*GIT_IDENTITY, "commit", "-q", "--allow-empty", "-m", message)

    def run(self, *args: str, timeout: float = 600) -> Run:
        assert OPENTIDE_BIN is not None
        done = subprocess.run(
            [OPENTIDE_BIN, "--json", *args],
            cwd=self.root,
            env={**os.environ, "NO_COLOR": "1", **self.env},
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        try:
            doc = json.loads(done.stdout)
        except ValueError:
            doc = {}
        return Run(done.returncode, doc if isinstance(doc, dict) else {}, done.stdout, done.stderr)

    def deploy(self, *extra: str, all_rules: bool = True) -> Run:
        """``deploy`` of every rule file (``--all``) or only the files the last commit changed."""
        return self.run(
            "deploy",
            "--platform",
            self.platform,
            *(["--all"] if all_rules else []),
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            *extra,
        )

    def prune(self) -> Run:
        """The run that retires the rules whose file the last commit deleted (a diff)."""
        return self.run("deploy", "--platform", self.platform, "--strategy", "RELEASE", "--prune")

    def drift(self, *extra: str) -> Run:
        return self.run("drift", "--platform", self.platform, *extra)


@contextmanager
def workspace(platform: str, toml: str, env: dict[str, str]) -> Iterator[Workspace]:
    ws = Workspace(platform, toml, env)
    try:
        yield ws
    finally:
        ws.close()


def set_status(text: str, status: str) -> str:
    """The rule file *text* with the ``status:`` of its platform block changed."""
    out, seen, done = [], False, False
    for line in text.splitlines(keepends=True):
        stripped = line.lstrip()
        seen = seen or line.startswith("configurations:")
        if seen and not done and stripped.startswith("status:"):
            line = f"{line[: len(line) - len(stripped)]}status: {status}\n"
            done = True
        out.append(line)
    return "".join(out)


def clone_rule(text: str, index: int, uuid_prefix: str = "00000000-0000-4000-9000-") -> str:
    """A copy of the rule file *text* with its own uuid and name (for bulk runs)."""
    old = re.search(r"uuid: (\S+)", text)
    name = re.search(r"^name: (.*)$", text, re.MULTILINE)
    assert old is not None and name is not None
    value = name.group(1)
    suffix = f" bulk {index:03d}"
    quote = value[-1] if value[-1:] in ("'", '"') else ""
    renamed = value[: len(value) - len(quote)] + suffix + quote
    out = text.replace(old.group(1), f"{uuid_prefix}{index:012d}")
    return re.sub(r"^name: .*$", lambda _: f"name: {renamed}", out, count=1, flags=re.MULTILINE)
