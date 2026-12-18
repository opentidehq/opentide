"""A minimal MCP client over stdio, for the ``mcp`` step (stdlib only).

``opentide mcp start`` speaks newline-delimited JSON-RPC 2.0 on stdin and stdout (docs/mcp/):
nothing else may reach stdout, so a line that is not one JSON object is a defect the step reports.
The client is as small as the step needs: ``initialize``, ``tools/list`` and ``tools/call``.
"""

from __future__ import annotations

import contextlib
import json
import queue
import subprocess
import threading
import time
from typing import Any

PROTOCOL_VERSION = "2025-06-18"


class McpError(RuntimeError):
    """The server did not answer, or answered with a JSON-RPC error."""


class McpClient:
    """One ``opentide mcp start`` process and the requests made to it.

    ``stray`` collects every stdout line that is not a JSON object (the stream must hold nothing
    but JSON-RPC), ``stderr`` the server's log lines.
    """

    def __init__(self, process: subprocess.Popen[bytes], timeout: float = 120.0) -> None:
        self.process = process
        self.timeout = timeout
        self.stray: list[str] = []
        self.stderr: list[str] = []
        self.notifications: list[dict[str, Any]] = []
        self._next_id = 0
        self._answers: queue.Queue[dict[str, Any]] = queue.Queue()
        self._threads = [
            threading.Thread(target=self._read_stdout, daemon=True),
            threading.Thread(target=self._read_stderr, daemon=True),
        ]
        for thread in self._threads:
            thread.start()

    # -- plumbing ------------------------------------------------------------------------------

    def _read_stdout(self) -> None:
        assert self.process.stdout is not None
        for raw in self.process.stdout:
            line = raw.decode("utf-8", "replace").strip()
            if not line:
                continue
            try:
                message = json.loads(line)
            except ValueError:
                self.stray.append(line[:200])
                continue
            if not isinstance(message, dict):
                self.stray.append(line[:200])
            elif "id" in message and ("result" in message or "error" in message):
                self._answers.put(message)
            else:
                self.notifications.append(message)

    def _read_stderr(self) -> None:
        assert self.process.stderr is not None
        for raw in self.process.stderr:
            self.stderr.append(raw.decode("utf-8", "replace").rstrip())

    def _send(self, message: dict[str, Any]) -> None:
        assert self.process.stdin is not None
        self.process.stdin.write((json.dumps(message) + "\n").encode("utf-8"))
        self.process.stdin.flush()

    def request(self, method: str, params: dict[str, Any] | None = None) -> Any:
        """One request; the ``result``. A JSON-RPC ``error`` raises :class:`McpError`."""
        self._next_id += 1
        wanted = self._next_id
        self._send({"jsonrpc": "2.0", "id": wanted, "method": method, "params": params or {}})
        deadline = time.monotonic() + self.timeout
        while True:
            left = deadline - time.monotonic()
            if left <= 0:
                raise McpError(f"{method}: no answer within {self.timeout:.0f}s")
            try:
                answer = self._answers.get(timeout=min(left, 1.0))
            except queue.Empty:
                if self.process.poll() is not None:
                    raise McpError(
                        f"{method}: the server exited ({self.process.returncode})"
                    ) from None
                continue
            if answer.get("id") != wanted:
                continue
            if "error" in answer:
                raise McpError(f"{method}: {answer['error']}")
            return answer["result"]

    # -- the protocol ----------------------------------------------------------------------------

    def initialize(self) -> dict[str, Any]:
        """The handshake: ``initialize`` then ``notifications/initialized``; the server's reply."""
        result = self.request(
            "initialize",
            {
                "protocolVersion": PROTOCOL_VERSION,
                "capabilities": {},
                "clientInfo": {"name": "opentide-platform-e2e", "version": "1"},
            },
        )
        self._send({"jsonrpc": "2.0", "method": "notifications/initialized"})
        return result  # type: ignore[no-any-return]

    def list_tools(self) -> list[dict[str, Any]]:
        """``tools/list``: every tool of the server."""
        return self.request("tools/list")["tools"]  # type: ignore[no-any-return]

    def call(self, name: str, **arguments: Any) -> tuple[dict[str, Any], bool]:
        """``tools/call``: the tool's payload (parsed from its text content) and ``isError``.

        A payload that is not one JSON object is returned as ``{"text": ...}``.
        """
        result = self.request("tools/call", {"name": name, "arguments": arguments})
        return payload_of(result), bool(result.get("isError"))

    def close(self) -> int | None:
        """Close stdin, wait for the server to end (kill it after a few seconds): its exit code."""
        if self.process.stdin is not None:
            with contextlib.suppress(OSError):
                self.process.stdin.close()
        try:
            self.process.wait(timeout=10)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()
        for thread in self._threads:
            thread.join(timeout=2)
        return self.process.returncode


def payload_of(result: dict[str, Any]) -> dict[str, Any]:
    """The JSON object in a ``tools/call`` result: ``structuredContent`` or the text content."""
    structured = result.get("structuredContent")
    if isinstance(structured, dict):
        return structured
    for item in result.get("content", []) or []:
        if isinstance(item, dict) and item.get("type") == "text":
            try:
                parsed = json.loads(item.get("text", ""))
            except ValueError:
                return {"text": item.get("text", "")}
            return parsed if isinstance(parsed, dict) else {"value": parsed}
    return {}
