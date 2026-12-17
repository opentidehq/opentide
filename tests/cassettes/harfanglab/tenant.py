"""A stand-in HarfangLab EDR tenant for the recorded-HTTP scenarios (UC-4.2, #832).

``cargo xtask cassettes record harfanglab/...`` starts it on a free loopback
port (printed on the first line of stdout) and routes ``hl-tenant.invalid`` to
it. It answers the threat-intelligence and telemetry calls the Python client
makes, with the bodies the Python tests stand in with
(``tests/test_platforms/test_query_runners.py``): Sigma rules (``PUT`` of a
rule it does not hold is a 404, so the client creates it with ``POST``), YARA
files, and a telemetry source's search. ``POST /__stand-in/reset`` forgets every
rule and file, as a fresh start would (the cross-SDK conformance suite resets it
before each SDK's runner). Standard library only; deterministic answers.
"""

from __future__ import annotations

import json
import os
import re
import sys
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Any
from urllib.parse import parse_qsl, urlsplit

SIGMA = "/api/data/threat_intelligence/SigmaRule/"
YARA = "/api/data/threat_intelligence/YaraFile/"
TELEMETRY = "/api/data/telemetry/"
RESET = "/__stand-in/reset"
STATE = "/__stand-in/state"
TAMPER = "/__stand-in/tamper"
#: ``STAND_IN_LIFECYCLE=1``: a Sigma rule created with ``POST`` is held under the ``id`` of its
#: Sigma ``content`` (HarfangLab reads it there), not ``sigma-<count>``, so the ``PUT``, ``GET`` and
#: ``DELETE`` at the rule's uuid find it; the recorded scenarios hold the generated id.
LIFECYCLE = bool(os.environ.get("STAND_IN_LIFECYCLE"))
#: Rules a ``DELETE`` removed: a second ``DELETE`` (or a ``GET``) of one is the vendor's own 404.
#: A delete of an id that was never held keeps the 204 the recorded scenario holds.
DELETED: set[str] = set()
#: Rules a ``GET`` list answers per page (HarfangLab's DRF default ``limit`` is 20).
LIST_LIMIT = 20

SIGMA_RULES: dict[str, dict[str, Any]] = {}
YARA_FILES: dict[str, dict[str, Any]] = {}


class Handler(BaseHTTPRequestHandler):
    """HarfangLab's threat-intelligence and telemetry APIs."""

    server_version = "hl-stand-in"
    sys_version = ""
    protocol_version = "HTTP/1.1"

    def version_string(self) -> str:
        return "hl-stand-in"

    def log_message(self, format: str, *args: Any) -> None:
        return

    def _answer(self, status: int, payload: object | None, *, text: str | None = None) -> None:
        if text is not None:
            body = text.encode()
            kind = "text/html; charset=utf-8"
        else:
            body = b"" if payload is None else json.dumps(payload).encode()
            kind = "application/json"
        self.send_response(status)
        if body:
            self.send_header("Content-Type", kind)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _body(self) -> dict[str, Any]:
        length = int(self.headers.get("Content-Length") or 0)
        data = json.loads(self.rfile.read(length) or b"{}")
        return data if isinstance(data, dict) else {}

    def _authorised(self) -> bool:
        if self.headers.get("Authorization") == f"Token {os.environ['HARFANGLAB_API_TOKEN']}":
            return True
        self._answer(401, {"detail": "Invalid token."})
        return False

    def _refused(self, rule: dict[str, Any]) -> bool:
        name = str(rule.get("name", ""))
        if "Forbidden" in name:
            self._answer(403, {"detail": "You do not have permission to perform this action."})
            return True
        if "Rejected" in name:
            self._answer(400, {"content": ["Invalid rule: detection.condition is missing"]})
            return True
        return False

    def do_PUT(self) -> None:
        if not self._authorised():
            return
        path = urlsplit(self.path).path
        rule = self._body()
        if path.startswith(SIGMA) and path != SIGMA:
            if self._refused(rule):
                return
            rule_id = path[len(SIGMA) :].strip("/")
            if rule_id not in SIGMA_RULES:
                self._answer(404, {"detail": "Not found."})
                return
            SIGMA_RULES[rule_id] = {"id": rule_id, **rule}
            self._answer(
                200, {"id": rule_id, "name": rule.get("name"), "enabled": rule.get("enabled")}
            )
            return
        if path.startswith(YARA) and path != YARA:
            if self._refused(rule):
                return
            rule_id = path[len(YARA) :].strip("/")
            if rule_id not in YARA_FILES:
                self._answer(404, {"detail": "Not found."})
                return
            YARA_FILES[rule_id] = {"id": rule_id, **rule}
            self._answer(200, {"id": rule_id, "name": rule.get("name")})
            return
        self._answer(404, {"detail": "Not found."})

    def do_POST(self) -> None:
        path = urlsplit(self.path).path
        if path == RESET:
            SIGMA_RULES.clear()
            YARA_FILES.clear()
            DELETED.clear()
            self._answer(200, {"reset": True})
            return
        if path == TAMPER:
            # A console edit: ``{"id", "merge": {...}}`` or ``{"id", "delete": true}``.
            change = self._body()
            rule_id = str(change.get("id"))
            store = SIGMA_RULES if rule_id in SIGMA_RULES else YARA_FILES
            if rule_id not in store:
                self._answer(404, {"detail": "no such rule"})
            elif change.get("delete"):
                del store[rule_id]
                DELETED.add(rule_id)
                self._answer(200, {"deleted": rule_id})
            else:
                store[rule_id].update(change.get("merge") or {})
                self._answer(200, store[rule_id])
            return
        if not self._authorised():
            return
        rule = self._body()
        if self._refused(rule):
            return
        if path == SIGMA:
            # A body with its own ``id`` is held under it; one without gets a generated id.
            rule_id = str(rule.get("id") or f"sigma-{len(SIGMA_RULES) + 1}")
            declared = re.search(
                r"^id:\s*['\"]?([^\s'\"]+)", str(rule.get("content", "")), re.MULTILINE
            )
            if LIFECYCLE and not rule.get("id") and declared:
                rule_id = declared.group(1)
            SIGMA_RULES[rule_id] = {"id": rule_id, **rule}
            DELETED.discard(rule_id)
            self._answer(201, {"id": rule_id, "name": rule.get("name")})
            return
        if path == YARA:
            rule_id = str(rule.get("id") or f"yara-{len(YARA_FILES) + 1}")
            YARA_FILES[rule_id] = rule
            DELETED.discard(rule_id)
            self._answer(201, {"id": rule_id, "name": rule.get("name")})
            return
        self._answer(404, {"detail": "Not found."})

    def do_DELETE(self) -> None:
        if not self._authorised():
            return
        path = urlsplit(self.path).path
        for prefix in (SIGMA, YARA):
            if path.startswith(prefix):
                rule_id = path[len(prefix) :].strip("/")
                store = SIGMA_RULES if prefix == SIGMA else YARA_FILES
                if rule_id.endswith("-missing") or rule_id in DELETED:
                    self._answer(404, {"detail": "Not found."})
                else:
                    if store.pop(rule_id, None) is not None:
                        DELETED.add(rule_id)
                    self._answer(204, None)
                return
        self._answer(404, {"detail": "Not found."})

    def _read_rules(self, parts: Any, prefix: str, store: dict[str, dict[str, Any]]) -> None:
        """``GET`` of one rule (``<kind>/<id>/``) or of the list (``limit``, ``offset``)."""
        rule_id = parts.path[len(prefix) :].strip("/")
        if rule_id:
            rule = store.get(rule_id)
            if rule is None:
                self._answer(404, {"detail": "Not found."})
            else:
                self._answer(200, {"id": rule_id, **rule})
            return
        query = dict(parse_qsl(parts.query))
        limit = max(1, int(query.get("limit") or LIST_LIMIT))
        offset = max(0, int(query.get("offset") or 0))
        ids = sorted(store)
        page = ids[offset : offset + limit]
        base = f"{prefix}?limit={limit}&offset="
        self._answer(
            200,
            {
                "count": len(ids),
                "next": base + str(offset + limit) if offset + limit < len(ids) else None,
                "previous": base + str(max(0, offset - limit)) if offset else None,
                "results": [{"id": i, **store[i]} for i in page],
            },
        )

    def do_GET(self) -> None:
        if urlsplit(self.path).path == STATE:
            self._answer(200, {"sigma": SIGMA_RULES, "yara": YARA_FILES})
            return
        if not self._authorised():
            return
        parts = urlsplit(self.path)
        for prefix, store in ((SIGMA, SIGMA_RULES), (YARA, YARA_FILES)):
            if parts.path.startswith(prefix):
                self._read_rules(parts, prefix, store)
                return
        if parts.path.startswith(TELEMETRY):
            params = dict(parse_qsl(parts.query))
            if params.get("process_name") == "gateway.exe":
                self._answer(
                    502,
                    None,
                    text=(
                        "<html><head><title>502 Bad Gateway</title></head><body>nginx</body></html>"
                    ),
                )
                return
            if params.get("process_name") == "broken.exe":
                self._answer(400, {"detail": "Unknown field: process_nam"})
                return
            self._answer(
                200,
                {
                    "count": 5,
                    "next": None,
                    "previous": None,
                    "results": [
                        {
                            "process_name": "cmd.exe",
                            "agent": {"hostname": "ws-01", "agentid": "a1"},
                            "@event_create_date": "2026-10-26T09:00:00.000Z",
                        },
                        {"process_name": "cmd.exe", "agent": {"hostname": "ws-02"}, "pid": 4242},
                    ],
                },
            )
            return
        self._answer(404, {"detail": "Not found."})


def main() -> None:
    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    sys.stdout.write(f"{server.server_address[1]}\n")
    sys.stdout.flush()
    server.serve_forever()


if __name__ == "__main__":
    main()
