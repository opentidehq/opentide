"""A stand-in CrowdStrike Falcon tenant for the recorded-HTTP scenarios (UC-4.2, #832).

``cargo xtask cassettes record crowdstrike/...`` starts it on a free loopback
port (printed on the first line of stdout) and routes the EU-1 cloud,
``api.eu-1.crowdstrike.com``, to it. It answers as Falcon answers the calls
the Python client makes, with the bodies the Python tests stand in with
(``tests/test_platforms/test_query_runners.py``,
``tests/test_platforms/test_crowdstrike_client.py``): the OAuth2 token, the
correlation rules API (its read of a rule by id, the one a deploy makes before
it updates a rule) and the Next-Gen SIEM query jobs. Standard library only;
deterministic answers.
"""

from __future__ import annotations

import copy
import json
import os
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Any
from urllib.parse import parse_qs, urlsplit

RULES_PATH = "/correlation-rules/entities/rules/v1"
JOBS_PREFIX = "/humio/api/v1/repositories/"
META = {"query_time": 0.012, "trace_id": "00000000-0000-4000-8000-0000000000aa"}

RULE_IDS_PATH = "/correlation-rules/queries/rules/v1"
STATS_PATH = "/__stand-in/stats"
RESET_PATH = "/__stand-in/reset"

STATE: dict[str, Any] = {"rules": 0, "jobs": 0, "polls": {}, "writes": 0}
#: The rules created and not deleted, by id (the one the create answers with).
HELD: dict[str, dict[str, Any]] = {}
#: The ids of rules that were created and then deleted.
GONE: set[str] = set()
LOCK = threading.RLock()
#: What the stand-in received, for ``GET /__stand-in/requests``.
LOG: list[dict[str, Any]] = []


def _now() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def _merge(held: dict[str, Any], sent: dict[str, Any]) -> None:
    """A ``PATCH``: members sent replace those held, objects merge, nothing is cleared."""
    for key, value in sent.items():
        if isinstance(value, dict) and isinstance(held.get(key), dict):
            _merge(held[key], value)
        elif value is not None:
            held[key] = copy.deepcopy(value)


def _read(remote: str) -> dict[str, Any]:
    """A held rule as a read answers it: its version's ``id`` and its ``rule_id``."""
    rule = HELD[remote]
    return {
        **copy.deepcopy(rule),
        "id": f"version-of-{remote}-{rule['version']}",
        "rule_id": remote,
    }


def _token() -> str:
    return f"at-{os.environ['CROWDSTRIKE_CLIENT_SECRET']}"


class Handler(BaseHTTPRequestHandler):
    """Falcon's OAuth2, correlation rules and query jobs APIs."""

    server_version = "falcon-stand-in"
    sys_version = ""
    protocol_version = "HTTP/1.1"

    def version_string(self) -> str:
        return "falcon-stand-in"

    def log_message(self, format: str, *args: Any) -> None:
        return

    def _answer(self, status: int, payload: object | None) -> None:
        body = b"" if payload is None else json.dumps(payload).encode()
        self.send_response(status)
        if payload is not None:
            self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _body(self) -> bytes:
        length = int(self.headers.get("Content-Length") or 0)
        raw = self.rfile.read(length)
        if len(LOG) < 20000:
            LOG.append(
                {"method": self.command, "path": self.path, "body": raw.decode("utf-8", "replace")}
            )
        return raw

    def _authorised(self) -> bool:
        if self.command in ("GET", "DELETE") and len(LOG) < 20000:
            LOG.append({"method": self.command, "path": self.path, "body": None})
        if self.headers.get("Authorization") == f"Bearer {_token()}":
            return True
        self._answer(
            401,
            {
                "meta": META,
                "errors": [{"code": 401, "message": "access denied, invalid bearer token"}],
            },
        )
        return False

    def do_POST(self) -> None:
        parts = urlsplit(self.path)
        raw = self._body()
        if parts.path == RESET_PATH:
            with LOCK:
                HELD.clear()
                GONE.clear()
                LOG.clear()
                STATE.update({"rules": 0, "jobs": 0, "polls": {}, "writes": 0})
            self._answer(200, {"reset": True})
            return
        if parts.path == "/oauth2/token":
            form = parse_qs(raw.decode())
            if form.get("client_secret") != [os.environ["CROWDSTRIKE_CLIENT_SECRET"]]:
                self._answer(
                    401, {"meta": META, "errors": [{"code": 401, "message": "access denied"}]}
                )
                return
            self._answer(
                201, {"access_token": _token(), "token_type": "bearer", "expires_in": 1799}
            )
            return
        if not self._authorised():
            return
        if parts.path == RULES_PATH:
            rule = json.loads(raw)
            if "Rejected" in rule.get("name", ""):
                self._answer(
                    400,
                    {
                        "meta": META,
                        "resources": [],
                        "errors": [{"code": 400, "message": "search.filter: invalid query"}],
                    },
                )
                return
            with LOCK:
                STATE["rules"] += 1
                STATE["writes"] += 1
                remote = f"cs-rule-{STATE['rules']}"
                held = copy.deepcopy(rule)
                operation = held.setdefault("operation", {})
                # Falcon requires a rule to start: a create that sends no
                # start gets one (#3580).
                operation.setdefault("start_on", _now())
                held.update(
                    {
                        "rule_id": remote,
                        "created_on": _now(),
                        "last_updated_on": _now(),
                        "version": 1,
                    }
                )
                HELD[remote] = held
            self._answer(
                200,
                {
                    "meta": META,
                    "resources": [
                        {"id": remote, "name": rule.get("name"), "status": rule.get("status")}
                    ],
                    "errors": [],
                },
            )
            return
        if parts.path.startswith(JOBS_PREFIX) and parts.path.endswith("/queryjobs"):
            repository = parts.path[len(JOBS_PREFIX) : -len("/queryjobs")]
            if repository == "forbidden_view":
                self._answer(
                    403,
                    {
                        "meta": META,
                        "errors": [{"code": 403, "message": "access denied, authorization failed"}],
                    },
                )
                return
            STATE["jobs"] += 1
            job = f"{repository}-job-{STATE['jobs']}"
            STATE["polls"][job] = 0
            STATE.setdefault("queries", {})[job] = json.loads(raw or b"{}")
            self._answer(200, {"id": job, "hashedQueryOnView": "f00d"})
            return
        self._answer(404, {"meta": META, "errors": [{"code": 404, "message": "not found"}]})

    def do_PATCH(self) -> None:
        parts = urlsplit(self.path)
        raw = self._body()
        if not self._authorised():
            return
        if parts.path == RULES_PATH:
            rules = json.loads(raw)
            if any("Rejected" in rule.get("name", "") for rule in rules):
                self._answer(
                    400,
                    {
                        "meta": META,
                        "resources": [],
                        "errors": [{"code": 400, "message": "bad rule"}],
                    },
                )
                return
            with LOCK:
                STATE["writes"] += 1
                for rule in rules:
                    remote = rule.get("id")
                    if remote in GONE:
                        self._answer(
                            404,
                            {
                                "meta": META,
                                "resources": [],
                                "errors": [{"code": 404, "message": f"rule {remote} not found"}],
                            },
                        )
                        return
                    if remote in HELD:
                        _merge(HELD[remote], {k: v for k, v in rule.items() if k != "id"})
                        HELD[remote]["version"] += 1
                        HELD[remote]["last_updated_on"] = _now()
            self._answer(
                200,
                {
                    "meta": META,
                    "resources": [
                        {"id": rule.get("id"), "status": rule.get("status")} for rule in rules
                    ],
                    "errors": [],
                },
            )
            return
        self._answer(404, {"meta": META, "errors": [{"code": 404, "message": "not found"}]})

    def do_DELETE(self) -> None:
        parts = urlsplit(self.path)
        if not self._authorised():
            return
        if parts.path == RULES_PATH:
            ids = parse_qs(parts.query).get("ids", [""])
            with LOCK:
                STATE["writes"] += 1
                if ids == ["cs-rule-missing"] or any(remote in GONE for remote in ids):
                    self._answer(
                        404,
                        {
                            "meta": META,
                            "resources": [],
                            "errors": [{"code": 404, "message": "rule not found"}],
                        },
                    )
                    return
                for remote in ids:
                    if HELD.pop(remote, None) is not None:
                        GONE.add(remote)
            self._answer(200, {"meta": META, "resources": ids, "errors": []})
            return
        if parts.path.startswith(JOBS_PREFIX) and "/queryjobs/" in parts.path:
            self._answer(204, None)
            return
        self._answer(404, {"meta": META, "errors": [{"code": 404, "message": "not found"}]})

    def do_GET(self) -> None:
        parts = urlsplit(self.path)
        if parts.path == STATS_PATH:
            self._answer(200, {"writes": STATE["writes"], "rules": len(HELD)})
            return
        if parts.path == "/__stand-in/requests":
            self._answer(200, {"requests": list(LOG)})
            return
        if not self._authorised():
            return
        if parts.path == RULE_IDS_PATH:
            with LOCK:
                self._answer(200, {"meta": META, "resources": list(HELD), "errors": []})
            return
        if parts.path == RULES_PATH:
            # A read of the rules by id, as a deploy reads a rule before it
            # updates it (#3580): a rule the stand-in holds is answered as the
            # last write left it; one it never created is held under a name
            # no update sends, so the update is a change; ``cs-rule-missing``
            # and a rule deleted since are not held (``200`` with Falcon's own
            # ``404`` in ``errors``).
            ids = parse_qs(parts.query).get("ids", [""])
            with LOCK:
                held = []
                for remote in ids:
                    if remote in HELD:
                        held.append(_read(remote))
                    elif remote not in GONE and remote != "cs-rule-missing":
                        held.append(
                            {
                                "id": f"version-of-{remote}",
                                "rule_id": remote,
                                "name": "Held by the stand-in",
                            }
                        )
            found = {rule["rule_id"] for rule in held}
            missing = [
                {"code": 404, "message": "rule not found"} for remote in ids if remote not in found
            ]
            self._answer(200, {"meta": META, "resources": held, "errors": missing})
            return
        if parts.path.startswith(JOBS_PREFIX) and "/queryjobs/" in parts.path:
            job = parts.path.rsplit("/", 1)[1]
            polls = STATE["polls"].get(job)
            if polls is None:
                self._answer(
                    404, {"meta": META, "errors": [{"code": 404, "message": "no such job"}]}
                )
                return
            STATE["polls"][job] = polls + 1
            if job.startswith("slow_view-") or polls == 0:
                self._answer(200, {"done": False, "events": [], "metaData": {"eventCount": 0}})
                return
            if job.startswith("cancelled_view-"):
                self._answer(200, {"done": False, "cancelled": True, "events": []})
                return
            sent = STATE.get("queries", {}).get(job, {})
            text = str(sent.get("queryString", ""))
            start = int(sent.get("start") or 0)
            if text.startswith("min(@ingesttimestamp"):
                # The backtest's read of the retention: the oldest event is at the window's start.
                done = {"opentide_oldest": str(start)}
                self._answer(
                    200,
                    {
                        "done": True,
                        "cancelled": False,
                        "events": [done],
                        "metaData": {"eventCount": 1},
                    },
                )
                return
            if "select([@timestamp])" in text:
                # The backtest's replay: three events inside the hour the window asks for.
                events = [{"@timestamp": str(start + 60000 * step)} for step in (1, 2, 3)]
                self._answer(
                    200,
                    {
                        "done": True,
                        "cancelled": False,
                        "events": events,
                        "metaData": {"eventCount": 3},
                    },
                )
                return
            self._answer(
                200,
                {
                    "done": True,
                    "cancelled": False,
                    "events": [
                        {
                            "ComputerName": "ws-01",
                            "aid": {"id": "a1", "cid": "c1"},
                            "@timestamp": 1761465600000,
                        },
                        {
                            "ComputerName": "ws-02",
                            "aid": {"id": "a2"},
                            "UserName": "Ünïcode",
                            "tags": ["x", 1],
                        },
                        "not an event",
                    ],
                    "messages": [{"message": "the search hit a limit"}, "plain warning"],
                    "metaData": {"eventCount": 3},
                },
            )
            return
        self._answer(404, {"meta": META, "errors": [{"code": 404, "message": "not found"}]})


def main() -> None:
    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    sys.stdout.write(f"{server.server_address[1]}\n")
    sys.stdout.flush()
    server.serve_forever()


if __name__ == "__main__":
    main()
