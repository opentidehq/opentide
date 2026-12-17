"""A stand-in SentinelOne tenant: the management console's API (UC-4.2).

``cargo xtask cassettes record sentinel_one/<scenario>`` starts it on a free loopback
port (printed on the first line of stdout) and routes ``s1.invalid`` to it. Its
answers are the ones the Python suite mocks (``tests/test_platforms/
test_query_runners.py``, ``test_sentinel_one_deployer.py``):

- a PowerQuery naming ``slow`` is still running at its first poll; one naming
  ``fails`` ends FAILED; ``| syntax`` is refused (400) with the API's detail; any
  other finishes at once;
- a STAR rule update of an id the console does not hold is a 404;
- a read of the rules (``GET .../cloud-detection/rules?ids=``, as a deploy
  reads a rule back after its delete, and as drift reads it) lists those of the rules
  created that were not deleted since, on one page, each as the last write left it
  with the members the console writes itself (``id``, ``createdAt``, ``updatedAt``,
  the scope ids of the filter the rule was written under, ...); without ``ids`` it
  lists them all. An update (``PUT .../rules/<id>``) replaces the rule's ``data``
  whole, the disable (``PUT .../rules`` with a filter of ids) sets its status to
  ``Disabled``, and the delete forgets it (a second delete of the same id is a 400,
  as the console answers for a rule it does not hold).
- ``GET /__stand-in/stats`` counts the writes the console received, and
  ``GET /__stand-in/requests`` lists what it received (method, path, body); the
  nightly platform lifecycle (``scripts/platform_e2e/``) reads both.

``POST /__stand-in/reset`` forgets every rule and query, as a fresh start would:
the cross-SDK conformance suite (``tests/conformance/``) runs each SDK's runner
on one stand-in and resets it before each, so that every runner sees the same
ids. Standard library only; deterministic answers.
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

API = "/web/api/v2.1"
RULES = API + "/cloud-detection/rules"
PQ = API + "/dv/events/pq"
PING = API + "/dv/events/pq-ping"
RESET = "/__stand-in/reset"
STATS = "/__stand-in/stats"
REQUESTS = "/__stand-in/requests"

RULE_IDS: list[str] = []
DELETED: set[str] = set()
QUERIES: dict[str, dict[str, Any]] = {}
#: The rules created and not deleted, as a read answers them, by id.
HELD: dict[str, dict[str, Any]] = {}
WRITES = {"count": 0}
LOG: list[dict[str, Any]] = []
LOCK = threading.RLock()

#: The scope lists of a filter and the member of a read rule that carries each.
SCOPES = {"accountIds": "accountId", "siteIds": "siteId", "groupIds": "groupId"}


def _now() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%S.000000Z", time.gmtime())


def _scope(filter_: dict[str, Any] | None) -> dict[str, str]:
    """The scope ids a rule is written under, as a read carries them."""
    found: dict[str, str] = {}
    for key, member in SCOPES.items():
        ids = (filter_ or {}).get(key) or []
        if ids:
            found[member] = str(ids[0])
    return found


COLUMNS = [{"name": "src.process.name", "type": "string"}, {"name": "endpoint.name"}]
ROWS = [["cmd.exe", "ws-1"], ["powershell.exe", "ws-2"]]


class Handler(BaseHTTPRequestHandler):
    server_version = "s1-tenant"
    sys_version = ""
    protocol_version = "HTTP/1.1"

    def version_string(self) -> str:
        return "s1-tenant"

    def log_message(self, format: str, *args: Any) -> None:
        return

    def _json(self, status: int, payload: object) -> None:
        body = json.dumps(payload).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _errors(self, status: int, code: int, title: str, detail: str) -> None:
        self._json(status, {"errors": [{"code": code, "title": title, "detail": detail}]})

    def _read(self) -> Any:
        data = self.rfile.read(int(self.headers.get("Content-Length") or 0))
        body = json.loads(data) if data else None
        if len(LOG) < 20000:
            LOG.append({"method": self.command, "path": self.path, "body": body})
        return body

    def _authorised(self) -> bool:
        if self.headers.get("Authorization") == f"ApiToken {os.environ['S1_API_TOKEN']}":
            return True
        self._errors(401, 4010010, "Authentication Failed", "Invalid API token")
        return False

    def do_POST(self) -> None:
        path = urlsplit(self.path).path
        if path == RESET:
            with LOCK:
                RULE_IDS.clear()
                DELETED.clear()
                QUERIES.clear()
                HELD.clear()
                LOG.clear()
                WRITES["count"] = 0
            self._json(200, {"reset": True})
            return
        if not self._authorised():
            return
        body = self._read()
        if path == RULES:
            with LOCK:
                remote = str(1900000000000000001 + len(RULE_IDS))
                RULE_IDS.append(remote)
                WRITES["count"] += 1
                HELD[remote] = {
                    **copy.deepcopy(body["data"]),
                    "id": remote,
                    **_scope(body.get("filter")),
                    "createdAt": _now(),
                    "updatedAt": _now(),
                    "creator": "opentide",
                    "creatorId": "1",
                    "generatedAlerts": 0,
                }
            self._json(200, {"data": {"id": remote, **body["data"]}})
        elif path == PQ:
            query = str(body.get("query") or "")
            if "| syntax" in query:
                self._errors(400, 4000010, "Validation Error", "Syntax error at 3")
                return
            query_id = f"pq-{len(QUERIES) + 1}"
            pending = "slow" in query or "fails" in query
            QUERIES[query_id] = {"query": query, "polls": 0, "from": body.get("fromDate")}
            if pending:
                self._json(200, {"data": {"queryId": query_id, "status": "RUNNING", "progress": 0}})
            else:
                self._json(200, {"data": self._finished(query_id)})
        else:
            self._errors(404, 4040000, "Not Found", "no such resource")

    def _finished(self, query_id: str) -> dict[str, Any]:
        state = QUERIES.get(query_id, {})
        if str(state.get("query", "")).endswith("| columns event.time"):
            # The backtest's replay: three events inside the window it asks for.
            start = str(state.get("from") or "2026-01-01T00:00:00.000Z")[:11]
            stamps = [f"{start}00:0{minute}:00.000Z" for minute in (1, 2, 3)]
            return {
                "queryId": query_id,
                "status": "FINISHED",
                "progress": 100,
                "columns": [{"name": "event.time", "type": "string"}],
                "data": [[stamp] for stamp in stamps],
            }
        return {
            "queryId": query_id,
            "status": "FINISHED",
            "progress": 100,
            "columns": COLUMNS,
            "data": ROWS,
            "recommendations": ["Add a filter on event.type to speed up the query"],
        }

    def do_GET(self) -> None:
        parts = urlsplit(self.path)
        if parts.path == STATS:
            self._json(200, {"writes": WRITES["count"], "rules": len(HELD)})
            return
        if parts.path == REQUESTS:
            with LOCK:
                self._json(200, {"requests": list(LOG)})
            return
        if not self._authorised():
            return
        if parts.path == RULES:
            asked = parse_qs(parts.query).get("ids")
            wanted = ",".join(asked).split(",") if asked is not None else None
            with LOCK:
                live = [remote for remote in RULE_IDS if remote not in DELETED]
                held = [
                    copy.deepcopy(HELD.get(remote, {"id": remote}))
                    for remote in live
                    if wanted is None or remote in wanted
                ]
            pagination = {"totalItems": len(held), "nextCursor": None}
            self._json(200, {"data": held, "pagination": pagination})
            return
        if parts.path != PING:
            self._errors(404, 4040000, "Not Found", "no such resource")
            return
        query_id = parse_qs(parts.query).get("queryId", [""])[0]
        state = QUERIES.get(query_id)
        if state is None:
            self._errors(404, 4040000, "Not Found", "unknown query")
            return
        state["polls"] += 1
        if "fails" in state["query"]:
            data = {"queryId": query_id, "status": "FAILED", "responseError": "out of memory"}
        elif state["polls"] < 2:
            data = {"queryId": query_id, "status": "RUNNING", "progress": 50}
        else:
            data = self._finished(query_id)
        self._json(200, {"data": data})

    def do_PUT(self) -> None:
        if not self._authorised():
            return
        path = urlsplit(self.path).path
        body = self._read()
        if path == RULES:
            ids = [str(remote) for remote in body["filter"]["ids"]]
            with LOCK:
                WRITES["count"] += 1
                for remote in ids:
                    if remote in HELD:
                        HELD[remote]["status"] = "Disabled"
                        HELD[remote]["updatedAt"] = _now()
            self._json(200, {"data": {"affected": len(ids)}})
            return
        remote = path.removeprefix(RULES + "/")
        if remote not in RULE_IDS or remote in DELETED:
            self._errors(404, 4040010, "Not Found", f"Rule {remote} not found")
            return
        with LOCK:
            WRITES["count"] += 1
            if remote in HELD:
                held = HELD[remote]
                scope = _scope(body.get("filter")) or {
                    member: held[member] for member in SCOPES.values() if member in held
                }
                keep = {
                    key: held[key]
                    for key in ("id", "createdAt", "creator", "creatorId", "generatedAlerts")
                    if key in held
                }
                HELD[remote] = {**copy.deepcopy(body["data"]), **keep, **scope, "updatedAt": _now()}
        self._json(200, {"data": {"id": remote, **body["data"]}})

    def do_DELETE(self) -> None:
        if not self._authorised():
            return
        body = self._read()
        ids = [str(remote) for remote in body["filter"]["ids"]]
        with LOCK:
            WRITES["count"] += 1
            if any(remote in DELETED for remote in ids):
                self._errors(
                    400, 4000010, "Validation Error", f"Could not find rule with id {ids[0]}"
                )
                return
            DELETED.update(ids)
            for remote in ids:
                HELD.pop(remote, None)
        self._json(200, {"data": {"affected": len(ids)}})


def main() -> None:
    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    sys.stdout.write(f"{server.server_address[1]}\n")
    sys.stdout.flush()
    server.serve_forever()


if __name__ == "__main__":
    main()
