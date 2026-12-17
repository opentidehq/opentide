"""A stateful stand-in Bitdefender GravityZone tenant: the Incidents API's custom rules.

Started on a free loopback port (printed on the first line of stdout). A tenant reaches it with
``url = "http://127.0.0.1:<port>/api"`` in its ``setup`` (the connector posts to
``<url>/v1.0/jsonrpc/incidents``), ``api_key = "$VAR"`` where ``$VAR`` holds
``GRAVITYZONE_STAND_IN_KEY`` (default ``gz-stand-in-key``) and ``key_type`` ``personal`` (HTTP
Basic, the key as the user name) or ``service`` (``X-API-Key``).

JSON-RPC 2.0, ``POST /api/v1.0/jsonrpc/incidents``; every answer echoes the request ``id``:

- A wrong or missing key is HTTP ``401`` with ``error.code`` ``-32001``; a body that is not JSON-RPC
  is ``-32600``; an unknown method ``-32601`` (``STAND_IN_NO_INCIDENTS=1`` makes every method that,
  as an on-premises console does); bad parameters ``-32602`` with the reason in
  ``error.data.details``.
- ``createCustomRule`` ``{type: 1, subtype: 0|1, name, description, tags, settings, targets?,
  companyId?, returnRuleId}``: ``result`` is the 24-hex rule id (``true`` without ``returnRuleId``).
  A name already used in the company is ``-32602`` with ``details`` "A rule with this name already
  exists". More than 50 YARA rules (subtype 1) is refused, as GravityZone does.
- ``updateCustomRule`` ``{ruleId, type, name?, description?, tags?, settings?, targets?}``: a member
  sent is replaced (``settings`` whole), one left out is kept; ``result: true``; an unknown
  ``ruleId`` is ``-32002``.
- ``deleteCustomRule`` ``{ruleId, type}``: ``result: true``; unknown ``-32002``.
- ``getCustomRulesList`` ``{type: 1, page, perPage}``: ``result`` ``{page, perPage, pagesCount,
  total, items}`` with ``perPage`` at most ``STAND_IN_PAGE_MAX`` (default 100). Without ``type: 1``
  it lists the (always empty) exclusions.

Out of band (no key): ``POST /__stand-in/reset``, ``GET /__stand-in/state``, ``POST
/__stand-in/tamper`` ``{"id", "merge": {...}}`` (a console edit) or ``{"id", "delete": true}``.

Known differences from GravityZone: ``STAND_IN_RATE_LIMIT=n`` answers every n-th call ``-32003``;
the stand-in does not enforce GravityZone's five-creates-a-minute limit (the connector paces itself
to it, so a bulk of 60 creates takes twelve minutes of wall clock whatever the tenant does); the
settings check is structural (a Basic rule needs a ``target`` and a ``criteriaList``, a YARA rule a
``yaraQuery``); ``enableAutomaticActions`` is derived from ``automaticActions`` as GravityZone
derives it; exclusions (``type: 2``) are not served. Standard library only.
"""

from __future__ import annotations

import base64
import json
import os
import secrets
import sys
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Any
from urllib.parse import urlsplit

API = "/api/v1.0/jsonrpc/incidents"
RESET = "/__stand-in/reset"
STATE = "/__stand-in/state"
TAMPER = "/__stand-in/tamper"

KEY = os.environ.get("GRAVITYZONE_STAND_IN_KEY", "gz-stand-in-key")
PAGE_MAX = int(os.environ.get("STAND_IN_PAGE_MAX", "100"))
RATE_LIMIT = int(os.environ.get("STAND_IN_RATE_LIMIT", "0"))
NO_INCIDENTS = bool(os.environ.get("STAND_IN_NO_INCIDENTS"))
COMPANY = "61827b8036492c2fc0718722"
YARA_LIMIT = 50

LOCK = threading.Lock()
RULES: dict[str, dict[str, Any]] = {}
CALLS = [0]


class RpcError(Exception):
    def __init__(self, code: int, message: str, details: str | None = None) -> None:
        super().__init__(message)
        self.code, self.message, self.details = code, message, details


def invalid(details: str) -> RpcError:
    return RpcError(-32602, "Invalid params", details)


def check_rule(
    params: dict[str, Any], *, creating: bool, current: dict[str, Any] | None = None
) -> None:
    if params.get("type") != 1:
        raise invalid("type must be 1 (custom rules); exclusions are not managed here")
    if creating:
        if params.get("subtype") not in {0, 1}:
            raise invalid("subtype must be 0 (Basic detection) or 1 (YARA)")
        if not isinstance(params.get("name"), str) or not params["name"].strip():
            raise invalid("name is required")
        if not isinstance(params.get("settings"), dict):
            raise invalid("settings is required")
    subtype = params.get("subtype") if creating else (current or {}).get("subtype")
    if "name" in params and not isinstance(params["name"], str):
        raise invalid("name must be a string")
    for key, kind in (("description", str), ("tags", list), ("targets", dict)):
        if key in params and not isinstance(params[key], kind):
            raise invalid(f"{key} must be a {kind.__name__}")
    settings = params.get("settings")
    if settings is not None:
        if not isinstance(settings, dict):
            raise invalid("settings must be an object")
        if "status" in settings and settings["status"] not in {0, 1}:
            raise invalid("settings.status must be 0 (disabled) or 1 (enabled)")
        if subtype == 0:
            if not isinstance(settings.get("criteriaList"), list) or not settings["criteriaList"]:
                raise invalid("settings.criteriaList needs at least one criterion")
            for index, criterion in enumerate(settings["criteriaList"]):
                if not isinstance(criterion, dict) or not {"field", "relation", "value"} <= set(
                    criterion
                ):
                    raise invalid(f"settings.criteriaList[{index}] needs field, relation and value")
            if settings.get("target") not in {
                "process",
                "file",
                "network",
                "registry",
                "user",
                "module",
            }:
                raise invalid("settings.target is not a target GravityZone knows")
        elif subtype == 1 and not isinstance(settings.get("yaraQuery"), str):
            raise invalid("settings.yaraQuery is required for a YARA rule")
        actions = settings.get("automaticActions")
        if actions is not None and (
            not isinstance(actions, list)
            or any(not isinstance(a, dict) or "type" not in a for a in actions)
        ):
            raise invalid("settings.automaticActions entries need a type")


def with_derived(settings: dict[str, Any], subtype: int | None = None) -> dict[str, Any]:
    settings = json.loads(json.dumps(settings))
    if subtype == 0:
        # GravityZone stores `filters` on every Basic rule, empty when none was sent.
        settings.setdefault("filters", [])
    actions = settings.get("automaticActions")
    if isinstance(actions, list):
        settings["enableAutomaticActions"] = any(a.get("enabled") for a in actions)
    return settings


class Handler(BaseHTTPRequestHandler):
    server_version = "gz-stand-in"
    sys_version = ""
    protocol_version = "HTTP/1.1"

    def version_string(self) -> str:
        return "gz-stand-in"

    def log_message(self, format: str, *args: Any) -> None:
        if os.environ.get("STAND_IN_LOG"):
            sys.stderr.write(f"{self.command} {self.path} -> {args[1] if len(args) > 1 else ''}\n")

    def _send(
        self, status: int, payload: object | None = None, headers: dict[str, str] | None = None
    ) -> None:
        body = b"" if payload is None else json.dumps(payload).encode()
        self.send_response(status)
        if body:
            self.send_header("Content-Type", "application/json")
        for name, value in (headers or {}).items():
            self.send_header(name, value)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _rpc_error(self, status: int, request_id: Any, error: RpcError) -> None:
        data = {"details": error.details} if error.details else {}
        self._send(
            status,
            {
                "jsonrpc": "2.0",
                "id": request_id,
                "error": {"code": error.code, "message": error.message, "data": data},
            },
        )

    def _key_ok(self) -> bool:
        presented = self.headers.get("X-API-Key")
        if presented is None:
            header = self.headers.get("Authorization") or ""
            if header.startswith("Basic "):
                try:
                    presented = base64.b64decode(header[6:]).decode().partition(":")[0]
                except ValueError:
                    presented = None
        return presented == KEY

    def _body(self) -> bytes:
        length = int(self.headers.get("Content-Length") or 0)
        return self.rfile.read(length) if length else b""

    def do_POST(self) -> None:
        path = urlsplit(self.path).path
        raw = self._body()
        if path.startswith("/__stand-in/"):
            self._out_of_band("POST", path, raw)
            return
        if path != API:
            self._send(404, {"error": "not found"})
            return
        if not self._key_ok():
            self._rpc_error(401, None, RpcError(-32001, "Invalid API key"))
            return
        try:
            request = json.loads(raw)
        except ValueError:
            request = None
        if (
            not isinstance(request, dict)
            or request.get("jsonrpc") != "2.0"
            or "method" not in request
        ):
            self._rpc_error(200, None, RpcError(-32600, "Invalid Request"))
            return
        request_id = request.get("id")
        if NO_INCIDENTS:
            self._rpc_error(200, request_id, RpcError(-32601, "Method not found"))
            return
        if RATE_LIMIT:
            with LOCK:
                CALLS[0] += 1
                limited = CALLS[0] % RATE_LIMIT == 0
            if limited:
                self._send(
                    200,
                    {
                        "jsonrpc": "2.0",
                        "id": request_id,
                        "error": {"code": -32003, "message": "Too many requests"},
                    },
                    {"Retry-After": "1"},
                )
                return
        params = request.get("params")
        with LOCK:
            try:
                if not isinstance(params, dict):
                    raise invalid("params must be an object")
                result = self._call(str(request["method"]), params)
            except RpcError as error:
                self._rpc_error(200, request_id, error)
                return
        self._send(200, {"jsonrpc": "2.0", "id": request_id, "result": result})

    def _call(self, method: str, params: dict[str, Any]) -> Any:
        if method == "createCustomRule":
            check_rule(params, creating=True)
            name = params["name"]
            if any(r["name"].lower() == name.lower() for r in RULES.values()):
                raise invalid("A rule with this name already exists in the company")
            if (
                params["subtype"] == 1
                and sum(1 for r in RULES.values() if r["subtype"] == 1) >= YARA_LIMIT
            ):
                raise invalid(f"At most {YARA_LIMIT} YARA rules are allowed in a company")
            rule_id = secrets.token_hex(12)
            RULES[rule_id] = {
                "id": rule_id,
                "name": name,
                "owner": COMPANY,
                "description": params.get("description", ""),
                "companyId": params.get("companyId") or COMPANY,
                "tags": params.get("tags", []),
                "type": 1,
                "subtype": params["subtype"],
                "settings": with_derived(params["settings"], params["subtype"]),
                "targets": params.get("targets", {}),
            }
            return rule_id if params.get("returnRuleId") else True
        if method in {"updateCustomRule", "deleteCustomRule"}:
            rule = RULES.get(str(params.get("ruleId")))
            if params.get("type") != 1:
                raise invalid("type must be 1")
            if rule is None:
                raise RpcError(-32002, "Rule not found", "No custom rule has this ruleId")
            if method == "deleteCustomRule":
                del RULES[rule["id"]]
                return True
            check_rule(params, creating=False, current=rule)
            if "name" in params and any(
                r["id"] != rule["id"] and r["name"].lower() == params["name"].lower()
                for r in RULES.values()
            ):
                raise invalid("A rule with this name already exists in the company")
            for key in ("name", "description", "tags", "targets"):
                if key in params:
                    rule[key] = params[key]
            if "settings" in params:
                rule["settings"] = with_derived(params["settings"], rule["subtype"])
            return True
        if method == "getCustomRulesList":
            page = int(params.get("page") or 1)
            per_page = max(1, min(int(params.get("perPage") or 30), PAGE_MAX))
            items = list(RULES.values()) if params.get("type") == 1 else []
            pages = max(1, -(-len(items) // per_page))
            return {
                "page": page,
                "perPage": per_page,
                "pagesCount": pages,
                "total": len(items),
                "items": items[(page - 1) * per_page : page * per_page],
            }
        raise RpcError(-32601, "Method not found")

    def do_GET(self) -> None:
        path = urlsplit(self.path).path
        if path.startswith("/__stand-in/"):
            self._out_of_band("GET", path, b"")
        else:
            self._send(404, {"error": "not found"})

    def _out_of_band(self, method: str, path: str, raw: bytes) -> None:
        with LOCK:
            if path == RESET and method == "POST":
                RULES.clear()
                self._send(200, {"reset": True})
            elif path == STATE and method == "GET":
                self._send(200, {"rules": list(RULES.values())})
            elif path == TAMPER and method == "POST":
                try:
                    body = json.loads(raw or b"{}")
                except ValueError:
                    body = {}
                rule = RULES.get(str(body.get("id")))
                if rule is None:
                    self._send(404, {"detail": "no such rule"})
                elif body.get("delete"):
                    del RULES[rule["id"]]
                    self._send(200, {"deleted": rule["id"]})
                else:
                    for key, value in (body.get("merge") or {}).items():
                        if key == "settings" and isinstance(value, dict):
                            rule["settings"] = with_derived(
                                {**rule["settings"], **value}, rule["subtype"]
                            )
                        else:
                            rule[key] = value
                    self._send(200, rule)
            else:
                self._send(404, {"detail": "no such stand-in route"})


def main() -> None:
    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    sys.stdout.write(f"{server.server_address[1]}\n")
    sys.stdout.flush()
    server.serve_forever()


if __name__ == "__main__":
    main()
