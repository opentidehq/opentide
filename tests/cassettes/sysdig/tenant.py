"""A stand-in Sysdig Secure tenant for the recorded-HTTP scenarios (UC-4.2, #832).

``cargo xtask cassettes record sysdig/deploy`` starts it on a free loopback
port (printed on the first line of stdout) and routes
``sysdig-tenant.invalid`` to it. It answers the runtime API as
``FakeSysdig`` in ``tests/test_platforms/test_sysdig_deployer.py`` does:
custom Falco rules at ``/api/secure/rules`` (ids from 42, a version that an
update must carry and that it bumps) and runtime policies at
``/api/v2/policies``, listed or read by id (#3450), whose update must carry a
``version`` (``400`` without one, as the live tenant answers). The rules of a
name are at ``/api/secure/rules/groups?name=`` (matched as written, as the
live tenant matches them: the preflight's name check, #3451). Rule 401 is one
the token may not read; a rule named ``Rejected ...`` fails Sysdig's
server-side validation (``400``). For ``opentide sync sysdig`` (#3452) it also
serves a synthetic catalogue: the rules', macros' and lists' summaries and
their ``groups?name=``, the rules created besides. Standard library only;
deterministic answers.

The nightly platform lifecycle (``scripts/platform_e2e/``) also drives it: the Falco
macros and lists a run creates are kept and served (``POST``, ``GET``, ``PUT`` and
``DELETE`` of ``/api/secure/falco/macros`` and ``/lists``; an append needs its base,
a second base of a name is refused, deleting a base deletes its appends, and a macro
a rule's condition names cannot be deleted, as the tenant answers), and
``GET /__stand-in/stats`` counts the writes received, ``GET /__stand-in/requests``
lists the requests and ``GET /__stand-in/rules`` the rules and definitions held.
"""

from __future__ import annotations

import json
import os
import re
import sys
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Any

POLICY = "opentide managed detections"
RULES: dict[int, dict[str, Any]] = {}
POLICIES: list[dict[str, Any]] = [
    {"id": 7, "name": POLICY, "ruleNames": ["Other rule"], "type": "falco", "version": 2},
    {"id": 8, "name": "Ünïcode policy", "ruleNames": [], "type": "falco", "version": 1},
]
STATE = {"next_id": 42, "writes": 0, "next_definition": 7300}
LOCK = threading.RLock()
LOG: list[dict[str, Any]] = []
#: The ids of rules created and deleted since.
GONE: set[int] = set()
#: The macros and lists a run created, by kind then id.
CREATED: dict[str, dict[int, dict[str, Any]]] = {"macros": {}, "lists": {}}

# The catalogue `opentide sync sysdig` reads (#3452), synthetic: one rule name
# two rules share (a base rule and its tuning), one rule of its own, one macro
# with an appending definition, one list. One name of each kind is read by
# `groups?name=`, so the requests come in one order whatever runs at once.
RULE_SUMMARIES = [
    {
        "ids": [3, 5],
        "name": "Shell in container",
        "ruleType": "FALCO",
        "publishedBys": [{"origin": "Secure UI", "versionId": ""}],
    },
    {
        "ids": [9],
        "name": "Cloud trail tampering",
        "source": "awscloudtrail",
        "ruleType": "FALCO",
        "publishedBys": [{"origin": "Sysdig", "versionId": "1.0.0"}],
    },
]
RULE_GROUPS = {
    "Shell in container": [
        {"id": 3, "name": "Shell in container", "details": {"append": False}},
        {"id": 5, "name": "Shell in container", "details": {"append": True}},
    ],
}
MACROS = {
    "spawned": [
        {
            "id": 11,
            "name": "spawned",
            "origin": "Sysdig",
            "versionId": "1.2.0",
            "append": False,
            "condition": {"condition": "evt.type = execve"},
        },
        {
            "id": 12,
            "name": "spawned",
            "origin": "Secure UI",
            "versionId": None,
            "append": True,
            "condition": {"condition": "and proc.name != ünïcode"},
        },
    ],
}
LISTS = {
    "shells": [
        {
            "id": 21,
            "name": "shells",
            "origin": "Sysdig",
            "versionId": "1.2.0",
            "append": False,
            "items": {"items": ["bash", "sh"]},
        },
    ],
}


def _named(kind: str, name: str) -> list[dict[str, Any]]:
    """Every entry of *name* the tenant holds: the synthetic catalogue's, then the created ones."""
    static = (MACROS if kind == "macros" else LISTS).get(name, [])
    return [*static, *(each for each in CREATED[kind].values() if each["name"] == name)]


def _names(kind: str) -> dict[str, list[dict[str, Any]]]:
    """Every definition by name: the synthetic catalogue's, then the created ones."""
    static = MACROS if kind == "macros" else LISTS
    names = [
        *static,
        *(each["name"] for each in CREATED[kind].values() if each["name"] not in static),
    ]
    return {name: _named(kind, name) for name in dict.fromkeys(names)}


class Handler(BaseHTTPRequestHandler):
    """Sysdig Secure's rules and policies."""

    server_version = "sysdig-stand-in"
    sys_version = ""
    protocol_version = "HTTP/1.1"

    def version_string(self) -> str:
        return "sysdig-stand-in"

    def log_message(self, format: str, *args: Any) -> None:
        return

    def _answer(self, status: int, payload: object | None = None) -> None:
        body = b"" if payload is None else json.dumps(payload).encode()
        self.send_response(status)
        if payload is not None:
            self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _body(self) -> Any:
        length = int(self.headers.get("Content-Length") or 0)
        return json.loads(self.rfile.read(length) or b"null")

    def _handle(self, method: str) -> None:
        path = self.path.split("?", 1)[0]
        if path.startswith("/__stand-in/"):
            self._admin(path)
            return
        if self.headers.get("Authorization") != f"Bearer {os.environ['SYSDIG_SECURE_API_TOKEN']}":
            self._answer(401, {"message": "Bad credentials"})
            return
        body = self._body() if method in ("POST", "PUT") else None
        with LOCK:
            if len(LOG) < 20000:
                LOG.append({"method": method, "path": self.path, "body": body})
            if method != "GET":
                STATE["writes"] += 1
        parts = path.strip("/").split("/")
        if self._definitions(method, path, body):
            return
        if method == "GET" and self._catalogue(path):
            return
        if path == "/api/secure/rules" and method == "POST":
            if "Rejected" in str(body.get("name")):
                refusal = "Error parsing condition: unexpected token at position 12"
                self._answer(400, {"message": refusal})
                return
            rule = {**body, "id": STATE["next_id"], "version": 1}
            RULES[STATE["next_id"]] = rule
            STATE["next_id"] += 1
            self._answer(201, rule)
            return
        if path.startswith("/api/secure/rules/"):
            rule_id = int(parts[-1])
            if rule_id == 401:
                self._answer(403, {"message": "Forbidden: missing permission secure.rules.read"})
                return
            if rule_id not in RULES:
                # A rule this stand-in deleted is answered as the tenant does, naming
                # the id (drift reads that as `missing`); any other id as recorded.
                message = f"Rule {rule_id} not found" if rule_id in GONE else "not found"
                self._answer(404, {"message": message})
                return
            if method == "GET":
                self._answer(200, RULES[rule_id])
                return
            if method == "PUT":
                if body.get("version") != RULES[rule_id]["version"]:
                    self._answer(409, {"message": "version conflict"})
                    return
                # Sysdig keeps a rule's name on update.
                name = RULES[rule_id]["name"]
                RULES[rule_id] = {**body, "name": name, "version": body["version"] + 1}
                self._answer(200, RULES[rule_id])
                return
            if method == "DELETE":
                held = any(RULES[rule_id]["name"] in policy["ruleNames"] for policy in POLICIES)
                if held and not RULES[rule_id].get("details", {}).get("append"):
                    self._answer(400, {"message": "Rule is still being used by policies"})
                    return
                del RULES[rule_id]
                GONE.add(rule_id)
                self._answer(204)
                return
        if path == "/api/v2/policies" and method == "GET":
            self._answer(200, POLICIES)
            return
        if path.startswith("/api/v2/policies/") and method == "GET":
            policy_id = int(parts[-1])
            for policy in POLICIES:
                if policy["id"] == policy_id:
                    self._answer(200, policy)
                    return
            self._answer(404, {"message": "not found"})
            return
        if path.startswith("/api/v2/policies/") and method == "PUT":
            if body.get("version") is None:
                refusal = "The field 'version' must not be null when updating a policy"
                self._answer(400, {"message": refusal})
                return
            policy_id = int(parts[-1])
            for index, policy in enumerate(POLICIES):
                if policy["id"] == policy_id:
                    POLICIES[index] = {**body, "version": policy["version"] + 1}
                    self._answer(200, POLICIES[index])
                    return
        self._answer(404, {"message": f"no route for {method} {path}"})

    def _admin(self, path: str) -> None:
        """The stand-in's own routes (no token): what the nightly lifecycle reads."""
        with LOCK:
            if path.endswith("/stats"):
                self._answer(200, {"writes": STATE["writes"], "rules": len(RULES)})
            elif path.endswith("/requests"):
                self._answer(200, {"requests": list(LOG)})
            elif path.endswith("/rules"):
                held = {
                    "rules": list(RULES.values()),
                    "policies": POLICIES,
                    "macros": list(CREATED["macros"].values()),
                    "lists": list(CREATED["lists"].values()),
                }
                self._answer(200, held)
            else:
                self._answer(404, {"message": f"no route {path}"})

    def _definitions(self, method: str, path: str, body: Any) -> bool:
        """The Falco macros and lists a run creates; whether *path* was theirs."""
        match = re.fullmatch(r"/api/secure/falco/(macros|lists)(?:/(\d+))?", path)
        if match is None:
            return False
        kind, raw_id = match.group(1), match.group(2)
        created = CREATED[kind]
        with LOCK:
            if raw_id is None:
                if method != "POST":
                    return False
                return self._create_definition(kind, body)
            entry = created.get(int(raw_id))
            if entry is None:
                self._answer(404, {"message": "not found"})
                return True
            if method == "GET":
                self._answer(200, entry)
            elif method == "PUT":
                content = "condition" if kind == "macros" else "items"
                entry = {**entry, content: body[content], "version": entry["version"] + 1}
                created[entry["id"]] = entry
                self._answer(200, entry)
            elif method == "DELETE":
                return self._delete_definition(kind, entry)
            else:
                return False
        return True

    def _create_definition(self, kind: str, body: dict[str, Any]) -> bool:
        name, append = body["name"], bool(body.get("append"))
        held = [*_named(kind, name)]
        if append and not any(not each["append"] for each in held):
            self._answer(400, {"message": f"could not find the parent {kind[:-1]} '{name}'"})
            return True
        if not append and any(not each["append"] for each in held):
            self._answer(400, {"message": f"{kind[:-1]} '{name}' exists without append flag"})
            return True
        entry = {
            **body,
            "id": STATE["next_definition"],
            "version": 1,
            "origin": "Secure UI",
            "versionId": None,
        }
        STATE["next_definition"] += 1
        CREATED[kind][entry["id"]] = entry
        self._answer(201, entry)
        return True

    def _delete_definition(self, kind: str, entry: dict[str, Any]) -> bool:
        name = entry["name"]
        if kind == "macros" and not entry["append"]:
            for rule in RULES.values():
                condition = str(rule.get("details", {}).get("condition", {}).get("condition", ""))
                if re.search(rf"\b{re.escape(name)}\b", condition):
                    self._answer(
                        400, {"message": f"Undefined macro '{name}' in rule '{rule['name']}'"}
                    )
                    return True
        # A base takes its appends with it.
        for each in [each for each in CREATED[kind].values() if each["name"] == name]:
            if each["id"] == entry["id"] or not entry["append"]:
                del CREATED[kind][each["id"]]
        self._answer(204)
        return True

    def _catalogue(self, path: str) -> bool:
        """The catalogue's summaries and groups; whether *path* was one."""
        from urllib.parse import parse_qs, urlsplit

        name = parse_qs(urlsplit(self.path).query).get("name", [""])[0]

        def summary(named: dict[str, list[dict[str, Any]]]) -> list[dict[str, Any]]:
            return [
                {"ids": [each["id"] for each in definitions], "name": key, "publishedBys": []}
                for key, definitions in named.items()
            ]

        summaries = {
            "/api/secure/rules/summaries": RULE_SUMMARIES,
            "/api/secure/falco/macros/summaries": summary(_names("macros")),
            "/api/secure/falco/lists/summaries": summary(_names("lists")),
        }
        groups = {
            "/api/secure/rules/groups": RULE_GROUPS,
            "/api/secure/falco/macros/groups": _names("macros"),
            "/api/secure/falco/lists/groups": _names("lists"),
        }
        if path in summaries:
            self._answer(200, summaries[path])
            return True
        if path in groups:
            held = groups[path].get(name, [])
            if path == "/api/secure/rules/groups":
                held = held + [rule for rule in RULES.values() if rule.get("name") == name]
            self._answer(200, held)
            return True
        return False

    def do_GET(self) -> None:
        self._handle("GET")

    def do_POST(self) -> None:
        self._handle("POST")

    def do_PUT(self) -> None:
        self._handle("PUT")

    def do_DELETE(self) -> None:
        self._handle("DELETE")


def main() -> None:
    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    sys.stdout.write(f"{server.server_address[1]}\n")
    sys.stdout.flush()
    server.serve_forever()


if __name__ == "__main__":
    main()
