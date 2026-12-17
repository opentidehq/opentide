"""A stateful stand-in Exabeam New-Scale SIEM tenant: correlation rules and Search.

Started on a free loopback port (printed on the first line of stdout). A tenant reaches it with
``api_url = "http://127.0.0.1:<port>"`` in its ``setup`` (the connector sends to ``api_url`` instead
of ``https://api.<region>.exabeam.cloud``), with ``client_id`` and ``client_secret`` set to
``EXABEAM_STAND_IN_CLIENT_ID`` and ``EXABEAM_STAND_IN_CLIENT_SECRET`` (defaults ``stand-in-id`` and
``stand-in-secret``).

- ``POST /auth/v1/token``: ``{client_id, client_secret, grant_type: client_credentials}`` ->
  ``{"access_token", "token_type": "Bearer", "expires_in"}``; wrong credentials are ``401 {"error":
  "invalid_client"}``. A token lives ``STAND_IN_TOKEN_TTL`` seconds (default 14400); an expired or
  unknown token is ``401`` with ``"token expired"`` in the body, which the connector answers with
  one new token.
- ``GET /correlation-rules/v2/rules[?nameContains=]``: one JSON array, no paging (as Exabeam answers
  it), every rule or those whose name holds the text, case-insensitively.
- ``POST /correlation-rules/v2/rules``: validates the body (a name of at most 128 characters, unique
  ignoring case; ``severity`` none..critical; ``sequencesConfig.sequences`` each with a ``name``, a
  ``query`` that parses as Exabeam Query Language and a ``condition``), stores it, answers ``200``
  with the rule plus ``id`` (a UUID), ``createdAt``, ``updatedAt``, ``author``, ``type``,
  ``autoDisabled: false``.
- ``GET|PUT|DELETE /correlation-rules/v2/rules/{id}``: ``PUT`` replaces the whole rule (a member
  left out is gone, as the connector assumes), ``DELETE`` is ``204``; an unknown id is ``404
  {"errors": [{"code": "NOT_FOUND", ...}]}``. A bad body is ``400 {"errors": [{"code", "message",
  "fields"}], "traceId"}``.
- ``POST /search/v2/events``: ``{filter, fields, startTime, endTime, limit}`` over a generated event
  stream (one event a minute for 30 days before the stand-in started), answering ``{"rows": [...],
  "totalRows": n}``; the filter is Exabeam Query Language (``field:"value"``, ``field:("a", "b")``,
  ``RGX``/``RGXi``, ``[a.b.c.d/n]``, ``AND``/``OR``/``NOT``, parentheses, ``*`` wildcards); one that
  does not parse is ``400``. ``limit`` is capped at 3000.

Out of band (no token): ``POST /__stand-in/reset``, ``GET /__stand-in/state``, ``POST
/__stand-in/tamper`` ``{"id", "merge": {...}}`` or ``{"id", "delete": true}``.

Known differences from Exabeam: no 100-requests-a-minute limit (``STAND_IN_RATE_LIMIT=n`` answers
every n-th authenticated call ``429`` with ``Retry-After: 1``), the rule validation is a subset, the
409 "feature not enabled" answer is available only with ``STAND_IN_FEATURE_OFF=1``, the search
language is a practical subset (no functions beyond RGX/RGXi, no ``SELECT`` clauses beyond a leading
``SELECT ... WHERE``). Standard library only.
"""

from __future__ import annotations

import ipaddress
import json
import os
import re
import secrets
import sys
import threading
import time
import uuid
from datetime import UTC, datetime, timedelta
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Any
from urllib.parse import parse_qs, unquote, urlsplit

TOKEN = "/auth/v1/token"
RULES = "/correlation-rules/v2/rules"
SEARCH = "/search/v2/events"
RESET = "/__stand-in/reset"
STATE = "/__stand-in/state"
TAMPER = "/__stand-in/tamper"

CLIENT_ID = os.environ.get("EXABEAM_STAND_IN_CLIENT_ID", "stand-in-id")
CLIENT_SECRET = os.environ.get("EXABEAM_STAND_IN_CLIENT_SECRET", "stand-in-secret")
TOKEN_TTL = int(os.environ.get("STAND_IN_TOKEN_TTL", "14400"))
RATE_LIMIT = int(os.environ.get("STAND_IN_RATE_LIMIT", "0"))
FEATURE_OFF = bool(os.environ.get("STAND_IN_FEATURE_OFF"))
NAME_LIMIT = 128
MAX_ROWS = 3000

LOCK = threading.Lock()
RULE_STORE: dict[str, dict[str, Any]] = {}
TOKENS: dict[str, float] = {}
CALLS = [0]
STARTED = datetime.now(UTC).replace(second=0, microsecond=0)
SEVERITIES = {"none", "low", "medium", "high", "critical"}


class Refused(Exception):
    """A 400 with Exabeam's ``errors`` shape."""

    def __init__(self, code: str, message: str, fields: list[str] | None = None) -> None:
        super().__init__(message)
        self.code, self.message, self.fields = code, message, fields or []


# --- Exabeam Query Language ------------------------------------------------

TOKEN_RE = re.compile(
    r"""\s*(\(|\)|,|\[[^\]]*\]|"(?:[^"\\]|\\.)*"|[A-Za-z_][A-Za-z0-9_.]*:|[^\s(),"\[\]:]+)"""
)


def tokenize(text: str) -> list[str]:
    tokens: list[str] = []
    position = 0
    while position < len(text):
        if text[position:].strip() == "":
            break
        found = TOKEN_RE.match(text, position)
        if not found:
            raise Refused("INVALID_QUERY", f"cannot read the query at offset {position}", ["query"])
        tokens.append(found.group(1))
        position = found.end()
    return tokens


def unquote_text(token: str) -> str:
    if token.startswith('"') and token.endswith('"') and len(token) >= 2:
        return token[1:-1].replace('\\"', '"')
    return token


def wildcard(pattern: str) -> re.Pattern[str]:
    return re.compile(
        "^" + ".*".join(re.escape(p) for p in pattern.split("*")) + "$", re.IGNORECASE
    )


def compile_filter(text: str):
    """A predicate over event dicts for the query text; raises ``Refused`` when it does not
    parse."""
    text = text.strip()
    select = re.match(r"(?is)^SELECT\s+.*?\s+WHERE\s+(.*)$", text)
    if select:
        text = select.group(1)
    tokens = tokenize(text)
    position = [0]

    def peek() -> str | None:
        return tokens[position[0]] if position[0] < len(tokens) else None

    def take() -> str:
        token = peek()
        if token is None:
            raise Refused("INVALID_QUERY", "the query ends unexpectedly", ["query"])
        position[0] += 1
        return token

    def parse_or():
        left = parse_and()
        while peek() is not None and peek().upper() == "OR":
            take()
            right = parse_and()
            left = (lambda a, b: lambda e: a(e) or b(e))(left, right)
        return left

    def parse_and():
        left = parse_not()
        while peek() is not None and peek() != ")" and peek().upper() != "OR":
            if peek().upper() == "AND":
                take()
            right = parse_not()
            left = (lambda a, b: lambda e: a(e) and b(e))(left, right)
        return left

    def parse_not():
        if peek() is not None and peek().upper() == "NOT":
            take()
            inner = parse_not()
            return lambda e: not inner(e)
        return parse_atom()

    def parse_atom():
        token = take()
        if token == "(":
            inner = parse_or()
            if take() != ")":
                raise Refused("INVALID_QUERY", "unbalanced parentheses", ["query"])
            return inner
        if token in {")", ","}:
            raise Refused("INVALID_QUERY", f"unexpected {token!r}", ["query"])
        if token.endswith(":") and not token.startswith('"'):
            return parse_field(token[:-1])
        needle = unquote_text(token).lower()
        return lambda e: any(needle in str(v).lower() for v in e.values())

    def parse_field(name: str):
        values = [parse_value()] if peek() != "(" else parse_value_list()
        return lambda e: (name in e) and any(v(str(e[name])) for v in values)

    def parse_value_list() -> list:
        take()
        values = [parse_value()]
        while peek() == ",":
            take()
            values.append(parse_value())
        if take() != ")":
            raise Refused("INVALID_QUERY", "unbalanced parentheses in a value list", ["query"])
        return values

    def parse_value():
        token = take()
        if token.startswith("RGX") and peek() == "(":
            ignore_case = token == "RGXi"
            take()
            pattern = unquote_text(take())
            if take() != ")":
                raise Refused("INVALID_QUERY", "RGX( is not closed", ["query"])
            try:
                regex = re.compile(pattern, re.IGNORECASE if ignore_case else 0)
            except re.error as error:
                raise Refused(
                    "INVALID_QUERY", f"invalid regular expression: {error}", ["query"]
                ) from error
            return lambda v: regex.search(v) is not None
        if token.startswith("["):
            cidr = token[1:-1].strip()
            try:
                network = ipaddress.ip_network(cidr, strict=False)
            except ValueError as error:
                raise Refused("INVALID_QUERY", f"invalid range {token}", ["query"]) from error

            def in_network(v: str) -> bool:
                try:
                    return ipaddress.ip_address(v) in network
                except ValueError:
                    return False

            return in_network
        if token in {"(", ")", ","} or token.endswith(":"):
            raise Refused("INVALID_QUERY", f"a value is expected, not {token!r}", ["query"])
        matcher = wildcard(unquote_text(token))
        return lambda v: matcher.match(v) is not None

    if not tokens:
        return lambda _event: True
    predicate = parse_or()
    if position[0] != len(tokens):
        raise Refused("INVALID_QUERY", "unbalanced parentheses", ["query"])
    return predicate


STEP = 60
SPAN = timedelta(days=30)
USERS = ["alice", "bob", "carol", "dave", "erin"]


def event_at(k: int) -> dict[str, Any]:
    """The k-th event (k in steps from the epoch): a pure function of k."""
    when = datetime.fromtimestamp(k * STEP, UTC)
    kind = k % 4
    event: dict[str, Any] = {
        "@timestamp": when.strftime("%Y-%m-%dT%H:%M:%S.000Z"),
        "approxLogTime": when.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "user": USERS[k % 5],
        "host": f"host-{k % 6}",
        "src_ip": ("198.51.100.7" if kind == 0 else f"198.51.100.{k % 60}")
        if kind in {0, 1}
        else f"10.1.{k % 8}.{k % 200}",
    }
    if kind == 0:
        event.update(activity_type="app-login", outcome="fail")
    elif kind == 1:
        event.update(activity_type="app-login", outcome="success")
    elif kind == 2:
        event.update(
            activity_type="process-create",
            process_name="powershell.exe" if k % 8 == 2 else "cmd.exe",
            parent_process_name="winword.exe" if k % 16 == 2 else "explorer.exe",
            process_command_line="powershell -enc AAAA" if k % 8 == 2 else "cmd /c dir",
        )
    else:
        event.update(
            activity_type="network-session",
            process_name="powershell.exe",
            dest_ip=f"203.0.113.{k % 90}",
        )
    return event


def parse_time(value: Any, default: datetime) -> datetime:
    if isinstance(value, str):
        try:
            return datetime.fromisoformat(value).astimezone(UTC)
        except ValueError:
            pass
    return default


# --- rules -----------------------------------------------------------------


def validate_rule(body: Any, *, skip_id: str | None = None) -> None:
    if not isinstance(body, dict):
        raise Refused("INVALID_BODY", "the body is not a JSON object")
    name = body.get("name")
    if not isinstance(name, str) or not name.strip():
        raise Refused("INVALID_NAME", "name is required", ["name"])
    if len(name) > NAME_LIMIT:
        raise Refused("INVALID_NAME", f"name is longer than {NAME_LIMIT} characters", ["name"])
    for rule_id, rule in RULE_STORE.items():
        if rule_id != skip_id and rule["name"].lower() == name.lower():
            raise Refused("DUPLICATE_NAME", "a rule with this name already exists", ["name"])
    if body.get("severity") not in SEVERITIES:
        raise Refused(
            "INVALID_SEVERITY", f"severity must be one of {sorted(SEVERITIES)}", ["severity"]
        )
    if not isinstance(body.get("enabled"), bool):
        raise Refused("INVALID_ENABLED", "enabled must be true or false", ["enabled"])
    config = body.get("sequencesConfig")
    if (
        not isinstance(config, dict)
        or not isinstance(config.get("sequences"), list)
        or not config["sequences"]
    ):
        raise Refused(
            "INVALID_SEQUENCES",
            "sequencesConfig.sequences needs at least one sequence",
            ["sequencesConfig"],
        )
    for index, sequence in enumerate(config["sequences"]):
        if (
            not isinstance(sequence, dict)
            or not sequence.get("name")
            or not isinstance(sequence.get("condition"), dict)
        ):
            raise Refused(
                "INVALID_SEQUENCE",
                f"sequence {index} needs a name and a condition",
                [f"sequencesConfig.sequences[{index}]"],
            )
        if not isinstance(sequence.get("query"), str):
            raise Refused(
                "INVALID_QUERY",
                f"sequence {index} needs a query",
                [f"sequencesConfig.sequences[{index}].query"],
            )
        try:
            compile_filter(sequence["query"])
        except Refused as error:
            raise Refused(
                error.code,
                f"sequence {index}: {error.message}",
                [f"sequencesConfig.sequences[{index}].query"],
            ) from error


def stored(body: dict[str, Any], rule_id: str, created: str) -> dict[str, Any]:
    rule = json.loads(json.dumps(body))
    rule.update(
        {
            "id": rule_id,
            "type": "CORRELATION",
            "author": "stand-in",
            "lastModifier": "stand-in",
            "createdAt": created,
            "updatedAt": datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "autoDisabled": False,
            "timesTriggered": 0,
        }
    )
    return rule


# --- the server ---------------------------------------------------------------


class Handler(BaseHTTPRequestHandler):
    server_version = "exabeam-stand-in"
    sys_version = ""
    protocol_version = "HTTP/1.1"

    def version_string(self) -> str:
        return "exabeam-stand-in"

    def log_message(self, format: str, *args: Any) -> None:
        if os.environ.get("STAND_IN_LOG"):
            sys.stderr.write(
                f"{time.strftime('%H:%M:%S')} {self.command} {self.path} -> "
                f"{args[1] if len(args) > 1 else ''}\n"
            )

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

    def _refuse(self, error: Refused) -> None:
        self._send(
            400,
            {
                "errors": [{"code": error.code, "message": error.message, "fields": error.fields}],
                "traceId": secrets.token_hex(8),
            },
        )

    def _not_found(self, what: str = "rule") -> None:
        self._send(
            404,
            {
                "errors": [{"code": "NOT_FOUND", "message": f"{what} not found"}],
                "traceId": secrets.token_hex(8),
            },
        )

    def _body(self) -> Any:
        length = int(self.headers.get("Content-Length") or 0)
        raw = self.rfile.read(length) if length else b""
        if not raw:
            return None
        try:
            return json.loads(raw)
        except ValueError:
            return ValueError

    def _bearer_ok(self) -> bool:
        header = self.headers.get("Authorization") or ""
        token = header[7:] if header.startswith("Bearer ") else ""
        expires = TOKENS.get(token)
        if expires is None or expires < time.time():
            self._send(
                401,
                {
                    "message": "token expired" if expires is not None else "invalid token",
                    "traceId": "stand-in",
                },
                {"WWW-Authenticate": 'Bearer error="invalid_token"'},
            )
            return False
        if FEATURE_OFF:
            self._send(
                409, {"message": "Feature is not enabled for subscription", "traceId": "stand-in"}
            )
            return False
        if RATE_LIMIT:
            with LOCK:
                CALLS[0] += 1
                limited = CALLS[0] % RATE_LIMIT == 0
            if limited:
                self._send(429, {"message": "Too many requests"}, {"Retry-After": "1"})
                return False
        return True

    def _route(self, method: str) -> None:
        parts = urlsplit(self.path)
        path = parts.path
        if path.startswith("/__stand-in/"):
            self._out_of_band(method, path)
            return
        body = self._body() if method in {"POST", "PUT"} else None
        if body is ValueError:
            self._refuse(Refused("INVALID_BODY", "the body is not JSON"))
            return
        if path == TOKEN and method == "POST":
            self._token(body)
            return
        if not self._bearer_ok():
            return
        query = parse_qs(parts.query)
        with LOCK:
            try:
                if path == RULES and method == "GET":
                    needle = (query.get("nameContains") or [""])[0].lower()
                    self._send(200, [r for r in RULE_STORE.values() if needle in r["name"].lower()])
                elif path == RULES and method == "POST":
                    validate_rule(body)
                    rule_id = str(uuid.uuid4())
                    now = datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
                    RULE_STORE[rule_id] = stored(body, rule_id, now)
                    self._send(200, RULE_STORE[rule_id])
                elif path.startswith(RULES + "/"):
                    self._one(method, unquote(path[len(RULES) + 1 :]), body)
                elif path == SEARCH and method == "POST":
                    self._search(body)
                else:
                    self._not_found("route")
            except Refused as error:
                self._refuse(error)

    def _token(self, body: Any) -> None:
        if (
            not isinstance(body, dict)
            or body.get("client_id") != CLIENT_ID
            or body.get("client_secret") != CLIENT_SECRET
            or body.get("grant_type") != "client_credentials"
        ):
            self._send(
                401, {"error": "invalid_client", "error_description": "Invalid client credentials"}
            )
            return
        token = secrets.token_urlsafe(24)
        TOKENS[token] = time.time() + TOKEN_TTL
        self._send(200, {"access_token": token, "token_type": "Bearer", "expires_in": TOKEN_TTL})

    def _one(self, method: str, rule_id: str, body: Any) -> None:
        rule = RULE_STORE.get(rule_id)
        if rule is None:
            # Exabeam's answer names the rule (the connector tells a rule's 404 from a route's by
            # it).
            self._not_found(f"rule {rule_id}")
        elif method == "GET":
            self._send(200, rule)
        elif method == "PUT":
            validate_rule(body, skip_id=rule_id)
            RULE_STORE[rule_id] = stored(body, rule_id, rule["createdAt"])
            self._send(200, RULE_STORE[rule_id])
        elif method == "DELETE":
            del RULE_STORE[rule_id]
            self._send(204)
        else:
            self._send(405, {"message": "Method Not Allowed"})

    def _search(self, body: Any) -> None:
        if not isinstance(body, dict) or not isinstance(body.get("filter"), str):
            raise Refused("INVALID_QUERY", "filter is required", ["filter"])
        if os.environ.get("STAND_IN_LOG") == "2":
            sys.stderr.write("search " + json.dumps(body) + "\n")
        predicate = compile_filter(body["filter"])
        start = parse_time(body.get("startTime"), datetime.now(UTC) - timedelta(minutes=15))
        end = parse_time(body.get("endTime"), datetime.now(UTC))
        if end < start:
            raise Refused("INVALID_TIME", "endTime is before startTime", ["endTime"])
        limit = max(1, min(int(body.get("limit") or 100), MAX_ROWS))
        fields = body.get("fields") or ["*"]
        group_by = body.get("groupBy") or []
        counts = [
            m.group(1) for f in fields if (m := re.fullmatch(r"(?i)COUNT\(\*\)\s+AS\s+(\w+)", f))
        ]
        plain = [
            f for f in fields if f != "*" and not re.fullmatch(r"(?i)COUNT\(\*\)\s+AS\s+\w+", f)
        ]
        newest, oldest = min(end, STARTED), max(start, STARTED - SPAN)
        k_high, k_low = int(newest.timestamp() // STEP), -int(-oldest.timestamp() // STEP)
        matched = (event_at(k) for k in range(k_high, k_low - 1, -1))
        matched = (e for e in matched if predicate(e))
        rows: list[dict[str, Any]] = []
        if counts:
            groups: dict[tuple[Any, ...], int] = {}
            for event in matched:
                key = tuple(event.get(g) for g in group_by)
                groups[key] = groups.get(key, 0) + 1
            if not group_by:
                groups = groups or {(): 0}
            for key, number in groups.items():
                row = dict(zip(group_by, key, strict=False))
                row.update(dict.fromkeys(counts, number))
                rows.append(row)
            total = len(rows)
            rows = rows[:limit]
        else:
            total = 0
            for event in matched:
                total += 1
                if len(rows) < limit:
                    rows.append(
                        event if fields == ["*"] else {f: event[f] for f in plain if f in event}
                    )
        self._send(200, {"rows": rows, "totalRows": total})

    def _out_of_band(self, method: str, path: str) -> None:
        with LOCK:
            if path == RESET and method == "POST":
                RULE_STORE.clear()
                self._send(200, {"reset": True})
            elif path == STATE and method == "GET":
                self._send(200, {"rules": list(RULE_STORE.values())})
            elif path == TAMPER and method == "POST":
                body = self._body()
                rule = (
                    RULE_STORE.get(str((body or {}).get("id"))) if isinstance(body, dict) else None
                )
                if rule is None:
                    self._send(404, {"detail": "no such rule"})
                elif body.get("delete"):
                    del RULE_STORE[rule["id"]]
                    self._send(200, {"deleted": rule["id"]})
                else:
                    rule.update(body.get("merge") or {})
                    self._send(200, rule)
            else:
                self._send(404, {"detail": "no such stand-in route"})

    def do_GET(self) -> None:
        self._route("GET")

    def do_POST(self) -> None:
        self._route("POST")

    def do_PUT(self) -> None:
        self._route("PUT")

    def do_DELETE(self) -> None:
        self._route("DELETE")


def main() -> None:
    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    sys.stdout.write(f"{server.server_address[1]}\n")
    sys.stdout.flush()
    server.serve_forever()


if __name__ == "__main__":
    main()
