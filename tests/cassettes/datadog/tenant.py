"""A stateful stand-in Datadog tenant: Cloud SIEM rules and Logs, as opentide calls them.

Started on a free loopback port (printed on the first line of stdout). A tenant reaches it with
``api_url = "http://127.0.0.1:<port>"`` in its ``setup``: the Datadog connector sends to ``api_url``
when it is set, so no routing proxy is needed. The keys it accepts are ``DD_STAND_IN_API_KEY`` and
``DD_STAND_IN_APP_KEY`` (defaults ``dd-api-key`` and ``dd-app-key``); any other pair is ``403
{"errors": ["Forbidden"]}``, Datadog's answer to a key it does not know.

Cloud SIEM (``/api/v2/security_monitoring``), kept in memory:

- ``POST /rules/validation``: ``204`` for a rule body that holds a name, queries and cases whose
  conditions name only queries of the rule, ``400 {"errors": [...]}`` else.
- ``POST /rules``: validates, stores, answers ``200`` with the rule as Datadog holds it (``id`` like
  ``abc-def-ghi``, ``version`` 1, ``isDefault``, ``isDeleted``, ``createdAt``, ``defaultTags``, and
  each query's ``hasOptionalGroupByFields``/``metrics``).
- ``GET /rules/{id}``: the rule, or ``404 {"errors": ["Not Found"]}`` (the body names no rule, as
  Datadog's does). A deleted rule is gone.
- ``PUT /rules/{id}``: a partial update (a member left out is kept), ``version`` bumped; a
  ``version`` that is not the stored one is ``409``.
- ``DELETE /rules/{id}``: ``204``; a second one is ``404``. Default rules (``isDefault``) are
  refused with ``403``.
- ``GET /rules?page[size]=&page[number]=``: ``{"data": [...], "meta": {"page": ...}}``, at most
  ``STAND_IN_PAGE_MAX`` (default 100, Datadog's) rules a page; page numbers start at 0.

Logs (a read-only generated log stream, one event every three minutes for 30 days before the
stand-in started, all deterministic):

- ``POST /api/v2/logs/events/search``: ``filter.query`` (Datadog search syntax: ``source:``,
  ``@attr.path:``, ``*`` wildcards, ``AND``/``OR``/``NOT``/``-``, parentheses, quotes; a query it
  cannot parse is ``400``), ``filter.from``/``to``, ``page.limit``, ``page.cursor``; answers
  ``data`` and ``meta.page.after``.
- ``POST /api/v2/logs/analytics/aggregate``: a ``count`` ``timeseries`` (``interval``, ``group_by``)
  or ``total`` compute, as the backtest sends it.
- ``GET /api/v1/logs/config/indexes``: one index with 15 days of retention.

Out of band, for a harness that tampers with the tenant (no keys needed):

- ``POST /__stand-in/reset``: forgets every rule.
- ``GET /__stand-in/state``: every rule, deleted ones included.
- ``POST /__stand-in/tamper`` ``{"id": ..., "merge": {...}}`` merges members into the stored rule
  (what a console edit does; ``version`` is bumped), ``{"id": ..., "delete": true}`` deletes it.

Known differences from Datadog: no rate limit (``STAND_IN_RATE_LIMIT=n`` answers ``429`` with
``X-RateLimit-Reset: 1`` to every n-th call that carries keys), no signals, no historical jobs
(``/siem-historical-detections``, so ``native_jobs`` is not served), no Terraform or default rules,
validation is a structural subset of Datadog's. Standard library only.
"""

from __future__ import annotations

import base64
import json
import os
import re
import sys
import threading
import time
from datetime import UTC, datetime, timedelta
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Any
from urllib.parse import parse_qs, unquote, urlsplit

RULES = "/api/v2/security_monitoring/rules"
VALIDATION = RULES + "/validation"
SEARCH = "/api/v2/logs/events/search"
AGGREGATE = "/api/v2/logs/analytics/aggregate"
INDEXES = "/api/v1/logs/config/indexes"
RESET = "/__stand-in/reset"
STATE = "/__stand-in/state"
TAMPER = "/__stand-in/tamper"

API_KEY = os.environ.get("DD_STAND_IN_API_KEY", "dd-api-key")
APP_KEY = os.environ.get("DD_STAND_IN_APP_KEY", "dd-app-key")
PAGE_MAX = int(os.environ.get("STAND_IN_PAGE_MAX", "100"))
RATE_LIMIT = int(os.environ.get("STAND_IN_RATE_LIMIT", "0"))

LOCK = threading.Lock()
RULE_STORE: dict[str, dict[str, Any]] = {}
CALLS = [0]
STARTED = datetime.now(UTC).replace(second=0, microsecond=0)
ALPHABET = "abcdefghijklmnopqrstuvwxyz0123456789"
COUNTER = [0]


def new_id() -> str:
    """An id in Datadog's ``xxx-xxx-xxx`` shape, unique for the run."""
    COUNTER[0] += 1
    number = COUNTER[0] * 7919 + 104729
    chunks = []
    for _ in range(3):
        chunk = ""
        for _ in range(3):
            chunk += ALPHABET[number % 36]
            number //= 36
        chunks.append(chunk)
        number += 12345
    return "-".join(chunks)


def now_ms() -> int:
    return int(time.time() * 1000)


# --- rules -----------------------------------------------------------------

CONDITION_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def refusals(body: Any, *, partial: bool = False) -> list[str]:
    """What Datadog would refuse in a rule body (a structural subset)."""
    if not isinstance(body, dict):
        return ["Invalid request body: a rule is a JSON object"]
    errors: list[str] = []
    if not partial:
        for key in ("name", "type", "queries", "cases", "message", "isEnabled", "options"):
            if key not in body:
                errors.append(f"{key} is required")
    if "name" in body and (not isinstance(body["name"], str) or not body["name"].strip()):
        errors.append("name must be a non-empty string")
    if body.get("type", "log_detection") not in {
        "log_detection",
        "workload_security",
        "signal_correlation",
    }:
        errors.append(f"type: unknown rule type {body.get('type')!r}")
    queries = body.get("queries")
    if queries is not None and (not isinstance(queries, list) or not queries):
        errors.append("queries must be a non-empty list")
    names: set[str] = set()
    if isinstance(queries, list):
        for index, query in enumerate(queries):
            if not isinstance(query, dict) or not isinstance(query.get("query"), str):
                errors.append(f"queries[{index}].query is required")
                continue
            names.add(str(query.get("name") or ""))
    cases = body.get("cases")
    if cases is not None and (not isinstance(cases, list) or not cases):
        errors.append("cases must be a non-empty list")
    if isinstance(cases, list):
        for index, case in enumerate(cases):
            if not isinstance(case, dict) or case.get("status") not in {
                "info",
                "low",
                "medium",
                "high",
                "critical",
            }:
                errors.append(
                    f"cases[{index}].status must be one of info, low, medium, high, critical"
                )
                continue
            condition = case.get("condition")
            if condition and (body.get("options") or {}).get("detectionMethod") != "third_party":
                for word in CONDITION_NAME.findall(str(condition)):
                    if word not in names and word.lower() not in {"then", "and", "or"}:
                        errors.append(f"cases[{index}].condition refers to unknown query {word!r}")
    return errors


OPTION_DEFAULTS: dict[str, dict[str, Any]] = {
    "anomalyDetectionOptions": {
        "bucketDuration": 300,
        "learningDuration": 24,
        "detectionTolerance": 5,
        "instantaneousBaseline": False,
        "instantaneousBaselineTimeoutMinutes": 30,
    },
    "newValueOptions": {
        "learningThreshold": 0,
        "instantaneousBaseline": False,
        "instantaneousBaselineTimeoutMinutes": 30,
    },
}


def stored_form(body: dict[str, Any], version: int, rule_id: str, created: int) -> dict[str, Any]:
    """The rule as Datadog answers it: the body plus what Datadog fills in."""
    rule = json.loads(json.dumps(body))
    rule.update(
        {
            "id": rule_id,
            "version": version,
            "isDefault": False,
            "isDeleted": False,
            "isEnabled": bool(body.get("isEnabled", True)),
            "createdAt": created,
            "updatedAt": now_ms(),
            "creationAuthorId": 1,
            "updateAuthorId": 1,
            "hasExtendedTitle": bool(body.get("hasExtendedTitle", False)),
            "defaultTags": [],
        }
    )
    rule.setdefault("tags", [])
    rule.setdefault("filters", [])
    rule.setdefault("groupSignalsBy", [])
    for query in rule.get("queries") or []:
        if isinstance(query, dict):
            query.setdefault("hasOptionalGroupByFields", False)
            query.setdefault("metrics", [])
    options = rule.get("options")
    if isinstance(options, dict):
        # What Datadog stores for an option a rule leaves out (read back from real rules).
        for member, defaults in OPTION_DEFAULTS.items():
            if isinstance(options.get(member), dict):
                for name, value in defaults.items():
                    options[member].setdefault(name, value)
        if isinstance(options.get("impossibleTravelOptions"), dict):
            options["impossibleTravelOptions"].setdefault("detectIpTransition", False)
        if options.get("detectionMethod") == "anomaly_detection":
            options["evaluationWindow"] = 1800
    return rule


# --- the log stream ---------------------------------------------------------

STEP = 180  # seconds between two generated events
SPAN = timedelta(days=30)
SOURCES = ["cloudtrail", "okta", "windows"]
NAMES = {"cloudtrail": "ConsoleLogin", "okta": "user.session.start", "windows": "process-create"}
HOSTS = ["ws-01", "ws-02", "srv-01", "srv-02"]


def event_at(k: int) -> dict[str, Any]:
    """The k-th event, k counted in steps from the epoch: a pure function of k."""
    at = datetime.fromtimestamp(k * STEP, UTC)
    source = SOURCES[k % 3]
    failure = k % 4 == 0
    user = f"user{k % 7}"
    return {
        "id": "AAAA" + base64.urlsafe_b64encode(str(k).encode()).decode().rstrip("="),
        "type": "log",
        "attributes": {
            "timestamp": at.strftime("%Y-%m-%dT%H:%M:%S.000Z"),
            "host": HOSTS[k % 4],
            "service": source,
            "status": "warn" if failure else "info",
            "message": f"{source} {NAMES[source]} {'failed' if failure else 'ok'} for {user}",
            "tags": [f"source:{source}", "env:stand-in"],
            "attributes": {
                "evt": {"name": NAMES[source], "outcome": "Failure" if failure else "Success"},
                "usr": {"name": user},
                "network": {"client": {"ip": f"198.51.100.{k % 50}"}},
            },
        },
        "_source": source,
    }


def lookup(event: dict[str, Any], key: str) -> list[str]:
    """The values of a facet: ``@a.b`` is an attribute path, a bare name a reserved member."""
    attributes = event["attributes"]
    if key.startswith("@"):
        node: Any = attributes["attributes"]
        for part in key[1:].split("."):
            if not isinstance(node, dict) or part not in node:
                return []
            node = node[part]
        return [str(node)]
    if key == "source":
        return [event["_source"]]
    if key in {"host", "service", "status", "message"}:
        return [str(attributes[key])]
    for tag in attributes["tags"]:
        name, _, value = tag.partition(":")
        if name == key:
            return [value]
    return []


TOKENS = re.compile(r'\s*(\(|\)|"(?:[^"\\]|\\.)*"|[^\s()]+)')


def tokenize(text: str) -> list[str]:
    tokens: list[str] = []
    position = 0
    while position < len(text):
        found = TOKENS.match(text, position)
        if not found:
            if text[position:].strip() == "":
                break
            raise ValueError(f"cannot read the query at offset {position}")
        tokens.append(found.group(1))
        position = found.end()
    # A quote that never closed is a term that starts with a quote.
    for token in tokens:
        if token.count('"') % 2 == 1:
            raise ValueError("unterminated quote in the query")
    return tokens


def wildcard(pattern: str) -> re.Pattern[str]:
    return re.compile(
        "^" + ".*".join(re.escape(part) for part in pattern.split("*")) + "$", re.IGNORECASE
    )


def compile_query(text: str):
    """A predicate over events for Datadog's search syntax (a practical subset)."""
    tokens = tokenize(text)
    position = [0]

    def peek() -> str | None:
        return tokens[position[0]] if position[0] < len(tokens) else None

    def take() -> str:
        token = tokens[position[0]]
        position[0] += 1
        return token

    def parse_or():
        left = parse_and()
        while peek() == "OR":
            take()
            right = parse_and()
            left = (lambda a, b: lambda e: a(e) or b(e))(left, right)
        return left

    def parse_and():
        left = parse_not()
        while peek() is not None and peek() not in {"OR", ")"}:
            if peek() == "AND":
                take()
            right = parse_not()
            left = (lambda a, b: lambda e: a(e) and b(e))(left, right)
        return left

    def parse_not():
        token = peek()
        if token is None or token in {"OR", "AND", ")"}:
            raise ValueError("the query ends where a term is expected")
        if token == "NOT" or token == "-":
            take()
            inner = parse_not()
            return lambda e: not inner(e)
        if token.startswith("-") and len(token) > 1:
            tokens[position[0]] = token[1:]
            inner = parse_not()
            return lambda e: not inner(e)
        return parse_atom()

    def parse_atom():
        token = take()
        if token == "(":
            inner = parse_or()
            if peek() != ")":
                raise ValueError("unbalanced parentheses in the query")
            take()
            return inner
        if token == ")":
            raise ValueError("unbalanced parentheses in the query")
        key, colon, value = token.partition(":")
        if colon and key and not key.startswith('"'):
            value = value.strip('"')
            matcher = wildcard(value) if value else wildcard("*")
            return lambda e: any(matcher.match(v) for v in lookup(e, key))
        needle = token.strip('"').lower()
        return lambda e: needle in e["attributes"]["message"].lower()

    if not tokens:
        return lambda _event: True
    predicate = parse_or()
    if position[0] != len(tokens):
        raise ValueError("unbalanced parentheses in the query")
    return predicate


def parse_time(value: Any, default: datetime) -> datetime:
    if isinstance(value, (int, float)):
        return datetime.fromtimestamp(value / 1000, UTC)
    if isinstance(value, str):
        text = value.strip()
        if text.startswith("now"):
            delta = re.fullmatch(r"now(?:([+-])(\d+)([smhdw]))?", text)
            if delta and delta.group(1):
                unit = {"s": 1, "m": 60, "h": 3600, "d": 86400, "w": 604800}[delta.group(3)]
                seconds = int(delta.group(2)) * unit * (-1 if delta.group(1) == "-" else 1)
                return datetime.now(UTC) + timedelta(seconds=seconds)
            return datetime.now(UTC)
        try:
            return datetime.fromisoformat(text).astimezone(UTC)
        except ValueError:
            pass
    return default


def events_between(start: datetime, end: datetime):
    """Generated events in [start, end], newest first, none from after the stand-in began."""
    newest = min(end, STARTED)
    oldest = max(start, STARTED - SPAN)
    k_high = int(newest.timestamp() // STEP)
    k_low = -int(-oldest.timestamp() // STEP)
    for k in range(k_high, k_low - 1, -1):
        yield event_at(k)


def interval_seconds(text: str) -> int:
    found = re.fullmatch(r"(\d+)([smhdw])", text or "")
    if not found:
        raise ValueError(f"interval {text!r} is not a duration such as 5m")
    return (
        int(found.group(1)) * {"s": 1, "m": 60, "h": 3600, "d": 86400, "w": 604800}[found.group(2)]
    )


# --- the server ---------------------------------------------------------------


class Handler(BaseHTTPRequestHandler):
    server_version = "dd-stand-in"
    sys_version = ""
    protocol_version = "HTTP/1.1"

    def version_string(self) -> str:
        return "dd-stand-in"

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

    def _error(self, status: int, *messages: str) -> None:
        self._send(status, {"errors": list(messages)})

    def _body(self) -> Any:
        length = int(self.headers.get("Content-Length") or 0)
        raw = self.rfile.read(length) if length else b""
        if not raw:
            return None
        try:
            return json.loads(raw)
        except ValueError:
            return ValueError

    def _authorised(self) -> bool:
        if (
            self.headers.get("DD-API-KEY") != API_KEY
            or self.headers.get("DD-APPLICATION-KEY") != APP_KEY
        ):
            self._error(403, "Forbidden")
            return False
        if RATE_LIMIT:
            with LOCK:
                CALLS[0] += 1
                limited = CALLS[0] % RATE_LIMIT == 0
            if limited:
                self._error(429, "Too many requests")
                return False
        return True

    def _route(self, method: str) -> None:
        parts = urlsplit(self.path)
        path = parts.path
        query = parse_qs(parts.query)
        if path.startswith("/__stand-in/"):
            self._out_of_band(method, path)
            return
        if not self._authorised():
            return
        body = self._body() if method in {"POST", "PUT", "PATCH"} else None
        if body is ValueError:
            self._error(400, "Invalid request body: not JSON")
            return
        with LOCK:
            if path == VALIDATION and method == "POST":
                self._validate(body)
            elif path == RULES and method == "POST":
                self._create(body)
            elif path == RULES and method == "GET":
                self._list(query)
            elif path.startswith(RULES + "/"):
                self._one(method, unquote(path[len(RULES) + 1 :]), body)
            elif path == SEARCH and method == "POST":
                self._search(body)
            elif path == AGGREGATE and method == "POST":
                self._aggregate(body)
            elif path == INDEXES and method == "GET":
                self._send(
                    200,
                    {
                        "indexes": [
                            {
                                "name": "main",
                                "num_retention_days": 15,
                                "num_flex_logs_retention_days": 0,
                            }
                        ]
                    },
                )
            else:
                self._error(404, "Not Found")

    def _validate(self, body: Any) -> None:
        errors = refusals(body)
        if errors:
            self._error(400, *errors)
        else:
            self._send(204)

    def _create(self, body: Any) -> None:
        errors = refusals(body)
        if errors:
            self._error(400, *errors)
            return
        rule_id = new_id()
        RULE_STORE[rule_id] = stored_form(body, 1, rule_id, now_ms())
        self._send(200, RULE_STORE[rule_id])

    def _one(self, method: str, rule_id: str, body: Any) -> None:
        rule = RULE_STORE.get(rule_id)
        if rule is None or rule.get("isDeleted"):
            self._error(404, "Not Found")
            return
        if method == "GET":
            self._send(200, rule)
        elif method == "PUT":
            self._update(rule, body)
        elif method == "DELETE":
            if rule.get("isDefault"):
                self._error(403, "Default rules cannot be deleted")
            else:
                del RULE_STORE[rule_id]
                self._send(204)
        else:
            self._error(405, "Method Not Allowed")

    def _update(self, rule: dict[str, Any], body: Any) -> None:
        if not isinstance(body, dict):
            self._error(400, "Invalid request body")
            return
        if rule.get("isDefault"):
            self._error(403, "Default rules cannot be changed")
            return
        if "version" in body and body["version"] != rule["version"]:
            self._error(
                409, f"Rule version {body['version']} is not the current version {rule['version']}"
            )
            return
        errors = refusals(body, partial=True)
        if errors:
            self._error(400, *errors)
            return
        merged = dict(rule.items())
        for key, value in body.items():
            if key == "version":
                continue
            merged[key] = value
        updated = stored_form(
            {k: v for k, v in merged.items() if k not in {"id", "version", "createdAt"}},
            rule["version"] + 1,
            rule["id"],
            rule["createdAt"],
        )
        RULE_STORE[rule["id"]] = updated
        self._send(200, updated)

    def _list(self, query: dict[str, list[str]]) -> None:
        try:
            size = int((query.get("page[size]") or ["10"])[0])
            number = int((query.get("page[number]") or ["0"])[0])
        except ValueError:
            self._error(400, "page[size] and page[number] are integers")
            return
        size = max(1, min(size, PAGE_MAX))
        everything = list(RULE_STORE.values())
        page = everything[number * size : (number + 1) * size]
        self._send(
            200,
            {
                "data": page,
                "meta": {
                    "page": {
                        "total_count": len(everything),
                        "total_filtered_count": len(everything),
                    }
                },
            },
        )

    def _search_filter(self, body: Any):
        if not isinstance(body, dict) or not isinstance(body.get("filter"), dict):
            self._send(
                400,
                {
                    "errors": [
                        {"status": "400", "title": "Bad Request", "detail": "filter is required"}
                    ]
                },
            )
            return None
        flt = body["filter"]
        try:
            predicate = compile_query(str(flt.get("query") or "*"))
        except ValueError as error:
            self._send(
                400,
                {
                    "errors": [
                        {
                            "status": "400",
                            "title": "Bad Request",
                            "detail": f"Invalid query: {error}",
                        }
                    ]
                },
            )
            return None
        start = parse_time(flt.get("from"), datetime.now(UTC) - timedelta(minutes=15))
        end = parse_time(flt.get("to"), datetime.now(UTC))
        return predicate, start, end

    def _search(self, body: Any) -> None:
        found = self._search_filter(body)
        if found is None:
            return
        predicate, start, end = found
        page = body.get("page") or {}
        limit = max(1, min(int(page.get("limit") or 10), 1000))
        skip = 0
        if page.get("cursor"):
            try:
                skip = int(base64.urlsafe_b64decode(page["cursor"] + "==").decode())
            except ValueError:
                self._send(
                    400,
                    {
                        "errors": [
                            {"status": "400", "title": "Bad Request", "detail": "Invalid cursor"}
                        ]
                    },
                )
                return
        matched = (e for e in events_between(start, end) if predicate(e))
        rows = []
        more = False
        for index, event in enumerate(matched):
            if index < skip:
                continue
            if len(rows) == limit:
                more = True
                break
            row = {k: v for k, v in event.items() if k != "_source"}
            rows.append(row)
        meta: dict[str, Any] = {"status": "done", "elapsed": 3, "request_id": "stand-in"}
        if more:
            cursor = base64.urlsafe_b64encode(str(skip + limit).encode()).decode().rstrip("=")
            meta["page"] = {"after": cursor}
        self._send(200, {"data": rows, "meta": meta})

    def _aggregate(self, body: Any) -> None:
        found = self._search_filter(body)
        if found is None:
            return
        predicate, start, end = found
        computes = (body or {}).get("compute") or []
        if (
            not computes
            or not isinstance(computes[0], dict)
            or computes[0].get("aggregation") != "count"
        ):
            self._send(
                400,
                {
                    "errors": [
                        {"status": "400", "title": "Bad Request", "detail": "compute needs a count"}
                    ]
                },
            )
            return
        compute = computes[0]
        facets = [g["facet"] for g in (body.get("group_by") or [])]
        matched = [e for e in events_between(start, end) if predicate(e)]
        if compute.get("type") == "total":
            groups: dict[tuple[str, ...], int] = {}
            for event in matched:
                key = tuple((lookup(event, f) or [""])[0] for f in facets)
                groups[key] = groups.get(key, 0) + 1
            if not facets:
                groups = {(): len(matched)}
            buckets = [
                {"by": dict(zip(facets, key, strict=False)), "computes": {"c0": count}}
                for key, count in groups.items()
            ]
        else:
            try:
                width = interval_seconds(str(compute.get("interval") or "5m"))
            except ValueError as error:
                self._send(
                    400,
                    {"errors": [{"status": "400", "title": "Bad Request", "detail": str(error)}]},
                )
                return
            series: dict[tuple[str, ...], dict[int, int]] = {}
            for event in matched:
                key = tuple((lookup(event, f) or [""])[0] for f in facets)
                stamp = int(datetime.fromisoformat(event["attributes"]["timestamp"]).timestamp())
                slot = stamp // width * width
                series.setdefault(key, {})
                series[key][slot] = series[key].get(slot, 0) + 1
            buckets = [
                {
                    "by": dict(zip(facets, key, strict=False)),
                    "computes": {
                        "c0": [
                            {
                                "time": datetime.fromtimestamp(slot, UTC).strftime(
                                    "%Y-%m-%dT%H:%M:%SZ"
                                ),
                                "value": count,
                            }
                            for slot, count in sorted(slots.items())
                        ]
                    },
                }
                for key, slots in series.items()
            ]
        self._send(
            200,
            {"data": {"buckets": buckets}, "meta": {"status": "done", "request_id": "stand-in"}},
        )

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
                    rule["version"] += 1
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
