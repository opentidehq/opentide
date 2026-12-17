"""A stateful stand-in Google Security Operations (Chronicle API v1) tenant.

Started on a free loopback port (printed on the first line of stdout). A tenant reaches it with
``endpoint = "http://127.0.0.1:<port>"`` in its ``setup`` (the connector sends to ``endpoint``
instead of ``https://<location>-chronicle.googleapis.com``) and a service-account key whose
``token_uri`` is ``http://127.0.0.1:<port>/token`` (see ``test_google_secops_tenant.py``, which
builds one from the throwaway key the connector's own tests use). Application Default Credentials
work too: an ``authorized_user`` file with the same ``token_uri``, named by
``GOOGLE_APPLICATION_CREDENTIALS``.

Authentication, as Google's token endpoint does it:

- ``POST /token`` (form encoded): ``grant_type=urn:ietf:params:oauth:grant-type:jwt-bearer`` with an
  ``assertion`` JWT whose ``iss`` is ``GSO_STAND_IN_CLIENT_EMAIL`` (default
  ``deploy@acme.iam.gserviceaccount.com``), ``aud`` is this ``/token`` URL, ``scope`` is
  ``https://www.googleapis.com/auth/cloud-platform`` and ``exp`` is in the future; or
  ``grant_type=refresh_token`` with ``GSO_STAND_IN_REFRESH_TOKEN`` (default ``stand-in-refresh``)
  and client id/secret ``stand-in-client``/``stand-in-secret``. Answers ``{"access_token",
  "expires_in": 3599, "token_type": "Bearer"}`` or ``400 invalid_grant``. **The JWT signature is not
  verified** (no RSA in the standard library).
- Every API call needs ``Authorization: Bearer <token it issued>``; else ``401`` with Google's
  ``{"error": {"code": 401, "message": ..., "status": "UNAUTHENTICATED"}}``.

Chronicle API v1, under ``/v1/projects/{p}/locations/{l}/instances/{i}`` (any instance; the rules of
each are kept apart):

- ``POST :verifyRuleText`` ``{ruleText}`` -> ``{"success", "compilationDiagnostics",
  "allowedRunFrequencies"}`` after a structural check of the YARA-L text (a ``rule name {`` header,
  ``events:`` and ``condition:`` sections, balanced braces, condition variables declared in
  ``events``).
- ``POST /rules`` ``{text, scope?}`` -> the rule (``name`` ``.../rules/ru_<uuid>``, ``revisionId``,
  ``displayName``, ``text``, ``etag``, ``type``, ``createTime``, ``compilationState``); the text is
  verified first (``400 INVALID_ARGUMENT``); a rule name already used is ``409 ALREADY_EXISTS``; its
  deployment starts ``enabled: false, alerting: false, archived: false``.
- ``GET /rules/{id}?view=FULL``, ``PATCH /rules/{id}?updateMask=text|scope`` (an ``etag`` that is
  not current is ``409 ABORTED``; an archived rule is ``400 FAILED_PRECONDITION``), ``DELETE
  /rules/{id}`` (``force`` is accepted and ignored), ``GET /rules?pageSize&pageToken`` (``rules``
  and ``nextPageToken``; at most ``STAND_IN_PAGE_MAX``, default 1000, a page).
- ``GET|PATCH /rules/{id}/deployment`` (``updateMask`` of ``enabled``, ``alerting``,
  ``runFrequency``, ``archived``): a rule with a ``match`` section allows ``HOURLY``/``DAILY``, a
  single-event rule also ``LIVE``; an archived rule cannot be enabled and a rule must be disabled to
  be archived.
- ``GET :udmSearch`` (``query``, ``queryDialect=YL2``, ``timeRange.*``, ``limit``) over a generated
  UDM stream (one event every three minutes for 30 days before start); filter searches only
  (``metadata.event_type = "X" and principal.hostname =~ /re/``).
- ``POST /v1alpha/.../legacy:legacyRunTestRule`` ``{text, timeRange, maxResults}``: a streamed
  answer (a JSON array of messages) with one detection per generated event the rule's ``events``
  conditions match.

Out of band (no token): ``POST /__stand-in/reset``, ``GET /__stand-in/state``, ``POST
/__stand-in/tamper`` with ``{"id": "ru_...", "text"?: ..., "deployment"?: {...}}`` (a console edit)
or ``{"id": ..., "delete": true}``.

Known differences from Chronicle: no rule revisions (``revisionId`` changes, old ones cannot be
read), no detections, no ``force`` semantics, no quota; the YARA-L check is far smaller than
Google's compiler; ``udmSearch`` has no statistics and ``legacyRunTestRule`` counts one detection
per matching event whatever the ``match`` window. Standard library only.
"""

from __future__ import annotations

import base64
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

TOKEN = "/token"
RESET = "/__stand-in/reset"
STATE = "/__stand-in/state"
TAMPER = "/__stand-in/tamper"
SCOPE = "https://www.googleapis.com/auth/cloud-platform"
INSTANCE = re.compile(r"^/(v1|v1alpha)/(projects/[^/]+/locations/[^/]+/instances/[^/:]+)(.*)$")

CLIENT_EMAIL = os.environ.get("GSO_STAND_IN_CLIENT_EMAIL", "deploy@acme.iam.gserviceaccount.com")
REFRESH_TOKEN = os.environ.get("GSO_STAND_IN_REFRESH_TOKEN", "stand-in-refresh")
PAGE_MAX = int(os.environ.get("STAND_IN_PAGE_MAX", "1000"))

LOCK = threading.Lock()
RULES: dict[str, dict[str, dict[str, Any]]] = {}  # instance -> rule id -> {"rule", "deployment"}
TOKENS: dict[str, float] = {}
STARTED = datetime.now(UTC).replace(second=0, microsecond=0)


def google_error(status: int, code: str, message: str) -> tuple[int, dict[str, Any]]:
    return status, {"error": {"code": status, "message": message, "status": code}}


# --- YARA-L ----------------------------------------------------------------

HEADER = re.compile(r"\brule\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{")
SECTION = re.compile(r"^\s*(meta|events|match|outcome|condition|options):", re.MULTILINE)


def sections(text: str) -> dict[str, str]:
    found = list(SECTION.finditer(text))
    result: dict[str, str] = {}
    for index, match in enumerate(found):
        end = found[index + 1].start() if index + 1 < len(found) else text.rstrip().rfind("}")
        result[match.group(1)] = text[match.end() : end]
    return result


def verify_text(text: Any) -> tuple[list[dict[str, Any]], bool]:
    """Diagnostics for a rule text and whether it has a ``match`` section."""
    if not isinstance(text, str) or not text.strip():
        return [diag("rule text is empty", 1, 1)], False
    errors: list[dict[str, Any]] = []
    header = HEADER.search(text)
    if not header:
        return [diag("expected `rule <name> {`", 1, 1)], False
    if text.count("{") != text.count("}"):
        errors.append(diag("unbalanced braces", text.count("\n") + 1, 1))
    parts = sections(text)
    for needed in ("events", "condition"):
        if needed not in parts:
            errors.append(diag(f"the rule has no `{needed}:` section", 1, 1))
    events = parts.get("events", "")
    declared = set(re.findall(r"(\$[A-Za-z_][A-Za-z0-9_]*)\.", events)) | set(
        re.findall(r"(\$[A-Za-z_][A-Za-z0-9_]*)\s*=", events)
    )
    for variable in re.findall(r"\$[A-Za-z_][A-Za-z0-9_]*", parts.get("condition", "")):
        if variable not in declared:
            line = text[: text.find(variable, text.find("condition:"))].count("\n") + 1
            errors.append(diag(f"undeclared variable {variable}", line, 1))
    if "match" in parts and not re.search(r"\bover\s+\d+\s*[smhd]\b", parts["match"]):
        errors.append(
            diag(
                "a match section needs `over <window>`",
                text[: text.find("match:")].count("\n") + 1,
                1,
            )
        )
    return errors, "match" in parts


def diag(message: str, line: int, column: int) -> dict[str, Any]:
    return {
        "message": message,
        "position": {
            "startLine": line,
            "startColumn": column,
            "endLine": line,
            "endColumn": column + 1,
        },
        "severity": "ERROR",
    }


def rule_name(text: str) -> str:
    found = HEADER.search(text)
    return found.group(1) if found else ""


def allowed_frequencies(multi_event: bool) -> list[str]:
    if multi_event:
        return ["HOURLY", "HOURLY_CUSTOMIZABLE", "DAILY"]
    return ["LIVE", "LIVE_CUSTOMIZABLE", "HOURLY", "HOURLY_CUSTOMIZABLE", "DAILY"]


# --- UDM stream --------------------------------------------------------------

STEP = 180
SPAN = timedelta(days=30)
TYPES = ["USER_LOGIN", "PROCESS_LAUNCH", "NETWORK_CONNECTION", "USER_LOGIN"]
USERS = ["alice", "bob", "carol", "dave"]


def udm_at(k: int) -> dict[str, Any]:
    when = datetime.fromtimestamp(k * STEP, UTC)
    kind = TYPES[k % 4]
    event: dict[str, Any] = {
        "metadata": {"eventTimestamp": when.strftime("%Y-%m-%dT%H:%M:%SZ"), "eventType": kind},
        "principal": {"hostname": f"host-{k % 6}.example.com", "user": {"userid": USERS[k % 4]}},
    }
    if kind == "PROCESS_LAUNCH":
        event["target"] = {
            "process": {
                "file": {
                    "fullPath": "C:\\Windows\\System32\\cmd.exe"
                    if k % 8 == 1
                    else "C:\\Tools\\a.exe"
                }
            }
        }
    elif kind == "NETWORK_CONNECTION":
        event["target"] = {"ip": [f"203.0.113.{k % 90}"], "port": 443}
    else:
        event["securityResult"] = [{"action": ["BLOCK" if k % 3 == 0 else "ALLOW"]}]
    return event


SNAKE = {
    "event_type": "eventType",
    "full_path": "fullPath",
    "event_timestamp": "eventTimestamp",
}


def get_path(event: dict[str, Any], path: str) -> list[str]:
    node: Any = event
    for part in path.split("."):
        part = SNAKE.get(part, part)
        if isinstance(node, list):
            node = [n.get(part) for n in node if isinstance(n, dict)]
            node = [n for n in node if n is not None]
            if not node:
                return []
            continue
        if not isinstance(node, dict) or part not in node:
            return []
        node = node[part]
    values = node if isinstance(node, list) else [node]
    flat: list[str] = []
    for value in values:
        flat.extend(str(v) for v in value) if isinstance(value, list) else flat.append(str(value))
    return flat


CLAUSE = re.compile(
    r"""^\s*(?:\$[A-Za-z_][A-Za-z0-9_]*\.)?([A-Za-z0-9_.]+)\s*(!=|=~|=)\s*("(?:[^"\\]|\\.)*"|/(?:[^/\\]|\\.)*/)\s*(nocase)?\s*$"""
)


def udm_predicate(conditions: str):
    """A predicate for ``a = "x" and b =~ /y/`` conditions; ``None`` for a condition it cannot
    read."""
    clauses = [c for c in re.split(r"\s+and\s+|\n", conditions, flags=re.IGNORECASE) if c.strip()]
    tests = []
    for clause in clauses:
        found = CLAUSE.match(clause)
        if not found:
            return None
        path, operator, operand, nocase = found.groups()
        flags = re.IGNORECASE if nocase else 0
        if operand.startswith("/"):
            regex = re.compile(operand[1:-1], flags | re.IGNORECASE if operator == "=~" else flags)
            test = (lambda p, r: lambda e: any(r.search(v) for v in get_path(e, p)))(path, regex)
        else:
            literal = operand[1:-1]
            if operator == "=~":
                regex = re.compile(literal, flags)
                test = (lambda p, r: lambda e: any(r.search(v) for v in get_path(e, p)))(
                    path, regex
                )
            else:
                test = (
                    lambda p, v, f: (
                        lambda e: any(
                            (x.lower() == v.lower()) if f else x == v for x in get_path(e, p)
                        )
                    )
                )(path, literal, bool(nocase))
        if operator == "!=":
            test = (lambda t: lambda e: not t(e))(test)
        tests.append(test)
    return lambda e: all(t(e) for t in tests)


def parse_time(value: Any, default: datetime) -> datetime:
    if isinstance(value, str):
        try:
            return datetime.fromisoformat(value).astimezone(UTC)
        except ValueError:
            pass
    return default


def stream(start: datetime, end: datetime):
    newest, oldest = min(end, STARTED), max(start, STARTED - SPAN)
    for k in range(int(newest.timestamp() // STEP), -int(-oldest.timestamp() // STEP) - 1, -1):
        yield k, udm_at(k)


# --- the server ----------------------------------------------------------------


class Handler(BaseHTTPRequestHandler):
    server_version = "gso-stand-in"
    sys_version = ""
    protocol_version = "HTTP/1.1"

    def version_string(self) -> str:
        return "gso-stand-in"

    def log_message(self, format: str, *args: Any) -> None:
        if os.environ.get("STAND_IN_LOG"):
            sys.stderr.write(
                f"{time.strftime('%H:%M:%S')} {self.command} {self.path} -> "
                f"{args[1] if len(args) > 1 else ''}\n"
            )

    def _send(self, status: int, payload: object | None = None) -> None:
        body = b"" if payload is None else json.dumps(payload).encode()
        if os.environ.get("STAND_IN_LOG") == "2":
            sys.stderr.write(f"  response {status}: {body[:600].decode()}\n")
        self.send_response(status)
        if body:
            self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _fail(self, status: int, code: str, message: str) -> None:
        status, payload = google_error(status, code, message)
        self._send(status, payload)

    def _raw(self) -> bytes:
        length = int(self.headers.get("Content-Length") or 0)
        raw = self.rfile.read(length) if length else b""
        if os.environ.get("STAND_IN_LOG") == "2":
            sys.stderr.write(
                f"  request {self.command} {self.path}: {raw[:600].decode(errors='replace')}\n"
            )
        return raw

    def _json(self, raw: bytes) -> Any:
        if not raw:
            return {}
        try:
            return json.loads(raw)
        except ValueError:
            return None

    def _route(self, method: str) -> None:
        parts = urlsplit(self.path)
        path = parts.path
        raw = self._raw() if method in {"POST", "PATCH", "PUT"} else b""
        if path.startswith("/__stand-in/"):
            self._out_of_band(method, path, raw)
            return
        if path == TOKEN and method == "POST":
            self._token(raw)
            return
        header = self.headers.get("Authorization") or ""
        token = header[7:] if header.startswith("Bearer ") else ""
        if TOKENS.get(token, 0) < time.time():
            self._fail(
                401,
                "UNAUTHENTICATED",
                "Request had invalid authentication credentials. Expected OAuth 2 access token.",
            )
            return
        match = INSTANCE.match(path)
        if not match:
            self._fail(404, "NOT_FOUND", f"Method not found: {path}")
            return
        version, instance, rest = match.groups()
        query = {k: v[0] for k, v in parse_qs(parts.query).items()}
        with LOCK:
            self._dispatch(method, version, instance, unquote(rest), query, raw)

    def _token(self, raw: bytes) -> None:
        form = {k: v[0] for k, v in parse_qs(raw.decode()).items()}
        host = self.headers.get("Host", "")
        problem = None
        if form.get("grant_type") == "urn:ietf:params:oauth:grant-type:jwt-bearer":
            try:
                head, payload, _signature = form["assertion"].split(".")
                claims = json.loads(base64.urlsafe_b64decode(payload + "=" * (-len(payload) % 4)))
                json.loads(base64.urlsafe_b64decode(head + "=" * (-len(head) % 4)))
            except (KeyError, ValueError):
                claims = None
                problem = "Invalid JWT: not a signed assertion"
            if claims is not None:
                if claims.get("iss") != CLIENT_EMAIL:
                    problem = "Invalid JWT: unknown issuer"
                elif claims.get("scope") != SCOPE:
                    problem = "Invalid JWT: invalid scope"
                elif not str(claims.get("aud", "")).endswith(f"{host}{TOKEN}"):
                    problem = "Invalid JWT: audience is not this token endpoint"
                elif claims.get("exp", 0) < time.time():
                    problem = "Invalid JWT: Token must be a short-lived token and in a reasonable timeframe"  # noqa: E501 -- Google's own text
        elif form.get("grant_type") == "refresh_token":
            if (
                form.get("refresh_token") != REFRESH_TOKEN
                or form.get("client_secret") != "stand-in-secret"
            ):
                problem = "Bad Request"
        else:
            self._send(
                400, {"error": "unsupported_grant_type", "error_description": "Invalid grant_type"}
            )
            return
        if problem:
            self._send(400, {"error": "invalid_grant", "error_description": problem})
            return
        token = "ya29." + secrets.token_urlsafe(32)
        TOKENS[token] = time.time() + 3599
        self._send(200, {"access_token": token, "expires_in": 3599, "token_type": "Bearer"})

    # -- API ---------------------------------------------------------------

    def _dispatch(
        self, method: str, version: str, instance: str, rest: str, query: dict[str, str], raw: bytes
    ) -> None:
        store = RULES.setdefault(instance, {})
        body = self._json(raw)
        if body is None:
            self._fail(400, "INVALID_ARGUMENT", "Invalid JSON payload received.")
            return
        if rest == ":verifyRuleText" and method == "POST":
            errors, multi = verify_text(body.get("ruleText"))
            self._send(
                200,
                {
                    "success": not errors,
                    "compilationDiagnostics": errors,
                    "allowedRunFrequencies": allowed_frequencies(multi) if not errors else [],
                },
            )
        elif rest == ":udmSearch" and method == "GET":
            self._udm_search(query)
        elif rest == "/legacy:legacyRunTestRule" and method == "POST" and version == "v1alpha":
            self._test_rule(body)
        elif rest == "/rules" and method == "POST":
            self._create(instance, store, body)
        elif rest == "/rules" and method == "GET":
            self._list(instance, store, query)
        elif rest.startswith("/rules/"):
            tail = rest[len("/rules/") :]
            rule_id, _, sub = tail.partition("/")
            entry = store.get(rule_id)
            if entry is None:
                self._fail(404, "NOT_FOUND", f"Rule {instance}/rules/{rule_id} not found")
            elif sub == "" and method == "GET":
                self._send(200, entry["rule"])
            elif sub == "" and method == "PATCH":
                self._patch_rule(entry, query, body)
            elif sub == "" and method == "DELETE":
                del store[rule_id]
                self._send(200, {})
            elif sub == "deployment" and method == "GET":
                self._send(200, entry["deployment"])
            elif sub == "deployment" and method == "PATCH":
                self._patch_deployment(entry, query, body)
            else:
                self._fail(404, "NOT_FOUND", f"Method not found: {method} {rest}")
        else:
            self._fail(404, "NOT_FOUND", f"Method not found: {method} {rest}")

    def _create(
        self, instance: str, store: dict[str, dict[str, Any]], body: dict[str, Any]
    ) -> None:
        text = body.get("text")
        errors, multi = verify_text(text)
        if errors:
            self._fail(
                400,
                "INVALID_ARGUMENT",
                "compilation failed: " + "; ".join(e["message"] for e in errors),
            )
            return
        name = rule_name(text)
        if any(e["rule"]["displayName"] == name for e in store.values()):
            self._fail(409, "ALREADY_EXISTS", f"A rule with the display name {name} already exists")
            return
        rule_id = f"ru_{uuid.uuid4()}"
        now = datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%S.%fZ")
        rule = {
            "name": f"{instance}/rules/{rule_id}",
            "revisionId": f"v_{int(time.time())}_{time.time_ns() % 10**9:09d}",
            "displayName": name,
            "text": text,
            "author": "stand-in",
            "severity": {"displayName": "Medium"},
            "metadata": {},
            "createTime": now,
            "revisionCreateTime": now,
            "compilationState": "SUCCEEDED",
            "type": "MULTI_EVENT" if multi else "SINGLE_EVENT",
            "etag": secrets.token_hex(8),
            "allowedRunFrequencies": allowed_frequencies(multi),
        }
        if body.get("scope"):
            rule["scope"] = body["scope"]
        deployment = {
            "name": f"{instance}/rules/{rule_id}/deployment",
            "enabled": False,
            "alerting": False,
            "archived": False,
            "runFrequency": "HOURLY" if multi else "LIVE",
            "executionState": "DEFAULT",
        }
        store[rule_id] = {"rule": rule, "deployment": deployment}
        self._send(200, rule)

    def _list(self, instance: str, store: dict[str, dict[str, Any]], query: dict[str, str]) -> None:
        try:
            size = int(query.get("pageSize") or 100)
            offset = (
                int(base64.urlsafe_b64decode(query["pageToken"] + "==").decode())
                if query.get("pageToken")
                else 0
            )
        except ValueError:
            self._fail(400, "INVALID_ARGUMENT", "invalid pageSize or pageToken")
            return
        size = max(1, min(size, PAGE_MAX))
        rules = [e["rule"] for e in store.values()]
        page = rules[offset : offset + size]
        payload: dict[str, Any] = {"rules": page} if page else {}
        if offset + size < len(rules):
            payload["nextPageToken"] = (
                base64.urlsafe_b64encode(str(offset + size).encode()).decode().rstrip("=")
            )
        self._send(200, payload)

    def _patch_rule(
        self, entry: dict[str, Any], query: dict[str, str], body: dict[str, Any]
    ) -> None:
        rule, deployment = entry["rule"], entry["deployment"]
        mask = query.get("updateMask", "")
        if mask not in {"text", "scope"}:
            self._fail(400, "INVALID_ARGUMENT", f"unsupported updateMask {mask!r}")
            return
        if "etag" in body and body["etag"] != rule["etag"]:
            self._fail(409, "ABORTED", "The rule was modified by another request; read it again")
            return
        if deployment["archived"]:
            self._fail(
                400,
                "FAILED_PRECONDITION",
                "Archived rules cannot be edited; unarchive the rule first",
            )
            return
        if mask == "text":
            errors, multi = verify_text(body.get("text"))
            if errors:
                self._fail(
                    400,
                    "INVALID_ARGUMENT",
                    "compilation failed: " + "; ".join(e["message"] for e in errors),
                )
                return
            rule["text"] = body["text"]
            rule["displayName"] = rule_name(body["text"])
            rule["type"] = "MULTI_EVENT" if multi else "SINGLE_EVENT"
            rule["allowedRunFrequencies"] = allowed_frequencies(multi)
            rule["revisionId"] = f"v_{int(time.time())}_{time.time_ns() % 10**9:09d}"
            rule["revisionCreateTime"] = datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%S.%fZ")
        else:
            if body.get("scope"):
                rule["scope"] = body["scope"]
            else:
                rule.pop("scope", None)
        rule["etag"] = secrets.token_hex(8)
        self._send(200, rule)

    def _patch_deployment(
        self, entry: dict[str, Any], query: dict[str, str], body: dict[str, Any]
    ) -> None:
        rule, deployment = entry["rule"], entry["deployment"]
        fields = [f for f in query.get("updateMask", "").split(",") if f]
        if not fields or any(
            f not in {"enabled", "alerting", "runFrequency", "archived"} for f in fields
        ):
            self._fail(
                400,
                "INVALID_ARGUMENT",
                "updateMask must name enabled, alerting, runFrequency or archived",
            )
            return
        wanted = {f: body.get(f) for f in fields}
        if "runFrequency" in wanted and wanted["runFrequency"] not in rule["allowedRunFrequencies"]:
            self._fail(
                400,
                "INVALID_ARGUMENT",
                f"runFrequency {wanted['runFrequency']} is not allowed for this rule",
            )
            return
        merged = {**deployment, **{k: v for k, v in wanted.items() if v is not None}}
        if merged["archived"] and (merged["enabled"] or merged["alerting"]):
            self._fail(
                400,
                "FAILED_PRECONDITION",
                "A rule must be disabled (enabled and alerting off) to be or stay archived",
            )
            return
        if merged["alerting"] and not merged["enabled"]:
            self._fail(400, "FAILED_PRECONDITION", "A rule cannot alert while it is not enabled")
            return
        deployment.update(merged)
        self._send(200, deployment)

    def _udm_search(self, query: dict[str, str]) -> None:
        text = query.get("query", "")
        predicate = udm_predicate(text)
        if not text.strip() or predicate is None or "match:" in text:
            self._fail(
                400,
                "INVALID_ARGUMENT",
                'the stand-in reads filter searches only: path = "value" and path =~ /re/',
            )
            return
        start = parse_time(query.get("timeRange.startTime"), datetime.now(UTC) - timedelta(hours=1))
        end = parse_time(query.get("timeRange.endTime"), datetime.now(UTC))
        limit = max(1, min(int(query.get("limit") or 100), 10000))
        events, more = [], False
        for k, event in stream(start, end):
            if not predicate(event):
                continue
            if len(events) == limit:
                more = True
                break
            events.append({"name": f"events/stand-in-{k}", "udm": event})
        self._send(200, {"events": events, "moreDataAvailable": more})

    def _test_rule(self, body: dict[str, Any]) -> None:
        text = body.get("text")
        errors, _multi = verify_text(text)
        if errors:
            self._send(
                200,
                [{"error": {"code": 3, "message": "compilation failed: " + errors[0]["message"]}}],
            )
            return
        events_section = sections(text).get("events", "")
        predicate = udm_predicate(events_section)
        if predicate is None:
            self._send(200, [{"progressPercent": 100, "detections": []}])
            return
        window = body.get("timeRange") or {}
        start = parse_time(window.get("startTime"), datetime.now(UTC) - timedelta(days=1))
        end = parse_time(window.get("endTime"), datetime.now(UTC))
        cap = int(body.get("maxResults") or 10000)
        detections = []
        for k, event in stream(start, end):
            if predicate(event):
                at = event["metadata"]["eventTimestamp"]
                detections.append(
                    {"id": f"de_stand-in-{k}", "type": "RULE_DETECTION", "detectionTime": at}
                )
        message: dict[str, Any] = {"progressPercent": 100, "detections": detections[:cap]}
        if len(detections) > cap:
            message["tooManyDetections"] = True
        self._send(200, [message])

    def _out_of_band(self, method: str, path: str, raw: bytes) -> None:
        with LOCK:
            if path == RESET and method == "POST":
                RULES.clear()
                self._send(200, {"reset": True})
            elif path == STATE and method == "GET":
                self._send(200, {inst: list(s.values()) for inst, s in RULES.items()})
            elif path == TAMPER and method == "POST":
                body = self._json(raw) or {}
                for store in RULES.values():
                    entry = store.get(str(body.get("id")))
                    if entry is None:
                        continue
                    if body.get("delete"):
                        del store[body["id"]]
                    else:
                        if "text" in body:
                            entry["rule"]["text"] = body["text"]
                            entry["rule"]["displayName"] = rule_name(body["text"])
                            entry["rule"]["etag"] = secrets.token_hex(8)
                        entry["deployment"].update(body.get("deployment") or {})
                    self._send(200, {"ok": True})
                    return
                self._send(404, {"detail": "no such rule"})
            else:
                self._send(404, {"detail": "no such stand-in route"})

    def do_GET(self) -> None:
        self._route("GET")

    def do_POST(self) -> None:
        self._route("POST")

    def do_PATCH(self) -> None:
        self._route("PATCH")

    def do_DELETE(self) -> None:
        self._route("DELETE")


def main() -> None:
    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    sys.stdout.write(f"{server.server_address[1]}\n")
    sys.stdout.flush()
    server.serve_forever()


if __name__ == "__main__":
    main()
