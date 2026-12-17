"""A stand-in Microsoft Defender tenant: Entra ID's token endpoint and Microsoft Graph's beta
custom detection API (RFC 0021, microsoft-defender-1.0).

The recorder starts it on a free loopback port (printed on the first line of stdout) and
routes ``login.microsoftonline.com`` and ``graph.microsoft.com`` to it. It holds custom
detection rules by their client-provided ``id`` (``opentide-`` and the rule's uuid, #1886):

- ``GET {base}/{id}`` answers a rule it holds as Graph stores it (200; microsoft-defender-1.3,
  Stored rule comparison): with the members Graph writes itself (``createdBy``,
  ``lastModifiedDateTime``, ``schedule.period``, ``impactedAssets``, ...), 24 hours as
  ``P1D``, a lookback the rule did not send as the one Graph fixes for the frequency, and
  the empty entity and action kinds dropped; and 404 for an id it does not hold. It holds
  ``opentide-...0000d2`` with its frequency and host mapping changed on the tenant,
  ``...0000d6`` with an earlier query, and ``...0000d8`` as the deploy sends it; and it
  refuses to read ``...0000d9`` (403, an app registration without the permission), which
  a dry run reports as ``microsoft_defender_rule_unread`` (#3437);
- ``PATCH {base}/{id}`` refuses a query holding ``// refused`` (400), updates a rule it
  holds (200), and answers 404 with no body for an id it does not hold;
- ``POST {base}`` creates the rule under its ``id`` (201), or answers 409 when that id
  exists or another rule holds its display name or alert title; the id ``opentide-...0000d3``
  is created by "another run" when its ``GET`` answers 404, so its ``POST`` meets the 409;
  the rule ``...0000d7`` opentide 1.0.0 left under its bare uuid, renamed since, still holds
  the alert title ``Defender name held rule``;
- ``DELETE {base}/{id}`` deletes a rule (204), or answers 404;
- ``GET {base}`` lists the rules ``generate extract`` imports, in the beta shape, over two
  pages: one opentide deployed (``opentide-<uuid>``) and the copy 1.0.0 left of it under the
  bare uuid, renamed, and two others under a bare uuid (opentide 1.0.0);
- a hunting query returns the columns its ``| project`` names (the default schema
  otherwise); ``whre`` is a syntax error (400), a ``// forbidden`` query a missing
  permission (403), a ``// gateway`` query a proxy's HTML page (502).

Standard library only; deterministic answers.
"""

from __future__ import annotations

import copy
import json
import os
import re
import sys
from datetime import UTC, datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Any
from urllib.parse import parse_qs, urlsplit

TOKEN = "graph-access-token-for-the-stand-in"
RULES = "/beta/security/rules/detectionRules"
HUNTING = "/beta/security/runHuntingQuery"
DEFAULT_SCHEMA = [
    ("Timestamp", "DateTime"),
    ("DeviceId", "String"),
    ("DeviceName", "String"),
    ("ReportId", "Int64"),
]
# The golden deploy's rules as an earlier deploy wrote them (the PATCH body): each kind of
# entity and action sent, empty when unset.
ENTITY_KINDS = [
    "hosts", "accounts", "mailboxes", "files", "processes", "ips", "urls", "dns",
    "registryValues", "mailMessages", "mailClusters", "cloudApplications",
    "oAuthApplications", "securityGroups", "azureResources", "amazonResources",
    "googleCloudResources",
]  # fmt: skip
ACTION_KINDS = [
    "isolateDevices", "collectInvestigationPackages", "runAntivirusScans",
    "initiateInvestigations", "restrictAppExecutions", "allowFiles", "blockFiles",
    "stopAndQuarantineFiles", "disableUsers", "forceUserPasswordResets",
    "markUsersAsCompromised", "softDeleteEmails", "hardDeleteEmails",
    "moveEmailsToDeletedItems", "moveEmailsToInbox", "moveEmailsToJunk",
]  # fmt: skip
GOLDEN = "A rule the Microsoft Defender stand-in tenant receives in a deploy that sends; "


def _written(
    name: str, said: str, query: str, frequency: str, lookback: str, host: dict[str, str]
) -> dict[str, Any]:
    """A golden rule as a deploy's PATCH wrote it: *said* ends its description."""
    entities: dict[str, list[Any]] = {kind: [] for kind in ENTITY_KINDS}
    entities["hosts"] = [host]
    description = GOLDEN + said + "\n"
    return {
        "displayName": name,
        "description": description,
        "status": "enabled",
        "queryCondition": {"queryText": query},
        "schedule": {"frequency": frequency, "lookback": lookback},
        "detectionAction": {
            "alertTemplate": {
                "title": name,
                "description": description,
                "severity": "high",
                "entityMappings": entities,
                "customDetails": {},
                "eventGroupingKind": "alertPerEvent",
            },
            "automatedActions": {kind: [] for kind in ACTION_KINDS},
            "organizationalScope": {"deviceGroups": []},
            "incidentConfiguration": {"isExcludedFromIncidentCorrelation": False},
        },
    }


# The rules the tenant holds, by id: the golden deploy's rule d2, whose frequency and host
# mapping an analyst changed on the tenant; d6 with the query it had before; d8 as the
# deploy sends it; and a rule opentide 1.0.0 deployed under its bare uuid, renamed since,
# whose alert title is still the one the golden deploy's rule d7 sends (#1886).
CREATED: dict[str, dict[str, Any]] = {
    "opentide-00000000-0000-4000-8047-0000000000d2": _written(
        "Defender update rule",
        "the tenant holds it with its frequency and host mapping changed on the tenant: "
        "a GET, then one PATCH naming both.",
        "DeviceProcessEvents\n| take 1\n",
        "PT3H",
        "PT4H",
        {"deviceIdColumn": "DeviceId", "nameColumn": "DeviceName"},
    ),
    "opentide-00000000-0000-4000-8047-0000000000d6": _written(
        "Defender refused rule",
        "the tenant holds an earlier query and refuses the update (400): the rule fails and "
        "the run goes on.",
        "DeviceProcessEvents\n| take 1\n",
        "PT1H",
        "PT4H",
        {"deviceIdColumn": "DeviceId"},
    ),
    "opentide-00000000-0000-4000-8047-0000000000d8": _written(
        "Defender unchanged rule",
        "the tenant holds it as the body has it, in Graph's own form (P1D for 24 hours, empty "
        "kinds dropped, the members Graph writes): a GET, and nothing written.",
        "DeviceProcessEvents\n| take 1\n",
        "PT24H",
        "P30D",
        {"deviceIdColumn": "DeviceId"},
    ),
    "00000000-0000-4000-8047-0000000000d7": {
        "displayName": "Defender name held rule (1.0.0)",
        "detectionAction": {"alertTemplate": {"title": "Defender name held rule"}},
    },
}
SEED = copy.deepcopy(CREATED)
#: ``STAND_IN_LIFECYCLE=1``: ``GET {base}`` lists the rules the tenant holds (what a deploy wrote,
#: and the seeded ones) in pages of ``STAND_IN_PAGE_SIZE`` (default 50) joined by ``$skiptoken``
#: offsets, in place of the fixed extract set.
LIFECYCLE = bool(os.environ.get("STAND_IN_LIFECYCLE"))
PAGE_SIZE = int(os.environ.get("STAND_IN_PAGE_SIZE") or 50)
# Ids whose GET Graph refuses (403): a dry run warns that it could not read them (#3437).
READ_REFUSED = {"opentide-00000000-0000-4000-8047-0000000000d9"}
# Ids another run creates as soon as this run's GET has found none.
RACING = {"opentide-00000000-0000-4000-8047-0000000000d3"}
# How Graph stores a frequency, and the `period` it derives from it.
FREQUENCIES = {
    "PT0S": ("PT0S", "0"),
    "PT0H": ("PT0S", "0"),
    "PT1H": ("PT1H", "1H"),
    "PT3H": ("PT3H", "3H"),
    "PT12H": ("PT12H", "12H"),
    "PT24H": ("P1D", "24H"),
    "P1D": ("P1D", "24H"),
}
# The lookback Graph fixes for a frequency when the rule sends none.
LOOKBACKS = {"0": "PT0S", "1H": "PT4H", "3H": "PT12H", "12H": "P2D", "24H": "P30D"}
# The impacted asset Graph mirrors from a host mapping.
IMPACTED_DEVICE = {
    "@odata.type": "#microsoft.graph.security.impactedDeviceAsset",
    "identifier": "deviceId",
}


def _filled(members: dict[str, Any]) -> dict[str, Any]:
    """*members* without the empty ones, as Graph answers the kinds a rule leaves empty."""
    return {key: value for key, value in members.items() if value not in ([], {}, None, "")}


def _stored(remote: str, rule: dict[str, Any]) -> dict[str, Any]:
    """*rule* as Graph answers ``GET {base}/{id}``: its own members and forms."""
    schedule = dict(rule.get("schedule", {}))
    frequency, period = FREQUENCIES.get(schedule.get("frequency", ""), ("PT1H", "1H"))
    schedule.update(
        frequency=frequency,
        lookback=schedule.get("lookback") or LOOKBACKS[period],
        period=period,
        nextRunDateTime="2099-01-01T01:00:00Z",
    )
    action = dict(rule.get("detectionAction", {}))
    template = dict(action.get("alertTemplate", {}))
    entities = _filled(template.get("entityMappings", {}))
    template.update(
        entityMappings=entities,
        category=None,
        mitreTechniques=[],
        impactedAssets=[IMPACTED_DEVICE] if "hosts" in entities else [],
    )
    action.update(alertTemplate=template)
    for kinds in ("automatedActions", "organizationalScope"):
        if kinds in action:
            action[kinds] = _filled(action[kinds])
    stored = {key: value for key, value in rule.items() if key != "id"}
    stored.update(
        schedule=schedule,
        detectionAction=_filled(action),
        queryCondition={
            **rule.get("queryCondition", {}),
            "lastModifiedDateTime": "2099-01-01T00:00:00Z",
        },
    )
    return {
        "id": remote,
        **stored,
        "isEnabled": rule.get("status") == "enabled",
        "detectorId": "00000000-0000-0000-0000-000000000000",
        "contentProvenance": None,
        "createdBy": "00000000-0000-4000-8000-00000000c11d",
        "createdDateTime": "2099-01-01T00:00:00Z",
        "lastModifiedBy": "00000000-0000-4000-8000-00000000c11d",
        "lastModifiedDateTime": "2099-01-01T00:00:00Z",
        "lastRunDetails": None,
    }


def _held(rule: dict[str, Any]) -> set[str]:
    """The display name and alert title *rule* holds: Graph refuses another rule either."""
    title = rule.get("detectionAction", {}).get("alertTemplate", {}).get("title")
    return {name for name in (rule.get("displayName"), title) if name}


def _row(names: list[str], number: int) -> dict[str, Any]:
    values = {
        "Timestamp": f"2026-10-27T07:5{number}:00.0000000Z",
        "DeviceId": f"dev-{number}",
        "DeviceName": f"ws-{number}.contoso.example",
        "ReportId": 1000 + number,
    }
    return {name: values.get(name, f"{name.lower()}-{number}") for name in names}


SPAN = re.compile(r"opentide_at >= datetime\(([^)]+)\) and opentide_at < datetime\(([^)]+)\)")


def _replay(query: str) -> dict[str, Any] | None:
    """The answer to a backtest's query (``STAND_IN_LIFECYCLE=1``), or ``None`` for any other.

    For a span, one event at its middle (the rows) or one bin at its start with a count of one (the
    bins); the columns are the ones the query's last line names, bracket quoted.
    """
    span = SPAN.search(query)
    if span is None:
        return None

    def moment(text: str) -> datetime:
        return datetime.fromisoformat(text.replace("Z", "+00:00"))

    def stamp(value: datetime) -> str:
        return value.astimezone(UTC).strftime("%Y-%m-%dT%H:%M:%S.0000000Z")

    start, end = moment(span.group(1)), moment(span.group(2))
    tail = query.rsplit("\n", 1)[-1]
    extras = re.findall(r"\['([^']+)'\]", tail)
    if "summarize opentide_count" in tail:
        columns = [("opentide_count", "Int64"), ("opentide_bin", "DateTime")]
        row: dict[str, Any] = {"opentide_count": 1, "opentide_bin": stamp(start)}
    else:
        columns = [("opentide_at", "DateTime")]
        row = {"opentide_at": stamp(start + (end - start) / 2)}
    for name in extras:
        columns.append((name, "String"))
        row[name] = f"{name.lower()}-1"
    return {"schema": [{"name": n, "type": t} for n, t in columns], "results": [row]}


def _listed(rule_id: str, name: str, **changes: Any) -> dict[str, Any]:
    rule: dict[str, Any] = {
        "id": rule_id,
        "displayName": name,
        "description": "PowerShell started by an Office application.",
        "status": "enabled",
        "createdBy": "alice@contoso.example",
        "createdDateTime": "2026-01-02T03:04:05.123Z",
        "lastModifiedBy": "alice@contoso.example",
        "lastModifiedDateTime": "2026-02-03T04:05:06Z",
        "queryCondition": {
            "queryText": 'DeviceProcessEvents\n  | where FileName == "powershell.exe"\n'
        },
        "schedule": {"frequency": "PT1H"},
        "detectionAction": {
            "alertTemplate": {
                "title": name,
                "description": (
                    "PowerShell started by an Office application.\nInvestigate the parent."
                ),
                "severity": "high",
                "recommendedActions": None,
                "tactics": [],
                "entityMappings": {"hosts": [{"deviceIdColumn": "DeviceId"}]},
            },
        },
    }
    rule.update(changes)
    return rule


LISTED: list[dict[str, Any]] = [
    # The copy opentide 1.0.0 left under the bare uuid, renamed: extract keeps the other.
    _listed(
        "8d7c6b5a-0000-4000-8000-000000000201",
        'Suspicious PowerShell: "encoded" command (1.0.0)',
    ),
    _listed(
        "opentide-8d7c6b5a-0000-4000-8000-000000000201",
        'Suspicious PowerShell: "encoded" command',
        lastModifiedBy="bob@contoso.example",
        schedule={"frequency": "PT1H", "lookback": "PT4H"},
        detectionAction={
            "alertTemplate": {
                "title": "Encoded PowerShell",
                "description": "An encoded command line.",
                "severity": "medium",
                "recommendedActions": "Isolate the device.\n  Collect the investigation package.",
                "tactics": [
                    {
                        "tactic": "Execution",
                        "techniques": [{"technique": "T1059", "subTechniques": ["T1059.001"]}],
                    },
                    {"tactic": "DefenseEvasion", "techniques": [{"technique": "T1027"}]},
                ],
                "entityMappings": {
                    "hosts": [{"deviceIdColumn": "DeviceId", "nameColumn": "DeviceName"}],
                    "accounts": [{"upnColumn": "AccountUpn"}],
                },
                "customDetails": {"CommandLine": "ProcessCommandLine"},
                "eventGroupingKind": "singleAlert",
            },
            "automatedActions": {
                "isolateDevices": [{"deviceIdColumn": "DeviceId", "isolationType": "full"}]
            },
            "organizationalScope": {"deviceGroups": ["Tier 0"]},
            "incidentConfiguration": {"isExcludedFromIncidentCorrelation": True},
        },
    ),
    _listed(
        "8d7c6b5a-0000-4000-8000-000000000202",
        "Office spawns PowerShell",
        status="disabled",
        schedule={"frequency": "PT0S"},
    ),
    _listed(
        "8d7c6b5a-0000-4000-8000-000000000203",
        "office spawns powershell",
    ),
]


class Handler(BaseHTTPRequestHandler):
    server_version = "defender-tenant"
    sys_version = ""
    protocol_version = "HTTP/1.1"

    def version_string(self) -> str:
        return "defender-tenant"

    def log_message(self, format: str, *args: Any) -> None:
        return

    def _send(self, status: int, body: bytes, content_type: str = "application/json") -> None:
        self.send_response(status)
        if body:
            self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _json(self, status: int, payload: object) -> None:
        self._send(status, json.dumps(payload).encode())

    def _error(self, status: int, code: str, message: str) -> None:
        self._json(status, {"error": {"code": code, "message": message}})

    def _read(self) -> bytes:
        return self.rfile.read(int(self.headers.get("Content-Length") or 0))

    def _authorised(self) -> bool:
        if self.headers.get("Authorization") == f"Bearer {TOKEN}":
            return True
        self._error(401, "InvalidAuthenticationToken", "Access token is empty.")
        return False

    def do_GET(self) -> None:
        # One rule, read before deploy writes it (#3404); or the custom detection rules
        # `generate extract defender` lists (UC-4.4b): two pages, the second through
        # `@odata.nextLink`.
        if self.path.startswith("/__stand-in/"):
            self._out_of_band("GET")
            return
        if not self._authorised():
            return
        if LIFECYCLE and self.path.split("?")[0] == RULES:
            self._list_held()
            return
        if self.path.startswith(RULES + "/"):
            remote = self.path.removeprefix(RULES + "/")
            if remote in READ_REFUSED:
                self._error(403, "Forbidden", "Insufficient privileges to complete the operation.")
                return
            if remote in CREATED:
                self._json(200, _stored(remote, CREATED[remote]))
                return
            if remote in RACING:
                # Another run creates it now: this run's POST meets a 409.
                RACING.discard(remote)
                CREATED[remote] = {}
            self._error(404, "NotFound", f"Detection rule {remote} was not found.")
        elif self.path == RULES:
            self._json(
                200,
                {
                    "value": LISTED[:3],
                    "@odata.nextLink": f"https://graph.microsoft.com{RULES}?$skiptoken=2",
                },
            )
        elif self.path == RULES + "?$skiptoken=2":
            self._json(200, {"value": LISTED[3:]})
        else:
            self._error(404, "ResourceNotFound", "no such resource")

    def _list_held(self) -> None:
        """The rules the tenant holds, a page of ``PAGE_SIZE`` from the ``$skiptoken`` offset."""
        offset = int(parse_qs(urlsplit(self.path).query).get("$skiptoken", ["0"])[0])
        held = [_stored(remote, rule) for remote, rule in sorted(CREATED.items()) if rule]
        page: dict[str, Any] = {"value": held[offset : offset + PAGE_SIZE]}
        if offset + PAGE_SIZE < len(held):
            page["@odata.nextLink"] = (
                f"https://graph.microsoft.com{RULES}?$skiptoken={offset + PAGE_SIZE}"
            )
        self._json(200, page)

    def _out_of_band(self, method: str) -> None:
        """``reset`` (seeded rules again), ``state``, ``tamper`` (``merge`` or ``delete`` by id)."""
        path = self.path.split("?")[0]
        if path == "/__stand-in/reset" and method == "POST":
            CREATED.clear()
            CREATED.update(copy.deepcopy(SEED))
            self._json(200, {"reset": True})
        elif path == "/__stand-in/state" and method == "GET":
            self._json(200, {"rules": {key: _stored(key, rule) for key, rule in CREATED.items()}})
        elif path == "/__stand-in/tamper" and method == "POST":
            change = json.loads(self._read() or b"{}")
            remote = str(change.get("id"))
            if remote not in CREATED:
                self._json(404, {"detail": "no such rule"})
            elif change.get("delete"):
                del CREATED[remote]
                self._json(200, {"deleted": remote})
            else:
                CREATED[remote].update(change.get("merge") or {})
                self._json(200, CREATED[remote])
        else:
            self._json(404, {"detail": "no such stand-in route"})

    def do_POST(self) -> None:
        if self.path.startswith("/__stand-in/"):
            self._out_of_band("POST")
            return
        if self.path.endswith("/oauth2/v2.0/token"):
            form = parse_qs(self._read().decode())
            secret = form.get("client_secret", [""])[0]
            if secret != os.environ["DEFENDER_CLIENT_SECRET"]:
                self._json(401, {"error": "invalid_client"})
                return
            self._json(
                200,
                {
                    "token_type": "Bearer",
                    "expires_in": 3599,
                    "ext_expires_in": 3599,
                    "access_token": TOKEN,
                },
            )
            return
        if not self._authorised():
            return
        body = json.loads(self._read() or b"{}")
        if self.path == RULES:
            remote = body.get("id", "")
            if remote in CREATED or any(_held(body) & _held(rule) for rule in CREATED.values()):
                self._error(
                    409,
                    "Conflict",
                    "A detection rule with this name, title, or rule ID already exists.",
                )
                return
            CREATED[remote] = body
            self._json(201, body)
            return
        if self.path == HUNTING:
            query = body["Query"]
            if "// forbidden" in query:
                self._error(403, "Forbidden", "Insufficient privileges to complete the operation.")
            elif "// gateway" in query:
                page = b"<html><head><title>502 Bad Gateway</title></head><body></body></html>"
                self._send(502, page, "text/html")
            elif "whre" in query:
                self._error(400, "BadRequest", "Syntax error near 'whre'")
            elif LIFECYCLE and _replay(query) is not None:
                self._json(200, _replay(query))
            else:
                project = re.search(r"\|\s*project\s+([^|\n]+)", query)
                if project:
                    names = [name.strip() for name in project.group(1).split(",")]
                    schema = [{"Name": name, "Type": "String"} for name in names]
                else:
                    names = [name for name, _ in DEFAULT_SCHEMA]
                    schema = [{"name": name, "type": kind} for name, kind in DEFAULT_SCHEMA]
                rows = [_row(names, number) for number in (1, 2)]
                key = "Schema" if project else "schema"
                self._json(200, {key: schema, "results": rows})
            return
        self._error(404, "ResourceNotFound", "no such resource")

    def do_PATCH(self) -> None:
        if not self._authorised():
            return
        body = json.loads(self._read() or b"{}")
        remote = self.path.removeprefix(RULES + "/")
        if "// refused" in body.get("queryCondition", {}).get("queryText", ""):
            self._error(400, "BadRequest", "The query is not valid for a custom detection.")
            return
        if remote not in CREATED:
            # Graph's answer to an id it does not know: no body at all.
            self._send(404, b"")
            return
        CREATED[remote] = body
        self._json(200, {"id": remote, **body})

    def do_DELETE(self) -> None:
        if not self._authorised():
            return
        remote = self.path.removeprefix(RULES + "/")
        if CREATED.pop(remote, None) is None:
            self._error(404, "NotFound", f"rule {remote} not found")
            return
        self._send(204, b"")


def main() -> None:
    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    sys.stdout.write(f"{server.server_address[1]}\n")
    sys.stdout.flush()
    server.serve_forever()


if __name__ == "__main__":
    main()
