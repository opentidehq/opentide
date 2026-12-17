"""Graylog event definitions, read and changed straight through the REST API,
without opentide.

How opentide names a definition here: Graylog gives each event definition its
own 24-hex `id`, which `opentide deploy` records in
`.opentide/states/deployment/<uuid>.json` under `platforms.graylog.<tenant>`
(`opentide-connectors`' `graylog.rs`; it never lists definitions and never
looks one up by title). On Graylog 7.2 and later the definition also carries
the tag `opentide.<uuid>` (`opentide-compile`'s `graylog.rs`, `uuid_tag`),
which the "create got no answer" failure tells a person to search for; before
7.2 (6.3, 7.0 and 7.1) a definition has no tags, so only its title (the
block's `name`, else the rule's `name`) and the recorded id find it. So
`rule_ref` is any one of:

  - the 24-hex definition id (a `vendor_id`, or the id in deployment state);
  - the rule's `metadata.uuid`: found by its `opentide.<uuid>` tag (7.2+), or,
    with `workspace=<path>`, by the id in that workspace's deployment state
    (any version), tried in that order;
  - with `title=<text>`, an exact title (any version). Titles are not unique
    in Graylog: the first match is returned.

`env` holds what containers/graylog/start.sh exports: E2E_GRAYLOG_URL and
either E2E_GRAYLOG_TOKEN (an access token, sent as HTTP Basic `<token>:token`,
as opentide sends it) or E2E_GRAYLOG_ADMIN_USER with E2E_GRAYLOG_ADMIN_PASSWORD.
The harness reads with the admin's password when it has it, so a check does
not depend on the token opentide deploys with. E2E_GRAYLOG_CA names a CA file,
E2E_GRAYLOG_SSL=false skips verification, for an https server.

Only definitions of the scope `DEFAULT` are ever changed or deleted: Graylog's
own (`GRAYLOG_NONDELETEABLE_SCOPE`, `ILLUMINATE`) are left alone.
"""

from __future__ import annotations

import base64
import json
import re
from collections.abc import Mapping
from pathlib import Path
from typing import Any
from urllib.parse import urlencode

from . import _http

PAGE = 100
ID = re.compile(r"^[0-9a-fA-F]{24}$")
UUID = re.compile(r"^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$")

#: What Graylog writes itself and a `PUT` must not send (opentide's SERVER_FIELDS
#: but `id`).
SERVER_FIELDS = ("state", "storage", "scheduler", "updated_at", "matched_at", "_entity_source")

#: What `tamper` can change, as an analyst would in the console.
TAMPERS = ("query", "priority", "enabled", "description")


def _headers(env: Mapping[str, str], *, write: bool) -> dict[str, str]:
    if env.get("E2E_GRAYLOG_ADMIN_PASSWORD"):
        user = env.get("E2E_GRAYLOG_ADMIN_USER") or "admin"
        pair = f"{user}:{env['E2E_GRAYLOG_ADMIN_PASSWORD']}"
    else:
        pair = f"{env['E2E_GRAYLOG_TOKEN']}:token"
    headers = {
        "Accept": "application/json",
        "Content-Type": "application/json",
        "Authorization": "Basic " + base64.b64encode(pair.encode()).decode(),
    }
    if write:
        headers["X-Requested-By"] = "opentide-e2e"
    return headers


def _call(
    env: Mapping[str, str],
    method: str,
    path: str,
    body: Mapping[str, Any] | None = None,
    *,
    ok: tuple[int, ...] = (),
) -> tuple[int, Any]:
    url = env["E2E_GRAYLOG_URL"].rstrip("/") + path
    ctx = _http.context(
        env.get("E2E_GRAYLOG_SSL", "true").lower() != "false", env.get("E2E_GRAYLOG_CA")
    )
    status, data = _http.call(
        method,
        url,
        headers=_headers(env, write=method != "GET"),
        body=json.dumps(body).encode() if body is not None else None,
        ctx=ctx,
        ok=ok,
    )
    return status, _http.loads(data)


def version(env: Mapping[str, str]) -> str:
    """The server's version, `GET /api/system` (`7.2.2+abc1234`)."""
    return str(_call(env, "GET", "/api/system")[1]["version"])


def _definition(raw: Mapping[str, Any]) -> Mapping[str, Any]:
    """The definition itself: an answer may wrap it as `event_definition`."""
    inner = raw.get("event_definition")
    return inner if isinstance(inner, Mapping) else raw


def normalise(raw: Mapping[str, Any]) -> dict[str, Any]:
    """A definition as `{present, enabled, name, query, vendor_id, raw}`, plus
    `state` (`ENABLED` or `DISABLED`), `priority`, `description`, `tags`,
    `type` (`aggregation-v1`, `filter-v1`), `scope`, `streams` and `uuid` (from
    the `opentide.<uuid>` tag; None before 7.2)."""
    definition = _definition(raw)
    config = definition.get("config") or {}
    tags = list(definition.get("tags") or [])
    uuid = next(
        (
            tag[len("opentide.") :]
            for tag in tags
            if tag.startswith("opentide.") and UUID.match(tag[9:])
        ),
        None,
    )
    return {
        "present": True,
        "enabled": definition.get("state") == "ENABLED",
        "name": definition.get("title"),
        "query": config.get("query"),
        "vendor_id": definition.get("id"),
        "state": definition.get("state"),
        "priority": definition.get("priority"),
        "description": definition.get("description"),
        "tags": tags,
        "type": config.get("type"),
        "scope": definition.get("_scope"),
        "streams": list(config.get("streams") or []),
        "uuid": uuid,
        "raw": dict(definition),
    }


def _state_id(workspace: str | Path, uuid: str) -> str | None:
    """The definition id deployment state records for `uuid`, any tenant."""
    path = Path(workspace) / ".opentide" / "states" / "deployment" / f"{uuid.lower()}.json"
    if not path.is_file():
        return None
    graylog = (json.loads(path.read_text(encoding="utf-8")).get("platforms") or {}).get(
        "graylog"
    ) or {}
    for binding in graylog.values():
        if isinstance(binding, str) and ID.match(binding):
            return binding
        if isinstance(binding, Mapping) and ID.match(str(binding.get("id", ""))):
            return str(binding["id"])
    return None


def _get_by_id(env: Mapping[str, str], definition_id: str) -> dict[str, Any] | None:
    status, body = _call(env, "GET", f"/api/events/definitions/{definition_id}", ok=(404,))
    return None if status == 404 else normalise(body)


def _all(env: Mapping[str, str]) -> list[dict[str, Any]]:
    """Every definition, every page read (the list answers each with its
    `state`, which the single read does too)."""
    found: list[dict[str, Any]] = []
    page = 1
    while True:
        query = urlencode({"page": page, "per_page": PAGE, "sort": "title", "order": "asc"})
        _, body = _call(env, "GET", "/api/events/definitions?" + query)
        batch = body.get("event_definitions") or []
        found.extend(normalise(item) for item in batch)
        if not batch or page * PAGE >= int(body.get("total", 0)):
            return found
        page += 1


def get_rule(
    env: Mapping[str, str],
    rule_ref: str,
    *,
    workspace: str | Path | None = None,
    title: str | None = None,
) -> dict[str, Any] | None:
    """The definition `rule_ref` names (see the module doc), or None when
    Graylog has none. Reads the definition itself, so `state`, `config` and
    the rest are what the tenant holds now."""
    if ID.match(rule_ref):
        return _get_by_id(env, rule_ref.lower())
    if UUID.match(rule_ref):
        if workspace is not None and (recorded := _state_id(workspace, rule_ref)):
            found = _get_by_id(env, recorded)
            if found is not None:
                return found
        tag = f"opentide.{rule_ref.lower()}"
        for item in _all(env):
            if tag in (t.lower() for t in item["tags"]):
                return _get_by_id(env, item["vendor_id"])
        if title is None:
            return None
    wanted = title if title is not None else rule_ref
    for item in _all(env):
        if item["name"] == wanted:
            return _get_by_id(env, item["vendor_id"])
    return None


def list_rules(env: Mapping[str, str], prefix: str = "") -> list[dict[str, Any]]:
    """Every definition of the scope `DEFAULT` whose title starts with
    `prefix` (all of them for an empty prefix; Graylog's own are never listed)."""
    return [
        item
        for item in _all(env)
        if item["scope"] == "DEFAULT" and (item["name"] or "").startswith(prefix)
    ]


def tamper(
    env: Mapping[str, str], rule_ref: str, what: str = "query", **find: Any
) -> dict[str, Any]:
    """Change the definition behind opentide's back, as an analyst in the
    console would, so `opentide drift` must report it. `what` is `query`
    (append a clause: the default), `priority` (set one the rule does not
    have), `enabled` (flip the schedule) or `description`. `find` is
    `get_rule`'s `workspace=` and `title=`. Returns `{field, before, after}`."""
    if what not in TAMPERS:
        raise ValueError(f"unknown tamper {what!r}; one of {TAMPERS}")
    current = get_rule(env, rule_ref, **find)
    if current is None:
        raise LookupError(f"no definition {rule_ref} to tamper with")
    definition = {k: v for k, v in current["raw"].items() if k not in SERVER_FIELDS}
    enabled = bool(current["enabled"])
    if what == "query":
        before = current["query"]
        after: Any = f"({before}) OR e2e_tampered:true"
        definition["config"] = {**definition["config"], "query": after}
    elif what == "priority":
        before = current["priority"]
        after = 1 if before != 1 else 3
        definition["priority"] = after
    elif what == "description":
        before = current["description"]
        after = f"{before} (edited in the console)"
        definition["description"] = after
    else:
        before = enabled
        after = enabled = not enabled
    _call(
        env,
        "PUT",
        f"/api/events/definitions/{current['vendor_id']}?"
        + urlencode({"schedule": str(enabled).lower()}),
        definition,
    )
    return {"field": what, "before": before, "after": after}


def delete_rule(env: Mapping[str, str], definition_id: str) -> None:
    """Delete the definition with this id (a 404 is fine)."""
    _call(env, "DELETE", f"/api/events/definitions/{definition_id}", ok=(404,))


def delete_all(env: Mapping[str, str], prefix: str = "") -> int:
    """Delete every definition `list_rules(env, prefix)` finds; returns how many."""
    rules = list_rules(env, prefix)
    for rule in rules:
        _call(env, "DELETE", f"/api/events/definitions/{rule['vendor_id']}", ok=(404,))
    return len(rules)
