"""Graylog event definitions, read and changed straight through the REST API,
without opentide.

How opentide names a definition here: Graylog gives each event definition its
own 24-hex `id`, which `opentide deploy` records in
`.opentide/states/deployment/<uuid>.json` under `platforms.graylog.<tenant>`
(`opentide-connectors`' `graylog.rs`; it lists definitions only to find a
rule with no recorded id by its marker, and never looks one up by title).
On Graylog 7.2 and later the definition also carries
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
from datetime import UTC, datetime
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


def _all(env: Mapping[str, str], per_page: int = PAGE) -> list[dict[str, Any]]:
    """Every definition, every page read (the list answers each with its
    `state`, which the single read does too)."""
    return read_pages(env, per_page)[0]


def read_pages(env: Mapping[str, str], per_page: int = PAGE) -> tuple[list[dict[str, Any]], int]:
    """Every definition and the number of pages it took at `per_page` a page.

    Graylog's list answers `total` (what exists), `count` (this page) and `per_page`; the read
    stops at the page that reaches `total`, so a server that capped `per_page` below what was
    asked still gives every definition."""
    found: list[dict[str, Any]] = []
    page = 1
    while True:
        query = urlencode({"page": page, "per_page": per_page, "sort": "title", "order": "asc"})
        _, body = _call(env, "GET", "/api/events/definitions?" + query)
        batch = body.get("event_definitions") or []
        found.extend(normalise(item) for item in batch)
        if not batch or len(found) >= int(body.get("total", 0)):
            return found, page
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


def list_rules(
    env: Mapping[str, str], prefix: str = "", per_page: int = PAGE
) -> list[dict[str, Any]]:
    """Every definition of the scope `DEFAULT` whose title starts with
    `prefix` (all of them for an empty prefix; Graylog's own are never listed)."""
    return [
        item
        for item in _all(env, per_page)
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


def _set_path(node: Any, path: str, value: Any) -> Any:
    """`node` with the dotted `path` set to `value` (`config.series.0.field`; an integer step
    indexes a list). Returns the value it replaced."""
    steps = path.split(".")
    for step in steps[:-1]:
        node = node[int(step)] if isinstance(node, list) else node[step]
    last = steps[-1]
    if isinstance(node, list):
        before = node[int(last)]
        node[int(last)] = value
    else:
        before = node.get(last)
        node[last] = value
    return before


def put_definition(
    env: Mapping[str, str], definition_id: str, definition: Mapping[str, Any], *, enabled: bool
) -> None:
    """`PUT` a whole definition as it is (the console's save), scheduled or not."""
    body = {k: v for k, v in definition.items() if k not in SERVER_FIELDS}
    _call(
        env,
        "PUT",
        f"/api/events/definitions/{definition_id}?" + urlencode({"schedule": str(enabled).lower()}),
        body,
    )


def tamper_path(
    env: Mapping[str, str], rule_ref: str, path: str, value: Any, **find: Any
) -> dict[str, Any]:
    """Set one member of the definition (`path` is dotted: `config.search_within_ms`,
    `notification_settings.backlog_size`, `config.series.0.type`) behind opentide's back, keeping
    the schedule as it is. Returns `{field, before, after}`."""
    current = get_rule(env, rule_ref, **find)
    if current is None:
        raise LookupError(f"no definition {rule_ref} to tamper with")
    definition = json.loads(json.dumps(current["raw"]))
    before = _set_path(definition, path, value)
    put_definition(env, current["vendor_id"], definition, enabled=bool(current["enabled"]))
    return {"field": path, "before": before, "after": value}


def delete_rule(env: Mapping[str, str], definition_id: str) -> None:
    """Delete the definition with this id (a 404 is fine)."""
    _call(env, "DELETE", f"/api/events/definitions/{definition_id}", ok=(404,))


def delete_all(env: Mapping[str, str], prefix: str = "") -> int:
    """Delete every definition `list_rules(env, prefix)` finds; returns how many."""
    rules = list_rules(env, prefix)
    for rule in rules:
        _call(env, "DELETE", f"/api/events/definitions/{rule['vendor_id']}", ok=(404,))
    return len(rules)


def count_messages(
    env: Mapping[str, str],
    query: str,
    stream_ids: list[str],
    start: float,
    end: float,
) -> int:
    """How many messages match `query` in the streams between two unix times (`POST
    /api/search/messages`, absolute range, the largest page)."""

    def stamp(value: float) -> str:
        return datetime.fromtimestamp(value, UTC).strftime("%Y-%m-%dT%H:%M:%S.000Z")

    body = {
        "query": query,
        "streams": stream_ids,
        "timerange": {"type": "absolute", "from": stamp(start), "to": stamp(end)},
        "fields": ["timestamp"],
        "size": 5000,
    }
    _, answer = _call(env, "POST", "/api/search/messages", body)
    return len(answer.get("datarows") or [])


def user_id(env: Mapping[str, str], username: str) -> str | None:
    """The id of the user `username` (the admin's view), or None."""
    users = _call(env, "GET", "/api/users")[1]["users"]
    return next((u["id"] for u in users if u["username"] == username), None)


def create_token(env: Mapping[str, str], username: str, name: str) -> tuple[str, str]:
    """A new access token of `username`: (its secret, its id). The secret is shown once."""
    uid = user_id(env, username)
    if uid is None:
        raise LookupError(f"no user {username}")
    answer = _call(env, "POST", f"/api/users/{uid}/tokens/{name}", {"token_ttl": "P1D"})[1]
    return str(answer["token"]), str(answer["id"])


def delete_token(env: Mapping[str, str], username: str, token_id: str) -> None:
    """Revoke a token (404 is fine)."""
    uid = user_id(env, username)
    if uid is not None:
        _call(env, "DELETE", f"/api/users/{uid}/tokens/{token_id}", ok=(404,))


def role_permissions(env: Mapping[str, str], role: str) -> list[str]:
    """The permissions of a role."""
    return list(_call(env, "GET", f"/api/roles/{role}")[1]["permissions"])


def set_role_permissions(env: Mapping[str, str], role: str, permissions: list[str]) -> None:
    """Replace the permissions of a role (not a built-in one)."""
    current = _call(env, "GET", f"/api/roles/{role}")[1]
    body = {
        "name": role,
        "description": current.get("description", ""),
        "permissions": permissions,
        "read_only": False,
    }
    _call(env, "PUT", f"/api/roles/{role}", body)
