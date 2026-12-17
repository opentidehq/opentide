"""Splunk saved searches, read and changed straight through splunkd's REST API
on 8089, without opentide.

How opentide names a rule here: the saved search is called by the rule's name
(`name`, trimmed; with ` - Rule` added for an Enterprise Security correlation
search) in the tenant's app, created through `/servicesNS/nobody/<app>/`, and
its `description` ends with a marker line, `opentide rule <uuid>`, which is how
a deploy finds a renamed rule's old saved search. So `rule_ref` is the rule's
uuid (found by that marker) or, when it is not a uuid, the saved search's name.

`env` holds what containers/splunk/start.sh exports: E2E_SPLUNK_BASE
(https://host:port), E2E_SPLUNK_APP, and E2E_SPLUNK_USER with
E2E_SPLUNK_PASSWORD (admin: independent of the token opentide deploys with) or
E2E_SPLUNK_TOKEN. E2E_SPLUNK_SSL=false skips certificate verification (the
container's is self-signed); E2E_SPLUNK_CA names a CA file.
"""

from __future__ import annotations

import base64
import re
from collections.abc import Mapping
from typing import Any
from urllib.parse import quote, urlencode

from . import _http

MARKER = "opentide rule "
UUID = re.compile(r"^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$")


def _headers(env: Mapping[str, str]) -> dict[str, str]:
    if env.get("E2E_SPLUNK_USER") and env.get("E2E_SPLUNK_PASSWORD"):
        token = base64.b64encode(
            f"{env['E2E_SPLUNK_USER']}:{env['E2E_SPLUNK_PASSWORD']}".encode()
        ).decode()
        return {"Authorization": f"Basic {token}"}
    return {"Authorization": f"Splunk {env['E2E_SPLUNK_TOKEN']}"}


def _call(
    env: Mapping[str, str],
    method: str,
    path: str,
    form: Mapping[str, str] | None = None,
    *,
    ok: tuple[int, ...] = (),
) -> tuple[int, Any]:
    ctx = _http.context(
        env.get("E2E_SPLUNK_SSL", "true").lower() != "false", env.get("E2E_SPLUNK_CA")
    )
    headers = _headers(env)
    body = None
    if form is not None:
        headers["Content-Type"] = "application/x-www-form-urlencoded"
        body = urlencode(form).encode()
    separator = "&" if "?" in path else "?"
    status, data = _http.call(
        method,
        f"{env['E2E_SPLUNK_BASE'].rstrip('/')}{path}{separator}output_mode=json",
        headers=headers,
        body=body,
        ctx=ctx,
        ok=ok,
    )
    return status, _http.loads(data)


def _app(env: Mapping[str, str]) -> str:
    return env.get("E2E_SPLUNK_APP") or "search"


def marked_uuid(description: str | None) -> str | None:
    """The rule uuid on the last line of a description, when it is the marker's."""
    lines = (description or "").strip().splitlines()
    if lines and lines[-1].strip().startswith(MARKER):
        return lines[-1].strip()[len(MARKER) :].strip() or None
    return None


def normalise(entry: Mapping[str, Any]) -> dict[str, Any]:
    """A saved search as `{present, enabled, name, query, vendor_id, raw}`,
    plus `rule_id` (the uuid of the marker line), `severity`, `owner`, `app`
    and `edit` (the path to change or delete it) for convenience."""
    content = entry.get("content", {})
    disabled = str(content.get("disabled", "0")).lower() in ("1", "true")
    return {
        "present": True,
        "enabled": not disabled,
        "name": entry.get("name"),
        "query": content.get("search"),
        "vendor_id": entry.get("id"),
        "rule_id": marked_uuid(content.get("description")),
        "severity": content.get("alert.severity"),
        "owner": entry.get("acl", {}).get("owner"),
        "app": entry.get("acl", {}).get("app"),
        "edit": entry.get("links", {}).get("edit"),
        "raw": {"name": entry.get("name"), "acl": entry.get("acl"), "content": dict(content)},
    }


def _entries(env: Mapping[str, str], **filters: str) -> list[dict[str, Any]]:
    """Every saved search of the app, of any owner, filtered by Splunk's own
    `search` text match when one is given."""
    query = {"count": "0", **filters}
    _, body = _call(
        env, "GET", f"/servicesNS/-/{quote(_app(env), safe='')}/saved/searches?{urlencode(query)}"
    )
    return [normalise(entry) for entry in body.get("entry", [])]


def get_rule(env: Mapping[str, str], rule_ref: str) -> dict[str, Any] | None:
    """The saved search of the rule uuid `rule_ref` (found by the marker line;
    the first when an earlier name's copy is also there), or, when it is not a
    uuid, the one called `rule_ref`. None when there is none."""
    if UUID.match(rule_ref):
        found = [
            rule
            for rule in _entries(env, search=rule_ref)
            if (rule["rule_id"] or "").lower() == rule_ref.lower()
        ]
    else:
        found = [rule for rule in _entries(env) if rule["name"] == rule_ref]
    return found[0] if found else None


def list_rules(env: Mapping[str, str], prefix: str = "") -> list[dict[str, Any]]:
    """Every saved search of the app whose name or marker uuid starts with
    `prefix` (all of them, Splunk's own included, for an empty prefix)."""
    return [
        rule
        for rule in _entries(env)
        if (rule["name"] or "").startswith(prefix) or (rule["rule_id"] or "").startswith(prefix)
    ]


TAMPERS = ("severity", "query", "enabled")


def tamper(env: Mapping[str, str], rule_ref: str, what: str = "severity") -> dict[str, Any]:
    """Change the saved search behind opentide's back, as an analyst in Splunk
    Web would, so `opentide drift` must report it. `what` is `severity` (the
    default), `query` (append a `| head` command) or `enabled` (flip
    `disabled`). Returns `{field, before, after}`."""
    if what not in TAMPERS:
        raise ValueError(f"unknown tamper {what!r}; one of {TAMPERS}")
    current = get_rule(env, rule_ref)
    if current is None:
        raise LookupError(f"no saved search for {rule_ref} to tamper with")
    before = current[what]
    if what == "severity":
        after: Any = "2" if str(before) != "2" else "6"
        form = {"alert.severity": after}
    elif what == "enabled":
        after = not before
        form = {"disabled": "0" if after else "1"}
    else:
        after = f"{before} | head 1000"
        form = {"search": after}
    _call(env, "POST", current["edit"], form)
    return {"field": what, "before": before, "after": after}


def delete_rule(env: Mapping[str, str], rule: Mapping[str, Any]) -> None:
    """Delete one saved search as `list_rules` or `get_rule` returned it (a 404 is fine)."""
    _call(env, "DELETE", rule["edit"], ok=(404,))


def delete_all(env: Mapping[str, str], prefix: str = "") -> int:
    """Delete every saved search `list_rules(env, prefix)` finds (an empty
    prefix is refused: it would take Splunk's own); returns how many."""
    if not prefix:
        raise ValueError(
            "delete_all needs a prefix: an empty one would match Splunk's own saved searches"
        )
    rules = list_rules(env, prefix)
    for rule in rules:
        _call(env, "DELETE", rule["edit"], ok=(404,))
    return len(rules)
