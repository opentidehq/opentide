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

Beyond the saved searches of the lifecycle, this module also reaches what the
Splunk steps of `targets/_splunk_steps.py` need and opentide does not own:
search macros, an independent search (`search`), splunkd's restart, the
saved searches' ACL (`acl`) and the plain `rest` call.
"""

from __future__ import annotations

import base64
import re
import time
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


def apps(env: Mapping[str, str]) -> list[str]:
    """The apps the run's tenants write to: the tenant's own and, when the container made one, the
    second tenant's."""
    return [a for a in (_app(env), env.get("E2E_SPLUNK_APP_B")) if a]


def _entries(
    env: Mapping[str, str], *, app: str | None = None, **filters: str
) -> list[dict[str, Any]]:
    """Every saved search of the app, of any owner, filtered by Splunk's own
    `search` text match when one is given."""
    query = {"count": "0", **filters}
    _, body = _call(
        env,
        "GET",
        f"/servicesNS/-/{quote(app or _app(env), safe='')}/saved/searches?{urlencode(query)}",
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


def list_rules(
    env: Mapping[str, str], prefix: str = "", *, every_app: bool = False
) -> list[dict[str, Any]]:
    """Every saved search of the app (of both tenants' apps with `every_app`) whose name or
    marker uuid starts with `prefix` (all of them, Splunk's own included, for an empty prefix)."""
    return [
        rule
        for app in (apps(env) if every_app else [_app(env)])
        for rule in _entries(env, app=app)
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
    rules = list_rules(env, prefix, every_app=True)
    for rule in rules:
        _call(env, "DELETE", rule["edit"], ok=(404,))
    return len(rules)


# -- what the Splunk steps need beyond the lifecycle ----------------------------------------


def rest(
    env: Mapping[str, str],
    method: str,
    path: str,
    form: Mapping[str, str] | None = None,
    *,
    ok: tuple[int, ...] = (),
) -> tuple[int, Any]:
    """One call to splunkd as the environment's (admin) credentials; (status, JSON)."""
    return _call(env, method, path, form, ok=ok)


def saved(
    env: Mapping[str, str], name: str, app: str | None = None, owner: str = "nobody"
) -> dict[str, Any] | None:
    """The saved search `name` of `app` (the environment's by default) as owner `owner`'s
    namespace holds it, `normalise`d; None when Splunk answers 404."""
    status, body = _call(
        env,
        "GET",
        f"/servicesNS/{quote(owner, safe='')}/{quote(app or _app(env), safe='')}"
        f"/saved/searches/{quote(name, safe='')}",
        ok=(404,),
    )
    if status == 404 or not body or not body.get("entry"):
        return None
    return normalise(body["entry"][0])


def create_saved(
    env: Mapping[str, str],
    name: str,
    search: str,
    settings: Mapping[str, str] | None = None,
    *,
    app: str | None = None,
    owner: str = "nobody",
) -> None:
    """Create a saved search the way an analyst's tool would (not opentide), in the
    namespace of `owner` and `app`, with `settings` (`description`, `disabled`, ...)."""
    _call(
        env,
        "POST",
        f"/servicesNS/{quote(owner, safe='')}/{quote(app or _app(env), safe='')}/saved/searches",
        {"name": name, "search": search, **(settings or {})},
    )


def share(
    env: Mapping[str, str],
    name: str,
    owner: str,
    *,
    app: str | None = None,
    sharing: str = "app",
) -> None:
    """Share the saved search `name` owned by `owner` at `sharing` level (`app`, `global`), as
    an analyst who clones a search and shares it with the app does."""
    _call(
        env,
        "POST",
        f"/servicesNS/{quote(owner, safe='')}/{quote(app or _app(env), safe='')}/saved/searches/"
        f"{quote(name, safe='')}/acl",
        {"sharing": sharing, "owner": owner},
    )


def set_saved(
    env: Mapping[str, str], name: str, settings: Mapping[str, str], app: str | None = None
) -> None:
    """Change settings of a saved search behind opentide's back (a console user's edit)."""
    _call(
        env,
        "POST",
        f"/servicesNS/nobody/{quote(app or _app(env), safe='')}/saved/searches/"
        f"{quote(name, safe='')}",
        settings,
    )


def delete_saved(env: Mapping[str, str], name: str, app: str | None = None) -> None:
    """Delete one saved search by name from `app` (a 404 is fine)."""
    _call(
        env,
        "DELETE",
        f"/servicesNS/nobody/{quote(app or _app(env), safe='')}/saved/searches/"
        f"{quote(name, safe='')}",
        ok=(404,),
    )


def listing(
    env: Mapping[str, str], app: str | None = None, *, page: int = 100
) -> list[dict[str, Any]]:
    """Every saved search of `app`, of every owner, read page by page (`count`, `offset`),
    the way a client without `count=0` has to: Splunk's default page is 30."""
    found: list[dict[str, Any]] = []
    offset = 0
    while True:
        _, body = _call(
            env,
            "GET",
            f"/servicesNS/-/{quote(app or _app(env), safe='')}/saved/searches"
            f"?count={page}&offset={offset}",
        )
        entries = body.get("entry", [])
        found.extend(normalise(entry) for entry in entries)
        total = int(body.get("paging", {}).get("total", len(found)))
        offset += len(entries)
        if not entries or offset >= total:
            return found


def macro(env: Mapping[str, str], name: str, app: str | None = None) -> dict[str, Any] | None:
    """The search macro `name` (with its argument count, `corp_hosts(1)`) of `app`, or None."""
    status, body = _call(
        env,
        "GET",
        f"/servicesNS/nobody/{quote(app or _app(env), safe='')}/data/macros/{quote(name, safe='')}",
        ok=(404,),
    )
    if status == 404 or not body or not body.get("entry"):
        return None
    return body["entry"][0]


def create_macro(
    env: Mapping[str, str],
    name: str,
    definition: str,
    *,
    args: str = "",
    app: str | None = None,
    iseval: bool = False,
) -> None:
    """Define a search macro on the tenant (what a Splunk admin does; opentide never does)."""
    form = {"name": name, "definition": definition, "iseval": "1" if iseval else "0"}
    if args:
        form["args"] = args
    _call(env, "POST", f"/servicesNS/nobody/{quote(app or _app(env), safe='')}/data/macros", form)


def delete_macro(env: Mapping[str, str], name: str, app: str | None = None) -> None:
    """Remove a search macro (a 404 is fine)."""
    _call(
        env,
        "DELETE",
        f"/servicesNS/nobody/{quote(app or _app(env), safe='')}/data/macros/{quote(name, safe='')}",
        ok=(404,),
    )


def search(
    env: Mapping[str, str], spl: str, earliest: str = "-30d", latest: str = "now"
) -> list[dict[str, Any]]:
    """An independent one-shot search through splunkd (the ground truth for counts): the
    result rows as dictionaries."""
    form = {
        "search": spl if spl.lstrip().startswith("|") else f"search {spl}",
        "exec_mode": "oneshot",
        "earliest_time": earliest,
        "latest_time": latest,
        "count": "0",
    }
    _, body = _call(env, "POST", "/services/search/jobs", form)
    return list(body.get("results", [])) if body else []


def wait_ready(env: Mapping[str, str], timeout: float = 300.0) -> None:
    """Block until splunkd answers an authenticated read again (after a restart)."""
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        try:
            status, _ = _call(env, "GET", "/services/server/info", ok=(503,))
            if status == 200:
                return
        except _http.VendorError:
            pass
        time.sleep(2)
    raise TimeoutError(f"splunkd did not come back within {timeout:.0f}s")


def begin_restart(env: Mapping[str, str], timeout: float = 120.0) -> None:
    """Ask splunkd to restart through its REST API and return once it no longer answers (the
    outage a step may run commands in)."""
    _call(env, "POST", "/services/server/control/restart")
    down = time.monotonic() + timeout
    while time.monotonic() < down:
        try:
            _call(env, "GET", "/services/server/info")
        except _http.VendorError:
            return
        time.sleep(0.5)


def finish_restart(env: Mapping[str, str], timeout: float = 300.0) -> None:
    """Wait until splunkd answers and takes writes again: the KV store is ready (tokens live in
    it: until then a token is refused with HTTP 401) and the token itself is accepted."""
    wait_ready(env, timeout)
    as_token = {**env, "E2E_SPLUNK_USER": ""}
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        try:
            _call(env, "GET", "/services/authentication/current-context")
            _, status = _call(env, "GET", "/services/kvstore/status")
            current = status["entry"][0]["content"].get("current", {})
            if current.get("status") == "ready":
                _call(as_token, "GET", "/services/server/info")
                return
        except (_http.VendorError, KeyError, IndexError):
            pass
        time.sleep(2)
    raise TimeoutError(f"splunkd did not take requests within {timeout:.0f}s")


def restart(env: Mapping[str, str], timeout: float = 300.0) -> None:
    """Restart splunkd through its REST API and wait until it answers (and takes writes) again."""
    begin_restart(env)
    finish_restart(env, timeout)
