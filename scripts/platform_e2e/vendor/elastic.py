"""Elastic Security, read and changed straight through Kibana's detection
engine API, without opentide.

How opentide names a rule here: the deploy sends the rule's `metadata.uuid`
as the Kibana `rule_id` (`opentide-compile`'s `elastic.rs`), and reads, updates
and deletes it by `GET|PUT|DELETE <kibana>[/s/<space>]/api/detection_engine/
rules?rule_id=<uuid>`. So `rule_ref` is the rule's uuid. Kibana also gives the
rule its own `id` (the `vendor_id`).

`env` holds what containers/elastic/start.sh exports: E2E_ELASTIC_KIBANA_URL,
E2E_ELASTIC_SPACE, and either E2E_ELASTIC_USER with E2E_ELASTIC_PASSWORD (the
superuser: independent of the API key opentide deploys with) or
E2E_ELASTIC_API_KEY. E2E_ELASTIC_CA names a CA file for an https Kibana;
E2E_ELASTIC_SSL=false skips verification of one.
"""

from __future__ import annotations

import base64
import json
from collections.abc import Mapping
from typing import Any
from urllib.parse import quote, urlencode

from . import _http

API_VERSION = "2023-10-31"
PAGE = 100


def _base(env: Mapping[str, str]) -> str:
    base = env["E2E_ELASTIC_KIBANA_URL"].rstrip("/")
    space = env.get("E2E_ELASTIC_SPACE") or "default"
    return base if space == "default" else f"{base}/s/{quote(space, safe='')}"


def _headers(env: Mapping[str, str], *, write: bool) -> dict[str, str]:
    headers = {
        "Accept": "application/json",
        "Content-Type": "application/json",
        "elastic-api-version": API_VERSION,
    }
    if env.get("E2E_ELASTIC_USER") and env.get("E2E_ELASTIC_PASSWORD"):
        token = base64.b64encode(
            f"{env['E2E_ELASTIC_USER']}:{env['E2E_ELASTIC_PASSWORD']}".encode()
        ).decode()
        headers["Authorization"] = f"Basic {token}"
    else:
        headers["Authorization"] = f"ApiKey {env['E2E_ELASTIC_API_KEY']}"
    if write:
        headers["kbn-xsrf"] = "true"
    return headers


def _call(
    env: Mapping[str, str],
    method: str,
    path: str,
    body: Mapping[str, Any] | None = None,
    *,
    ok: tuple[int, ...] = (),
) -> tuple[int, Any]:
    url = _base(env) + path
    ctx = _http.context(
        env.get("E2E_ELASTIC_SSL", "true").lower() != "false", env.get("E2E_ELASTIC_CA")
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


def normalise(raw: Mapping[str, Any]) -> dict[str, Any]:
    """A Kibana rule as `{present, enabled, name, query, vendor_id, raw}`, plus
    `rule_id`, `severity`, `type` and `language` for convenience."""
    return {
        "present": True,
        "enabled": bool(raw.get("enabled")),
        "name": raw.get("name"),
        "query": raw.get("query"),
        "vendor_id": raw.get("id"),
        "rule_id": raw.get("rule_id"),
        "severity": raw.get("severity"),
        "type": raw.get("type"),
        "language": raw.get("language"),
        "raw": dict(raw),
    }


def get_rule(env: Mapping[str, str], rule_ref: str) -> dict[str, Any] | None:
    """The rule whose `rule_id` is `rule_ref`, or None when Kibana has none."""
    status, body = _call(
        env, "GET", "/api/detection_engine/rules?" + urlencode({"rule_id": rule_ref}), ok=(404,)
    )
    if status == 404:
        return None
    return normalise(body)


def list_rules(env: Mapping[str, str], prefix: str = "") -> list[dict[str, Any]]:
    """Every rule of the space whose name or `rule_id` starts with `prefix`
    (all of them for an empty prefix), every page read."""
    found: list[dict[str, Any]] = []
    page = 1
    while True:
        query = urlencode(
            {"page": page, "per_page": PAGE, "sort_field": "created_at", "sort_order": "asc"}
        )
        _, body = _call(env, "GET", "/api/detection_engine/rules/_find?" + query)
        for raw in body.get("data", []):
            if (raw.get("name") or "").startswith(prefix) or (raw.get("rule_id") or "").startswith(
                prefix
            ):
                found.append(normalise(raw))
        if page * PAGE >= int(body.get("total", 0)) or not body.get("data"):
            return found
        page += 1


# What each kind of tamper changes: the field, and how to derive the new value.
TAMPERS = ("severity", "query", "enabled")


def tamper(env: Mapping[str, str], rule_ref: str, what: str = "severity") -> dict[str, Any]:
    """Change the rule behind opentide's back, as an analyst in the console
    would, so `opentide drift` must report it. `what` is `severity` (the
    default: set it to something the rule does not have), `query` (append a
    clause) or `enabled` (flip it). Returns `{field, before, after}`."""
    if what not in TAMPERS:
        raise ValueError(f"unknown tamper {what!r}; one of {TAMPERS}")
    current = get_rule(env, rule_ref)
    if current is None:
        raise LookupError(f"no rule {rule_ref} to tamper with")
    before = current[what]
    if what == "severity":
        after: Any = "low" if before != "low" else "critical"
    elif what == "enabled":
        after = not before
    else:
        after = f'({before}) or process.name: "e2e-tampered.exe"'
        if current.get("language") == "lucene":
            after = f'({before}) OR process.name:"e2e-tampered.exe"'
    _call(env, "PATCH", "/api/detection_engine/rules", {"rule_id": rule_ref, what: after})
    return {"field": what, "before": before, "after": after}


def delete_rule(env: Mapping[str, str], rule_ref: str) -> bool:
    """Delete the rule `rule_ref`; False when Kibana had none."""
    status, _ = _call(
        env,
        "DELETE",
        "/api/detection_engine/rules?" + urlencode({"rule_id": rule_ref}),
        ok=(404,),
    )
    return status != 404


def delete_all(env: Mapping[str, str], prefix: str = "") -> int:
    """Delete every rule `list_rules(env, prefix)` finds; returns how many."""
    rules = list_rules(env, prefix)
    for rule in rules:
        _call(
            env,
            "DELETE",
            "/api/detection_engine/rules?" + urlencode({"rule_id": rule["rule_id"]}),
            ok=(404,),
        )
    return len(rules)
