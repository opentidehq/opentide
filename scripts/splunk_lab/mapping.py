"""The reference mapping of RFC 0026: a `platform::splunk::2.0` block to its saved-search form.

It is the executable form of the RFC's field table, small enough to read beside it.
Every value comes from one field of the block, or from SAVED_SEARCH_DEFAULTS when the
block leaves the field out: a deploy writes the whole state it owns, so a field
removed from a rule is reset on the tenant, not left behind. Nothing reads the
tenant but its Enterprise Security switch.

    python scripts/splunk_lab/mapping.py <rule.yaml> [--es]
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

import yaml

STRING, BOOL, INT, LIST, JSON = "string", "bool", "int", "list", "json"
ES = "es-public"  # from Splunk's contentctl templates and ES docs; not run here


def param(
    kind: str,
    default: Any = "",
    allowed: list[Any] | None = None,
    *,
    required: bool = False,
    scope: str = "search",
    verified: str = "live",
) -> dict[str, Any]:
    """One alert-action parameter of the catalog."""
    return {
        "type": kind,
        "default": default,
        "allowed": allowed,
        "required": required,
        "scope": scope,
        "verified": verified,
    }


CATALOG: dict[str, dict[str, Any]] = {
    # Splunk 10.6.2.5 and 9.4.18: alert_actions.conf.spec and alerts/alert_actions [live]
    "email": {
        "custom": False,
        "label": "Send email",
        "params": {
            "to": param(STRING, required=True),
            "cc": param(STRING),
            "bcc": param(STRING),
            "priority": param(INT, 3, [1, 2, 3, 4, 5]),
            "subject.alert": param(STRING, "Splunk Alert: $name$"),
            "message.alert": param(STRING, "The alert condition for '$name$' was triggered."),
            "content_type": param(STRING, "html", ["html", "plain"]),
            "include.results_link": param(BOOL, True),
            "include.search": param(BOOL, False),
            "include.trigger": param(BOOL, False),
            "include.trigger_time": param(BOOL, False),
            "include.view_link": param(BOOL, True),
            "inline": param(BOOL, False),
            "sendcsv": param(BOOL, False),
            "sendpdf": param(BOOL, False),
            "sendpng": param(BOOL, False),
            "from": param(STRING, scope="server"),
            "mailserver": param(STRING, scope="server"),
        },
    },
    "webhook": {
        "custom": True,
        "label": "Webhook",
        "params": {
            "url": param(STRING, required=True),
            "user_agent": param(STRING, "Splunk/$server.guid$", scope="server"),
        },
    },
    "logevent": {
        "custom": True,
        "label": "Log Event",
        "params": {
            "event": param(STRING, required=True),
            "host": param(STRING),
            "source": param(STRING, "alert:$name$"),
            "sourcetype": param(STRING, "generic_single_line"),
            "index": param(STRING, "main"),
        },
    },
    "lookup": {
        "custom": False,
        "label": "Output results to lookup",
        "params": {"filename": param(STRING, required=True), "append": param(BOOL, False)},
    },
    "summary_index": {
        "custom": False,
        "label": "Log to summary index",
        "params": {
            "_name": param(STRING, "summary"),
            "_type": param(STRING, "event", ["event", "metric"]),
            "inline": param(BOOL, True),
        },
    },
    "script": {
        "custom": False,
        "label": "Run a script (deprecated)",
        "params": {"filename": param(STRING, required=True)},
    },
    # source: Splunk Enterprise Security (not installable here)
    "notable": {
        "custom": True,
        "es": True,
        "label": "Notable / finding",
        "params": {
            "rule_title": param(STRING, verified=ES),
            "rule_description": param(STRING, verified=ES),
            "security_domain": param(
                STRING,
                "threat",
                ["access", "endpoint", "network", "threat", "identity", "audit"],
                verified=ES,
            ),
            "severity": param(
                STRING,
                "high",
                ["informational", "low", "medium", "high", "critical", "unknown"],
                verified=ES,
            ),
            "default_owner": param(STRING, verified=ES),
            "default_status": param(STRING, verified=ES),
            "nes_fields": param(LIST, verified=ES),
            "drilldown_name": param(STRING, verified=ES),
            "drilldown_search": param(STRING, verified=ES),
            "drilldown_earliest_offset": param(STRING, verified=ES),
            "drilldown_latest_offset": param(STRING, verified=ES),
            "drilldown_searches": param(JSON, [], verified=ES),
            "investigation_profiles": param(JSON, {}, verified=ES),
            "extract_artifacts": param(JSON, {}, verified=ES),
            "next_steps": param(JSON, {}, verified=ES),
            "recommended_actions": param(LIST, verified=ES),
        },
    },
    "risk": {
        "custom": True,
        "es": True,
        "label": "Risk analysis",
        "params": {
            "_risk_message": param(STRING, verified=ES),
            "_risk": param(JSON, [], verified=ES),
            "_risk_score": param(INT, 0, verified=ES),
            "verbose": param(BOOL, False, verified=ES),
        },
    },
}
# A workspace's splunk.toml [[actions]] (the complete fixture declares one).
DECLARED: dict[str, dict[str, Any]] = {
    "soar_ticket": {
        "custom": True,
        "label": "Open SOAR ticket",
        "params": {
            "queue": param(STRING, "tier1"),
            "priority": param(STRING, "medium", ["low", "medium", "high"], required=True),
            "assignee": param(STRING),
        },
    }
}

# `GET saved/searches/_new` on Splunk 10.6.2.5 and 9.4.18 (identical for these keys).
SAVED_SEARCH_DEFAULTS = {
    "is_scheduled": "0",
    "cron_schedule": "",
    "dispatch.earliest_time": "",
    "dispatch.latest_time": "",
    "schedule_window": "0",
    "schedule_priority": "default",
    "allow_skew": "0",
    "realtime_schedule": "1",
    "dispatchAs": "owner",
    "alert_type": "always",
    "alert_comparator": "",
    "alert_threshold": "",
    "alert_condition": "",
    "alert.digest_mode": "1",
    "alert.expires": "24h",
    "alert.suppress": "0",
    "alert.suppress.period": "",
    "alert.suppress.fields": "",
    "alert.suppress.group_name": "",
    "alert.track": "0",
    "alert.severity": "3",
    "actions": "",
}
ES_DEFAULTS = {
    "action.correlationsearch.enabled": "0",
    "action.correlationsearch.label": "",
    "action.correlationsearch.detection_type": "",
    "action.correlationsearch.annotations": "",
}
SEVERITY = {"info": 1, "low": 2, "medium": 3, "high": 4, "critical": 5}
DIGEST = {"once": "1", "each_result": "0"}
MARKER = "opentide rule "


def text(value: Any, kind: str = STRING) -> str:
    """A value as Splunk stores it: booleans 1/0, lists comma-joined, json compact."""
    if isinstance(value, bool):
        return "1" if value else "0"
    if kind == JSON:
        return json.dumps(value, separators=(",", ":"), ensure_ascii=False)
    if isinstance(value, list):
        return ",".join(str(v) for v in value)
    return "" if value is None else str(value)


def flatten(table: dict[str, Any], whole: set[str], prefix: str = "") -> dict[str, Any]:
    """Nested maps joined with dots (`include: {search: true}` is `include.search`),
    except a parameter typed json, which stays one value."""
    flat: dict[str, Any] = {}
    for key, value in table.items():
        path = f"{prefix}{key}"
        if isinstance(value, dict) and path not in whole:
            flat.update(flatten(value, whole, path + "."))
        else:
            flat[path] = value
    return flat


def action_settings(
    name: str, params: dict[str, Any] | None, catalog: dict[str, Any]
) -> dict[str, str]:
    """An action's parameters: each search-scope one at its value or default, and a
    server-scope one only when written."""
    entry = catalog[name]
    whole = {key for key, spec in entry["params"].items() if spec["type"] == JSON}
    written = flatten(params or {}, whole)
    stem = f"action.{name}.param." if entry["custom"] else f"action.{name}."
    out: dict[str, str] = {}
    for key, spec in entry["params"].items():
        if spec["scope"] != "search" and key not in written:
            continue
        out[stem + key] = text(written.get(key, spec["default"]), spec["type"])
    return out


ES_SUFFIX = " - Rule"


def compile_block(rule: dict[str, Any], tenant: dict[str, Any]) -> tuple[str, dict[str, str]]:
    """The saved-search name and form a 2.0 block deploys (create adds `name`)."""
    b = rule["configurations"]["splunk"]
    assert b.get("schema") == "platform::splunk::2.0"
    catalog = {**CATALOG, **DECLARED}
    form = dict(SAVED_SEARCH_DEFAULTS)
    if tenant.get("enterprise_security"):
        form.update(ES_DEFAULTS)
    name = (b.get("name") or rule["name"]).strip()
    written = name
    if "enterprise_security" in b and not name.endswith(ES_SUFFIX):
        name += ES_SUFFIX  # ES lists only correlation searches named "... - Rule" (E2, E3)
    form["search"] = b["query"].strip()
    description = (b.get("description") or rule.get("description") or "").strip()
    form["description"] = (
        f"{description}\n\n{MARKER}{rule['metadata']['uuid']}"
        if description
        else MARKER + rule["metadata"]["uuid"]
    )
    # The lab marks DISABLEMENT with the status `DISABLED`; opentide reads the status strategy.
    form["disabled"] = "1" if b.get("status") == "DISABLED" else "0"
    if "run_as" in b:
        form["dispatchAs"] = b["run_as"]
    s = b.get("schedule")
    if s:
        form["is_scheduled"] = "1"
        form["cron_schedule"] = s["cron"]
        for key, conf in [
            ("earliest", "dispatch.earliest_time"),
            ("latest", "dispatch.latest_time"),
            ("window", "schedule_window"),
            ("priority", "schedule_priority"),
            ("skew", "allow_skew"),
        ]:
            if key in s:
                form[conf] = text(s[key])
        if "continuous" in s:
            form["realtime_schedule"] = "0" if s["continuous"] else "1"
    rt = b.get("realtime")
    if rt is not None:  # what Splunk Web writes for "Alert type: Real-time"
        form["is_scheduled"] = "1"
        form["cron_schedule"] = "* * * * *"
        w = rt.get("window")
        form["dispatch.earliest_time"], form["dispatch.latest_time"] = (
            (f"rt-{w}", f"rt-0{w[-1]}") if w else ("rt", "rt")
        )
    t = b.get("trigger") or {}
    for key, conf in [
        ("when", "alert_type"),
        ("comparator", "alert_comparator"),
        ("threshold", "alert_threshold"),
        ("condition", "alert_condition"),
        ("expires", "alert.expires"),
    ]:
        if key in t:
            form[conf] = text(t[key])
    if "mode" in t:
        form["alert.digest_mode"] = DIGEST[t["mode"]]
    if "throttle" in t:
        th = t["throttle"]
        form["alert.suppress"] = "1"
        form["alert.suppress.period"] = th["period"]
        if "fields" in th:
            form["alert.suppress.fields"] = text(th["fields"])
        if "group_name" in th:
            form["alert.suppress.group_name"] = th["group_name"]
    names = []
    for action, params in (b.get("actions") or {}).items():
        if action == "triggered_alerts":
            form["alert.track"] = "1"
            if params and "severity" in params:
                form["alert.severity"] = str(SEVERITY[params["severity"]])
            continue
        names.append(action)
        form.update(action_settings(action, params, catalog))
    form["actions"] = ",".join(names)
    es = b.get("enterprise_security")
    if es is not None:
        form["action.correlationsearch.enabled"] = "1"
        form["action.correlationsearch.label"] = es.get("label") or written
        if "detection_type" in es:
            form["action.correlationsearch.detection_type"] = es["detection_type"]
        if "annotations" in es:
            form["action.correlationsearch.annotations"] = text(es["annotations"], "json")
    for key, value in (b.get("advanced") or {}).items():
        form[key] = text(value)
    return name, form


def main() -> None:
    rule = yaml.safe_load(Path(sys.argv[1]).read_text(encoding="utf-8"))
    name, form = compile_block(rule, {"enterprise_security": "--es" in sys.argv})
    print(json.dumps({"name": name, "form": form}, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
