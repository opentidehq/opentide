"""Graylog's end-to-end steps, the pure part: rule files, what a server of a version holds, and the
comparison of a definition Graylog answers with what opentide sent. No network, no process.

``adapt`` turns the definition the dry run shows (always the newest shape: a dry run reads no
server version) into what a server of a given version must hold, from the version table of
``specs/platforms/graylog-1.0.md`` (Versions). ``diff`` is the field by field comparison, written
here and not taken from the connector so that a mistake of the connector's cannot hide in both.
"""

from __future__ import annotations

import copy
import json
import re
from collections.abc import Mapping
from typing import Any

Version = tuple[int, int, int]

#: Graylog's own members of a definition, which a request never carries.
SERVER_KEYS = frozenset(
    {"id", "state", "storage", "scheduler", "updated_at", "matched_at", "_entity_source"}
)

#: Lists that are sets: Graylog keeps no order for them (it answers streams and categories sorted).
SET_PATHS = frozenset({"tags", "tactics_techniques", "config.streams", "config.stream_categories"})

#: A member Graylog adds with a value of its own, as a regular expression of the dotted path
#: (a list index is a number) and the value: what the specification says it writes.
DEFAULTS: tuple[tuple[re.Pattern[str], Any], ...] = (
    (re.compile(r"^config\.event_limit$"), 0),
    (re.compile(r"^field_spec\.[^.]+\.providers\.\d+\.exclude_empty_fields$"), True),
    # Graylog's own defaults of a series: an `avg` is not a whole number, a `percentage` counts
    # messages. Drift excuses both, on those two functions only (#4016).
    (re.compile(r"^config\.series\.\d+\.whole_number$"), False),
    (re.compile(r"^config\.series\.\d+\.strategy$"), "COUNT"),
)


def parse_version(text: str) -> Version:
    """``7.2.2+94adc86`` as ``(7, 2, 2)``."""
    match = re.match(r"(\d+)\.(\d+)\.(\d+)", text)
    if match is None:
        raise ValueError(f"not a Graylog version: {text!r}")
    return int(match.group(1)), int(match.group(2)), int(match.group(3))


def takes_tags(version: Version) -> bool:
    """Tags and ``tactics_techniques`` are 7.2 and later."""
    return version >= (7, 2, 0)


def takes_summary(version: Version) -> bool:
    """``event_summary_template`` is 7.1 and later."""
    return version >= (7, 1, 0)


def informational(version: Version) -> int:
    """The number Graylog's Informational priority is sent as: 0 from 7.1, else Low's 1."""
    return 0 if version >= (7, 1, 0) else 1


# ------------------------------------------------------------------------------------------
# rule files
# ------------------------------------------------------------------------------------------


def rule_yaml(
    uuid: str,
    name: str,
    block: Mapping[str, Any],
    *,
    description: str = "An end-to-end rule.",
    techniques: list[str] | None = None,
    severity: str | None = "High",
    status: str = "PRODUCTION",
) -> str:
    """A ``rule::1.1`` file with a Graylog block. Every value is written as JSON, which YAML
    reads: no quoting question, whatever the query holds."""
    lines = [
        f"name: {json.dumps(name)}",
        "metadata:",
        f"  uuid: {uuid}",
        "  schema: rule::1.1",
        "  version: 1",
        '  created: "2026-01-01"',
        '  modified: "2026-01-02"',
        "  tlp: clear",
        f"description: {json.dumps(description)}",
    ]
    if techniques:
        lines.append(f"techniques: {json.dumps(techniques)}")
    if severity:
        lines += ["response:", f"  alert_severity: {severity}"]
    lines += [
        "configurations:",
        "  graylog:",
        "    enabled: true",
        "    schema: platform::graylog::1.0",
        f"    status: {status}",
    ]
    lines += [f"    {key}: {json.dumps(value)}" for key, value in block.items()]
    return "\n".join(lines) + "\n"


def platform_toml(
    *,
    url: str,
    tenants: list[dict[str, Any]],
    ssl: bool = False,
    extra_setup: Mapping[str, str] | None = None,
) -> str:
    """The platform file: each tenant is ``{name, strategies, token_variable, streams,
    stream_ids, notification_ids, tags, ssl, url}`` (the last two default to the arguments)."""
    out = ['[platform]\nenabled = true\nname = "Graylog"\n']
    for tenant in tenants:
        out.append("[[tenants]]")
        out.append(f"name = {json.dumps(tenant['name'])}")
        out.append(f"strategies = {json.dumps(tenant.get('strategies', ['PREVIEW', 'RELEASE']))}")
        out.append("[tenants.setup]")
        verify = tenant.get("ssl", ssl)
        out.append(f"ssl = {json.dumps(verify)}")
        out.append(f"url = {json.dumps(tenant.get('url', url))}")
        out.append(f"token = {json.dumps('$' + tenant.get('token_variable', 'GRAYLOG_TOKEN'))}")
        out.append("allow_leading_wildcard = false")
        if tenant.get("streams") is not None:
            out.append(f"streams = {json.dumps(tenant['streams'])}")
        if tenant.get("tags") is not None:
            out.append(f"tags = {json.dumps(tenant['tags'])}")
        for key, value in (extra_setup or {}).items():
            out.append(f"{key} = {value}")
        out.append("[tenants.setup.stream_ids]")
        out += [f"{alias} = {json.dumps(i)}" for alias, i in tenant.get("stream_ids", {}).items()]
        out.append("[tenants.setup.notification_ids]")
        out += [
            f"{alias} = {json.dumps(i)}" for alias, i in tenant.get("notification_ids", {}).items()
        ]
        out.append("")
    return "\n".join(out)


# ------------------------------------------------------------------------------------------
# what a server of a version holds
# ------------------------------------------------------------------------------------------


def marker_line(uuid: str) -> str:
    """What a description ends with below 7.2, where Graylog keeps no tags: the paragraph the rule
    *uuid* is found by (graylog-1.0, "Pull-request staging")."""
    return f"\n\nopentide: {uuid}"


def adapt(entity: Mapping[str, Any], version: Version) -> dict[str, Any]:
    """The definition a server of *version* must hold for the dry run's *entity* (7.2's shape).

    * below 7.2: no ``tags`` or ``tactics_techniques``; the ATT&CK ids go into the description
      (``\\n\\nATT&CK: T1, T2``) and an ``attack_techniques`` event field (unless the block has
      its own); the marker is the description's last paragraph, not the first tag
      (:func:`marker_line`);
    * below 7.1: no ``event_summary_template``, and Informational (0) is Low's 1.
    """
    held = copy.deepcopy(dict(entity))
    held.pop("share_request", None)
    if not takes_tags(version):
        ids = list(held.pop("tactics_techniques", None) or [])
        tags = held.pop("tags", None) or []
        if ids:
            held["description"] = f"{held.get('description', '')}\n\nATT&CK: {', '.join(ids)}"
            spec = held.setdefault("field_spec", {})
            spec.setdefault(
                "attack_techniques",
                {
                    "data_type": "string",
                    "providers": [
                        {"type": "template-v1", "template": ",".join(ids), "require_values": False}
                    ],
                },
            )
        marker = next((t.removeprefix("opentide.") for t in tags if t.startswith("opentide.")), "")
        if marker:
            held["description"] = f"{held.get('description', '')}{marker_line(marker)}"
    if not takes_summary(version):
        held.pop("event_summary_template", None)
        if held.get("priority") == 0:
            held["priority"] = 1
    return held


def _empty(value: Any) -> bool:
    return value is None or value in ([], {}, "")


def _number(value: Any) -> bool:
    return isinstance(value, int | float) and not isinstance(value, bool)


def diff(expected: Any, held: Any, path: str = "") -> list[str]:
    """What differs between a definition as sent (*expected*) and as Graylog holds it (*held*).

    A member sent must be held equal (numbers by value; ``tags`` and ``tactics_techniques`` as
    sets; every other list in order). A member Graylog holds that was not sent is a difference
    unless it is empty, one of Graylog's own (``SERVER_KEYS``) or a default it writes
    (``DEFAULTS``)."""
    if isinstance(expected, Mapping):
        if not isinstance(held, Mapping):
            return [f"{path or '.'}: sent an object, held {held!r}"]
        out: list[str] = []
        for key, value in expected.items():
            at = f"{path}.{key}" if path else str(key)
            if key not in held:
                if not _empty(value):
                    out.append(f"{at}: sent {value!r}, held nothing")
                continue
            out += diff(value, held[key], at)
        for key, value in held.items():
            at = f"{path}.{key}" if path else str(key)
            if key in expected or (not path and key in SERVER_KEYS) or _empty(value):
                continue
            if any(pattern.match(at) and value == default for pattern, default in DEFAULTS):
                continue
            out.append(f"{at}: not sent, held {value!r}")
        return out
    if isinstance(expected, list):
        if not isinstance(held, list):
            return [f"{path}: sent a list, held {held!r}"]
        if path in SET_PATHS:
            return [] if set(expected) == set(held) else [f"{path}: sent {expected}, held {held}"]
        if len(expected) != len(held):
            return [f"{path}: sent {len(expected)} items {expected!r}, held {len(held)} {held!r}"]
        out = []
        for index, (a, b) in enumerate(zip(expected, held, strict=True)):
            out += diff(a, b, f"{path}.{index}")
        return out
    if _number(expected) and _number(held):
        return [] if float(expected) == float(held) else [f"{path}: sent {expected}, held {held}"]
    return (
        []
        if expected == held and type(expected) is type(held)
        else [f"{path}: sent {expected!r}, held {held!r}"]
    )


def paths_named(findings: list[dict[str, Any]], uuid: str) -> list[str]:
    """The ``path`` of each difference drift reports for the rule *uuid*."""
    out: list[str] = []
    for finding in findings:
        if finding.get("uuid") == uuid:
            out += [str(d.get("path")) for d in finding.get("differences") or []]
    return out


def vulnerable(version: Version) -> bool:
    """Below 6.3.12, 7.0.16 and 7.1.12 a revoked access token may keep working
    (``graylog_version_vulnerable``, GHSA-j769-9gv9-65gr)."""
    fixed = {(6, 3): 12, (7, 0): 16, (7, 1): 12}
    line = (version[0], version[1])
    if line in fixed:
        return version[2] < fixed[line]
    return version < (6, 3, 0)
