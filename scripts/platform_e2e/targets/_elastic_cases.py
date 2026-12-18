"""The rules of the Elastic target's coverage: one per rule type and language, and one that sets
every field of the block that does not depend on a licence.

``Case`` is one such rule: its block (the rule file's ``configurations.elastic``), the alerts a
backtest must count on each of the seeded days (``containers/elastic/seed.py`` derives them), and
what the drift tampers change. ``document`` writes the rule file; the file is the repository's
truth, the dry run's ``api_request.payload`` is what opentide plans, and Kibana's answer is what
the tenant holds.
"""

from __future__ import annotations

import dataclasses
import json
import re
from collections.abc import Mapping, Sequence
from typing import Any

#: The deterministic index (``seed.py``) and the indicator index of the indicator match rule.
FIXED = "e2e-fixed"
INDICATORS = "e2e-indicators"

#: Kibana's severity for each ``response.alert_severity`` and its default risk score.
SEVERITY = {
    "Low": ("low", 21),
    "Medium": ("medium", 47),
    "High": ("high", 73),
    "Critical": ("critical", 99),
}

#: A rule that runs every 5 minutes over a 6 minute window (5m plus the 1m look-back).
SCHEDULE: dict[str, Any] = {"interval": "5m", "lookback": "1m"}


# --------------------------------------------------------------------------------------------
# YAML: block style, scalars as JSON (a JSON string is a YAML double-quoted scalar)
# --------------------------------------------------------------------------------------------

_PLAIN_KEY = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def _scalar(value: Any) -> str:
    if isinstance(value, dict):
        return "{}"
    if isinstance(value, (list, tuple)):
        return "[]"
    return json.dumps(value, ensure_ascii=False)


def _key(key: Any) -> str:
    text = str(key)
    return text if _PLAIN_KEY.fullmatch(text) else json.dumps(text)


def emit(value: Any, indent: int = 0) -> list[str]:
    """*value* as the lines of block-style YAML."""
    pad = " " * indent
    lines: list[str] = []
    if isinstance(value, Mapping):
        for key, item in value.items():
            if isinstance(item, (Mapping, list, tuple)) and item:
                lines.append(f"{pad}{_key(key)}:")
                lines.extend(emit(item, indent + 2))
            else:
                lines.append(f"{pad}{_key(key)}: {_scalar(item)}")
    else:
        for item in value:
            if isinstance(item, Mapping) and item:
                inner = emit(item, indent + 2)
                lines.append(f"{pad}- {inner[0].lstrip()}")
                lines.extend(inner[1:])
            else:
                lines.append(f"{pad}- {_scalar(item)}")
    return lines


def document(
    name: str,
    uuid: str,
    block: Mapping[str, Any],
    *,
    severity: str = "Medium",
    techniques: Sequence[str] = (),
    description: str = "Platform end-to-end rule.",
    author: str = "e2e",
    procedure: str | None = None,
    references: Sequence[str] = (),
    version: int = 1,
) -> str:
    """The rule file of a rule whose Elastic block is *block*."""
    rule: dict[str, Any] = {
        "name": name,
        "metadata": {
            "uuid": uuid,
            "schema": "rule::1.1",
            "version": version,
            "created": "2026-01-01",
            "modified": "2026-01-02",
            "tlp": "clear",
            "author": author,
        },
        "description": description,
    }
    if techniques:
        rule["techniques"] = list(techniques)
    if references:
        rule["references"] = {"public": {str(i + 1): url for i, url in enumerate(references)}}
    response: dict[str, Any] = {"alert_severity": severity}
    if procedure:
        response["procedure"] = {"analysis": procedure}
    rule["response"] = response
    rule["configurations"] = {"elastic": dict(block)}
    return "\n".join(emit(rule)) + "\n"


# --------------------------------------------------------------------------------------------
# The cases
# --------------------------------------------------------------------------------------------


@dataclasses.dataclass(frozen=True)
class Case:
    """A rule of the coverage and what is asserted of it."""

    key: str
    #: Kibana's rule type (``type`` of the block).
    kind: str
    block: Mapping[str, Any]
    severity: str = "Medium"
    techniques: tuple[str, ...] = ()
    description: str = "Platform end-to-end rule."
    #: The alerts a backtest counts on each of the seeded days, ``None`` for a rule not replayed.
    per_day: int | None = None
    #: The alerts of the first seeded day, when it is not ``per_day`` (new terms).
    first_day: int | None = None
    #: Needs a licence beyond Basic (``trial``): ``"trial"``, else ``None``.
    licence: str | None = None
    #: What the rule is for, in the report.
    note: str = ""
    references: tuple[str, ...] = ()
    procedure: str | None = None

    def rule_block(self, status: str = "PRODUCTION") -> dict[str, Any]:
        """The block with its ``status`` (the first key, as ``opentide new`` writes it)."""
        return {"status": status, **self.block}

    def render(self, name: str, uuid: str, status: str = "PRODUCTION", version: int = 1) -> str:
        """The rule file."""
        return document(
            name,
            uuid,
            self.rule_block(status),
            severity=self.severity,
            techniques=self.techniques,
            description=self.description,
            references=self.references,
            procedure=self.procedure,
            version=version,
        )


def query_case(
    key: str, query: str, *, language: str = "kuery", per_day: int | None, **more: Any
) -> Case:
    """A ``query`` rule on the fixed index."""
    block = {
        "type": "query",
        "language": language,
        "query": query,
        "index": [FIXED],
        "scheduling": dict(SCHEDULE),
    }
    return Case(key, "query", block, per_day=per_day, **more)


CASES: tuple[Case, ...] = (
    query_case(
        "kql",
        'process.name: "powershell.exe"',
        per_day=3,
        severity="High",
        techniques=("T1059.001",),
        note="Kibana KQL",
    ),
    query_case(
        "lucene",
        'process.name:"powershell.exe" AND NOT user.name:bob',
        language="lucene",
        per_day=2,
        note="Lucene",
    ),
    Case(
        "eql",
        "eql",
        {
            "type": "eql",
            "query": 'process where process.name == "cmd.exe"',
            "index": [FIXED],
            "scheduling": dict(SCHEDULE),
            "eql": {"timestamp_field": "@timestamp", "event_category_override": "event.category"},
        },
        severity="Low",
        techniques=("T1059.003",),
        per_day=2,
        note="EQL event query",
    ),
    Case(
        "eql_sequence",
        "eql",
        {
            "type": "eql",
            "query": (
                "sequence by host.name with maxspan=5m\n"
                '  [process where process.name == "powershell.exe"]\n'
                '  [network where destination.ip == "10.0.0.5"]'
            ),
            "index": [FIXED],
            "scheduling": dict(SCHEDULE),
        },
        severity="High",
        per_day=2,
        note="EQL sequence: a PowerShell start then a connection to 10.0.0.5 on one host",
    ),
    Case(
        "esql",
        "esql",
        {
            "type": "esql",
            "query": (
                "FROM e2e-fixed METADATA _id, _version, _index\n"
                '| WHERE process.name == "powershell.exe"'
            ),
            "scheduling": dict(SCHEDULE),
        },
        per_day=3,
        note="ES|QL, rows",
    ),
    Case(
        "esql_stats",
        "esql",
        {
            "type": "esql",
            "query": (
                "FROM e2e-fixed METADATA _id, _version, _index\n"
                '| WHERE process.name == "powershell.exe"\n'
                "| STATS c = COUNT(*) BY host.name\n"
                "| WHERE c >= 2"
            ),
            "scheduling": dict(SCHEDULE),
        },
        per_day=1,
        note="ES|QL, aggregating: hosts with two PowerShell starts",
    ),
    Case(
        "threshold",
        "threshold",
        {
            "type": "threshold",
            "language": "kuery",
            "query": 'process.name: "powershell.exe"',
            "index": [FIXED],
            "threshold": {"field": ["host.name"], "value": 2},
            "scheduling": dict(SCHEDULE),
        },
        severity="High",
        per_day=1,
        note="threshold: two PowerShell starts on one host",
    ),
    Case(
        "threshold_cardinality",
        "threshold",
        {
            "type": "threshold",
            "language": "kuery",
            "query": "event.category: process",
            "index": [FIXED],
            "threshold": {
                "field": [],
                "value": 1,
                "cardinality": {"field": "host.name", "value": 4},
            },
            "scheduling": dict(SCHEDULE),
        },
        per_day=1,
        note="threshold with a cardinality: four hosts start processes",
    ),
    Case(
        "new_terms",
        "new_terms",
        {
            "type": "new_terms",
            "language": "kuery",
            "query": "event.category: process",
            "index": [FIXED],
            "new_terms": {"fields": ["user.name"], "history_window_start": "7d"},
            "scheduling": dict(SCHEDULE),
        },
        per_day=0,
        first_day=4,
        note="new terms: alice, bob, carol and dave are new on the first day, none after",
    ),
    Case(
        "threat_match",
        "threat_match",
        {
            "type": "threat_match",
            "language": "kuery",
            "query": "event.category: network",
            "index": [FIXED],
            "scheduling": dict(SCHEDULE),
            "threat": {
                "index": [INDICATORS],
                "query": 'threat.indicator.type: "ipv4-addr"',
                "language": "kuery",
                "indicator_path": "threat.indicator",
                "mapping": [
                    {"entries": [{"field": "destination.ip", "value": "threat.indicator.ip"}]}
                ],
            },
        },
        severity="Critical",
        per_day=3,
        note="indicator match: the three connections to 10.0.0.5",
    ),
)

#: An indicator match rule that leaves ``threat.indicator_path`` out: Kibana answers its default
#: (``threat.indicator``) and drift reports it as added (a product defect, the target lists it).
THREAT_DEFAULT_PATH = Case(
    "threat_default_path",
    "threat_match",
    {
        "type": "threat_match",
        "language": "kuery",
        "query": "event.category: network",
        "index": [FIXED],
        "scheduling": dict(SCHEDULE),
        "threat": {
            "index": [INDICATORS],
            "query": 'threat.indicator.type: "ipv4-addr"',
            "mapping": [{"entries": [{"field": "destination.ip", "value": "threat.indicator.ip"}]}],
        },
    },
    severity="Critical",
    per_day=3,
    note="indicator match without indicator_path",
)

#: The case whose rule sets every field of the block that needs no licence.
KITCHEN_SINK_KEY = "kitchen_sink"


def kitchen_sink(
    *,
    exception_list: Mapping[str, str] | None,
    connector_id: str | None,
    suppression: bool,
) -> Case:
    """The rule that sets as many fields as a Basic licence takes.

    *exception_list* (``id``, ``list_id``) and *connector_id* name what Kibana holds in the
    space; *suppression* adds alert suppression (Kibana stores it on Basic too, and applies it
    from a Platinum licence).
    """
    block: dict[str, Any] = {
        "type": "query",
        "language": "kuery",
        "query": 'process.name: "powershell.exe" and not user.name: "svc-backup"',
        "index": [FIXED],
        "filters": [{"field": "host.name", "value": "ws-99", "negate": True}],
        "scheduling": {"interval": "10m", "lookback": "2m", "max_alerts": 250},
        "severity": {
            "default": "High",
            "mapping": [{"field": "user.name", "value": "alice", "severity": "critical"}],
        },
        "risk": {
            "score": 80,
            "mapping": [{"field": "host.risk.calculated_score_norm", "value": ""}],
        },
        "highlighted_fields": ["host.name", "user.name", "process.command_line"],
        "required_fields": [
            {"name": "user.name", "type": "keyword"},
            {"name": "process.name", "type": "keyword"},
        ],
        "integration": ["windows", {"package": "endpoint", "version": "^8.0.0"}],
        "guide": {
            "investigation": "Open the process tree of the host.\n\nCheck the parent process.",
            "setup": "Windows process events with the ECS `process.*` fields.",
        },
        "false_positives": ["Administrators running scripts.", "Backup agents."],
        "tags": ["Windows", "e2e-kitchen-sink"],
        "overrides": {"name": "message", "timestamp": "event.ingested", "disable_fallback": False},
        "actions": {
            "timeline": {"id": "e2e-timeline-template", "title": "e2e investigation"},
        },
    }
    if suppression:
        block["suppression"] = {
            "group_by": ["host.name"],
            "duration": "1h",
            "missing_fields_strategy": "doNotSuppress",
        }
    if exception_list:
        block["exceptions"] = {
            "lists": [
                {
                    "id": exception_list["id"],
                    "list_id": exception_list["list_id"],
                    "namespace_type": "single",
                    "type": "detection",
                }
            ]
        }
    if connector_id:
        block["actions"]["notify"] = [
            {
                "id": connector_id,
                "action_type_id": ".server-log",
                "group": "default",
                "params": {"level": "info", "message": "e2e: {{rule.name}} on {{host.name}}"},
                "frequency": {"summary": False, "notifyWhen": "onActiveAlert", "throttle": None},
            }
        ]
    return Case(
        KITCHEN_SINK_KEY,
        "query",
        block,
        severity="High",
        techniques=("T1059.001", "T1059.003", "T1218.011", "T1021.002"),
        description="Every field of the block that needs no licence.",
        references=("https://attack.mitre.org/techniques/T1059/", "https://example.invalid/e2e"),
        procedure="Triage the host, then the user.",
        per_day=None,
        note="every field of the block",
    )


#: The cases that are not replayed: they exist for what they set.
BUILDING_BLOCK = Case(
    "building_block",
    "query",
    {
        "type": "query",
        "language": "kuery",
        "query": 'process.name: "notepad.exe"',
        "index": [FIXED],
        "building_block": True,
        "scheduling": dict(SCHEDULE),
    },
    severity="Low",
    note="building block: Kibana marks the rule, a backtest counts nothing",
)

#: A rule with no ``index``: it takes the tenant's ``setup.index`` (``logs-*``).
TENANT_INDEX = Case(
    "tenant_index",
    "query",
    {
        "type": "query",
        "language": "kuery",
        "query": 'process.name: "cmd.exe"',
        "scheduling": dict(SCHEDULE),
    },
    severity="Low",
    note="no index: the tenant's setup.index",
)

#: The machine learning rule (a licence beyond Basic and an anomaly detection job).
ML_JOB = "e2e-anomaly-job"
MACHINE_LEARNING = Case(
    "machine_learning",
    "machine_learning",
    {
        "type": "machine_learning",
        "machine_learning": {"job_id": ML_JOB, "anomaly_threshold": 50},
        "scheduling": dict(SCHEDULE),
    },
    severity="Medium",
    licence="trial",
    note="machine learning (trial licence, an existing anomaly detection job)",
)


def data_view_case(view_id: str) -> Case:
    """A rule on an existing Kibana data view in place of an index."""
    return Case(
        "data_view",
        "query",
        {
            "type": "query",
            "language": "kuery",
            "query": 'process.name: "cmd.exe"',
            "data_view_id": view_id,
            "scheduling": dict(SCHEDULE),
        },
        severity="Low",
        per_day=2,
        note="a Kibana data view in place of an index",
    )


# --------------------------------------------------------------------------------------------
# Comparing the plan with the tenant
# --------------------------------------------------------------------------------------------

#: Members Kibana writes itself or adds to what it was sent.
KIBANA_OWN = frozenset(
    {
        "id",
        "version",
        "revision",
        "created_at",
        "created_by",
        "updated_at",
        "updated_by",
        "execution_summary",
        "immutable",
        "rule_source",
        "outcome",
        "alias_target_id",
        "alias_purpose",
        "output_index",
        "meta",
        "namespace",
        "throttle",
        "concurrent_searches",
        "items_per_search",
    }
)

#: What Kibana adds inside an object it was sent: ``ecs`` on each required field, ``uuid`` on each
#: action, the defaults of an action's ``frequency``.
ADDED_INSIDE = frozenset({"ecs", "uuid"})

#: Members Kibana answers at its default when the rule leaves them out (docs/cli/deploy.md).
DEFAULTS: dict[str, Any] = {"max_signals": 100}


def _norm_text(value: Any) -> Any:
    return " ".join(value.split()) if isinstance(value, str) else value


def differences(planned: Any, held: Any, path: str = "") -> list[str]:
    """What of *planned* (the dry run's payload) *held* (Kibana's rule) does not hold.

    *held* may carry more (every member Kibana adds); every member and item of *planned* must be
    in it, equal. Text is compared with its white space collapsed (Kibana keeps a query as sent,
    a deploy trims it), numbers by value (``73`` is ``73.0``).
    """
    if isinstance(planned, Mapping):
        if not isinstance(held, Mapping):
            return [f"{path or '.'}: planned an object, Kibana holds {held!r}"]
        found: list[str] = []
        for key, value in planned.items():
            if key not in held:
                found.append(f"{path}{key}: planned {value!r}, Kibana holds nothing")
                continue
            found.extend(differences(value, held[key], f"{path}{key}."))
        return found
    if isinstance(planned, list):
        if not isinstance(held, list) or len(held) != len(planned):
            return [f"{path.rstrip('.')}: planned {planned!r}, Kibana holds {held!r}"]
        found = []
        for index, (value, other) in enumerate(zip(planned, held, strict=True)):
            found.extend(differences(value, other, f"{path}{index}."))
        return found
    if isinstance(planned, (int, float)) and not isinstance(planned, bool):
        same = isinstance(held, (int, float)) and not isinstance(held, bool) and planned == held
    else:
        same = _norm_text(planned) == _norm_text(held)
    return [] if same else [f"{path.rstrip('.')}: planned {planned!r}, Kibana holds {held!r}"]


def unplanned(planned: Mapping[str, Any], held: Mapping[str, Any]) -> list[str]:
    """The members Kibana holds that a replace should have set, though the plan has none: a
    rule must not carry a value the repository does not say (a leftover of a tamper)."""
    empty = (None, "", [], {})
    extra = []
    for key, value in held.items():
        if key in planned or key in KIBANA_OWN:
            continue
        if value in empty or DEFAULTS.get(key) == value:
            continue
        extra.append(key)
    return sorted(extra)
