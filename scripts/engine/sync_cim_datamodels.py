#!/usr/bin/env python3
"""Generate data/catalogs/spl/datamodels.toml from a splunk/pytest-splunk-addon checkout.

pytest-splunk-addon (Apache-2.0) ships one JSON file per Splunk Common
Information Model (CIM) data model in pytest_splunk_addon/data_models/: the
datasets, their parent/child lineage, every field name and the values CIM
expects for some fields. Splunk uses those files to test add-ons for CIM
compliance. This script keeps facts only (names, lineage, expected values);
the `docs` sentences are written here.

What the files leave out, and this script adds (each with its reason):

- Every dataset inherits `_time`, `host`, `source` and `sourcetype` from the
  CIM base event.
- `tag` and the asset and identity fields Enterprise Security adds to every
  root dataset (`dest_bunit`, `dest_category`, `dest_priority`, the same for
  `src`, `user`, `src_user` and `dvc`, and `dest_requires_av`,
  `dest_should_timesync`, `dest_should_update`, `dest_is_expected`). The CIM
  manual lists them on each model's page ("automatically provided by asset
  and identity correlation features").
- Fields and datasets CIM 4.x defines that the files (CIM 5 and later)
  dropped (`LEGACY_FIELDS`), since searches written for a CIM 4.x install
  still read them.
- Object names: a few files use the display name ("All Email", "Malware
  Attacks"); tstats and `datamodel=` use the object name (`All_Email`).
- Datasets and models the files do not carry: `Traffic_By_Action` as the
  parent of `Allowed_Traffic` / `Blocked_Traffic`, `Deferred_Malware`,
  `Virtual_OS.Tools`, the deprecated CIM models (Application_State,
  Change_Analysis) and the data models Enterprise Security adds (Risk,
  Threat_Intelligence, ...). Models and datasets without a complete field
  list carry `complete = false`: the engine knows their names and never
  checks their fields.

Root datasets also record the `tags` that select them: the `tag=` terms of the
file's `search_constraints` (CIM's own definition of "this event belongs to the
dataset", `tag=process tag=report` for Endpoint.Processes). A raw search that
names those tags is scoped to the dataset, and the engine checks its fields.

A second source, `DOC_MODELS`, holds data models typed in by hand from Splunk's
public documentation (the Enterprise Security manual): per model a one-line
`source`, whether its field tables are complete, and per dataset the lineage,
fields, tags, values and the page that lists them. Each such model gets a
`# <Model>: <source>` comment in the TOML. A model leaves `OPEN_MODEL_NAMES`'
name-only list when `DOC_MODELS` gives it rows. Nothing is added to those
fields (no base-event or asset enrichment): they are kept as typed.

The engine reports `spl_unknown_datamodel_field` only for a field that is
missing from a `complete` dataset *and* is a near miss of one it has, so a
field a site adds to its CIM models is never an error.

Usage:
    python scripts/engine/sync_cim_datamodels.py --source ../pytest-splunk-addon
    python scripts/engine/sync_cim_datamodels.py --source ../pytest-splunk-addon --check
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import NotRequired, TypedDict

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "data/catalogs/spl/datamodels.toml"
CIM_DOCS = "https://docs.splunk.com/Documentation/CIM/latest/User/"

BASE_FIELDS = ["_time", "host", "source", "sourcetype"]
ENRICHED = ["dest", "src", "user", "src_user", "dvc"]
ENRICHMENT_SUFFIXES = ["_bunit", "_category", "_priority"]
DEST_ENRICHMENT = [
    "dest_requires_av",
    "dest_should_timesync",
    "dest_should_update",
    "dest_is_expected",
]

# Files whose model_name is empty or wrong.
MODEL_NAMES = {"Interprocess Messaging.json": "Interprocess_Messaging"}
# Display names in the files that are not the object name tstats uses.
OBJECT_NAMES = {("JVM", "Event_Signatures"): "JVM"}
# CIM manual page for each model, where it is not the model name.
PAGES = {
    "Compute_Inventory": "Inventory",
    "Network_Resolution": "NetworkResolution",
    "Network_Sessions": "NetworkSessions",
    "Network_Traffic": "NetworkTraffic",
    "Intrusion_Detection": "IntrusionDetection",
    "Ticket_Management": "TicketManagement",
    "Data_Access": "DataAccess",
    "Event_Signatures": "EventSignatures",
    "Interprocess_Messaging": "InterprocessMessaging",
    "JVM": "JavaVirtualMachines",
}

# Datasets the files place under another parent than the CIM manual does:
# (model, lineage in the file) -> lineage in CIM.
MOVES = {
    (
        "Network_Traffic",
        "All_Traffic.Allowed_Traffic",
    ): "All_Traffic.Traffic_By_Action.Allowed_Traffic",
    (
        "Network_Traffic",
        "All_Traffic.Blocked_Traffic",
    ): "All_Traffic.Traffic_By_Action.Blocked_Traffic",
}
# Datasets the files leave out, added with no fields of their own.
EXTRA_DATASETS = {
    "Malware": ["Malware_Attacks.Deferred_Malware"],
    "Compute_Inventory": ["All_Inventory.Virtual_OS.Tools"],
    # CIM 4.x object names.
    "Event_Signatures": ["Signatures"],
    "Updates": ["Updates.Update_Errors"],
}
# Fields CIM 4.x defines that the files (CIM 5 and later) dropped. Searches
# written for a CIM 4.x install still read them. Source: the CIM 4.20 manual,
# https://docs.splunk.com/Documentation/CIM/4.20.0/User/<Model>.
LEGACY_FIELDS = {
    ("Authentication", "Authentication"): ["dest_nt_domain", "src_nt_domain", "src_user_id"],
    ("Certificates", "All_Certificates.SSL"): ["ssl_issuer_state"],
    ("Data_Access", "Data_Access"): ["tenant_id"],
    ("Event_Signatures", "Signatures"): ["dest", "signature", "signature_id", "vendor_product"],
    ("Network_Resolution", "DNS"): ["dest_port", "src_port"],
}

# Data models the files do not carry. Their names are known; their fields are
# not checked (complete = false).
OPEN_MODELS = [
    {
        "name": "Risk.All_Risk",
        "model": "Risk",
        "lineage": "All_Risk",
        "docs": "Risk events from Enterprise Security risk-based alerting (not part of the CIM).",
        "fields": [
            "risk_object",
            "risk_object_type",
            "risk_score",
            "calculated_risk_score",
            "source",
            "analyticstories",
            "tag",
            "annotations.mitre_attack.mitre_tactic",
            "annotations.mitre_attack.mitre_tactic_id",
            "annotations.mitre_attack.mitre_technique_id",
        ],
        "citation": "https://docs.splunk.com/Documentation/ES/latest/User/RiskScoring",
    },
    {
        "name": "Application_State.All_Application_State",
        "model": "Application_State",
        "lineage": "All_Application_State",
        "docs": "Deprecated CIM model (replaced by Endpoint).",
        "citation": CIM_DOCS + "ApplicationState",
    },
    {
        "name": "Change_Analysis.All_Changes",
        "model": "Change_Analysis",
        "lineage": "All_Changes",
        "docs": "Deprecated CIM model (replaced by Change).",
        "citation": CIM_DOCS + "ChangeAnalysis",
    },
]
OPEN_MODEL_NAMES = [
    "Assets_And_Identities",
    "Domain_Analysis",
    "Identity_Management",
    "Incident_Management",
    "Splunk_Audit",
    "Splunk_CIM_Validation",
    "Threat_Intelligence",
    "UEBA",
]


class DocDataset(TypedDict):
    """One dataset typed from Splunk's documentation."""

    lineage: str  # root to dataset, dotted: "Notable_Events.Notable"
    fields: list[str]  # the fields this dataset defines, as the cited page lists them
    citation: str  # URL of the page that lists the dataset
    tags: NotRequired[list[str]]  # roots only
    values: NotRequired[dict[str, list[str]]]  # values the page lists for a field
    docs: NotRequired[str]  # one sentence; a default is written when absent


class DocModel(TypedDict):
    """A data model typed from Splunk's documentation."""

    model: str  # the object name `datamodel=` uses
    source: str  # one-line provenance, written to the TOML as a comment
    complete: bool  # applies to every dataset of the model
    datasets: list[DocDataset]


# Data models typed in from Splunk's public documentation (a fact per field, each
# dataset with the page that lists it). A model here gets its rows from this table
# and leaves OPEN_MODEL_NAMES. Rule: `complete = True` only when the cited pages
# list every dataset's whole field table; otherwise `False`, and the engine never
# checks its fields. A model must not also come from pytest-splunk-addon or
# OPEN_MODELS. The other ES models (Domain_Analysis, Identity_Management,
# Splunk_CIM_Validation, Threat_Intelligence, UEBA) have no public page that lists
# their datasets, so they stay name-only.
CIM_AUDIT = (
    "https://help.splunk.com/en/splunk-enterprise/common-information-model/8.9/"
    "data-models/splunk-audit-logs"
)
ES_DASHBOARDS = (
    "https://help.splunk.com/en/splunk-enterprise-security-8/administer/8.9/dashboards/"
    "data-model-reference-for-dashboards-in-splunk-enterprise-security"
)
DOC_MODELS: list[DocModel] = [
    {
        # The page's field table lists each dataset's own fields (inherited ones
        # excluded) and its tag table the one child, Modular Action Invocations, by
        # display name; the object name is the display name's spaces as underscores,
        # as for the other CIM models. The ES dashboards reference writes
        # `Modular_Actions.<field>` and `View_Activity.<field>`: roots. The page
        # shows no other nesting, so its six field tables are taken as the whole
        # model; a dataset it leaves out costs a near-miss check, never an error.
        "model": "Splunk_Audit",
        "source": "typed from the CIM 8.9 manual, Splunk Audit Logs (field and tag tables)",
        "complete": True,
        "datasets": [
            {
                "lineage": "Datamodel_Acceleration",
                "fields": [
                    "access_count",
                    "access_time",
                    "app",
                    "buckets",
                    "buckets_size",
                    "complete",
                    "cron",
                    "datamodel",
                    "digest",
                    "earliest",
                    "is_inprogress",
                    "last_error",
                    "last_sid",
                    "latest",
                    "mod_time",
                    "retention",
                    "size",
                    "summary_id",
                ],
                "citation": CIM_AUDIT,
                "docs": "Data model acceleration summaries (Splunk audit).",
            },
            {
                "lineage": "Modular_Actions",
                "fields": [
                    "action_mode",
                    "action_status",
                    "app",
                    "duration",
                    "component",
                    "orig_rid",
                    "orig_sid",
                    "rid",
                    "search_name",
                    "action_name",
                    "signature",
                    "sid",
                    "user",
                ],
                "tags": ["modaction"],
                "citation": CIM_AUDIT,
                "docs": "Adaptive response and custom alert action runs.",
            },
            {
                "lineage": "Modular_Actions.Modular_Action_Invocations",
                "fields": [],
                "citation": CIM_AUDIT,
                "docs": "Invocations of a modular action (tag=invocation).",
            },
            {
                "lineage": "Scheduler_Activity",
                "fields": [
                    "app",
                    "host",
                    "savedsearch_name",
                    "sid",
                    "source",
                    "sourcetype",
                    "splunk_server",
                    "status",
                    "user",
                ],
                "citation": CIM_AUDIT,
                "docs": "Scheduled search runs (Splunk audit).",
            },
            {
                "lineage": "Search_Activity",
                "fields": [
                    "host",
                    "info",
                    "search",
                    "search_et",
                    "search_lt",
                    "search_type",
                    "source",
                    "sourcetype",
                    "user",
                    "user_bunit",
                    "user_category",
                    "user_priority",
                ],
                "citation": CIM_AUDIT,
                "docs": "Searches users and the scheduler ran (Splunk audit).",
            },
            {
                "lineage": "View_Activity",
                "fields": ["app", "spent", "uri", "user", "view"],
                "citation": CIM_AUDIT,
                "docs": "Dashboard and view loads (Splunk audit).",
            },
            {
                "lineage": "Web_Service_Errors",
                "fields": ["host", "source", "sourcetype", "event_id"],
                "citation": CIM_AUDIT,
                "docs": "splunkd web service errors (Splunk audit).",
            },
        ],
    },
    {
        # The dashboards reference lists only the fields its panels read, not a
        # field table: known datasets, fields never checked. It names the model
        # "Assets And Identities"; the object name is its spaces as underscores.
        "model": "Assets_And_Identities",
        "source": "typed from the ES 8.9 manual, data model reference for dashboards",
        "complete": False,
        "datasets": [
            {
                "lineage": "All_Assets",
                "fields": ["priority", "bunit", "category", "owner"],
                "citation": ES_DASHBOARDS,
                "docs": "Enterprise Security asset inventory.",
            },
            {
                "lineage": "All_Identities",
                "fields": ["priority", "bunit", "category"],
                "citation": ES_DASHBOARDS,
                "docs": "Enterprise Security identity inventory.",
            },
        ],
    },
    {
        "model": "Incident_Management",
        "source": "typed from the ES 8.9 manual, data model reference for dashboards",
        "complete": False,
        "datasets": [
            {
                "lineage": "Notable_Events",
                "fields": [
                    "user",
                    "src",
                    "dest",
                    "rule_name",
                    "severity",
                    "urgency",
                    "security_domain",
                    "status_label",
                    "owner",
                    "savedsearch_description",
                ],
                "citation": ES_DASHBOARDS,
                "docs": "Enterprise Security notable events (findings).",
            },
        ],
    },
]

# Short descriptions for the datasets detections read most.
DOCS = {
    "Endpoint.Processes": "Process creation (CIM Endpoint).",
    "Endpoint.Filesystem": "File create/modify/delete.",
    "Endpoint.Registry": "Registry changes.",
    "Endpoint.Services": "Service install / start.",
    "Endpoint.Ports": "Listening ports.",
    "Authentication.Authentication": "Logon / auth events.",
    "Network_Traffic.All_Traffic": "Firewall / flow.",
    "Web.Web": "Proxy / HTTP.",
    "Intrusion_Detection.IDS_Attacks": "IDS / IPS alerts.",
    "Malware.Malware_Attacks": "AV / EDR malware.",
    "Change.All_Changes": "Account / object change.",
    "Network_Resolution.DNS": "DNS queries.",
    "Email.All_Email": "Email flow.",
    "Alerts.Alerts": "Product alerts.",
}


def object_name(model: str, name: str) -> str:
    return OBJECT_NAMES.get((model, name), name.replace(" ", "_"))


def constraint_tags(model: str, obj: dict) -> list[str]:
    """The tags that select a root dataset, checked against its search constraint."""
    groups = obj.get("tags") or [[]]
    tags: list[str] = []
    for tag in groups[0]:
        if tag not in tags:
            tags.append(tag)
    constraint = obj.get("search_constraints", "")
    for tag in tags:
        if not re.search(rf'\btag="?{re.escape(tag)}"?(?![\w])', constraint):
            raise SystemExit(f"{model}.{obj['name']}: tag {tag!r} is not in {constraint!r}")
    return tags


def walk(model: str, objects: list[dict], parent: str, out: dict[str, dict]) -> None:
    for obj in objects:
        lineage = (
            f"{parent}.{object_name(model, obj['name'])}"
            if parent
            else object_name(model, obj["name"])
        )
        fields = [f["name"] for f in obj.get("fields", [])]
        values = {
            f["name"]: [str(v) for v in f["expected_values"]]
            for f in obj.get("fields", [])
            if f.get("expected_values")
        }
        tags = constraint_tags(model, obj) if not parent else []
        out[MOVES.get((model, lineage), lineage)] = {
            "fields": fields,
            "values": values,
            "tags": tags,
        }
        walk(model, obj.get("child_dataset", []), lineage, out)


def enrich(fields: list[str], root: bool) -> list[str]:
    extra = []
    if root:
        extra = [*list(BASE_FIELDS), "tag"]
        for base in ENRICHED:
            extra += [base + s for s in ENRICHMENT_SUFFIXES]
        extra += DEST_ENRICHMENT
    seen = set()
    out = []
    for f in fields + extra:
        if f not in seen:
            seen.add(f)
            out.append(f)
    return out


NAME_RE = re.compile(r"[A-Za-z0-9_]+")
CONTROL_RE = re.compile(r"[\x00-\x1f\x7f]")


def validate_doc_models(doc_models: list[DocModel], taken: set[str]) -> None:
    """Stop with a clear message on a DOC_MODELS table the catalogue cannot take.

    The engine matches model names case-insensitively, groups rows by the exact
    model name, ANDs `complete` over a model's rows and finds a dataset by its
    object name (the last lineage segment); each rule below protects one of those.
    """
    taken_folded = {name.casefold() for name in taken}
    open_folded = {name.casefold() for name in OPEN_MODEL_NAMES}
    seen: set[str] = set()
    for doc in doc_models:
        model = doc["model"]
        if not NAME_RE.fullmatch(model):
            raise SystemExit(f"DOC_MODELS: model name {model!r} must match ^[A-Za-z0-9_]+$")
        if model.casefold() in taken_folded:
            raise SystemExit(
                f"DOC_MODELS: {model} is also a pytest-splunk-addon or OPEN_MODELS model"
            )
        if model.casefold() in seen:
            raise SystemExit(
                f"DOC_MODELS: {model} is listed twice (model names compare case-insensitively)"
            )
        seen.add(model.casefold())
        if model.casefold() not in open_folded:
            raise SystemExit(f"DOC_MODELS: {model} is not in OPEN_MODEL_NAMES")
        if not doc["source"].strip():
            raise SystemExit(f"DOC_MODELS: {model} has an empty source")
        if CONTROL_RE.search(doc["source"]):
            raise SystemExit(f"DOC_MODELS: {model} source has a control character")
        if not doc["datasets"]:
            raise SystemExit(f"DOC_MODELS: {model} has no datasets")
        lineages: set[str] = set()
        for dataset in doc["datasets"]:
            lineage = dataset["lineage"]
            if any(not NAME_RE.fullmatch(part) for part in lineage.split(".")):
                raise SystemExit(
                    f"DOC_MODELS: {model} lineage {lineage!r} has a segment "
                    "that does not match [A-Za-z0-9_]+"
                )
            if lineage in lineages:
                raise SystemExit(f"DOC_MODELS: {model} lists {lineage} twice")
            lineages.add(lineage)
            if dataset.get("tags") and "." in lineage:
                raise SystemExit(
                    f"DOC_MODELS: {model}.{lineage} has tags but is not a root dataset"
                )
            if not dataset["citation"].strip():
                raise SystemExit(f"DOC_MODELS: {model}.{lineage} has no citation")
            if CONTROL_RE.search(dataset.get("docs", "")):
                raise SystemExit(f"DOC_MODELS: {model}.{lineage} docs has a control character")
            fields = dataset["fields"]
            for field in fields:
                if fields.count(field) > 1:
                    raise SystemExit(f"DOC_MODELS: {model}.{lineage} lists field {field} twice")
            for key in dataset.get("values", {}):
                if key not in fields:
                    raise SystemExit(
                        f"DOC_MODELS: {model}.{lineage} has values for {key}, "
                        "which is not in its fields"
                    )
        by_object: dict[str, str] = {}
        for lineage in implied_lineages(doc["datasets"]):
            name = lineage.split(".")[-1].casefold()
            if name in by_object:
                raise SystemExit(
                    f"DOC_MODELS: {model} has two datasets named {lineage.split('.')[-1]} "
                    f"({by_object[name]} and {lineage}); the engine finds a dataset by that name"
                )
            by_object[name] = lineage
        if doc["complete"]:
            for dataset in doc["datasets"]:
                parts = dataset["lineage"].split(".")
                for i in range(1, len(parts)):
                    ancestor = ".".join(parts[:i])
                    if ancestor not in lineages:
                        raise SystemExit(
                            f"DOC_MODELS: {model} is complete but {dataset['lineage']} "
                            f"implies {ancestor}, which is not listed"
                        )


def implied_lineages(datasets: list[DocDataset]) -> list[str]:
    """The listed lineages and every ancestor they imply, each once, listed first."""
    out: dict[str, None] = {d["lineage"]: None for d in datasets}
    for dataset in datasets:
        parts = dataset["lineage"].split(".")
        for i in range(1, len(parts)):
            out.setdefault(".".join(parts[:i]))
    return list(out)


def doc_rows(doc_models: list[DocModel], taken: set[str]) -> list[dict]:
    """The catalogue rows of the documentation-typed models.

    `taken` holds the models another source already gives rows to. Datasets a
    lineage implies (`A.B.C` implies `A.B`) are added with no fields.
    """
    validate_doc_models(doc_models, taken)
    rows: list[dict] = []
    for doc in doc_models:
        model = doc["model"]
        datasets: dict[str, DocDataset] = {d["lineage"]: d for d in doc["datasets"]}
        for dataset in doc["datasets"]:
            parts = dataset["lineage"].split(".")
            for i in range(1, len(parts)):
                implied = ".".join(parts[:i])
                datasets.setdefault(
                    implied, {"lineage": implied, "fields": [], "citation": dataset["citation"]}
                )
        first = True
        for lineage in sorted(datasets, key=lambda d: (d.split(".")[0], d.count("."), d)):
            data = datasets[lineage]
            name = lineage.split(".")[-1]
            row = {
                "name": f"{model}.{name}",
                "model": model,
                "prefix": lineage.split(".")[0],
                "lineage": lineage,
                "docs": data.get("docs") or f"{name} dataset of the {model} data model.",
                "complete": doc["complete"],
                "fields": list(data["fields"]),
                "values": dict(data.get("values", {})),
                "tags": list(data.get("tags", [])),
                "citation": data["citation"],
            }
            if first:
                row["source"] = doc["source"]
                first = False
            rows.append(row)
    return rows


def open_model_names(doc_models: list[DocModel]) -> list[str]:
    """OPEN_MODEL_NAMES without the models DOC_MODELS gives rows to, in order."""
    typed = {doc["model"].casefold() for doc in doc_models if doc["datasets"]}
    return [name for name in OPEN_MODEL_NAMES if name.casefold() not in typed]


def load(source: Path) -> list[dict]:
    rows = []
    for path in sorted((source / "pytest_splunk_addon/data_models").glob("*.json")):
        doc = json.loads(path.read_text())
        model = MODEL_NAMES.get(path.name) or doc["model_name"]
        datasets: dict[str, dict] = {}
        walk(model, doc["objects"], "", datasets)
        for extra in EXTRA_DATASETS.get(model, []):
            datasets.setdefault(extra, {"fields": [], "values": {}})
        for (legacy_model, lineage), names in LEGACY_FIELDS.items():
            if legacy_model == model:
                have = datasets[lineage]["fields"]
                have += [n for n in names if n not in have]
        # Intermediate datasets a move introduced.
        for lineage in list(datasets):
            parts = lineage.split(".")
            for i in range(1, len(parts)):
                datasets.setdefault(".".join(parts[:i]), {"fields": [], "values": {}})
        for lineage in sorted(datasets, key=lambda d: (d.split(".")[0], d.count("."), d)):
            data = datasets[lineage]
            name = lineage.split(".")[-1]
            row = {
                "name": f"{model}.{name}",
                "model": model,
                "prefix": lineage.split(".")[0],
                "lineage": lineage,
                "docs": DOCS.get(f"{model}.{name}")
                or (f"{name} dataset of the {model} CIM data model."),
                "complete": True,
                "fields": enrich(data["fields"], "." not in lineage),
                "values": data["values"],
                "tags": data.get("tags", []),
                "citation": CIM_DOCS + PAGES.get(model, model),
            }
            rows.append(row)
    for extra in OPEN_MODELS:
        rows.append(
            {
                "name": extra["name"],
                "model": extra["model"],
                "prefix": extra["lineage"].split(".")[0],
                "lineage": extra["lineage"],
                "docs": extra["docs"],
                "complete": False,
                "fields": extra.get("fields", []),
                "values": {},
                "citation": extra["citation"],
            }
        )
    rows += doc_rows(DOC_MODELS, {str(row["model"]) for row in rows})
    return rows


def toml_str(value: str) -> str:
    return json.dumps(value, ensure_ascii=False)


def toml_list(values: list[str]) -> str:
    return "[" + ", ".join(toml_str(v) for v in values) + "]"


def render(rows: list[dict], source: str, open_models: list[str] | None = None) -> str:
    if open_models is None:
        open_models = open_model_names(DOC_MODELS)
    lines = [
        "# Splunk CIM data models: datasets, lineage and field names.",
        "# Generated by scripts/sync_cim_datamodels.py from",
        f"# {source} (pytest_splunk_addon/data_models, Apache-2.0).",
        "# Do not edit by hand; change the script and regenerate.",
        "#",
        "# name     `datamodel=` form: Model.Dataset (the dataset's object name)",
        "# prefix   the root dataset: tstats fields are `<prefix>.<field>` until",
        "#          `drop_dm_object_name(<prefix>)` runs",
        "# lineage  root to dataset; a field a child dataset defines is",
        "#          `<lineage>.<field>` (All_Email.Filtering.filter_action)",
        "# tags     roots only: the tags a search names to select the dataset (CIM's",
        "#          search constraint, `tag=process tag=report` for Endpoint.Processes)",
        "# fields   the fields the dataset defines (children inherit their parents')",
        "# values   values CIM expects for a field (completion and hover only)",
        "# complete false: the fields are not a complete list and are never checked",
    ]
    if any(row.get("source") for row in rows):
        lines += [
            "#",
            "# A `# <Model>: <source>` comment marks a model typed by hand from Splunk's",
            "# public documentation (DOC_MODELS in the script); its datasets cite the page.",
        ]
    lines += [
        "",
        "models = " + toml_list(open_models),
        "",
    ]
    for row in rows:
        if row.get("source"):
            lines.append(f"# {row['model']}: {row['source']}")
        lines.append("[[datamodels]]")
        for key in ("name", "model", "prefix", "lineage", "docs"):
            lines.append(f"{key} = {toml_str(row[key])}")
        lines.append(f"complete = {'true' if row['complete'] else 'false'}")
        if row.get("tags"):
            lines.append(f"tags = {toml_list(row['tags'])}")
        lines.append(f"fields = {toml_list(row['fields'])}")
        if row["values"]:
            inner = ", ".join(f"{k} = {toml_list(v)}" for k, v in sorted(row["values"].items()))
            lines.append(f"values = {{ {inner} }}")
        lines.append(f"citation = {toml_str(row['citation'])}")
        lines.append("")
    return "\n".join(lines)


def strip_commit_line(document: str) -> str:
    """The document without the `# splunk/...@<commit>` line, which changes with every
    checkout; `--check` compares what is left (the rows and the model comments)."""
    return "\n".join(line for line in document.splitlines() if not line.startswith("# splunk/"))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source = args.source.resolve()
    commit = subprocess.run(
        ["git", "-C", str(source), "rev-parse", "HEAD"], capture_output=True, text=True, check=True
    ).stdout.strip()
    rows = load(source)
    text = render(rows, f"splunk/pytest-splunk-addon@{commit}")
    if args.check:
        current = OUT.read_text()
        if strip_commit_line(current) != strip_commit_line(text):
            sys.exit(
                f"{OUT.relative_to(ROOT)} is stale: rerun scripts/engine/sync_cim_datamodels.py"
            )
        print(f"{OUT.relative_to(ROOT)} is current")
        return
    OUT.write_text(text)
    print(f"splunk/pytest-splunk-addon@{commit}: {len(rows)} datasets")


if __name__ == "__main__":
    main()
