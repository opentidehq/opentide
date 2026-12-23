#!/usr/bin/env python3
"""Generate the Sigma catalogs (data/catalogs/sigma/) from three public sources.

Reads three checkouts:

- SigmaHQ/sigma-specification 2.1.0 (public domain): the rules, correlation and filter
  specifications and their JSON schemas (the attributes, their types, requirements and
  enumerated values), the modifiers appendix (every modifier and its class), and the taxonomy
  appendix (the standard log sources and the fields the appendix names);
- SigmaHQ/sigma (Detection Rule License 1.1): ``tests/logsource.json``, the field names SigmaHQ's
  own tests accept per log source (``legit``, ``addon`` and ``common``);
- opentidehq/coretide (EUPL-1.2): ``Framework/Meta Schemas/Sub Schemas/MDR Systems
  Deployment/HarfangLab.yaml``, HarfangLab's products, categories per product, fields per
  (product, category) with their descriptions, and the 21 modifiers its documentation lists
  (less those ``harfanglab_sigma_6_3.toml`` records the tenant refusing).

and one file of this repository: ``scripts/engine/harfanglab_sigma_6_3.toml``, HarfangLab 6.3's
additions (categories, fields and the field families many categories share), kept by hand since
coretide is archived.

and writes:

- ``rule.toml``: the attributes of detection rules, correlation rules and filters (key, type,
  required, enumerated values) and the correlation types;
- ``modifiers.toml``: every modifier of the appendix, its class, value type and prerequisites;
- ``taxonomy.toml``: the standard dialect's log sources and fields per log source;
- ``harfanglab.toml``: the HarfangLab dialect's closed catalogue.

Facts (names, types, requirements, enumerated values, field lists) come from the sources and
are checked against them (a source that changes fails the run until someone reads the change);
every summary is written in this script, except HarfangLab's field and modifier descriptions,
which are coretide's own (EUPL-1.2, like this repository).

Usage:
    python scripts/engine/sync_sigma_catalog.py --specification ../sigma-specification \
        --sigma ../sigma --coretide ../coretide [--check]
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "data" / "catalogs" / "sigma"
HARFANGLAB_YAML = "Framework/Meta Schemas/Sub Schemas/MDR Systems Deployment/HarfangLab.yaml"
HARFANGLAB_OVERLAY = ROOT / "scripts" / "engine" / "harfanglab_sigma_6_3.toml"
SCRIPT = "scripts/engine/sync_sigma_catalog.py"

# ---------------------------------------------------------------------------------------------
# rule.toml: the attribute table
# ---------------------------------------------------------------------------------------------

# One row per attribute: (document, path, type, required, summary).
#
# `path` is the dotted key path from the document's root; `[]` marks the elements of a list
# (`related[].type`). `type` is one of: string, string_or_list, uuid, date, timespan, integer,
# boolean, list, map. A key the rows do not list is "unknown", a hint (custom attributes are
# allowed). `required` is the specification's: the JSON schemas' `required` (checked below).
ATTRIBUTES: list[tuple[str, str, str, bool, str]] = [
    # --- detection rules --------------------------------------------------------------------
    (
        "detection",
        "title",
        "string",
        True,
        "A brief title that says what the rule detects (at most 256 characters).",
    ),
    (
        "detection",
        "id",
        "uuid",
        False,
        "Globally unique identifier of the rule, a UUID (version 4 is recommended).",
    ),
    (
        "detection",
        "name",
        "string",
        False,
        "Unique human-readable name, usable instead of the id by correlation rules.",
    ),
    (
        "detection",
        "related",
        "list",
        False,
        "Rules this one is related to, each with an id and a relation type.",
    ),
    ("detection", "related[].id", "uuid", True, "The id of the related rule."),
    ("detection", "related[].type", "string", True, "How the rule relates to the other one."),
    (
        "detection",
        "taxonomy",
        "string",
        False,
        "The taxonomy of the field names and log sources the rule uses; the default is sigma.",
    ),
    ("detection", "status", "string", False, "How far the rule has been tested and trusted."),
    (
        "detection",
        "description",
        "string",
        False,
        "A short description of the rule and the activity it detects (at most 65535 characters).",
    ),
    ("detection", "license", "string", False, "The rule's licence, an SPDX identifier."),
    ("detection", "author", "string", False, "Creator of the rule: a name, nickname or handle."),
    (
        "detection",
        "references",
        "list",
        False,
        "Where the rule comes from: articles, papers, talks or posts.",
    ),
    ("detection", "date", "date", False, "Creation date, in ISO 8601 form (YYYY-MM-DD)."),
    (
        "detection",
        "modified",
        "date",
        False,
        "Date of the last modification, in ISO 8601 form (YYYY-MM-DD).",
    ),
    ("detection", "logsource", "map", True, "The log data the rule applies to."),
    (
        "detection",
        "logsource.category",
        "string",
        False,
        "A group of products that write alike logs, such as process_creation or firewall.",
    ),
    (
        "detection",
        "logsource.product",
        "string",
        False,
        "A product or operating system, such as windows or apache.",
    ),
    (
        "detection",
        "logsource.service",
        "string",
        False,
        "A subset of a product's logs, such as sshd or the Security event log.",
    ),
    (
        "detection",
        "logsource.definition",
        "string",
        False,
        "Free text on the log source: how to configure it to produce the events the rule uses.",
    ),
    (
        "detection",
        "detection",
        "map",
        True,
        "The search identifiers and the condition that combines them.",
    ),
    (
        "detection",
        "detection.condition",
        "string_or_list",
        True,
        "How the search identifiers combine; a list is a set of conditions joined with OR.",
    ),
    (
        "detection",
        "fields",
        "list",
        False,
        "Log fields worth showing to the analyst who investigates a match.",
    ),
    ("detection", "falsepositives", "list", False, "Known situations that trigger the rule."),
    ("detection", "level", "string", False, "How critical a match is."),
    (
        "detection",
        "tags",
        "list",
        False,
        "Namespaced tags that categorise the rule (attack.t1059, for example).",
    ),
    (
        "detection",
        "scope",
        "list",
        False,
        "The kinds of system the rule is meant for, such as server.",
    ),
    # --- correlation rules ------------------------------------------------------------------
    (
        "correlation",
        "title",
        "string",
        True,
        "A brief title that says what the correlation detects (at most 256 characters).",
    ),
    ("correlation", "id", "uuid", False, "Globally unique identifier of the correlation rule."),
    (
        "correlation",
        "name",
        "string",
        False,
        "Unique human-readable name, usable instead of the id by other correlation rules.",
    ),
    (
        "correlation",
        "status",
        "string",
        False,
        "How far the correlation has been tested and trusted.",
    ),
    (
        "correlation",
        "description",
        "string",
        False,
        "A short description of the correlation (at most 65535 characters).",
    ),
    ("correlation", "author", "string", False, "Creator of the rule."),
    ("correlation", "references", "list", False, "Where the correlation comes from."),
    ("correlation", "date", "date", False, "Creation date, in ISO 8601 form (YYYY-MM-DD)."),
    (
        "correlation",
        "modified",
        "date",
        False,
        "Date of the last modification, in ISO 8601 form (YYYY-MM-DD).",
    ),
    (
        "correlation",
        "taxonomy",
        "string",
        False,
        "The taxonomy of the field names and log sources the rules use.",
    ),
    ("correlation", "correlation", "map", True, "The correlation to search for in the log data."),
    ("correlation", "correlation.type", "string", True, "The kind of correlation."),
    (
        "correlation",
        "correlation.rules",
        "list",
        True,
        "The rules (by id or name) or correlations whose matches are correlated.",
    ),
    (
        "correlation",
        "correlation.aliases",
        "map",
        False,
        "Field name aliases: per alias, the field each correlated rule's events carry.",
    ),
    (
        "correlation",
        "correlation.group-by",
        "list",
        False,
        "The fields whose values scope an occurrence: events are correlated per distinct value.",
    ),
    (
        "correlation",
        "correlation.timespan",
        "timespan",
        True,
        "The period in which the correlation applies: a number and a unit letter.",
    ),
    (
        "correlation",
        "correlation.condition",
        "map",
        False,
        "When the correlation matches: a count criterion, and for value types the field counted.",
    ),
    (
        "correlation",
        "correlation.condition.gt",
        "integer",
        False,
        "The count must be greater than the value.",
    ),
    (
        "correlation",
        "correlation.condition.gte",
        "integer",
        False,
        "The count must be greater than or equal to the value.",
    ),
    (
        "correlation",
        "correlation.condition.lt",
        "integer",
        False,
        "The count must be less than the value.",
    ),
    (
        "correlation",
        "correlation.condition.lte",
        "integer",
        False,
        "The count must be less than or equal to the value.",
    ),
    (
        "correlation",
        "correlation.condition.eq",
        "integer",
        False,
        "The count must be equal to the value.",
    ),
    (
        "correlation",
        "correlation.condition.neq",
        "integer",
        False,
        "The count must differ from the value.",
    ),
    (
        "correlation",
        "correlation.condition.field",
        "string_or_list",
        False,
        "The field whose values are counted, summed, averaged or ranked (value correlations).",
    ),
    ("correlation", "falsepositives", "list", False, "Known situations that trigger the rule."),
    (
        "correlation",
        "level",
        "string",
        False,
        "The severity the correlation gives its match, which may exceed its rules' levels.",
    ),
    (
        "correlation",
        "generate",
        "boolean",
        False,
        "Whether the referred rules also become stand-alone rules (the default is to generate "
        "only the correlation query).",
    ),
    # --- filters ----------------------------------------------------------------------------
    ("filter", "title", "string", True, "A brief title that says what the filter excludes."),
    ("filter", "id", "uuid", False, "Globally unique identifier of the filter."),
    (
        "filter",
        "description",
        "string",
        False,
        "A short description of the filter (at most 65535 characters).",
    ),
    ("filter", "date", "date", False, "Creation date, in ISO 8601 form (YYYY-MM-DD)."),
    (
        "filter",
        "modified",
        "date",
        False,
        "Date of the last modification, in ISO 8601 form (YYYY-MM-DD).",
    ),
    (
        "filter",
        "taxonomy",
        "string",
        False,
        "The taxonomy of the field names and log sources the filter uses.",
    ),
    ("filter", "logsource", "map", True, "The log data the filter applies to."),
    (
        "filter",
        "logsource.category",
        "string",
        False,
        "A group of products that write alike logs, such as process_creation or firewall.",
    ),
    (
        "filter",
        "logsource.product",
        "string",
        False,
        "A product or operating system, such as windows or apache.",
    ),
    (
        "filter",
        "logsource.service",
        "string",
        False,
        "A subset of a product's logs, such as sshd or the Security event log.",
    ),
    (
        "filter",
        "filter",
        "map",
        True,
        "What the filter adds to the rules it names: a selection and a condition.",
    ),
    (
        "filter",
        "filter.rules",
        "list",
        True,
        "The rules (by id or name) the filter is added to; at least one.",
    ),
    (
        "filter",
        "filter.selection",
        "map",
        True,
        "The search identifier the filter's condition uses: a map, or a list of maps or values.",
    ),
    (
        "filter",
        "filter.condition",
        "string",
        True,
        "How the filter's selection combines, usually `selection` or `not selection`.",
    ),
]

# Enumerated values: (document, path, value) -> summary. The sets are checked against the JSON
# schemas' `oneOf` constants.
VALUES: dict[tuple[str, str], list[tuple[str, str]]] = {
    ("detection", "status"): [
        ("stable", "Produced no obvious false positives in several environments over a long time."),
        ("test", "Mostly stable; may need adjusting to the environment."),
        (
            "experimental",
            "Not tested outside the lab; may be noisy, but may find interesting events.",
        ),
        ("deprecated", "Replaced or covered by another rule, which `related` links."),
        ("unsupported", "Cannot be used as it is (old correlation format, custom fields)."),
    ],
    ("detection", "level"): [
        ("informational", "Enrichment, such as tagging events: no alert, as matches are many."),
        ("low", "Notable but rarely an incident; relevant in numbers or with other events."),
        ("medium", "Relevant; review it manually on a regular basis."),
        ("high", "Relevant; raise an internal alert and review promptly."),
        ("critical", "Indicates an incident; review immediately."),
    ],
    ("detection", "related[].type"): [
        ("derived", "Derived from the referred rule, which may stay in use."),
        ("obsolete", "Replaces the referred rule, which is no longer used."),
        ("merged", "Merged from the referred rules, which may stay in use."),
        ("renamed", "Had the referred identifier before it was renamed."),
        ("similar", "Detects alike things (another log source, another level)."),
    ],
    ("correlation", "correlation.type"): [
        ("event_count", "Counts the events of the rules in the timespan, per group."),
        ("value_count", "Counts the distinct values of a field in the timespan, per group."),
        ("temporal", "The rules all match in the timespan, in any order, per group."),
        ("temporal_ordered", "The rules match in the timespan in the order listed, per group."),
        ("value_sum", "Sums a numeric field over the timespan, per group."),
        ("value_avg", "Averages a numeric field over the timespan, per group."),
        (
            "value_percentile",
            "Checks a percentile of a numeric field over the timespan, per group.",
        ),
    ],
}
VALUES[("correlation", "status")] = VALUES[("detection", "status")]
VALUES[("correlation", "level")] = VALUES[("detection", "level")]

# What each correlation type needs under `correlation`, from the specification's "Requires"
# lists and the correlation schema's conditional `required`; `field` is the condition's field.
CORRELATION_TYPES: dict[str, tuple[list[str], bool]] = {
    "event_count": (["group-by", "timespan", "condition"], False),
    "value_count": (["group-by", "timespan", "condition"], True),
    "temporal": (["rules", "group-by", "timespan"], False),
    "temporal_ordered": (["rules", "group-by", "timespan"], False),
    "value_sum": (["group-by", "timespan", "condition"], True),
    "value_avg": (["group-by", "timespan", "condition"], True),
    "value_percentile": (["group-by", "timespan", "condition"], True),
}

# ---------------------------------------------------------------------------------------------
# modifiers.toml
# ---------------------------------------------------------------------------------------------

# name -> (value type, requires, requires_any, summary)
#
# `value_type` is what the modifier makes of the value or needs it to be: any, string, regex,
# number, date, ip, boolean, field. Two modifiers whose types are both not `any` and differ
# cannot be chained. `requires`: every one of these modifiers must precede it; `requires_any`:
# at least one of these must. `needs_list`: more than one value is needed (`all`).
MODIFIERS: dict[str, tuple[str, list[str], list[str], str]] = {
    "all": ("any", [], [], "Joins the values of a list with AND instead of OR."),
    "startswith": ("any", [], [], "The value is at the start of the field."),
    "endswith": ("any", [], [], "The value is at the end of the field."),
    "contains": ("any", [], [], "The value is anywhere in the field."),
    "exists": ("boolean", [], [], "The field exists (true) or does not (false); not its value."),
    "cased": ("any", [], [], "Matches case-sensitively; the default is case-insensitive."),
    "neq": ("any", [], [], "The field differs from the value; also a numeric comparison."),
    "windash": (
        "string",
        [],
        [],
        "Matches every permutation of the dash characters - / – — ― in the value.",
    ),
    "re": ("regex", [], [], "The value is a regular expression, matched case-sensitively."),
    "i": ("regex", ["re"], [], "Regular expression flag: case-insensitive matching."),
    "m": ("regex", ["re"], [], "Regular expression flag: ^ and $ match at line boundaries."),
    "s": ("regex", ["re"], [], "Regular expression flag: the dot also matches a newline."),
    "base64": ("string", [], [], "Encodes the value with Base64."),
    "base64offset": (
        "string",
        [],
        [],
        "Base64 of the value at each of three byte offsets, so it is found "
        "inside a longer encoded string.",
    ),
    "utf16le": (
        "string",
        [],
        ["base64", "base64offset"],
        "Encodes the value as UTF-16 little endian.",
    ),
    "utf16be": (
        "string",
        [],
        ["base64", "base64offset"],
        "Encodes the value as UTF-16 big endian.",
    ),
    "utf16": (
        "string",
        [],
        ["base64", "base64offset"],
        "Encodes the value as UTF-16 with a byte order mark.",
    ),
    "wide": ("string", [], ["base64", "base64offset"], "Alias of utf16le."),
    "lt": ("number", [], [], "The field is less than the value."),
    "lte": ("number", [], [], "The field is less than or equal to the value."),
    "gt": ("number", [], [], "The field is greater than the value."),
    "gte": ("number", [], [], "The field is greater than or equal to the value."),
    "minute": ("date", [], [], "The minute of the date (0 to 59), for a numeric comparison."),
    "hour": ("date", [], [], "The hour of the date (0 to 23), for a numeric comparison."),
    "day": ("date", [], [], "The day of the month (1 to 31), for a numeric comparison."),
    "week": ("date", [], [], "The week of the year (1 to 52), for a numeric comparison."),
    "month": ("date", [], [], "The month of the date (1 to 12), for a numeric comparison."),
    "year": ("date", [], [], "The year of the date, for a numeric comparison."),
    "cidr": ("ip", [], [], "The value is an IPv4 or IPv6 network in CIDR notation."),
    "expand": ("string", [], [], "The value holds placeholders (%name%) that a pipeline replaces."),
    "fieldref": ("field", [], [], "The value names another field, compared with this one."),
}
# Aliases: name -> the modifier it stands for.
ALIASES = {"wide": "utf16le"}
# Written hints: modifiers a value of this one is normally followed by.
SUGGESTS = {"base64offset": ["contains"]}

SECTION_CLASSES = {
    "Generic Modifiers": "generic",
    "String Modifiers": "string",
    "Regular Expression": "regex",
    "Encoding": "encoding",
    "Numeric Modifiers": "numeric",
    "Time Modifiers": "time",
    "IP (Internet Protocol) Modifiers": "ip",
    "Specific Modifiers": "specific",
}

# ---------------------------------------------------------------------------------------------
# taxonomy.toml
# ---------------------------------------------------------------------------------------------

PRODUCTS: dict[str, str] = {
    "windows": "Microsoft Windows: event logs, Sysmon and PowerShell.",
    "linux": "Linux: system logs, auditd and Sysmon for Linux.",
    "macos": "Apple macOS: endpoint events.",
    "aws": "Amazon Web Services.",
    "azure": "Microsoft Azure and Entra ID logs.",
    "gcp": "Google Cloud and Google Workspace logs.",
    "github": "GitHub.",
    "bitbucket": "Atlassian Bitbucket.",
    "m365": "Microsoft 365.",
    "okta": "Okta.",
    "onelogin": "OneLogin.",
    "cisco": "Cisco network and security products.",
    "huawei": "Huawei network devices.",
    "juniper": "Juniper network devices.",
    "zeek": "Zeek network security monitor logs.",
    "fortigate": "Fortinet FortiGate firewall.",
    "fortios": "Fortinet FortiOS.",
    "paloalto": "Palo Alto Networks.",
    "modsecurity": "ModSecurity web application firewall.",
    "kubernetes": "Kubernetes.",
    "django": "Django web framework (application logs).",
    "python": "Python applications (application logs).",
    "qualys": "Qualys.",
    "rpc_firewall": "RPC Firewall.",
    "ruby_on_rails": "Ruby on Rails applications (application logs).",
    "spring": "Spring Framework applications (application logs).",
    "sql": "SQL databases (application logs).",
    "jvm": "Java virtual machine applications (application logs).",
    "nodejs": "Node.js applications (application logs).",
    "opencanary": "OpenCanary honeypot.",
    "velocity": "Apache Velocity.",
}

CATEGORIES: dict[str, str] = {
    "antivirus": "Antivirus detection messages (the format depends on the vendor).",
    "application": "Application logs, mostly raw text: rules search keywords, not fields.",
    "clipboard_capture": "Sysmon: the clipboard's content changed.",
    "create_remote_thread": "A process created a thread in another process.",
    "create_stream_hash": "A file stream was created and its hash computed.",
    "database": "SQL query logs (drop, select, and so on).",
    "dns": "DNS queries and answers.",
    "dns_query": "A process queried a DNS name.",
    "driver_load": "A driver was loaded.",
    "file_access": "A file was accessed (ETW Kernel-File).",
    "file_block": "Sysmon blocked a file: an executable or a shredding.",
    "file_block_executable": "Sysmon blocked the creation of an executable file.",
    "file_block_shredding": "Sysmon blocked file shredding.",
    "file_change": "A file's creation time was changed (timestomping).",
    "file_delete": "A file was deleted (and archived, if Sysmon is set to).",
    "file_delete_detected": "A file deletion was detected (not archived).",
    "file_event": "A file was created or overwritten.",
    "file_executable_detected": "A new executable file was detected.",
    "file_rename": "A file was renamed (ETW Kernel-File).",
    "firewall": "Firewall connection logs.",
    "image_load": "A module (DLL) was loaded into a process.",
    "network": "Network events in general; a service narrows them.",
    "network_connection": "A process opened a network connection.",
    "pipe_created": "A named pipe was created or connected to.",
    "process_access": "A process opened another process.",
    "process_creation": "A process was created.",
    "process_tampering": "A process image was tampered with (hollowing, herpaderping).",
    "process_termination": "A process ended.",
    "proxy": "Web proxy logs, named after the W3C Extended Log File Format.",
    "ps_classic_provider_start": "Windows PowerShell: a provider started (event 600).",
    "ps_classic_script": "Windows PowerShell: a script ran (event 800).",
    "ps_classic_start": "Windows PowerShell: the engine started (event 400).",
    "ps_module": "PowerShell module logging (event 4103).",
    "ps_script": "PowerShell script block logging (event 4104).",
    "raw_access_read": "A process read a drive's raw data.",
    "raw_access_thread": "A process read a drive's raw data (Sysmon event 9).",
    "registry_add": "A registry key or value was created or deleted (Sysmon event 12).",
    "registry_delete": "A registry key or value was deleted (Sysmon event 12).",
    "registry_event": "A registry key or value was created, deleted, set or renamed.",
    "registry_rename": "A registry key or value was renamed.",
    "registry_set": "A registry value was set.",
    "sysmon_error": "Sysmon reported an error.",
    "sysmon_status": "Sysmon's state or configuration changed.",
    "webserver": "Web server access logs.",
    "wmi_event": "A WMI filter, consumer or binding was created or used.",
}

CATEGORY_EVENT_IDS_NOTE = "Event IDs and channels are the taxonomy appendix's."

# Field summaries, written here; the names are the appendix's and logsource.json's. A name with
# no summary here is still a field of its log sources.
FIELD_SUMMARIES: dict[str, str] = {
    # Sysmon / process creation (the appendix's table)
    "UtcTime": "When the event happened, in UTC.",
    "ProcessGuid": "Sysmon's unique identifier of the process.",
    "ProcessId": "The process identifier (PID).",
    "Image": "Full path of the process image.",
    "FileVersion": "File version from the image's version resource.",
    "Description": "File description from the image's version resource.",
    "Product": "Product name from the image's version resource.",
    "Company": "Company name from the image's version resource.",
    "OriginalFileName": "Original file name from the image's version resource.",
    "CommandLine": "The command line the process was started with.",
    "CurrentDirectory": "The process's working directory.",
    "User": "The account the process runs as (DOMAIN\\user).",
    "LogonGuid": "Sysmon's identifier of the logon session.",
    "LogonId": "The logon session identifier.",
    "TerminalSessionId": "The terminal services session identifier.",
    "IntegrityLevel": "The process's integrity level (Low, Medium, High, System).",
    "Hashes": "Hashes of the file as ALGORITHM=value pairs, such as SHA256=... and MD5=....",
    "Hash": "Hashes of the file as ALGORITHM=value pairs.",
    "imphash": "Hash of the image's import table.",
    "md5": "MD5 hash of the file.",
    "sha1": "SHA1 hash of the file.",
    "sha256": "SHA256 hash of the file.",
    "ParentProcessGuid": "Sysmon's unique identifier of the parent process.",
    "ParentProcessId": "The parent process's identifier.",
    "ParentImage": "Full path of the parent process image.",
    "ParentCommandLine": "The parent process's command line.",
    "ParentUser": "The account the parent process runs as.",
    "GrandParentImage": "Full path of the grandparent process image.",
    "GrandparentCommandLine": "The grandparent process's command line.",
    # network connection
    "Protocol": "The transport protocol (tcp or udp).",
    "Initiated": "Whether the process initiated the connection.",
    "SourceIsIpv6": "Whether the source address is IPv6.",
    "SourceIp": "Source IP address.",
    "SourceHostname": "Source host name.",
    "SourcePort": "Source port number.",
    "SourcePortName": "Name of the source port's service.",
    "DestinationIsIpv6": "Whether the destination address is IPv6.",
    "DestinationIp": "Destination IP address.",
    "DestinationHostname": "Destination host name.",
    "DestinationPort": "Destination port number.",
    "DestinationPortName": "Name of the destination port's service.",
    # image, driver, file, registry, pipe, dns, wmi
    "ImageLoaded": "Path of the module that was loaded.",
    "Signed": "Whether the file is signed.",
    "Signature": "The signer of the file.",
    "SignatureStatus": "The state of the signature (Valid, Expired, and so on).",
    "TargetFilename": "Full path of the file the event is about.",
    "CreationUtcTime": "The file's creation time, in UTC.",
    "PreviousCreationUtcTime": "The file's creation time before the change, in UTC.",
    "IsExecutable": "Whether the deleted file was an executable.",
    "Archived": "Whether Sysmon archived the deleted file.",
    "Device": "The device that was read.",
    "EventType": "The kind of event (SetValue, CreateKey, DeleteValue, and so on).",
    "TargetObject": "The registry key or value the event is about.",
    "Details": "The value that was written to the registry.",
    "NewName": "The new name of the renamed key or value.",
    "PipeName": "Name of the named pipe.",
    "QueryName": "The DNS name queried.",
    "QueryStatus": "The DNS query's result code.",
    "QueryResults": "The addresses and records the query returned.",
    "Operation": "What was done (Created, Deleted, Renamed, and so on).",
    "EventNamespace": "The WMI namespace of the event.",
    "Name": "Name of the object the event is about.",
    "Query": "The query or filter text.",
    "Type": "The kind of object or event.",
    "Destination": "The consumer's destination (a command line or script).",
    "Consumer": "The WMI consumer.",
    "Filter": "The WMI filter.",
    # remote thread and process access
    "SourceProcessGuid": "Sysmon's unique identifier of the source process.",
    "SourceProcessGUID": "Sysmon's unique identifier of the source process.",
    "SourceProcessId": "The source process's identifier.",
    "SourceThreadId": "The source thread's identifier.",
    "SourceImage": "Full path of the source process image.",
    "SourceUser": "The account the source process runs as.",
    "TargetProcessGuid": "Sysmon's unique identifier of the target process.",
    "TargetProcessGUID": "Sysmon's unique identifier of the target process.",
    "TargetProcessId": "The target process's identifier.",
    "TargetImage": "Full path of the target process image.",
    "TargetUser": "The account the target process runs as.",
    "GrantedAccess": "The access rights the source process was granted (a mask).",
    "CallTrace": "The stack trace of the call, as module+offset entries.",
    "NewThreadId": "The new thread's identifier.",
    "StartAddress": "The address the new thread starts at.",
    "StartModule": "The module the new thread starts in.",
    "StartFunction": "The function the new thread starts in.",
    # PowerShell
    "ScriptBlockText": "The text of the PowerShell script block.",
    "ScriptBlockId": "The identifier of the script block.",
    "ContextInfo": "PowerShell's context for the event: host, command and user.",
    "Payload": "The details of the PowerShell event.",
    # Windows event log
    "EventID": "The event log's event identifier.",
    "Provider_Name": "The name of the event's provider.",
    "Channel": "The event log channel the event was written to.",
    "Computer": "The host that wrote the event.",
    "Security_UserID": "The SID of the account that wrote the event.",
    "TargetUserName": "The account the event is about.",
    "TargetDomainName": "The domain of the account the event is about.",
    "TargetUserSid": "The SID of the account the event is about.",
    "TargetLogonId": "The logon session the event is about.",
    "WorkstationName": "The workstation the logon came from.",
    "ShareName": "The name of the network share.",
    "TaskName": "The name of the scheduled task.",
    "UserName": "The user name the event is about.",
    "DomainName": "The domain name the event is about.",
    "ClientUserName": "The client's user name.",
    "ClientDomainName": "The client's domain.",
    "ObjectName": "The name of the object the event is about.",
    "Message": "The event's message text.",
    "Status": "The status or result code of the event.",
    "ErrorCode": "The error code of the event.",
    "Reason": "Why the event happened.",
    "Path": "A file system or object path.",
    "FileName": "A file name.",
    "ProcessName": "The name of the process.",
    "ProcessPath": "The path of the process image.",
    "ProcessCommandLine": "The process's command line.",
    # Linux auditd and system logs
    "type": "The audit record type (SYSCALL, EXECVE, USER_AUTH, and so on).",
    "syscall": "The system call number or name.",
    "exe": "Path of the executable that made the call.",
    "comm": "The command name of the process.",
    "pid": "The process identifier.",
    "ppid": "The parent process identifier.",
    "uid": "The user identifier.",
    "gid": "The group identifier.",
    "auid": "The audit (login) user identifier.",
    "euid": "The effective user identifier.",
    "egid": "The effective group identifier.",
    "ses": "The login session identifier.",
    "tty": "The terminal.",
    "cwd": "The working directory.",
    "key": "The audit rule key that matched.",
    "success": "Whether the call succeeded.",
    "exit": "The call's return value.",
    "a0": "The first argument of the system call.",
    "a1": "The second argument of the system call.",
    "a2": "The third argument of the system call.",
    "a3": "The fourth argument of the system call.",
    "cmd": "The command executed.",
    "name": "The name of the object the record is about.",
    "proctitle": "The process title (the command line, hex-encoded when it has spaces).",
    "msg": "The message text.",
    "hostname": "The host name.",
    "addr": "The network address.",
    "res": "The result of the operation.",
    # W3C Extended Log File Format (proxy and web server)
    "c-ip": "The client's IP address.",
    "c-uri": "The URL the client requested.",
    "c-uri-extension": "The extension of the requested URL, commonly a file extension.",
    "c-uri-query": "The query part of the requested URL.",
    "c-uri-stem": "The stem (path) of the requested URL.",
    "c-useragent": "The client's user agent.",
    "cs-bytes": "Bytes the client sent.",
    "cs-content-type": "The content type of the client's request.",
    "cs-cookie": "The cookie the client sent.",
    "cs-host": "The host name the client requested.",
    "cs-method": "The request's HTTP method.",
    "cs-referer": "The referring page.",
    "cs-referrer": "The referring page.",
    "cs-uri": "The URL the client requested.",
    "cs-uri-query": "The query part of the requested URL.",
    "cs-uri-stem": "The stem (path) of the requested URL.",
    "cs-user-agent": "The client's user agent.",
    "cs-username": "The authenticated user name.",
    "cs-version": "The HTTP version of the request.",
    "date": "The date of the request.",
    "dst_ip": "The destination IP address.",
    "r-dns": "The DNS name of the remote host.",
    "s-computername": "The server's name.",
    "s-ip": "The server's IP address.",
    "s-port": "The server's port.",
    "s-sitename": "The site that served the request.",
    "sc-bytes": "Bytes the server sent.",
    "sc-status": "The HTTP status code of the response.",
    "sc-win32-status": "The Windows status code of the response.",
    "src_ip": "The source IP address.",
    "time": "The time of the request.",
    "time-taken": "How long the request took.",
}

APPENDIX_PROCESS_CREATION_PRODUCTS = ("windows", "linux", "macos", None)


# ---------------------------------------------------------------------------------------------
# HarfangLab
# ---------------------------------------------------------------------------------------------

HARFANGLAB_PRODUCTS = {
    "windows": "Windows endpoints, through the HarfangLab agent's telemetry.",
    "linux": "Linux endpoints, through the HarfangLab agent's telemetry.",
    "macos": "macOS endpoints, through the HarfangLab agent's telemetry.",
}

HARFANGLAB_CATEGORIES: dict[str, str] = {
    "process_creation": "A process was created.",
    "process_ptrace": "A process used ptrace on another one.",
    "bpf_event": "A BPF program was loaded or a BPF operation was made.",
    "driver_load": "A driver was loaded.",
    "library_event": "A library was loaded into a process.",
    "filesystem_event": "A file system operation.",
    "network_connection": "A network connection was opened.",
    "network_listen": "A process started listening on a port.",
    "network_rawsocket": "A process opened a raw socket.",
    "login_event": "A user logged in.",
    "logout_event": "A user logged out.",
    "url_request": "A URL was requested.",
    "dns_query": "A DNS name was queried.",
    "network_dpi": "Network traffic seen by deep packet inspection.",
    "network_close": "A network connection was closed.",
    "remote_thread": "A process created a thread in another process.",
    "injected_thread": "A thread that runs injected code was detected.",
    "raw_device_access": "A process opened a device for raw access.",
    "process_access": "A process opened another process.",
    "process_duplicate_handle": "A process duplicated a handle of another process.",
    "process_tampered": "A process image was tampered with.",
    "etwti_ntallocatevirtualmemory": "ETW Threat Intelligence: memory was allocated in a process.",
    "registry_event": "A registry key or value was changed.",
    "named_pipe_creation": "A named pipe was created.",
    "named_pipe_connection": "A process connected to a named pipe.",
    "file_create": "A file was created.",
    "file_read": "A file was read.",
    "file_write": "A file was written.",
    "file_rename": "A file was renamed.",
    "file_remove": "A file was removed.",
    "file_shadowcopy": "A file was read from a volume shadow copy.",
    "file_download": "A file was downloaded.",
    "powershell_event": "A PowerShell script or command ran.",
    "user": "A user account of the host.",
    "group": "A user group of the host.",
    "amsi_scan": "A buffer was scanned through AMSI.",
    "service": "A Windows service.",
    "scheduled_task": "A scheduled task.",
    "eventlog": "A Windows event log record.",
    "win32k_getasynckeystate": "A process called GetAsyncKeyState.",
    "win32k_registerrawinputdevices": "A process registered a raw input device.",
    "win32k_setwindowshookex": "A process installed a window hook.",
}


# ---------------------------------------------------------------------------------------------
# helpers
# ---------------------------------------------------------------------------------------------


def toml_str(value: str) -> str:
    # JSON string escapes are valid TOML basic-string escapes; DEL is the one control character
    # JSON leaves raw.
    return json.dumps(value, ensure_ascii=False).replace("\x7f", "\\u007f")


def toml_list(values: list[str]) -> str:
    return "[" + ", ".join(toml_str(v) for v in values) + "]"


def toml_ints(values: list[int]) -> str:
    return "[" + ", ".join(str(v) for v in values) + "]"


def toml_bool(value: bool) -> str:
    return "true" if value else "false"


def collapse(text: str) -> str:
    return " ".join(text.split())


def git_rev(path: Path) -> str:
    try:
        return subprocess.run(
            ["git", "-C", str(path), "rev-parse", "HEAD"],
            check=True,
            capture_output=True,
            text=True,
        ).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return "unknown"


def head(sources: dict[str, str], licences: list[str]) -> str:
    lines = [f"# Generated by {SCRIPT}. Do not edit."]
    for name, rev in sources.items():
        lines.append(f"# Source: {name}@{rev}")
    lines.extend(f"# {licence}" for licence in licences)
    return "\n".join(lines) + "\n"


class SourceChanged(Exception):
    """A source disagrees with what this script knows: someone has to read the change."""


def expect(condition: bool, message: str) -> None:
    if not condition:
        raise SourceChanged(message)


# ---------------------------------------------------------------------------------------------
# rule.toml
# ---------------------------------------------------------------------------------------------

# Attributes the specification's text gives but its JSON schema lacks: a correlation rule is
# referred to by `name` as a rule is.
BEYOND_SCHEMA = {("correlation", "name")}

SCHEMA_FILES = {
    "detection": "sigma-detection-rule-schema.json",
    "correlation": "sigma-correlation-rules-schema.json",
    "filter": "sigma-filters-schema.json",
}


def schema_enum(schema: dict, path: str) -> list[str]:
    """The constants of a property's `oneOf` in a JSON schema, at a dotted path."""
    node = schema
    for key in path.split("."):
        node = node["properties"][key]
    return [entry["const"] for entry in node["oneOf"]]


def check_attributes(specification: Path) -> None:
    """The attribute table against the JSON schemas: keys, required flags and enumerations."""
    for document, name in SCHEMA_FILES.items():
        schema = json.loads((specification / "json-schema" / name).read_text(encoding="utf-8"))
        top = {
            path: required
            for d, path, _, required, _ in ATTRIBUTES
            if d == document
            and "." not in path
            and "[" not in path
            and (d, path) not in BEYOND_SCHEMA
        }
        expect(
            set(top) == set(schema["properties"]),
            f"{document}: attributes {sorted(set(top) ^ set(schema['properties']))} differ "
            f"from {name}",
        )
        expect(
            {key for key, required in top.items() if required} == set(schema["required"]),
            f"{document}: required attributes differ from {name}",
        )
    detection = json.loads(
        (specification / "json-schema" / SCHEMA_FILES["detection"]).read_text(encoding="utf-8")
    )
    expect(
        sorted(v for v, _ in VALUES[("detection", "status")])
        == sorted(schema_enum(detection, "status")),
        "status values differ from the detection schema",
    )
    expect(
        sorted(v for v, _ in VALUES[("detection", "level")])
        == sorted(schema_enum(detection, "level")),
        "level values differ from the detection schema",
    )
    related = detection["properties"]["related"]["items"]["properties"]["type"]["oneOf"]
    expect(
        sorted(v for v, _ in VALUES[("detection", "related[].type")])
        == sorted(entry["const"] for entry in related),
        "related type values differ from the detection schema",
    )
    correlation = json.loads(
        (specification / "json-schema" / SCHEMA_FILES["correlation"]).read_text(encoding="utf-8")
    )
    expect(
        sorted(v for v, _ in VALUES[("correlation", "correlation.type")])
        == sorted(schema_enum(correlation["properties"]["correlation"], "type")),
        "correlation type values differ from the correlation schema",
    )
    expect(
        set(CORRELATION_TYPES) == {v for v, _ in VALUES[("correlation", "correlation.type")]},
        "CORRELATION_TYPES and the correlation type values differ",
    )
    condition = {
        path.removeprefix("correlation.condition.")
        for d, path, *_ in ATTRIBUTES
        if d == "correlation" and path.startswith("correlation.condition.")
    }
    schema_keys = {
        key
        for entry in correlation["properties"]["correlation"]["properties"]["condition"]["anyOf"]
        for key in entry
    }
    expect(
        schema_keys <= condition,
        f"correlation condition keys {sorted(schema_keys - condition)} are not listed",
    )
    correlation_keys = {
        path.removeprefix("correlation.")
        for d, path, *_ in ATTRIBUTES
        if d == "correlation" and path.startswith("correlation.") and path.count(".") == 1
    }
    expect(
        correlation_keys == set(correlation["properties"]["correlation"]["properties"]),
        "correlation keys differ from the correlation schema",
    )
    filter_schema = json.loads(
        (specification / "json-schema" / SCHEMA_FILES["filter"]).read_text(encoding="utf-8")
    )
    expect(
        {
            path.removeprefix("filter.")
            for d, path, *_ in ATTRIBUTES
            if d == "filter" and path.startswith("filter.")
        }
        == set(filter_schema["properties"]["filter"]["properties"]),
        "filter keys differ from the filter schema",
    )
    expect(
        set(filter_schema["properties"]["filter"]["required"])
        == {
            path.removeprefix("filter.")
            for d, path, _, required, _ in ATTRIBUTES
            if d == "filter" and path.startswith("filter.") and required
        },
        "required filter keys differ from the filter schema",
    )


def write_rule(header: str) -> str:
    out = [
        header,
        "# type is one of string, string_or_list, uuid, date, timespan, integer, boolean, list,",
        "# map.",
        "# `[]` in a path marks the elements of a list.",
        "# Patterns of the checked types (written here, from the specification and pySigma):",
        "#   uuid: 8-4-4-4-12 hexadecimal digits; date: YYYY-MM-DD;",
        "#   timespan: a number and one of s, m, h, d, M, y (the specification names s, m, h, d).",
        "",
    ]
    for document, path, kind, required, summary in ATTRIBUTES:
        out.append(
            "[[attributes]]\n"
            f"document = {toml_str(document)}\n"
            f"path = {toml_str(path)}\n"
            f"type = {toml_str(kind)}\n"
            f"required = {toml_bool(required)}\n"
            f"summary = {toml_str(summary)}\n"
        )
    for (document, path), values in VALUES.items():
        for value, summary in values:
            out.append(
                "[[values]]\n"
                f"document = {toml_str(document)}\n"
                f"path = {toml_str(path)}\n"
                f"value = {toml_str(value)}\n"
                f"summary = {toml_str(summary)}\n"
            )
    for name, (requires, condition_field) in CORRELATION_TYPES.items():
        out.append(
            "[[correlation_types]]\n"
            f"name = {toml_str(name)}\n"
            f"requires = {toml_list(requires)}\n"
            f"condition_field = {toml_bool(condition_field)}\n"
        )
    return "\n".join(out)


# ---------------------------------------------------------------------------------------------
# modifiers.toml
# ---------------------------------------------------------------------------------------------


def parse_modifier_sections(specification: Path) -> dict[str, str]:
    """Every modifier the appendix defines, with the class of its (first) section."""
    text = (specification / "specification" / "sigma-appendix-modifiers.md").read_text(
        encoding="utf-8"
    )
    section = ""
    found: dict[str, str] = {}
    for line in text.splitlines():
        heading = re.match(r"^#{3,4} (.+)$", line)
        if heading:
            section = heading.group(1).strip()
            continue
        bullet = re.match(r"^( *)- `([a-z0-9]+)`:", line)
        if not bullet or section not in SECTION_CLASSES:
            continue
        indent, name = len(bullet.group(1)), bullet.group(2)
        if indent == 0:
            found.setdefault(name, SECTION_CLASSES[section])
        elif indent == 2 and name in {"i", "m", "s"}:
            # `re` sub-modifiers: a class of their own.
            found.setdefault(name, "regex_flag")
    return found


def write_modifiers(specification: Path, header: str) -> str:
    classes = parse_modifier_sections(specification)
    expect(
        set(classes) == set(MODIFIERS),
        f"modifiers differ from the appendix: {sorted(set(classes) ^ set(MODIFIERS))}",
    )
    out = [
        header,
        "# class: generic, string, regex, regex_flag, encoding, numeric, time, ip, specific.",
        "# value_type: any, string, regex, number, date, ip, boolean, field. Two modifiers whose",
        "#   types are both not `any` and differ cannot be chained.",
        "# requires: every one of these must come before it; requires_any: at least one of them.",
        "# needs_list: more than one value is needed. suggests: what it is usually followed by.",
        "",
    ]
    order = list(classes)
    for name in order:
        value_type, requires, requires_any, summary = MODIFIERS[name]
        out.append(
            "[[modifiers]]\n"
            f"name = {toml_str(name)}\n"
            f"class = {toml_str(classes[name])}\n"
            f"value_type = {toml_str(value_type)}\n"
            f"requires = {toml_list(requires)}\n"
            f"requires_any = {toml_list(requires_any)}\n"
            f"needs_list = {toml_bool(name == 'all')}\n"
            + (f"alias_of = {toml_str(ALIASES[name])}\n" if name in ALIASES else "")
            + f"suggests = {toml_list(SUGGESTS.get(name, []))}\n"
            f"summary = {toml_str(summary)}\n"
        )
    return "\n".join(out)


# ---------------------------------------------------------------------------------------------
# taxonomy.toml
# ---------------------------------------------------------------------------------------------

Key = tuple[str | None, str | None, str | None]


def parse_appendix(specification: Path) -> dict[Key, dict]:
    """The appendix's log source rows: (product, category, service) -> facts."""
    lines = (
        (specification / "specification" / "sigma-appendix-taxonomy.md")
        .read_text(encoding="utf-8")
        .splitlines()
    )
    rows: dict[Key, dict] = {}
    inside = False
    for line in lines:
        if line.startswith("## "):
            inside = line.startswith(("## Log Sources", "## Network Events"))
        if not inside or not line.startswith("|"):
            continue
        cells = [cell.strip() for cell in line.strip().strip("|").split("|")]
        if cells[0] == "Product" or set("".join(cells)) <= set("- "):
            continue
        key: dict[str, str] = {}
        for part in cells[1].split("<br>"):
            name, _, value = part.partition(":")
            key[name.strip()] = value.strip()
        expect(set(key) <= {"product", "category", "service"}, f"appendix row {cells!r}")
        facts = parse_description(cells[2])
        # The appendix's `service: sysmon` beside Sysmon for Linux's event IDs.
        if facts["note"] == "service: sysmon":
            facts["note"] = "Sysmon for Linux event."
        rows[(key.get("product"), key.get("category"), key.get("service"))] = facts
    return rows


def parse_description(text: str) -> dict:
    """Event IDs, channels and free text of an appendix description cell."""
    event_ids: list[int] = []
    channels: list[str] = []
    notes: list[str] = []
    mode = ""
    for part in text.split("<br>"):
        part = part.strip()
        if not part:
            continue
        if re.fullmatch(r"EventIDs?:", part):
            mode = "ids"
        elif m := re.fullmatch(r"EventIDs?: (\d+)", part):
            event_ids.append(int(m.group(1)))
            mode = ""
        elif re.fullmatch(r"Channel:", part):
            mode = "channels"
        elif m := re.fullmatch(r"Channel: (.+)", part):
            channels.append(m.group(1).strip())
            mode = ""
        elif m := re.fullmatch(r"- (.+)", part):
            if mode == "ids":
                event_ids.append(int(m.group(1)))
            elif mode == "channels":
                channels.append(m.group(1).strip())
            else:
                notes.append(part)
        else:
            mode = ""
            notes.append(part)
    return {"event_ids": event_ids, "channels": channels, "note": "; ".join(notes)}


def parse_appendix_fields(specification: Path) -> list[str]:
    """The field names of the appendix's process creation table."""
    text = (specification / "specification" / "sigma-appendix-taxonomy.md").read_text(
        encoding="utf-8"
    )
    start = text.index("#### Process Creation Events")
    end = text.index("#### Other Generic Rule Categories")
    names = []
    for line in text[start:end].splitlines():
        if not line.startswith("|"):
            continue
        cell = line.strip("|").split("|")[0].strip()
        if cell and cell != "Field Name" and not set(cell) <= set("- "):
            names.append(cell)
    return names


def logsource_fields(sigma: Path) -> tuple[dict, dict[str, list[str]], dict]:
    """(fields per (product, kind, name), common per product, product set) from logsource.json."""
    data = json.loads((sigma / "tests" / "logsource.json").read_text(encoding="utf-8"))
    fields: dict[tuple[str | None, str, str], list[str]] = {}
    common: dict[str, list[str]] = {}
    products: set[str] = set()
    for product, section in data["legit"].items():
        name = None if product == "empty" else product
        if name:
            products.add(name)
            if section["common"]:
                common[name] = list(section["common"])
        for kind in ("category", "service"):
            for value, names in section[kind].items():
                fields[(name, kind, value)] = list(names)
    for product, section in data["addon"].items():
        name = None if product == "empty" else product
        for kind in ("category", "service"):
            for value, names in section[kind].items():
                row = fields.setdefault((name, kind, value), [])
                row.extend(n for n in names if n not in row)
    # The empty product's `empty` list holds a sentinel (`not_found`), not a field.
    return fields, common, products


def dedupe(names: list[str]) -> list[str]:
    seen: set[str] = set()
    return [n for n in names if not (n in seen or seen.add(n))]


def standard_logsources(specification: Path, sigma: Path):
    appendix = parse_appendix(specification)
    process_fields = parse_appendix_fields(specification)
    fields, common, json_products = logsource_fields(sigma)

    rows: dict[Key, dict] = {}
    for key, facts in appendix.items():
        rows[key] = {**facts, "fields": []}
    for (product, kind, value), names in fields.items():
        key: Key = (product, value, None) if kind == "category" else (product, None, value)
        row = rows.setdefault(key, {"event_ids": [], "channels": [], "note": "", "fields": []})
        row["fields"] = dedupe(row["fields"] + names)
    # The appendix's generic process creation fields.
    for product in APPENDIX_PROCESS_CREATION_PRODUCTS:
        row = rows.setdefault(
            (product, "process_creation", None),
            {"event_ids": [], "channels": [], "note": "", "fields": []},
        )
        row["fields"] = dedupe(row["fields"] + process_fields)

    # A row that names both category and service is a category (as logsource.json looks up).
    products = {k[0] for k in rows if k[0]} | json_products
    expect(
        products <= set(PRODUCTS),
        f"products without a summary: {sorted(products - set(PRODUCTS))}",
    )
    categories = {k[1] for k in rows if k[1]}
    expect(
        categories <= set(CATEGORIES),
        f"categories without a summary: {sorted(categories - set(CATEGORIES))}",
    )
    return rows, common, appendix, process_fields


def logsource_summary(key: Key, row: dict) -> str:
    product, category, service = key
    where = f" of {product}" if product else ""
    if category and service:
        return f"{CATEGORIES[category]} Narrowed to the {service} service{where}."
    if category:
        text = CATEGORIES[category]
        if category == "application" and product:
            return f"Application logs of {product}, mostly raw text: rules search keywords."
        return text if not product else f"{text[:-1]} on {product}."
    if service:
        text = f"The {service} log{where}"
        if row["channels"]:
            text += f", from the event log channel {row['channels'][0]}"
            if len(row["channels"]) > 1:
                text += f" and {len(row['channels']) - 1} more"
        return text + "."
    return PRODUCTS[product or ""]


def write_taxonomy(specification: Path, sigma: Path, header: str) -> str:
    rows, common, _, _ = standard_logsources(specification, sigma)

    def sort_key(key: Key) -> tuple:
        return tuple("" if part is None else part for part in key)

    used_fields: set[str] = set()
    for row in rows.values():
        used_fields.update(row["fields"])
    for names in common.values():
        used_fields.update(names)
    unknown = set(FIELD_SUMMARIES) - used_fields
    expect(not unknown, f"field summaries for names no log source has: {sorted(unknown)}")

    out = [
        header,
        "# A log source is a (product, category, service) row, each part optional. A row's",
        "# `fields` are the names the taxonomy lists for it, and the product's `common` fields",
        "# come with them. A row with no `fields` lists none: the taxonomy is silent on it.",
        "",
    ]
    products = sorted({k[0] for k in rows if k[0]})
    for product in products:
        out.append(
            "[[products]]\n"
            f"name = {toml_str(product)}\n"
            f"summary = {toml_str(PRODUCTS[product])}\n"
            f"common = {toml_list(common.get(product, []))}\n"
        )
    for key in sorted(rows, key=sort_key):
        row = rows[key]
        product, category, service = key
        lines = ["[[logsources]]"]
        if product:
            lines.append(f"product = {toml_str(product)}")
        if category:
            lines.append(f"category = {toml_str(category)}")
        if service:
            lines.append(f"service = {toml_str(service)}")
        lines.append(f"summary = {toml_str(logsource_summary(key, row))}")
        lines.append(f"event_ids = {toml_ints(row['event_ids'])}")
        lines.append(f"channels = {toml_list(row['channels'])}")
        lines.append(f"note = {toml_str(row['note'])}")
        lines.append(f"fields = {toml_list(row['fields'])}")
        out.append("\n".join(lines) + "\n")
    for name in sorted(FIELD_SUMMARIES):
        out.append(
            f"[[fields]]\nname = {toml_str(name)}\nsummary = {toml_str(FIELD_SUMMARIES[name])}\n"
        )
    return "\n".join(out)


# ---------------------------------------------------------------------------------------------
# harfanglab.toml
# ---------------------------------------------------------------------------------------------


def read_harfanglab(coretide: Path) -> dict:
    document = yaml.safe_load((coretide / HARFANGLAB_YAML).read_text(encoding="utf-8"))
    sigma = document["properties"]["sigma"]
    logsource = sigma["properties"]["logsource"]
    products = logsource["properties"]["product"]["enum"]
    categories: dict[str, list[str]] = {}
    for entry in logsource["allOf"]:
        product = entry["if"]["properties"]["product"]["const"]
        categories[product] = list(entry["then"]["properties"]["category"]["enum"])
    expect(set(categories) == set(products), "HarfangLab: products and categories differ")
    fields: dict[tuple[str, str], list[tuple[str, str]]] = {}
    for entry in sigma["allOf"]:
        selector = entry["if"]["properties"]["logsource"]["properties"]
        product, category = selector["product"]["const"], selector["category"]["const"]
        field = entry["then"]["properties"]["selections"]["items"]["properties"]["field"]
        names, described = field["enum"], field["markdownEnumDescriptions"]
        expect(len(names) == len(described), f"HarfangLab: {product}/{category} descriptions")
        rows = []
        for name, text in zip(names, described, strict=True):
            match = re.fullmatch(r"\*\*(.+?)\*\* - (.*)", text, re.DOTALL)
            expect(
                bool(match) and match.group(1) == name,
                f"HarfangLab: {product}/{category}: description of {name}",
            )
            assert match is not None
            rows.append((name, collapse(match.group(2))))
        expect(len({n for n, _ in rows}) == len(rows), f"HarfangLab: {product}/{category} repeats")
        fields[(product, category)] = rows
    for product, names in categories.items():
        for category in names:
            expect(
                (product, category) in fields,
                f"HarfangLab: {product}/{category} lists no fields",
            )
    for key in fields:
        expect(key[1] in categories[key[0]], f"HarfangLab: {key} is no category of its product")
    modifiers_node = sigma["properties"]["selections"]["items"]["properties"]["modifiers"]["items"]
    modifiers = []
    for name, text in zip(
        modifiers_node["enum"], modifiers_node["markdownEnumDescriptions"], strict=True
    ):
        match = re.fullmatch(r"\*\*(.+?)\*\* - (.*)", text, re.DOTALL)
        expect(bool(match) and match.group(1) == name, f"HarfangLab: modifier {name}")
        assert match is not None
        modifiers.append((name, collapse(match.group(2))))
    return {
        "products": list(products),
        "categories": categories,
        "fields": fields,
        "modifiers": modifiers,
    }


OVERLAY_KEYS = {
    "categories": ({"product", "name", "summary"}, {"documented"}),
    "fields": ({"product", "category", "name", "summary"}, set()),
    "category_fields": ({"product", "category", "fields"}, set()),
    "removed_fields": ({"product", "category", "name", "reason"}, set()),
    "field_sets": ({"name", "summary", "categories"}, {"prefixes", "fields"}),
    "set_fields": ({"set", "name", "summary"}, set()),
    "summaries": ({"name", "summary"}, set()),
    "modifiers": ({"name", "summary"}, set()),
    "refused_modifiers": ({"name", "issue"}, set()),
}


def read_overlay(path: Path) -> dict[str, list[dict]]:
    """HarfangLab 6.3's additions, each table checked for its keys."""
    document = tomllib.loads(path.read_text(encoding="utf-8"))
    unknown = set(document) - set(OVERLAY_KEYS)
    expect(not unknown, f"{path.name}: unknown tables {sorted(unknown)}")
    overlay: dict[str, list[dict]] = {}
    for table, (required, optional) in OVERLAY_KEYS.items():
        rows = document.get(table, [])
        for row in rows:
            keys = set(row)
            expect(required <= keys, f"{path.name}: [[{table}]] {row} lacks {required - keys}")
            expect(
                keys <= required | optional,
                f"{path.name}: [[{table}]] {row} has {sorted(keys - required - optional)}",
            )
        overlay[table] = rows
    return overlay


def merge_harfanglab(data: dict, overlay: dict[str, list[dict]]) -> dict:
    """coretide's catalogue with the overlay's categories, fields and field families."""
    products = data["products"]
    categories = {
        p: [(c, HARFANGLAB_CATEGORIES[c], True) for c in data["categories"][p]] for p in products
    }
    for row in overlay["categories"]:
        product, name = row["product"], row["name"]
        expect(product in categories, f"overlay: {product} is no HarfangLab product")
        expect(
            all(name != c for c, _, _ in categories[product]),
            f"overlay: {product}/{name} is already a category",
        )
        categories[product].append((name, row["summary"], row.get("documented", True)))
    fields = {key: list(rows) for key, rows in data["fields"].items()}
    # One summary per field name, for the names `[[category_fields]]` and a family's `fields`
    # list; each is used at least once.
    summaries: dict[str, str] = {}
    for row in overlay.get("summaries", []):
        expect(row["name"] not in summaries, f"overlay: summary of {row['name']} twice")
        summaries[row["name"]] = row["summary"]
    used: set[str] = set()

    def summary_of(name: str, where: str) -> str:
        expect(name in summaries, f"overlay: {name} of {where} has no [[summaries]] row")
        used.add(name)
        return summaries[name]

    for row in overlay.get("removed_fields", []):
        key = (row["product"], row["category"])
        rows = fields.get(key, [])
        expect(
            any(row["name"] == n for n, _ in rows),
            f"overlay: removed field {row['name']} is no field of {key}",
        )
        fields[key] = [(n, s) for n, s in rows if n != row["name"]]
    for row in overlay["fields"]:
        key = (row["product"], row["category"])
        expect(
            any(key[1] == c for c, _, _ in categories.get(key[0], [])),
            f"overlay: field {row['name']} of {key}, which is no category",
        )
        rows = fields.setdefault(key, [])
        expect(all(row["name"] != n for n, _ in rows), f"overlay: {key} has {row['name']}")
        rows.append((row["name"], row["summary"]))
    for row in overlay.get("category_fields", []):
        key = (row["product"], row["category"])
        expect(
            any(key[1] == c for c, _, _ in categories.get(key[0], [])),
            f"overlay: fields of {key}, which is no category",
        )
        rows = fields.setdefault(key, [])
        for name in row["fields"]:
            expect(all(name != n for n, _ in rows), f"overlay: {key} has {name}")
            rows.append((name, summary_of(name, f"{key[0]}/{key[1]}")))
    sets = overlay["field_sets"]
    names = [s["name"] for s in sets]
    expect(len(set(names)) == len(names), "overlay: a field set is named twice")
    attached: dict[tuple[str, str], list[str]] = {}
    pairs = [(p, c) for p in products for c, _, _ in categories[p]]
    for field_set in sets:
        for target in field_set["categories"]:
            if target == "*":
                chosen = [key for key in pairs if key in fields]
            else:
                product, _, category = target.partition("/")
                expect((product, category) in pairs, f"overlay: {target} is no category")
                expect(
                    (product, category) in fields or bool(field_set.get("fields")),
                    f"overlay: {target} lists no field",
                )
                chosen = [(product, category)]
            for key in chosen:
                own = attached.setdefault(key, [])
                expect(field_set["name"] not in own, f"overlay: {field_set['name']} twice on {key}")
                own.append(field_set["name"])
    set_fields = list(overlay["set_fields"])
    for field_set in sets:
        for name in field_set.get("fields", []):
            set_fields.append(
                {
                    "set": field_set["name"],
                    "name": name,
                    "summary": summary_of(name, field_set["name"]),
                }
            )
    for row in set_fields:
        expect(row["set"] in names, f"overlay: {row['set']} is no field set")
    modifiers = list(data["modifiers"])
    for row in overlay["modifiers"]:
        expect(
            all(row["name"] != name for name, _ in modifiers),
            f"overlay: modifier {row['name']} is already listed",
        )
        modifiers.append((row["name"], row["summary"]))
    for row in overlay["refused_modifiers"]:
        expect(
            any(row["name"] == name for name, _ in modifiers),
            f"overlay: refused modifier {row['name']} is not listed",
        )
        modifiers = [(name, text) for name, text in modifiers if name != row["name"]]
    members = [(row["set"], row["name"]) for row in set_fields]
    expect(len(set(members)) == len(members), "overlay: a field set lists a member twice")
    unused = sorted(set(summaries) - used)
    expect(not unused, f"overlay: summaries no field uses: {unused}")
    return {
        "products": products,
        "categories": categories,
        "fields": fields,
        "field_sets": sets,
        "set_fields": set_fields,
        "attached": attached,
        "modifiers": modifiers,
    }


def write_harfanglab(coretide: Path, specification: Path, header: str) -> str:
    data = read_harfanglab(coretide)
    expect(
        set(data["products"]) == set(HARFANGLAB_PRODUCTS),
        "HarfangLab: products without a summary",
    )
    all_categories = {c for names in data["categories"].values() for c in names}
    expect(
        all_categories == set(HARFANGLAB_CATEGORIES),
        f"HarfangLab: categories differ: {sorted(all_categories ^ set(HARFANGLAB_CATEGORIES))}",
    )
    expect(len(data["modifiers"]) == 21, "HarfangLab: the modifier list is no longer 21 long")
    expect(
        {name for name, _ in data["modifiers"]} <= set(MODIFIERS),
        "HarfangLab: a modifier the Sigma specification lacks",
    )
    merged = merge_harfanglab(data, read_overlay(HARFANGLAB_OVERLAY))
    out = [
        header,
        "# HarfangLab's closed catalogue: products, categories per product, fields per",
        "# (product, category), the field families many categories share and the modifiers its",
        "# engine accepts. Descriptions of fields and modifiers are HarfangLab's (transcribed in",
        "# coretide); summaries are written here. HarfangLab 6.3's additions come from",
        "# scripts/engine/harfanglab_sigma_6_3.toml, which says what each table means.",
        "",
    ]
    for product in merged["products"]:
        out.append(
            f"[[products]]\nname = {toml_str(product)}\n"
            f"summary = {toml_str(HARFANGLAB_PRODUCTS[product])}\ncommon = []\n"
        )
    for product in merged["products"]:
        for category, summary, documented in merged["categories"][product]:
            text = (
                f"[[categories]]\nproduct = {toml_str(product)}\nname = {toml_str(category)}\n"
                f"summary = {toml_str(summary)}\n"
            )
            if not documented:
                text += "documented = false\n"
            sets = merged["attached"].get((product, category), [])
            if sets:
                text += f"field_sets = {toml_list(sets)}\n"
            out.append(text)
    for product in merged["products"]:
        for category, _, _ in merged["categories"][product]:
            for name, description in merged["fields"].get((product, category), []):
                out.append(
                    f"[[fields]]\nproduct = {toml_str(product)}\n"
                    f"category = {toml_str(category)}\nname = {toml_str(name)}\n"
                    f"summary = {toml_str(description)}\n"
                )
    for field_set in merged["field_sets"]:
        out.append(
            f"[[field_sets]]\nname = {toml_str(field_set['name'])}\n"
            f"summary = {toml_str(field_set['summary'])}\n"
            f"prefixes = {toml_list(field_set.get('prefixes', []))}\n"
        )
    for row in merged["set_fields"]:
        out.append(
            f"[[set_fields]]\nset = {toml_str(row['set'])}\nname = {toml_str(row['name'])}\n"
            f"summary = {toml_str(row['summary'])}\n"
        )
    for name, description in merged["modifiers"]:
        out.append(f"[[modifiers]]\nname = {toml_str(name)}\nsummary = {toml_str(description)}\n")
    return "\n".join(out)


# ---------------------------------------------------------------------------------------------


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument(
        "--specification", type=Path, required=True, help="SigmaHQ/sigma-specification checkout"
    )
    parser.add_argument("--sigma", type=Path, required=True, help="SigmaHQ/sigma checkout")
    parser.add_argument("--coretide", type=Path, required=True, help="opentidehq/coretide checkout")
    parser.add_argument("--check", action="store_true", help="exit 1 when a file would change")
    args = parser.parse_args()

    revisions = {
        "SigmaHQ/sigma-specification": git_rev(args.specification),
        "SigmaHQ/sigma": git_rev(args.sigma),
        "opentidehq/coretide": git_rev(args.coretide),
    }
    spec_header = head(
        {"SigmaHQ/sigma-specification (2.1.0)": revisions["SigmaHQ/sigma-specification"]},
        ["Sigma specification: public domain (CC0). Summaries are written for this repository."],
    )
    taxonomy_header = head(
        {
            "SigmaHQ/sigma-specification (2.1.0)": revisions["SigmaHQ/sigma-specification"],
            "SigmaHQ/sigma tests/logsource.json": revisions["SigmaHQ/sigma"],
        },
        [
            "Sigma specification: public domain (CC0).",
            "logsource.json: Detection Rule License (DRL) 1.1, SigmaHQ; see NOTICE.",
        ],
    )
    harfanglab_header = head(
        {"opentidehq/coretide": revisions["opentidehq/coretide"]},
        ["coretide: EUPL-1.2 (HarfangLab's in-console documentation, transcribed); see NOTICE."],
    )

    try:
        check_attributes(args.specification)
        files = {
            OUT / "rule.toml": write_rule(spec_header),
            OUT / "modifiers.toml": write_modifiers(args.specification, spec_header),
            OUT / "taxonomy.toml": write_taxonomy(args.specification, args.sigma, taxonomy_header),
            OUT / "harfanglab.toml": write_harfanglab(
                args.coretide, args.specification, harfanglab_header
            ),
        }
    except SourceChanged as error:
        print(f"{SCRIPT}: {error}", file=sys.stderr)
        return 2

    stale = []
    for path, text in files.items():
        if args.check:
            if not path.is_file() or path.read_text(encoding="utf-8") != text:
                stale.append(path)
            continue
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")
    for path in stale:
        print(f"stale: {path.relative_to(ROOT)}", file=sys.stderr)
    return 1 if stale else 0


if __name__ == "__main__":
    raise SystemExit(main())
