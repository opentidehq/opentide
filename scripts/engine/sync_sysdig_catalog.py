#!/usr/bin/env python3
"""Generate the Sysdig field catalogue (data/catalogs/sysdig/fields.toml).

Sysdig Secure runs Falco rules over event sources of its own naming
(``opentide_core::sysdig``): ``awscloudtrail`` where the upstream plugin says
``aws_cloudtrail``, and sources upstream Falco has no plugin for. A tenant
serves its own field reference for each source::

    GET https://<region>/api/settings/falco/filters?eventSource=<source>

which returns ``[{name, description, ...}]``: every field a rule of that source
may name (with ``type`` and ``operators`` for agent sources). That list is the
catalogue's primary input. The script keeps the names only, and the types where
the tenant gives one; Sysdig's descriptions are not copied (the field rows the
upstream Falco catalogue already has keep libsinsp's and the plugins' text).

It writes ``data/catalogs/sysdig/fields.toml``:

- one ``[[sources]]`` row per Sysdig source: its name, the upstream Falco
  source whose field tables give the shared fields' types (``upstream``), the
  provenance, and ``fields``, every name the tenant serves for it;
- one ``[[fields]]`` row per name no upstream field has (``ct.targetaccountid``),
  in the Falco catalogue's row shape, so the engine checks it like any other
  field: a string, with no argument, unless the tenant gives its type.

A name the tenant serves that the upstream catalogue has keeps the upstream row
(its type, argument rule and description). An upstream field the tenant does
not serve for the source (``ct.time``, ``s3.bytes.in``) is not one of the
source's fields: Sysdig refuses a rule that names it.

Usage:
    python scripts/engine/sync_sysdig_catalog.py --cache <dir> [--fetch] [--check]

``--fetch`` reads the tenant (``SYSDIG_URL``, default the EU3 region; the token
from ``SYSDIG_SECURE_API_TOKEN``, or none behind a proxy that injects it) into
``<dir>/<source>.json`` first; without it the script reads only the cache.
``--check`` compares and writes nothing. The cache is the tenant's response, with
Sysdig's descriptions: keep it outside the repository.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import tomllib
import urllib.parse
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "data" / "catalogs" / "sysdig" / "fields.toml"
FALCO_FIELDS = ROOT / "data" / "catalogs" / "falco" / "fields.toml"

DEFAULT_URL = "https://app.eu3.sysdig.com"
ENDPOINT = "/api/settings/falco/filters?eventSource="
# The region and date the committed catalogue was read on. Change them with the
# cache they describe.
REGION = "Sysdig Secure SaaS, EU3"
RETRIEVED = "2026-12-10"

# The Sysdig sources the catalogue covers, each with the upstream Falco source
# whose field tables it shares (None: no upstream plugin) and a description
# written here. Sources Sysdig runs that are not listed here are not checked
# field by field yet (`falco_unknown_source`).
SOURCES: list[tuple[str, str | None, str]] = [
    (
        "awscloudtrail",
        "aws_cloudtrail",
        "AWS CloudTrail events, as Sysdig Secure names the source "
        "(the upstream cloudtrail plugin's aws_cloudtrail).",
    ),
    (
        "syscall",
        "syscall",
        "Linux system calls, as a Sysdig agent captures them: libsinsp's fields and "
        "the agent's own (proc.hash.*, fd.hash.*, dns.*, fim.*, syslog.*).",
    ),
    (
        "windows",
        None,
        "Windows events, as Sysdig's Windows agent captures them: libsinsp's process, "
        "file, user and container fields, and the agent's own.",
    ),
    ("guardduty", None, "Amazon GuardDuty findings, as Sysdig Secure reads them."),
    (
        "azure_entra",
        None,
        "Microsoft Entra ID sign-in and audit logs, as Sysdig Secure reads them.",
    ),
    (
        "azure_platformlogs",
        None,
        "Azure platform (activity and resource) logs, as Sysdig Secure reads them.",
    ),
    ("gcp_auditlog", "gcp_auditlog", "Google Cloud audit logs, as Sysdig Secure reads them."),
    ("k8s_audit", "k8s_audit", "Kubernetes audit events, as Sysdig Secure reads them."),
    ("okta", "okta", "Okta System Log events, as Sysdig Secure reads them."),
    ("github", "github", "GitHub webhook events, as Sysdig Secure reads them."),
]

# The engine Sysdig validates a source's rules with on create, from the
# version its refusals name ("Validation failed: linux 14.8.2. Reason:
# filter_check called with nonexistent field ..."), seen on EU3 on 2026-12-10
# and 2026-12-11 with scratch rules. A field outside the served list fails
# there as a typo does (k8s_audit, okta and github probed), which is why the
# catalogue holds exactly the served names. A source with no probe yet names
# none.
VALIDATORS: dict[str, str] = {
    "syscall": "linux agent 14.8.2",
    "k8s_audit": "linux agent 14.8.2",
    "windows": "windows agent 1.3.0",
    "okta": "falcocloud 0.1.5",
    "github": "falcocloud 0.1.5",
}

# Sources Sysdig runs no field validator for: a scratch rule naming a field
# outside the list, a misspelt one, or one that does not parse was accepted on
# EU3 on 2026-12-11 (azure_platformlogs, three rules). The engine reports an
# unknown field there as a warning.
UNVALIDATED: dict[str, str] = {
    "azure_platformlogs": "Sysdig runs no field validator for it (EU3, 2026-12-11)",
}

# Sources whose outputs Sysdig does not validate, though it does their
# conditions: a scratch rule whose output names a field outside the list was
# accepted on EU3 on 2026-12-11 (awscloudtrail `%ct.time`), where k8s_audit
# and okta refused one ("invalid formatting token"). The engine reports such
# an output field as a warning.
OUTPUTS_UNVALIDATED: dict[str, str] = {
    "awscloudtrail": "Sysdig does not validate its output fields (EU3, 2026-12-11)",
}

# Fields a source's page of Sysdig's Falco reference library documents that the
# tenant's field reference does not serve (it serves 5 for azure_platformlogs and 6
# for gcp_auditlog). Names, and the argument a field takes, only: no description.
# Read 2026-12-10 (sysdig-1.1 cites these pages for the two sources).
DOCS: dict[str, tuple[str, list[tuple[str, str | None]]]] = {
    "azure_platformlogs": (
        "https://docs.sysdig.com/en/sysdig-secure/falco-reference-library/azure/",
        [
            ("azure.compute.containerregistry", None),
            ("azure.compute.functions", None),
            ("azure.databases.sqlserver", None),
            ("azure.location", None),
            ("azure.networking.virtualnetwork", None),
            ("azure.requestBody", "KEY"),
            ("azure.resourceGroup", None),
            ("azure.resourceId", None),
            ("azure.resourceType", None),
            ("azure.responseBody", "KEY"),
            ("azure.statusMessage", "KEY"),
            ("azure.storage.blobservices.container", None),
            ("azure.storage.storageaccounts", None),
            ("azure.subscriptionId", None),
            ("azure.tenantId", None),
            ("azure.time", None),
            ("azure.user", None),
            ("jevt.obj", None),
            ("jevt.rawtime", None),
            ("json.obj", None),
            ("json.rawtime", None),
            ("json.value", None),
        ],
    ),
    "gcp_auditlog": (
        "https://docs.sysdig.com/en/sysdig-secure/falco-reference-library/gcp-audit/",
        [
            ("gcp.authorizationInfo", None),
            ("gcp.callerIP", None),
            ("gcp.cloudfunctions.function", None),
            ("gcp.cloudsql.databaseId", None),
            ("gcp.compute.instanceId", None),
            ("gcp.compute.networkId", None),
            ("gcp.compute.subnetwork", None),
            ("gcp.compute.subnetworkId", None),
            ("gcp.dns.zone", None),
            ("gcp.iam.serviceAccount", None),
            ("gcp.iam.serviceAccountId", None),
            ("gcp.location", None),
            ("gcp.logging.sink", None),
            ("gcp.methodName", None),
            ("gcp.policyDelta", None),
            ("gcp.projectId", None),
            ("gcp.request", None),
            ("gcp.resourceLabels", None),
            ("gcp.resourceName", None),
            ("gcp.resourceType", None),
            ("gcp.serviceName", None),
            ("gcp.storage.bucket", None),
            ("gcp.time", None),
            ("gcp.user", None),
            ("gcp.userAgent", None),
            ("jevt.obj", None),
            ("jevt.rawtime", None),
            ("jevt.value", None),
            ("json.obj", None),
            ("json.rawtime", None),
            ("json.value", None),
        ],
    ),
}

# Sources whose Sysdig profile extends the upstream fields instead of replacing
# them: the agent runs libsinsp, whose fields it accepts though its field
# reference leaves some out (`evt.dir`, `k8s.*`), and adds its own. The engine
# applies the profile to a Sysdig block only, so plain Falco stays strict.
EXTENDS = {"syscall"}

# The tenant's type names, as libsinsp's (the Falco catalogue's `type`), and
# the kind the engine checks values with.
TYPES: dict[str, tuple[str, str]] = {
    "string": ("CHARBUF", "string"),
    "charbuf": ("CHARBUF", "string"),
    "bool": ("BOOL", "bool"),
    "uint64": ("UINT64", "number"),
    "int64": ("INT64", "number"),
    "uint32": ("UINT32", "number"),
    "int32": ("INT32", "number"),
    "uint16": ("UINT16", "number"),
    "ipaddr": ("IPADDR", "ip"),
    "ipnet": ("IPNET", "ip"),
    "reltime": ("RELTIME", "number"),
    "abstime": ("ABSTIME", "number"),
    "fspath": ("FSPATH", "string"),
}


def fetch(cache: Path, url: str) -> None:
    """Read every source's field reference into the cache."""
    token = os.environ.get("SYSDIG_SECURE_API_TOKEN", "proxy-injected")
    cache.mkdir(parents=True, exist_ok=True)
    for name, _, _ in SOURCES:
        request = urllib.request.Request(
            url.rstrip("/") + ENDPOINT + urllib.parse.quote(name),
            headers={"Authorization": f"Bearer {token}", "Accept": "application/json"},
        )
        with urllib.request.urlopen(request, timeout=60) as response:
            body = json.load(response)
        (cache / f"{name}.json").write_text(json.dumps(body, indent=1), encoding="utf-8")


def raw_count(cache: Path, source: str) -> int:
    """How many entries the tenant served, repeats included."""
    return len(json.loads((cache / f"{source}.json").read_text(encoding="utf-8")))


def served(cache: Path, source: str) -> list[dict]:
    """The tenant's entries for a source, each name once, in name order."""
    entries = json.loads((cache / f"{source}.json").read_text(encoding="utf-8"))
    if not isinstance(entries, list) or not entries:
        raise SystemExit(f"{source}: the cached field reference is empty or not a list")
    by_name: dict[str, dict] = {}
    for entry in entries:
        name = entry.get("name")
        if not isinstance(name, str) or not name or name != name.strip():
            raise SystemExit(f"{source}: a field without a usable name: {entry!r}")
        # A name served with its argument (`jevt.value[/operationName]`) names
        # the field it takes the argument of.
        base = name.split("[", 1)[0]
        by_name.setdefault(base, {**entry, "name": base})
    docs = DOCS.get(source)
    if docs:
        for name, argument in docs[1]:
            entry: dict = {"name": name, "documented": True}
            if argument:
                entry["argument"] = {"required": True, "type": [argument]}
            by_name.setdefault(name, entry)
    return [by_name[name] for name in sorted(by_name)]


def toml_str(value: str) -> str:
    # JSON string escapes are valid TOML basic-string escapes.
    return json.dumps(value, ensure_ascii=False)


def owning_class(name: str, upstream_rows: list[dict], base: str | None) -> str:
    """The class of the upstream field of `base` that shares the longest dotted
    prefix with `name` (`ct.request` for `ct.request.rolename`): libsinsp tries a
    class's fields together, longest name first, so a Sysdig-only field must sit
    in the class whose shorter field would otherwise swallow it. `sysdig` when no
    upstream field shares even the first segment. Rows of every source (`*`,
    libsinsp's `evt.*`) are skipped: they are not `base`'s plugin's."""
    best, best_len = "sysdig", 0
    parts = name.split(".")
    for row in upstream_rows:
        # libsinsp's own classes are read by scanners of their own, which
        # never see a row added to them: only a plugin's class is shared.
        if base is None or base not in row["sources"] or row["origin"] != "plugin":
            continue
        other = row["name"].split(".")
        shared = 0
        for a, b in zip(parts, other, strict=False):
            if a != b:
                break
            shared += 1
        if shared > best_len:
            best, best_len = row["class"], shared
    return best


def field_row(name: str, sources: list[str], entry: dict[str, object], klass: str) -> str:
    """A Falco catalogue row for a field only Sysdig has, with the type, list and
    argument the tenant gives (a string with no argument when it gives none).

    An argument the tenant marks required is written `allowed`: Sysdig's own
    rules name `dns.response.domain` with no index, and the agent runs them."""
    field_type, kind = TYPES.get(str(entry.get("type") or "string").lower(), ("CHARBUF", "string"))
    argument = entry.get("argument") or {}
    arg_types = argument.get("type") or []
    if not argument and "type" not in entry and not entry.get("documented"):
        # A cloud source's reference gives names only, no argument rule:
        # Sysdig's own rules give some of them one
        # (`entra.targetResourceOfType.userPrincipalName[User]`), so the row
        # takes one of either kind rather than refuse a rule Sysdig runs.
        argument = {"type": ["INDEX", "KEY"]}
        arg_types = ["INDEX", "KEY"]
    quoted = ", ".join(toml_str(s) for s in sources)
    return (
        "[[fields]]\n"
        f"name = {toml_str(name)}\n"
        f"type = {toml_str(field_type)}\n"
        f"list = {'true' if entry.get('isList') else 'false'}\n"
        f"kind = {toml_str(kind)}\n"
        f"class = {toml_str(klass)}\n"
        'origin = "sysdig"\n'
        f"sources = [{quoted}]\n"
        f"arg = {toml_str('allowed' if argument else 'none')}\n"
        f"arg_index = {'true' if 'INDEX' in arg_types else 'false'}\n"
        f"arg_key = {'true' if 'KEY' in arg_types else 'false'}\n"
        "no_rhs = false\n"
        "no_transformer = false\n"
        "filter_only = false\n"
        "print_only = false\n"
        "deprecated = false\n"
        'description = ""\n'
    )


def render(cache: Path) -> str:
    upstream_rows = tomllib.loads(FALCO_FIELDS.read_text(encoding="utf-8"))["fields"]
    upstream = {row["name"] for row in upstream_rows}
    out = [
        "# Generated by scripts/engine/sync_sysdig_catalog.py. Do not edit.",
        f"# Source: GET {ENDPOINT}<source>, {REGION}, read {RETRIEVED}.",
        "# Field names and types are facts about Sysdig Secure; no Sysdig description is",
        "# copied. A field the upstream Falco catalogue (data/catalogs/falco/) has keeps",
        "# its row there.",
        "",
    ]
    extra: dict[str, tuple[list[str], dict[str, object], str]] = {}
    for name, base, description in SOURCES:
        entries = served(cache, name)
        out.append("[[sources]]")
        out.append(f"name = {toml_str(name)}")
        if base:
            out.append(f"upstream = {toml_str(base)}")
        if name in EXTENDS:
            out.append("extends = true")
        if name in UNVALIDATED:
            out.append("unvalidated = true")
        if name in OUTPUTS_UNVALIDATED:
            out.append("outputs_unvalidated = true")
        out.append(f"description = {toml_str(description)}")
        counts = f"{raw_count(cache, name)} entries served, {len(entries)} distinct names"
        provenance = f"GET {ENDPOINT}{name} ({REGION}, {RETRIEVED}): {counts}"
        if name in DOCS:
            provenance += f"; with the fields of {DOCS[name][0]} ({RETRIEVED})"
        if name in VALIDATORS:
            provenance += f"; Sysdig validates its rules with {VALIDATORS[name]}"
        if name in UNVALIDATED:
            provenance += f"; {UNVALIDATED[name]}"
        if name in OUTPUTS_UNVALIDATED:
            provenance += f"; {OUTPUTS_UNVALIDATED[name]}"
        out.append(f"provenance = {toml_str(provenance)}")
        out.append("fields = [")
        out.extend(f"  {toml_str(entry['name'])}," for entry in entries)
        out.append("]")
        out.append("")
        for entry in entries:
            if entry["name"] not in upstream:
                # A profile that extends libsinsp keeps the agent's rows in a
                # class of their own: libsinsp's classes are read by scanners
                # that never see added rows, and a plugin's (`container`) is
                # not the agent's.
                klass = (
                    "sysdig"
                    if name in EXTENDS
                    else owning_class(entry["name"], upstream_rows, base)
                )
                sources, _, _ = extra.setdefault(entry["name"], ([], entry, klass))
                sources.append(name)
    for field in sorted(extra):
        sources, entry, klass = extra[field]
        out.append(field_row(field, sources, entry, klass))
    return "\n".join(out).rstrip("\n") + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("--cache", type=Path, required=True, help="the tenant's responses")
    parser.add_argument("--fetch", action="store_true", help="read the tenant into the cache first")
    parser.add_argument("--check", action="store_true", help="exit 1 when the file would change")
    args = parser.parse_args()
    if args.fetch:
        fetch(args.cache, os.environ.get("SYSDIG_URL", DEFAULT_URL))
    text = render(args.cache)
    if args.check:
        if not OUT.is_file() or OUT.read_text(encoding="utf-8") != text:
            print(f"stale: {OUT.relative_to(ROOT)}", file=sys.stderr)
            return 1
        return 0
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(text, encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
