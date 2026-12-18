"""Splunk Enterprise in the real container of ``containers/splunk``.

Two targets: ``splunk-9.4`` (the oldest supported line) and ``splunk-10.6``. The rules are saved
searches of the stock ``search`` app; the tenant is read and changed through splunkd's REST API as
``admin`` (``vendor/splunk.py``), never through the token ``opentide`` deploys with.

``opentide`` writes a saved search whether or not it exists (an "upsert") and marks it with a last
description line ``opentide rule <uuid>``; a saved search has no id of its own, so the lifecycle
claims neither ``KEEPS_IDS`` nor, until the deploy reads before it writes, ``UNCHANGED``
(see ``SplunkSession.capabilities``).

**Splunk 9.4's default server certificate is X.509 version 1.** The 9.4 target starts its
container with it, so the run proves that ``ssl = false`` accepts it (``containers/splunk/start.sh``
can still make a version 3 one with ``E2E_SPLUNK_CERT=v3``, for debugging).
"""

from __future__ import annotations

import contextlib
from collections.abc import Iterator
from typing import Any

from harness import (
    BACKTEST,
    DELETE,
    DISABLE,
    DRIFT,
    DRIFT_FIX,
    LIVE_VALIDATE,
    PRUNE,
    PRUNE_BY_DIFF,
    QUERY,
    RECREATES_LOST,
    TAMPER_DELETE,
    AttachContext,
    ExtraStep,
    Observed,
    RuleSpec,
    Session,
    Target,
)
from vendor import splunk

from targets import _containers, _splunk_live, _splunk_ops, _splunk_steps

#: ``alert.severity`` by the rule model's severity (Splunk: 1 debug .. 6 critical).
SEVERITY_NUMBER = {"Informational": "2", "Low": "3", "Medium": "4", "High": "5", "Critical": "6"}
NUMBER_SEVERITY = {number: name for name, number in SEVERITY_NUMBER.items()}
SEVERITIES = ["High", "Medium", "Low", "Critical"]

#: What every product line needs; the 9.4 line adds the certificate workaround (module doc).
_REQUIRED = (
    "E2E_SPLUNK_BASE",
    "E2E_SPLUNK_URL",
    "E2E_SPLUNK_PORT",
    "E2E_SPLUNK_TOKEN",
    "E2E_SPLUNK_PASSWORD",
)


def product(minor: str) -> _containers.Product:
    """The Splunk container's description; the 9.4 line starts with a version 3 certificate."""
    return _containers.Product(
        directory="splunk",
        repository="splunk/splunk",
        version_variable="E2E_SPLUNK_VERSION",
        required=_REQUIRED,
        port_variables=("E2E_SPLUNK_PORT",),
    )


class SplunkSession(Session):
    """The ``search`` app of one Splunk."""

    platform = "splunk"
    tenant = "lab"
    capabilities = frozenset(
        {
            LIVE_VALIDATE,
            QUERY,
            BACKTEST,
            DRIFT,
            DRIFT_FIX,
            DISABLE,
            DELETE,
            PRUNE,
            PRUNE_BY_DIFF,
            RECREATES_LOST,
            TAMPER_DELETE,
        }
    )
    #: A saved search is written whether or not it exists: every row says `upsert`.
    actions = dict.fromkeys(("plan_create", "plan_update", "create", "update"), "upsert")
    query_for_test = "index=e2e EventCode=4688 | stats count by NewProcessName"

    def __init__(self, exports: dict[str, str]) -> None:
        self.exports = exports
        self.env = {"E2E_SPLUNK_TOKEN": exports["E2E_SPLUNK_TOKEN"]}
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "Splunk Enterprise"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            "[tenants.setup]\nssl = false\n"
            f'url = "{exports["E2E_SPLUNK_URL"]}"\nport = "{exports["E2E_SPLUNK_PORT"]}"\n'
            f'token = "$E2E_SPLUNK_TOKEN"\napp = "{exports.get("E2E_SPLUNK_APP", "search")}"\n'
        )

    # -- rules ------------------------------------------------------------------------------

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=(
                f"index=e2e EventCode=4688 NewProcessName=powershell.exe "
                f'SubjectUserName="tool{index:04d}-r{revision}"'
            ),
            severity=SEVERITIES[revision % len(SEVERITIES)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        return (
            f"name: {rule.name}\nmetadata:\n  uuid: {rule.uuid}\n  schema: rule::1.1\n"
            f"  version: {rule.revision + 1}\n"
            "  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n"
            f"description: Platform lifecycle rule {rule.index}.\n"
            f"response:\n  alert_severity: {rule.severity}\n"
            "configurations:\n  splunk:\n"
            f"    status: {rule.status}\n    query: {rule.query}\n"
            '    scheduling:\n      schedule:\n        cron: "*/5 * * * *"\n'
            "      timerange:\n        earliest: -1h\n        latest: now\n"
        )

    # -- the tenant, through splunkd ----------------------------------------------------------

    def _named(self, name: str) -> list[dict[str, Any]]:
        return [r for r in splunk.list_rules(self.exports, name) if r["name"] == name]

    def read(self, rule: RuleSpec) -> Observed:
        found = self._named(rule.name)
        if not found:
            return Observed(present=False)
        held = found[0]
        return Observed(
            present=True,
            enabled=held["enabled"],
            query=held["query"],
            name=held["name"],
            severity=NUMBER_SEVERITY.get(str(held["severity"])),
            vendor_id=None,
            raw=found,
        )

    def count(self, prefix: str) -> int:
        return sum(
            1
            for r in splunk.list_rules(self.exports, prefix, every_app=True)
            if (r["name"] or "").startswith(prefix)
        )

    def names(self, prefix: str) -> list[str]:
        """The names of the saved searches of every app that start with *prefix*, once each
        copy (for a report)."""
        return [
            f"{r['name']} ({r.get('app')})"
            for r in splunk.list_rules(self.exports, prefix, every_app=True)
            if (r["name"] or "").startswith(prefix)
        ]

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        if mode == "delete":
            for found in self._named(rule.name):
                splunk.delete_rule(self.exports, found)
        else:
            splunk.tamper(self.exports, rule.uuid, "query")

    def cleanup(self, prefix: str) -> None:
        for found in splunk.list_rules(self.exports, prefix, every_app=True):
            if (found["name"] or "").startswith(prefix):
                splunk.delete_rule(self.exports, found)

    #: A search splunkd's own parser refuses.
    bad_query = "index=e2e EventCode=4688 | stats count by | where ("

    def extra_steps(self) -> list[ExtraStep]:
        """The Splunk steps, in the order they run: the block's fields, drift and renames, the
        tenants, the macros, the searches that read, then what changes the instance (the
        restart, the certificate)."""
        steps = [
            ExtraStep(
                "live_rejects_bad_query",
                _containers.live_rejects_bad_query,
                capability=LIVE_VALIDATE,
            ),
            ExtraStep("splunk_fields", _splunk_steps.step_fields),
            ExtraStep("splunk_tamper", _splunk_steps.step_tamper, capability=DRIFT_FIX),
            ExtraStep("splunk_renames", _splunk_steps.step_renames),
            ExtraStep("splunk_two_tenants", _splunk_steps.step_two_tenants),
            ExtraStep("splunk_enterprise_security", _splunk_ops.step_enterprise_security),
            ExtraStep("splunk_macros_offline", _splunk_steps.step_macros_offline),
            ExtraStep("splunk_macro_unknown", _splunk_steps.step_macro_unknown),
            ExtraStep("splunk_macros_live", _splunk_steps.step_macros_live, capability=QUERY),
            ExtraStep(
                "splunk_live_validate", _splunk_live.step_live_validate, capability=LIVE_VALIDATE
            ),
            ExtraStep("splunk_query_ranges", _splunk_live.step_query_ranges, capability=QUERY),
            ExtraStep(
                "splunk_backtest_counts", _splunk_live.step_backtest_counts, capability=BACKTEST
            ),
            ExtraStep(
                "splunk_backtest_macro", _splunk_steps.step_backtest_macro, capability=BACKTEST
            ),
            ExtraStep("splunk_auth", _splunk_ops.step_auth),
            ExtraStep("splunk_failure_codes", _splunk_ops.step_failure_codes),
            ExtraStep("splunk_pagination", _splunk_ops.step_pagination),
            ExtraStep("splunk_restart", _splunk_ops.step_restart),
            ExtraStep("splunk_tls", _splunk_ops.step_tls),
        ]
        return steps

    def notes(self) -> dict[str, Any]:
        return {
            "splunk_version": self.exports.get("E2E_SPLUNK_VERSION"),
            "management": self.exports.get("E2E_SPLUNK_BASE"),
            "certificate": self.exports.get("E2E_SPLUNK_CERT", "default"),
        }


class SplunkContainer(Target):
    """Splunk Enterprise of one line (``9.4``, ``10.6``) in a container."""

    groups = ("containers", "splunk")

    def __init__(self, minor: str, known_failures: dict[str, str] | None = None) -> None:
        self.minor = minor
        self.name = f"splunk-{minor}"
        self.description = f"Splunk Enterprise {minor}.x in a container"
        self.known_failures = known_failures or {}

    def job_entry(self) -> dict[str, str]:
        return _containers.job_entry(self.name, product(self.minor), self.minor)

    def prerequisites(self) -> str | None:
        return _containers.prerequisites(product(self.minor), self.minor)

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[SplunkSession]:
        with _containers.container(context, product(self.minor), self.minor) as exports:
            yield SplunkSession(exports)


_MACRO_UNKNOWN = (
    "`opentide validate` and `validate query` never report `splunk_macro_unknown` for a rule that "
    "calls a macro the workspace does not define, although docs/cli/diagnostics.md says they do "
    "(a warning without a tenant snapshot, once `platforms/splunk.toml` defines a macro): only the "
    "language server resolves macros; https://github.com/opentidehq/opentide/issues/4013"
)
_FAILURE_CODES = (
    "A refused token (HTTP 401), a role without write (403) and an untrusted certificate are "
    "`query_rejected` (validate query --live, the 401 listed as a rejected query) or "
    "`command_failed` / `issues_found` (deploy) where docs/cli/diagnostics.md documents "
    "`authentication_failed` and `tenant_unreachable` for the same refusals; https://github.com/opentidehq/opentide/issues/4014"
)
_BACKTEST_MACRO_405 = (
    "`opentide backtest` of a rule that calls a tenant macro is `unreachable` (`query_rejected`, "
    "no query sent) on Splunk 10.6: it expands the macro with GET /servicesNS/nobody/<app>/search/"
    "parser?parse_only=t, which 10.6 answers HTTP 405 (the live check POSTs to the v2 parser); "
    "https://github.com/opentidehq/opentide/issues/4015"
)

TARGETS = [
    SplunkContainer(
        "9.4",
        known_failures={
            "splunk_macro_unknown": _MACRO_UNKNOWN,
            "splunk_failure_codes": _FAILURE_CODES,
            "wrong_credentials": _FAILURE_CODES,
        },
    ),
    SplunkContainer(
        "10.6",
        known_failures={
            "splunk_macro_unknown": _MACRO_UNKNOWN,
            "splunk_failure_codes": _FAILURE_CODES,
            "wrong_credentials": _FAILURE_CODES,
            "splunk_backtest_macro": _BACKTEST_MACRO_405,
        },
    ),
]
