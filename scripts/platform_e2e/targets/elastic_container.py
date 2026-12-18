"""Elastic Security (Kibana's detection engine) in the real containers of ``containers/elastic``.

Four targets: the floor and the newest line (``elastic-8.19``, ``elastic-9.5``) on a Basic licence
over HTTP, and the same two lines on a trial licence over HTTPS (``elastic-8.19-trial``,
``elastic-9.5-trial``: machine learning rules, alert suppression that acts, and the TLS settings).
The lifecycle's rules are Kibana KQL query rules in the space ``e2e`` that ``start.sh`` creates (a
second space, ``e2e-preview``, is the preview tenant of ``elastic_two_tenants``); the tenant is read
and changed through Kibana's detection engine API as the container's superuser
(``vendor/elastic.py``), never through the API key ``opentide`` deploys with. The Elastic-specific
steps (``_elastic_steps.py``, ``_elastic_more.py``) cover every rule type, tampers per field,
backtest counts, queries, two tenants, extraction, weak keys, type changes, a Kibana that stops,
TLS and what a trial licence adds.

``opentide`` names a rule on Kibana by its ``metadata.uuid`` (the Kibana ``rule_id``), so a read is
by ``rule_id``; the *name* is what the lifecycle's cleanup and counts go by.
"""

from __future__ import annotations

import contextlib
import dataclasses
from collections.abc import Iterator, Mapping
from typing import Any, ClassVar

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
    UNCHANGED,
    AttachContext,
    ExtraStep,
    Observed,
    RuleSpec,
    Session,
    Target,
)
from vendor import elastic

from targets import _containers
from targets import _elastic_more as _more
from targets import _elastic_steps as _steps

PRODUCT = _containers.Product(
    directory="elastic",
    repository="elasticsearch/elasticsearch",
    version_variable="E2E_ELASTIC_VERSION",
    required=("E2E_ELASTIC_KIBANA_URL", "E2E_ELASTIC_ES_URL", "E2E_ELASTIC_API_KEY"),
    port_variables=("E2E_ELASTIC_ES_PORT", "E2E_ELASTIC_KIBANA_PORT"),
)

#: The trial targets: a trial licence and HTTPS with a CA of the run's own.
TRIAL_PRODUCT = dataclasses.replace(
    PRODUCT, start_environment={"ELASTIC_TRIAL": "1", "E2E_ELASTIC_TLS": "1"}
)

#: Kibana's severities; the rule model's ``Informational`` has none.
SEVERITIES = ["High", "Medium", "Low", "Critical"]


def _issue(number: int) -> str:
    """The tracking issue's URL, as a known failure's reason starts."""
    return f"https://github.com/opentidehq/opentide/issues/{number}: "


class ElasticSession(Session):
    """One Kibana space on a container."""

    proxy_skips = {  # noqa: RUF012 -- a class-level constant, read only
        "query": _issue(4025) + "`query` through the proxy "
        'fails with "unexpected transfer-encoding parsed"'
    }

    platform = "elastic"
    tenant = "lab"
    capabilities: frozenset[str] = frozenset(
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
            UNCHANGED,
            TAMPER_DELETE,
            RECREATES_LOST,
        }
    )
    #: Kibana's rules are written without a read: the plan says `upsert`, the result row says what
    #: Kibana did.
    actions: ClassVar[Mapping[str, str]] = {
        "plan_create": "upsert",
        "plan_update": "upsert",
        "create": "create",
        "update": "update",
    }
    query_for_test = (
        'FROM logs-* | WHERE process.name == "powershell.exe" | KEEP @timestamp, process.name'
    )

    def __init__(self, exports: dict[str, str], version: str) -> None:
        self.exports = exports
        self.version = version
        self.env = {"E2E_ELASTIC_API_KEY": exports["E2E_ELASTIC_API_KEY"]}
        extra = (
            {_more.BASIC}
            if exports.get("E2E_ELASTIC_LICENCE", "basic") == "basic"
            else {_more.TRIAL}
        )
        if exports.get("E2E_ELASTIC_TLS") == "1" and exports.get("E2E_ELASTIC_CA"):
            # ssl = true, the CA of the run named by one of the variables opentide reads (the
            # others are for the tls step, and SSL_CERT_FILE is the proxy step's).
            self.env["REQUESTS_CA_BUNDLE"] = exports["E2E_ELASTIC_CA"]
            extra.add(_more.TLS)
        if exports.get("E2E_ELASTIC_KIBANA_CONTAINER"):
            extra.add(_more.RESTART)
        self.capabilities = self.capabilities | extra
        self.platform_toml = _steps.tenant_toml(exports)

    @property
    def credential_env(self) -> tuple[str, ...]:
        """The API key only: ``REQUESTS_CA_BUNDLE`` (HTTPS targets) is trust, not a credential."""
        return ("E2E_ELASTIC_API_KEY",)

    # -- rules ------------------------------------------------------------------------------

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=f'process.name: "powershell.exe" and user.name: "tool{index:04d}-r{revision}"',
            severity=SEVERITIES[revision % len(SEVERITIES)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        kind = rule.extra.get("type", "query")
        shape = {
            "query": "    type: query\n    language: kuery\n    index:\n      - logs-*\n",
            "eql": "    type: eql\n    index:\n      - logs-*\n",
            "esql": "    type: esql\n",
        }[kind]
        return (
            f"name: {rule.name}\nmetadata:\n  uuid: {rule.uuid}\n  schema: rule::1.1\n"
            f"  version: {rule.revision + 1}\n"
            "  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n"
            f"description: Platform lifecycle rule {rule.index}.\n"
            f"response:\n  alert_severity: {rule.severity}\n"
            "configurations:\n  elastic:\n"
            f"    status: {rule.status}\n{shape}"
            f"    query: |\n      {rule.query}\n"
            "    scheduling:\n      interval: 5m\n      lookback: 1h\n"
        )

    # -- the tenant, through Kibana ----------------------------------------------------------

    def read(self, rule: RuleSpec) -> Observed:
        found = elastic.get_rule(self.exports, rule.uuid)
        if found is None:
            return Observed(present=False)
        others = [r for r in elastic.list_rules(self.exports, rule.name) if r["name"] == rule.name]
        return Observed(
            present=True,
            enabled=found["enabled"],
            query=found["query"],
            name=found["name"],
            severity=found["severity"],
            vendor_id=found["vendor_id"],
            raw=others or found["raw"],
        )

    def count(self, prefix: str) -> int:
        """The run's rules in every space the run uses."""
        return sum(
            1
            for space in elastic.spaces(self.exports)
            for r in elastic.list_rules(self.exports, prefix, space)
        )

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        if mode == "delete":
            elastic.delete_rule(self.exports, rule.uuid)
        else:
            elastic.tamper(self.exports, rule.uuid, "query")

    def cleanup(self, prefix: str) -> None:
        # A step that stopped Kibana and failed leaves it starting: wait for it.
        elastic.wait_kibana(self.exports, 300)
        for space in elastic.spaces(self.exports):
            for found in elastic.list_rules(self.exports, prefix, space):
                elastic.delete_rule(self.exports, found["rule_id"], space)
        _more.remove_fixtures(self.exports, prefix)

    #: A query Kibana's own parser refuses (an unclosed parenthesis).
    bad_query = 'process.name: ("powershell.exe" and'

    def extra_steps(self) -> list[ExtraStep]:
        return [
            ExtraStep("elastic_rule_types", _steps.rule_types),
            ExtraStep("elastic_indicator_default_path", _steps.indicator_default_path),
            ExtraStep("elastic_tamper_fields", _steps.tamper_fields),
            ExtraStep("elastic_alert_counts", _steps.alert_counts),
            ExtraStep("elastic_query_languages", _steps.query_languages),
            ExtraStep("elastic_live_validation", _steps.live_validation),
            ExtraStep("elastic_live_bad_lucene", _steps.live_bad_lucene),
            ExtraStep("elastic_offline_queries", _steps.offline_queries),
            ExtraStep("elastic_two_tenants", _steps.two_tenants),
            ExtraStep("elastic_extract_round_trip", _steps.extract_round_trip),
            ExtraStep("elastic_weak_keys", _steps.weak_keys),
            ExtraStep("elastic_update_semantics", _more.update_semantics),
            ExtraStep("elastic_type_change", _more.type_change),
            ExtraStep("elastic_ml_refused", _more.ml_refused, capability=_more.BASIC),
            ExtraStep("elastic_machine_learning", _more.machine_learning, capability=_more.TRIAL),
            ExtraStep(
                "elastic_suppression_applied", _more.suppression_applied, capability=_more.TRIAL
            ),
            ExtraStep("elastic_tls", _more.tls, capability=_more.TLS),
            ExtraStep("elastic_kibana_restart", _more.kibana_restart, capability=_more.RESTART),
            ExtraStep(
                "live_rejects_bad_query",
                _containers.live_rejects_bad_query,
                capability=LIVE_VALIDATE,
            ),
            ExtraStep("elastic_cases_removed", _more.cases_removed),
            ExtraStep("elastic_fixtures_removed", _more.fixtures_removed),
        ]

    def notes(self) -> dict[str, Any]:
        return {
            "elastic_version": self.exports.get("E2E_ELASTIC_VERSION"),
            "licence": self.exports.get("E2E_ELASTIC_LICENCE"),
            "space": self.exports.get("E2E_ELASTIC_SPACE"),
            "kibana": self.exports.get("E2E_ELASTIC_KIBANA_URL"),
        }


class ElasticContainer(Target):
    """Elastic Security of one line (``8.19``, ``9.5``) in containers."""

    groups = ("containers", "elastic")

    def __init__(self, minor: str, *, trial: bool = False) -> None:
        self.minor = minor
        self.trial = trial
        self.product = TRIAL_PRODUCT if trial else PRODUCT
        self.name = f"elastic-{minor}" + ("-trial" if trial else "")
        self.description = f"Elastic Security {minor}.x: Elasticsearch and Kibana in containers" + (
            ", trial licence, HTTPS" if trial else ""
        )
        self.known_failures = known_failures_of(minor, trial)

    def job_entry(self) -> dict[str, str]:
        return _containers.job_entry(self.name, self.product, self.minor)

    def prerequisites(self) -> str | None:
        return _containers.prerequisites(self.product, self.minor)

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[ElasticSession]:
        with _containers.container(context, self.product, self.minor) as exports:
            if self.trial and exports.get("E2E_ELASTIC_LICENCE") != "trial":
                raise RuntimeError(
                    f"{self.name} needs a trial licence (ELASTIC_TRIAL=1), the container has "
                    f"{exports.get('E2E_ELASTIC_LICENCE')!r}"
                )
            yield ElasticSession(exports, self.minor)


def known_failures_of(minor: str, trial: bool) -> dict[str, str]:
    """The steps that fail today for a defect of the product (see each reason)."""
    found = {
        "elastic_indicator_default_path": (
            _issue(4010) + "an indicator match rule "
            "without threat.indicator_path is held by Kibana "
            "with threat_indicator_path 'threat.indicator': drift reports it added and every "
            "redeploy is an update"
        ),
        "elastic_live_bad_lucene": (
            _issue(4011) + "validate query --live "
            "accepts a Lucene query Elasticsearch refuses "
            "(process.name:( ): Kibana's rule preview raises no error for it"
        ),
    }
    found["concurrent_same"] = (
        _issue(4023) + "two concurrent deploys of the same new rules both create them"
    )
    if trial:
        found["elastic_machine_learning"] = (
            _issue(4012) + "Kibana answers "
            "machine_learning_job_id as a list, opentide plans a "
            "string: drift reports the job id changed after a clean deploy and a redeploy is an "
            "update"
        )
    return found


TARGETS = [
    ElasticContainer("8.19"),
    ElasticContainer("9.5"),
    ElasticContainer("8.19", trial=True),
    ElasticContainer("9.5", trial=True),
]
