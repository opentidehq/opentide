"""Elastic Security (Kibana's detection engine) in the real containers of ``containers/elastic``.

Two targets, the floor and the newest line: ``elastic-8.19`` and ``elastic-9.5``. Rules are Kibana
KQL query rules in the space ``e2e`` that ``start.sh`` creates; the tenant is read and changed
through Kibana's detection engine API as the container's superuser (``vendor/elastic.py``), never
through the API key ``opentide`` deploys with.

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

PRODUCT = _containers.Product(
    directory="elastic",
    repository="elasticsearch/elasticsearch",
    version_variable="E2E_ELASTIC_VERSION",
    required=("E2E_ELASTIC_KIBANA_URL", "E2E_ELASTIC_ES_URL", "E2E_ELASTIC_API_KEY"),
    port_variables=("E2E_ELASTIC_ES_PORT", "E2E_ELASTIC_KIBANA_PORT"),
)

#: Kibana's severities; the rule model's ``Informational`` has none.
SEVERITIES = ["High", "Medium", "Low", "Critical"]


class ElasticSession(Session):
    """One Kibana space on a container."""

    platform = "elastic"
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
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "Elastic Security"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            "[tenants.setup]\nssl = false\n"
            f'url = "{exports["E2E_ELASTIC_KIBANA_URL"]}"\n'
            f'elasticsearch_url = "{exports["E2E_ELASTIC_ES_URL"]}"\n'
            'api_key = "$E2E_ELASTIC_API_KEY"\n'
            f'space = "{exports.get("E2E_ELASTIC_SPACE", "e2e")}"\n'
            'index = ["logs-*"]\n'
        )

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
        return sum(
            1 for r in elastic.list_rules(self.exports) if (r["name"] or "").startswith(prefix)
        )

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        if mode == "delete":
            elastic.delete_rule(self.exports, rule.uuid)
        else:
            elastic.tamper(self.exports, rule.uuid, "query")

    def cleanup(self, prefix: str) -> None:
        for found in elastic.list_rules(self.exports):
            if (found["name"] or "").startswith(prefix):
                elastic.delete_rule(self.exports, found["rule_id"])

    #: A query Kibana's own parser refuses (an unclosed parenthesis).
    bad_query = 'process.name: ("powershell.exe" and'

    def extra_steps(self) -> list[ExtraStep]:
        return [
            ExtraStep("elastic_rule_types", rule_types),
            ExtraStep(
                "live_rejects_bad_query",
                _containers.live_rejects_bad_query,
                capability=LIVE_VALIDATE,
            ),
        ]

    def notes(self) -> dict[str, Any]:
        return {
            "elastic_version": self.exports.get("E2E_ELASTIC_VERSION"),
            "licence": self.exports.get("E2E_ELASTIC_LICENCE"),
            "space": self.exports.get("E2E_ELASTIC_SPACE"),
            "kibana": self.exports.get("E2E_ELASTIC_KIBANA_URL"),
        }


#: ES|QL and EQL rules (the lifecycle's own are Kibana KQL): their query and type.
TYPED = (
    ("esql", 'FROM logs-* METADATA _id, _version, _index | WHERE process.name == "cmd.exe"'),
    ("eql", 'process where process.name == "cmd.exe"'),
)


def rule_types(run: Any) -> None:
    """An ES|QL and an EQL rule are created as their type, in sync, then deleted."""
    session = run.session
    rules = [
        dataclasses.replace(
            session.make_rule(run.prefix, 6000 + number), query=query, extra={"type": kind}
        )
        for number, (kind, query) in enumerate(TYPED)
    ]
    run.write_rules(rules)
    run.workspace.commit("e2e: an ES|QL and an EQL rule")
    command = run.deploy()
    run.expect(command.exit_code == 0, "deploy exits 0", exit_code=command.exit_code)
    rows = run.results_by_uuid(command)
    for rule in rules:
        kind = rule.extra["type"]
        row = rows.get(rule.uuid, {})
        run.expect(
            row.get("status") == "deployed" and row.get("action") == "create",
            f"{kind}: created",
            row=row,
        )
        held = elastic.get_rule(session.exports, rule.uuid)
        run.expect(held is not None and held["type"] == kind, f"{kind}: Kibana holds it as {kind}")
        run.expect(
            held is not None and " ".join(held["query"].split()) == " ".join(rule.query.split()),
            f"{kind}: Kibana holds the query that was sent",
            seen=held and held["query"],
        )
    run.expect_in_sync(run.drift(), "after the ES|QL and EQL rules")
    gone = [r.with_status("REMOVED") for r in rules]
    run.write_rules(gone)
    run.workspace.commit("e2e: delete them")
    run.deploy()
    for rule in rules:
        run.expect(not session.read(rule).present, f"{rule.extra['type']}: deleted")


class ElasticContainer(Target):
    """Elastic Security of one line (``8.19``, ``9.5``) in containers."""

    groups = ("containers", "elastic")

    def __init__(self, minor: str) -> None:
        self.minor = minor
        self.name = f"elastic-{minor}"
        self.description = f"Elastic Security {minor}.x: Elasticsearch and Kibana in containers"

    def job_entry(self) -> dict[str, str]:
        return _containers.job_entry(self.name, PRODUCT, self.minor)

    def prerequisites(self) -> str | None:
        return _containers.prerequisites(PRODUCT, self.minor)

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[ElasticSession]:
        with _containers.container(context, PRODUCT, self.minor) as exports:
            yield ElasticSession(exports, self.minor)


TARGETS = [ElasticContainer("8.19"), ElasticContainer("9.5")]
