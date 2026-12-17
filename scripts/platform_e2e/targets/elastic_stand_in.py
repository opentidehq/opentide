"""Elastic Security against ``tests/cassettes/elastic/tenant.py`` (the Kibana detection engine API).

Kibana and Elasticsearch are the one stand-in (both URLs point at the recorder; the space is
``soc``, the stand-in's own). Rules are read and changed through
``/s/soc/api/detection_engine/rules``
with the API key; the three rules the stand-in is seeded with are left alone (the run only counts
and
deletes what carries its prefix).

Elastic keeps no vendor id in deployment state: the deploy names a rule by its ``rule_id``, which is
the rule's ``metadata.uuid`` (the target's step ``elastic_rule_id`` asserts it, and that Kibana's
own
``id`` differs). So ``--prune`` finds a deleted file only from the diff (``elastic_prune_from_diff``
replaces the shared ``prune`` step).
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

from ._stand_ins import (
    SEVERITIES,
    StandInSession,
    Tenant,
    action_alias,
    prune_from_diff,
    render_rule,
    start_tenant,
)

GROUPS = {"stand-ins"}

API_KEY = "elastic-e2e-key"
SPACE = "soc"
RULES = f"/s/{SPACE}/api/detection_engine/rules"


class ElasticSession(StandInSession):
    """An Elastic Security space: the stand-in, read through Kibana's detection engine API."""

    platform = "elastic"
    capabilities = StandInSession.capabilities | {
        LIVE_VALIDATE,
        QUERY,
        BACKTEST,
        DRIFT,
        DRIFT_FIX,
        DISABLE,
        DELETE,
        UNCHANGED,
        RECREATES_LOST,
        TAMPER_DELETE,
    }
    # Elasticsearch's `_query`, `_search`, `_eql/search`, `_field_caps` and the rule preview are
    # POSTs
    # that read.
    read_posts = (r"/_query", r"/_search", r"/_eql/", r"/preview", r"/_field_caps")
    query_for_test = "FROM logs-* | LIMIT 10"

    def __init__(self, tenant: Tenant) -> None:
        super().__init__(tenant)
        self.env = {"ELASTIC_E2E_API_KEY": API_KEY, **tenant.proxy_env}
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "Elastic stand-in"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nurl = "{tenant.url}"\nelasticsearch_url = "{tenant.url}"\n'
            f'space = "{SPACE}"\napi_key = "$ELASTIC_E2E_API_KEY"\nssl = false\n'
        )

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=f'process.name : "tool{index:04d}r{revision}.exe"',
            severity=SEVERITIES[revision % len(SEVERITIES)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        query = rule.query.replace("\\", "\\\\").replace('"', '\\"')
        block = (
            "  elastic:\n    enabled: true\n    schema: platform::elastic::1.0\n"
            f"    status: {rule.status}\n    type: query\n    language: kuery\n"
            f'    query: "{query}"\n    index:\n    - logs-*\n'
            "    severity:\n"
            f"      default: {rule.severity}\n"
        )
        return render_rule(rule, block)

    def _rules(self) -> list[dict[str, Any]]:
        return list(self.state()["rules"])

    def _named(self, name: str) -> list[dict[str, Any]]:
        return [r for r in self._rules() if r.get("name") == name]

    def read(self, rule: RuleSpec) -> Observed:
        found = self._named(rule.name)
        if not found:
            return Observed(present=False)
        held = found[0]
        return Observed(
            present=True,
            enabled=bool(held.get("enabled")),
            query=held.get("query"),
            name=held.get("name"),
            severity=held.get("severity"),
            vendor_id=str(held.get("id")),
            raw=found,
        )

    def count(self, prefix: str) -> int:
        return sum(1 for r in self._rules() if str(r.get("name", "")).startswith(prefix))

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        found = self._named(rule.name)
        if not found:
            raise RuntimeError(f"cannot tamper with {rule.name}: not on the tenant")
        if mode == "delete":
            self.out_of_band(rule_id=found[0]["rule_id"], delete=True)
            return
        self.out_of_band(rule_id=found[0]["rule_id"], merge={"query": 'process.name : "tampered"'})

    def cleanup(self, prefix: str) -> None:
        for held in self._rules():
            if str(held.get("name", "")).startswith(prefix):
                self.out_of_band(rule_id=held["rule_id"], delete=True)

    def extra_steps(self) -> list[ExtraStep]:
        return [
            ExtraStep("elastic_rule_id", rule_id_is_the_uuid),
            ExtraStep("elastic_prune_from_diff", prune_from_diff("elastic", 960)),
        ]


def rule_id_is_the_uuid(run: Any) -> None:
    """Kibana's ``rule_id`` is the rule's ``metadata.uuid``; its own ``id`` is another thing."""
    session: ElasticSession = run.session
    for rule in run.rules:
        if rule.status == "REMOVED":
            continue
        found = session._named(rule.name)
        if not found:
            continue
        held = found[0]
        run.expect(
            held.get("rule_id") == rule.uuid,
            f"{rule.name}: Kibana's rule_id is the rule's uuid",
            rule_id=held.get("rule_id"),
            uuid=rule.uuid,
        )
        run.expect(
            held.get("id") != rule.uuid,
            f"{rule.name}: Kibana's own id is another",
            id=held.get("id"),
        )
        # And the detection engine finds it by that rule_id, as opentide does.
        status, body = session.stand_in.http(
            "GET",
            f"{RULES}?rule_id={rule.uuid}",
            headers={"Authorization": f"ApiKey {API_KEY}"},
        )
        run.expect(
            status == 200 and isinstance(body, dict) and body.get("name") == rule.name,
            f"{rule.name}: GET ?rule_id=<uuid> finds it",
            status=status,
        )
        break


class ElasticStandIn(Target):
    """The Elastic stand-in."""

    name = "elastic-stand-in"
    description = "Elastic Security: tests/cassettes/elastic/tenant.py, through url"

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[Session]:
        with (
            start_tenant(context, "elastic", {"ELASTIC_API_KEY": API_KEY}) as tenant,
            # A rule is written by its rule_id, created when Kibana has none: a plan says `upsert`.
            action_alias(
                context,
                "upsert",
                "elastic",
                lambda session: {r.get("name") for r in session._rules()},
            ),
        ):
            yield ElasticSession(tenant)


TARGETS = [ElasticStandIn()]
