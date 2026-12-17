"""Datadog Cloud SIEM against ``tests/cassettes/datadog/tenant.py``.

The schema wants ``api_url`` to be ``https://`` (``opentide validate`` rejects an ``http://`` one),
so
the tenant names ``site = "datadoghq.com"`` and the route proxy sends ``api.datadoghq.com`` to the
stand-in (behind the recorder). Rules are read and changed through the Cloud SIEM API
(``/api/v2/security_monitoring/rules``)
with the two keys; the stand-in's ``/__stand-in/tamper`` is the console edit.

The target's own step, ``datadog_rule_versions``: Datadog numbers a rule's revisions and answers
``409``
to a ``PUT`` whose ``version`` is stale. opentide reads the rule, sends the ``version`` it read and
sends nothing for an unchanged rule, so a version moves exactly once per real change.
"""

from __future__ import annotations

import contextlib
from collections.abc import Iterator
from typing import Any

from harness import (
    DELETE,
    DISABLE,
    DRIFT,
    DRIFT_FIX,
    KEEPS_IDS,
    LIVE_VALIDATE,
    PRUNE,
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
    render_rule,
    start_tenant,
)

GROUPS = {"stand-ins"}

HOST = "api.datadoghq.com"
RULES = "/api/v2/security_monitoring/rules"
API_KEY, APP_KEY = "dd-api-key", "dd-app-key"
KEYS = {"DD-API-KEY": API_KEY, "DD-APPLICATION-KEY": APP_KEY, "Content-Type": "application/json"}


class DatadogSession(StandInSession):
    """A Datadog organisation: the stand-in, read through Cloud SIEM's own API."""

    platform = "datadog"
    capabilities = StandInSession.capabilities | {
        LIVE_VALIDATE,
        QUERY,
        DRIFT,
        DRIFT_FIX,
        DISABLE,
        DELETE,
        PRUNE,
        UNCHANGED,
        KEEPS_IDS,
        TAMPER_DELETE,
        RECREATES_LOST,
    }
    # BACKTEST is absent on purpose: the connector replays a rule through Datadog's historical jobs
    # (`/siem-historical-detections`, not modelled) or, paced at four queries a minute, over
    # windows of
    # three days or more; the lifecycle's one-day replay cannot run (STAND_INS.md, "Datadog").
    query_for_test = "source:cloudtrail"

    def __init__(self, tenant: Tenant) -> None:
        super().__init__(tenant)
        self.env = {"DD_E2E_API_KEY": API_KEY, "DD_E2E_APP_KEY": APP_KEY, **tenant.proxy_env}
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "Datadog stand-in"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            '[tenants.setup]\nsite = "datadoghq.com"\n'
            'api_key = "$DD_E2E_API_KEY"\napp_key = "$DD_E2E_APP_KEY"\n'
        )

    def api_headers(self) -> dict[str, str]:
        """The headers of a read through Cloud SIEM's own API (real keys in a subclass)."""
        return dict(KEYS)

    # -- rules ----------------------------------------------------------------------------

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=f"source:cloudtrail @evt.name:Tool{index:04d}r{revision}",
            severity=SEVERITIES[revision % len(SEVERITIES)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        block = (
            "  datadog:\n    schema: platform::datadog::1.0\n"
            f"    status: {rule.status}\n"
            "    queries:\n"
            f"      - query: {rule.query}\n"
            "    cases:\n      - condition: a > 5\n"
        )
        return render_rule(rule, block)

    # -- the tenant ---------------------------------------------------------------------------

    def _rules(self) -> list[dict[str, Any]]:
        return [r for r in self.state()["rules"] if not r.get("isDeleted")]

    def _named(self, name: str) -> list[dict[str, Any]]:
        return [r for r in self._rules() if r.get("name") == name]

    def read(self, rule: RuleSpec) -> Observed:
        found = self._named(rule.name)
        if not found:
            return Observed(present=False)
        held = found[0]
        # Read through the Cloud SIEM API too (what a console user would see), not only the state.
        status, body = self.stand_in.http(
            "GET", f"{RULES}/{held['id']}", headers=self.api_headers()
        )
        if status == 200 and isinstance(body, dict):
            held = body
        queries = held.get("queries") or [{}]
        case = (held.get("cases") or [{}])[0]
        return Observed(
            present=True,
            enabled=bool(held.get("isEnabled")),
            query=queries[0].get("query"),
            name=held.get("name"),
            severity=case.get("status"),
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
            self.out_of_band(id=found[0]["id"], delete=True)
            return
        queries = [dict(q) for q in found[0]["queries"]]
        queries[0]["query"] = "source:cloudtrail @evt.name:Tampered"
        self.out_of_band(id=found[0]["id"], merge={"queries": queries})

    def cleanup(self, prefix: str) -> None:
        for held in self._rules():
            if str(held.get("name", "")).startswith(prefix):
                self.stand_in.http("DELETE", f"{RULES}/{held['id']}", headers=self.api_headers())

    def extra_steps(self) -> list[ExtraStep]:
        return [ExtraStep("datadog_rule_versions", rule_versions, capability=KEEPS_IDS)]


def rule_versions(run: Any) -> None:
    """A rule's ``version`` moves once per change; a stale one is a 409; a console edit counts."""
    session: DatadogSession = run.session
    (rule,) = run.new_rules(1, 920)
    run.write_rules([rule])
    run.workspace.commit("e2e: a rule for the versions")
    created = run.deploy("--all")
    run.expect(created.exit_code == 0, "the create exits 0", exit_code=created.exit_code)
    held = session._named(rule.name)
    run.require(len(held) == 1, "the rule is on the tenant once", held=len(held))
    first = held[0]["version"]
    rule_id = held[0]["id"]
    run.workspace.commit("e2e: deployment state")

    again = run.deploy("--all")
    run.expect(again.exit_code == 0, "a redeploy exits 0", exit_code=again.exit_code)
    run.expect(
        session._named(rule.name)[0]["version"] == first,
        "an unchanged redeploy leaves the version alone",
        version=session._named(rule.name)[0]["version"],
        was=first,
    )

    changed = session.updated(rule)
    run.write_rules([changed])
    run.workspace.commit("e2e: change the rule")
    update = run.deploy()
    run.expect(update.exit_code == 0, "the update exits 0", exit_code=update.exit_code)
    second = session._named(rule.name)[0]["version"]
    run.expect(second == first + 1, "an update moves the version once", was=first, now=second)

    # A PUT that carries the version the rule had before is Datadog's 409: nothing is written.
    status, body = session.stand_in.http(
        "PUT",
        f"{RULES}/{rule_id}",
        {"name": rule.name, "version": first},
        headers=session.api_headers(),
    )
    run.expect(status == 409, "a stale version is refused with 409", status=status, body=body)
    run.expect(
        session._named(rule.name)[0]["name"] == rule.name,
        "the refused update changed nothing",
    )

    # A console edit moves the version too; the fix reads the new one first, so it is not a 409.
    session.tamper(changed, "edit")
    edited = session._named(rule.name)[0]["version"]
    run.expect(edited == second + 1, "a console edit moves the version", was=second, now=edited)
    fix = run.run("drift", "fix", "--platform", session.platform, "--to", "tenant", "--yes")
    run.expect(
        fix.exit_code == 0,
        "drift fix after a console edit exits 0 (no 409)",
        exit_code=fix.exit_code,
        message=fix.get("message"),
    )
    final = session._named(rule.name)[0]["version"]
    run.expect(final == edited + 1, "the fix moves the version once", was=edited, now=final)
    run.workspace.commit("e2e: deployment state")

    # Leave the main rule set as the next steps expect it: this rule is removed from the tenant.
    run.workspace.remove_rule(changed)
    run.workspace.commit("e2e: drop the version rule")
    pruned = run.deploy("--all", "--prune")
    run.expect(pruned.exit_code == 0, "--prune exits 0", exit_code=pruned.exit_code)
    run.expect(not session.read(rule).present, "the rule is gone again")
    run.workspace.commit("e2e: deployment state")


class DatadogStandIn(Target):
    """The Datadog stand-in."""

    name = "datadog-stand-in"
    description = "Datadog Cloud SIEM: tests/cassettes/datadog/tenant.py, through the route proxy"

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[Session]:
        with start_tenant(
            context,
            "datadog",
            {"DD_STAND_IN_API_KEY": API_KEY, "DD_STAND_IN_APP_KEY": APP_KEY},
            hosts=[HOST],
        ) as tenant:
            yield DatadogSession(tenant)


TARGETS = [DatadogStandIn()]
