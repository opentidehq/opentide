"""Microsoft Sentinel against ``tests/cassettes/sentinel/tenant.py`` (Entra ID, ARM, Log Analytics).

The three Microsoft hosts are fixed, so the run goes through ``cargo xtask route-proxy``: Entra ID
(``login.microsoftonline.com``), Azure Resource Manager (``management.azure.com``) and Log Analytics
(``api.loganalytics.io``) all go to the stand-in, behind the recorder. A rule is an analytics rule
(``alertRules/<uuid>``) written with a ``PUT``.

Sentinel keeps no vendor id in deployment state and writes with the one ``PUT`` that creates or
replaces, so a plan says ``upsert`` (``action_alias`` reads it as create or update) and ``--prune``
finds
a deleted file only from the diff (``sentinel_prune_from_diff`` replaces the shared ``prune`` step).

The target's own step, ``sentinel_read_before_write``: before it writes or deletes a rule opentide
``GET``s it (opentide#3849), sends no ``PUT`` for a rule that is already as the file says it should
be (``UNCHANGED``), and does not send a ``DELETE`` for a rule the tenant no longer holds.
"""

from __future__ import annotations

import contextlib
import re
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

HOSTS = ["login.microsoftonline.com", "management.azure.com", "api.loganalytics.io"]
SECRET = "sentinel-e2e-secret"
ALERT_RULES = re.compile(r"/alertRules(?:/([^/?]+))?(?:\?|$)")


class SentinelSession(StandInSession):
    """A Sentinel workspace: the stand-in, read through its state."""

    platform = "sentinel"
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
    # Log Analytics queries are POSTs that read; Entra's token request is not a write of the tenant.
    read_posts = (r"/v1/workspaces/", r"/oauth2/", r"/discovery/")
    query_for_test = "SecurityEvent | take 5"

    def __init__(self, tenant: Tenant) -> None:
        super().__init__(tenant)
        self.env = {"SENTINEL_E2E_SECRET": SECRET, **tenant.proxy_env}
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "Sentinel stand-in"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            '[tenants.setup]\nresource_group = "e2e-rg"\nworkspace_name = "e2e-ws"\n'
            'workspace_id = "00000000-0000-4000-8000-0000000000e2"\n'
            'azure_tenant_id = "contoso-tenant-id"\n'
            'azure_subscription_id = "00000000-0000-4000-8000-0000000000e3"\n'
            'azure_client_id = "00000000-0000-4000-8000-0000000000e4"\n'
            'azure_client_secret = "$SENTINEL_E2E_SECRET"\n'
        )

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=(
                "SecurityEvent | where EventID == 4688 "
                f"and Process == 'tool{index:04d}r{revision}.exe' "
                "| project TimeGenerated, Computer, EventID"
            ),
            severity=SEVERITIES[revision % len(SEVERITIES)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        query = "\n".join("      " + line for line in rule.query.splitlines())
        block = (
            "  sentinel:\n    enabled: true\n    schema: platform::sentinel::1.0\n"
            f"    name: {rule.name}\n    status: {rule.status}\n"
            "    tenants:\n      - lab\n"
            "    scheduling:\n      frequency: 1h\n      lookback: 1h\n"
            "    trigger:\n      operator: GreaterThan\n      threshold: 0\n"
            f"    alert:\n      severity: {rule.severity}\n      create_incident: false\n"
            "    grouping:\n      event: SingleAlert\n      alert:\n        enabled: false\n"
            f"    query: |\n{query}\n"
        )
        return render_rule(rule, block)

    # -- the tenant ---------------------------------------------------------------------------

    def _rules(self) -> dict[str, dict[str, Any]]:
        return dict(self.state()["rules"])

    def _held(self, rule: RuleSpec) -> dict[str, Any] | None:
        rules = self._rules()
        if rule.uuid in rules:
            return rules[rule.uuid]
        for held in rules.values():
            if (held.get("properties") or {}).get("displayName") == rule.name:
                return held
        return None

    def read(self, rule: RuleSpec) -> Observed:
        held = self._held(rule)
        if held is None:
            return Observed(present=False)
        props = held.get("properties") or {}
        return Observed(
            present=True,
            enabled=bool(props.get("enabled")),
            query=props.get("query"),
            name=props.get("displayName"),
            severity=props.get("severity"),
            raw=held,
        )

    def count(self, prefix: str) -> int:
        return sum(
            1
            for held in self._rules().values()
            if str((held.get("properties") or {}).get("displayName", "")).startswith(prefix)
        )

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        held = self._held(rule)
        if held is None:
            raise RuntimeError(f"cannot tamper with {rule.name}: not on the tenant")
        if mode == "delete":
            self.out_of_band(name=held["name"], delete=True)
            return
        self.out_of_band(
            name=held["name"], merge={"properties": {"query": "SecurityEvent | take 1"}}
        )

    def cleanup(self, prefix: str) -> None:
        for name, held in self._rules().items():
            if str((held.get("properties") or {}).get("displayName", "")).startswith(prefix):
                self.out_of_band(name=name, delete=True)

    def extra_steps(self) -> list[ExtraStep]:
        return [
            ExtraStep("sentinel_read_before_write", read_before_write),
            ExtraStep("sentinel_prune_from_diff", prune_from_diff("sentinel", 970)),
        ]


def _rule_calls(session: SentinelSession, mark: int) -> list[Any]:
    """The alert rule requests the recorder saw since *mark*."""
    return [s for s in session.recorder.since(mark) if ALERT_RULES.search(s.path)]


def read_before_write(run: Any) -> None:
    """A rule is read (``GET``) before it is written; nothing is sent for an unchanged one."""
    session: SentinelSession = run.session
    (rule,) = run.new_rules(1, 930)
    run.write_rules([rule])
    run.workspace.commit("e2e: a rule for the reads")

    mark = session.recorder.mark()
    created = run.deploy("--all")
    run.expect(created.exit_code == 0, "the create exits 0", exit_code=created.exit_code)
    calls = [(s.method, s.path) for s in _rule_calls(session, mark) if rule.uuid in s.path]
    methods = [m for m, _ in calls]
    run.expect(
        "PUT" in methods and "GET" in methods and methods.index("GET") < methods.index("PUT"),
        "the rule is read before it is written",
        calls=calls,
    )
    run.workspace.commit("e2e: deployment state")

    mark = session.recorder.mark()
    again = run.deploy("--all")
    run.expect(again.exit_code == 0, "a redeploy exits 0", exit_code=again.exit_code)
    again_calls = [s.method for s in _rule_calls(session, mark) if rule.uuid in s.path]
    run.expect(
        "PUT" not in again_calls and "DELETE" not in again_calls,
        "an unchanged rule is read and nothing is written",
        calls=again_calls,
    )

    # The rule is deleted from the console; deleting it through opentide reads first and finds it
    # gone,
    # so no DELETE goes out for a rule the tenant does not hold.
    session.tamper(rule, "delete")
    changed = session.updated(rule)
    run.write_rules([changed])
    run.workspace.commit("e2e: change the rule")
    mark = session.recorder.mark()
    update = run.deploy()
    run.expect(
        update.exit_code == 0, "the update of a lost rule exits 0", exit_code=update.exit_code
    )
    lost = [(s.method, s.status) for s in _rule_calls(session, mark) if rule.uuid in s.path]
    run.expect(
        lost[:1] == [("GET", 404)],
        "the read finds the rule gone (404)",
        calls=lost,
    )
    run.expect(session.read(changed).present, "and the rule is written again")
    run.workspace.commit("e2e: deployment state")


class SentinelStandIn(Target):
    """The Sentinel stand-in."""

    name = "sentinel-stand-in"
    description = "Microsoft Sentinel: tests/cassettes/sentinel/tenant.py, through the route proxy"

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[Session]:
        with (
            start_tenant(
                context, "sentinel", {"AZURE_CLIENT_SECRET": SECRET}, hosts=HOSTS
            ) as tenant,
            action_alias(
                context,
                "upsert",
                "sentinel",
                lambda session: {
                    (held.get("properties") or {}).get("displayName")
                    for held in session._rules().values()
                },
            ),
        ):
            yield SentinelSession(tenant)


TARGETS = [SentinelStandIn()]
