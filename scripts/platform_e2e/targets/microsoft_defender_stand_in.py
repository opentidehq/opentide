"""Microsoft Defender against ``tests/cassettes/defender/tenant.py`` (Entra ID and Graph beta).

The two Microsoft hosts are fixed, so the run goes through ``cargo xtask route-proxy``:
``login.microsoftonline.com`` (the token) and ``graph.microsoft.com`` (custom detection rules,
``/beta/security/rules/detectionRules``, and the hunting API) go to the stand-in, behind the
recorder.
The rule is held under the client-provided id ``opentide-<uuid>``; the stand-in also holds the
rules its
recorded scenarios use (``d2``..``d8``), which the run leaves alone (it counts and deletes only its
prefix).

Defender keeps no vendor id in deployment state and creates with ``POST`` but updates with
``PATCH``, so
a plan says ``upsert`` (``action_alias`` reads it as create or update); ``--prune`` finds a deleted
file only from
the diff (``defender_prune_from_diff`` replaces the shared ``prune`` step).

The target's own step, ``defender_read_before_write``: opentide ``GET``s a rule before it
``PATCH``es it,
sends no write for a rule that is already as the file says (``UNCHANGED``) and, for a rule the
tenant
lost, creates it again with ``POST`` (the read answered 404).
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

HOSTS = ["login.microsoftonline.com", "graph.microsoft.com"]
SECRET = "defender-e2e-secret"
RULES = "/beta/security/rules/detectionRules"
SEVERITY = {"High": "high", "Medium": "medium", "Low": "low", "Critical": "high"}


class DefenderSession(StandInSession):
    """A Defender tenant: the stand-in, read through its state."""

    platform = "microsoft_defender"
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
    # The hunting API and Entra's token request are POSTs that read.
    read_posts = (r"/runHuntingQuery", r"/oauth2/")
    query_for_test = "DeviceProcessEvents | take 5"

    def __init__(self, tenant: Tenant) -> None:
        super().__init__(tenant)
        self.env = {"DEFENDER_E2E_SECRET": SECRET, **tenant.proxy_env}
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "Defender stand-in"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            '[tenants.setup]\ntenant_id = "contoso-tenant-id"\n'
            'client_id = "00000000-0000-4000-8000-0000000000e5"\n'
            'client_secret = "$DEFENDER_E2E_SECRET"\n'
        )

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=(
                f'DeviceProcessEvents | where FileName =~ "tool{index:04d}r{revision}.exe" '
                "| project Timestamp, ReportId, DeviceId, DeviceName"
            ),
            severity=SEVERITIES[revision % len(SEVERITIES)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        block = (
            "  microsoft_defender:\n    enabled: true\n"
            "    schema: platform::microsoft_defender::1.0\n"
            f"    status: {rule.status}\n"
            f"    query: |\n      {rule.query}\n"
            "    schedule:\n      frequency: 1H\n"
            f"    alert:\n      title: {rule.name}\n      severity: {rule.severity}\n"
            "    entities:\n      hosts:\n        - device_id: DeviceId\n"
        )
        return render_rule(rule, block)

    # -- the tenant ---------------------------------------------------------------------------

    def _rules(self) -> dict[str, dict[str, Any]]:
        return dict(self.state()["rules"])

    def _id(self, rule: RuleSpec) -> str:
        return f"opentide-{rule.uuid}"

    @staticmethod
    def _title(held: dict[str, Any]) -> str:
        return str(held.get("displayName") or "")

    def read(self, rule: RuleSpec) -> Observed:
        held = self._rules().get(self._id(rule))
        if held is None:
            return Observed(present=False)
        template = (held.get("detectionAction") or {}).get("alertTemplate") or {}
        return Observed(
            present=True,
            enabled=held.get("status") == "enabled" or held.get("isEnabled") is True,
            query=(held.get("queryCondition") or {}).get("queryText"),
            name=self._title(held),
            severity=template.get("severity"),
            vendor_id=self._id(rule),
            raw=held,
        )

    def count(self, prefix: str) -> int:
        return sum(1 for held in self._rules().values() if self._title(held).startswith(prefix))

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        if self._id(rule) not in self._rules():
            raise RuntimeError(f"cannot tamper with {rule.name}: not on the tenant")
        if mode == "delete":
            self.out_of_band(id=self._id(rule), delete=True)
            return
        self.out_of_band(
            id=self._id(rule),
            merge={"queryCondition": {"queryText": "DeviceProcessEvents | take 1"}},
        )

    def cleanup(self, prefix: str) -> None:
        for remote, held in self._rules().items():
            if self._title(held).startswith(prefix):
                self.out_of_band(id=remote, delete=True)

    def extra_steps(self) -> list[ExtraStep]:
        return [
            ExtraStep("defender_read_before_write", read_before_write),
            ExtraStep("defender_prune_from_diff", prune_from_diff("defender", 970)),
        ]


def _calls(session: DefenderSession, mark: int, remote: str) -> list[tuple[str, int]]:
    """The ``(method, status)`` of the requests about one rule the recorder saw since *mark*."""
    return [
        (s.method, s.status)
        for s in session.recorder.since(mark)
        if s.path.split("?")[0].endswith(f"{RULES}/{remote}")
        or (s.method == "POST" and s.path.split("?")[0].endswith(RULES) and remote in s.body)
    ]


def read_before_write(run: Any) -> None:
    """A rule is read (``GET``) before it is changed; an unchanged one is not written."""
    session: DefenderSession = run.session
    (rule,) = run.new_rules(1, 930)
    remote = session._id(rule)
    run.write_rules([rule])
    run.workspace.commit("e2e: a rule for the reads")

    mark = session.recorder.mark()
    created = run.deploy("--all")
    run.expect(created.exit_code == 0, "the create exits 0", exit_code=created.exit_code)
    calls = _calls(session, mark, remote)
    run.expect(
        calls[:1] == [("GET", 404)] and ("POST", 201) in calls,
        "the rule is read (404), then created with POST",
        calls=calls,
    )
    run.workspace.commit("e2e: deployment state")

    mark = session.recorder.mark()
    again = run.deploy("--all")
    run.expect(again.exit_code == 0, "a redeploy exits 0", exit_code=again.exit_code)
    calls = _calls(session, mark, remote)
    run.expect(
        calls == [("GET", 200)],
        "an unchanged rule is read and nothing is written",
        calls=calls,
    )

    changed = session.updated(rule)
    run.write_rules([changed])
    run.workspace.commit("e2e: change the rule")
    mark = session.recorder.mark()
    update = run.deploy()
    run.expect(update.exit_code == 0, "the update exits 0", exit_code=update.exit_code)
    calls = _calls(session, mark, remote)
    run.expect(
        calls[:1] == [("GET", 200)] and ("PATCH", 200) in calls,
        "a changed rule is read, then replaced with PATCH",
        calls=calls,
    )
    run.workspace.commit("e2e: deployment state")

    # The rule is deleted on the tenant: the read finds it gone and the deploy creates it again.
    session.tamper(changed, "delete")
    again = session.updated(changed)
    run.write_rules([again])
    run.workspace.commit("e2e: change the rule again")
    mark = session.recorder.mark()
    lost = run.deploy()
    run.expect(lost.exit_code == 0, "the update of a lost rule exits 0", exit_code=lost.exit_code)
    calls = _calls(session, mark, remote)
    run.expect(
        calls[:1] == [("GET", 404)] and ("POST", 201) in calls,
        "a lost rule is read (404) and created again",
        calls=calls,
    )
    run.workspace.commit("e2e: deployment state")


class DefenderStandIn(Target):
    """The Defender stand-in."""

    name = "microsoft_defender-stand-in"
    description = "Microsoft Defender: tests/cassettes/defender/tenant.py, through the route proxy"

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[Session]:
        with (
            start_tenant(
                context, "defender", {"DEFENDER_CLIENT_SECRET": SECRET}, hosts=HOSTS
            ) as tenant,
            # A plan says `upsert` (a rule is read, then created or replaced): read as create or
            # update.
            action_alias(
                context,
                "upsert",
                "microsoft_defender",
                lambda session: {session._title(h) for h in session._rules().values()},
            ),
        ):
            yield DefenderSession(tenant)


TARGETS = [DefenderStandIn()]
