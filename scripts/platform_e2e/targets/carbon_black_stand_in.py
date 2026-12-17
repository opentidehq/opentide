"""Carbon Black Cloud against ``tests/cassettes/carbon_black/tenant.py``.

The tenant's ``url`` is the recorder's. A rule is one watchlist *report* (titled with the rule's
name, one IOC holding the query) in the watchlist ``opentide``; the report is the rule, so a rule
that is disabled or removed has its report deleted from the tenant:

* ``disable``: absent on purpose. The shared step expects a disabled rule to stay on the tenant;
  Carbon Black has no state of its own, so ``carbon_black_retire`` (the target's step) asserts that a
  ``DISABLED`` rule's report leaves the watchlist and the tenant.
* ``prune``: absent on purpose. ``deploy --prune`` cannot retire a rule whose file is gone (it has
  no title to find the report by): the row is ``skipped`` and the report stays. ``carbon_black_prune``
  asserts that current behaviour (docs/cli/deploy.md, "Carbon Black Cloud reports"); the day it
  retires the report this step fails and says so.

Pacing: the connector rewrites the watchlist for every rule, so 51 rules take about 90 s.
"""

from __future__ import annotations

import contextlib
from collections.abc import Iterator
from typing import Any

from harness import (
    BACKTEST,
    DELETE,
    DRIFT,
    DRIFT_FIX,
    LIVE_VALIDATE,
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

from ._stand_ins import (
    SEVERITIES,
    StandInSession,
    Tenant,
    action_alias,
    render_rule,
    start_tenant,
)

GROUPS = {"stand-ins"}

ORG = "ORGKEY01"
TOKEN = "cbc-e2e-token"
WATCHLIST = "opentide"
REPORTS = f"/threathunter/watchlistmgr/v3/orgs/{ORG}/reports"


class CarbonBlackSession(StandInSession):
    """A Carbon Black Cloud org: the stand-in, read through its state."""

    platform = "carbon_black_cloud"
    capabilities = StandInSession.capabilities | {
        LIVE_VALIDATE,
        QUERY,
        BACKTEST,
        DRIFT,
        DRIFT_FIX,
        DELETE,
        RECREATES_LOST,
        TAMPER_DELETE,
    }
    # The search validation and the search jobs are POSTs that read.
    read_posts = (r"/processes/",)
    query_for_test = "process_name:cmd.exe"

    def __init__(self, tenant: Tenant) -> None:
        super().__init__(tenant)
        self.env = {"CBC_E2E_TOKEN": TOKEN, **tenant.proxy_env}
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "Carbon Black Cloud stand-in"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nurl = "{tenant.url}"\norg_key = "{ORG}"\n'
            f'token = "$CBC_E2E_TOKEN"\nwatchlist = "{WATCHLIST}"\n'
        )

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=f"process_name:tool{index:04d}r{revision}.exe",
            severity=SEVERITIES[revision % len(SEVERITIES)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        block = (
            "  carbon_black_cloud:\n    enabled: true\n"
            f"    name: {rule.name}\n    status: {rule.status}\n"
            f"    query: {rule.query}\n"
        )
        return render_rule(rule, block)

    # -- the tenant -------------------------------------------------------------------------

    def _reports(self) -> list[dict[str, Any]]:
        return list(self.state()["reports"].values())

    def _named(self, title: str) -> list[dict[str, Any]]:
        return [r for r in self._reports() if r.get("title") == title]

    def _watchlisted(self, report_id: str) -> bool:
        return any(
            report_id in wl.get("report_ids", []) for wl in self.state()["watchlists"].values()
        )

    def read(self, rule: RuleSpec) -> Observed:
        found = self._named(rule.name)
        if not found:
            return Observed(present=False)
        held = found[0]
        iocs = held.get("iocs_v2") or [{}]
        values = iocs[0].get("values") or [None]
        return Observed(
            present=True,
            # A report no watchlist holds does not run.
            enabled=self._watchlisted(str(held["id"])),
            query=values[0],
            name=held.get("title"),
            vendor_id=str(held.get("id")),
            raw=found,
        )

    def count(self, prefix: str) -> int:
        return sum(1 for r in self._reports() if str(r.get("title", "")).startswith(prefix))

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        found = self._named(rule.name)
        if not found:
            raise RuntimeError(f"cannot tamper with {rule.name}: not on the tenant")
        if mode == "delete":
            self.out_of_band(id=found[0]["id"], delete=True)
            return
        iocs = [dict(i) for i in found[0]["iocs_v2"]]
        iocs[0]["values"] = ["process_name:tampered.exe"]
        self.out_of_band(id=found[0]["id"], merge={"iocs_v2": iocs})

    def cleanup(self, prefix: str) -> None:
        for held in self._reports():
            if str(held.get("title", "")).startswith(prefix):
                self.out_of_band(id=held["id"], delete=True)

    def extra_steps(self) -> list[ExtraStep]:
        return [
            ExtraStep("carbon_black_retire", retire),
            ExtraStep("carbon_black_prune", prune_leaves_reports),
        ]


def retire(run: Any) -> None:
    """A ``DISABLED`` rule has its report taken off the watchlist and deleted (no state of its own)."""
    session: CarbonBlackSession = run.session
    (rule,) = run.new_rules(1, 940)
    run.write_rules([rule])
    run.workspace.commit("e2e: a rule to retire")
    created = run.deploy("--all")
    run.expect(created.exit_code == 0, "the create exits 0", exit_code=created.exit_code)
    run.require(session.read(rule).present, "the rule's report is on the tenant")
    run.expect(session.read(rule).enabled is True, "and its watchlist holds it")
    run.workspace.commit("e2e: deployment state")

    off = rule.with_status("DISABLED")
    run.write_rules([off])
    run.workspace.commit("e2e: disable")
    disabled = run.deploy()
    run.expect(
        disabled.exit_code == 0,
        "disable exits 0",
        exit_code=disabled.exit_code,
        message=disabled.get("message"),
    )
    row = run.results_by_uuid(disabled).get(rule.uuid, {})
    run.expect(
        row.get("status") == "deployed" and row.get("action") in ("disable", "delete"),
        "the row is deployed as a disable or a delete",
        row=str(row)[:300],
    )
    run.expect(not session.read(rule).present, "the report is gone from the tenant")
    run.expect(
        not session._watchlisted(str(run.ids.get(rule.uuid, "-"))),
        "and no watchlist names it",
    )
    run.workspace.commit("e2e: deployment state")
    run.workspace.remove_rule(rule)
    run.workspace.commit("e2e: drop the rule")


def prune_leaves_reports(run: Any) -> None:
    """``--prune`` of a rule whose file is gone leaves its report (current documented behaviour)."""
    session: CarbonBlackSession = run.session
    (rule,) = run.new_rules(1, 941)
    run.write_rules([rule])
    run.workspace.commit("e2e: a rule to prune")
    run.require(run.deploy("--all").exit_code == 0, "the create exits 0")
    run.workspace.commit("e2e: deployment state")
    run.require(session.read(rule).present, "the rule's report is on the tenant")

    run.workspace.remove_rule(rule)
    run.workspace.commit("e2e: remove the rule's file")
    # Carbon Black keeps no vendor id, so only the run whose diff deleted the file can find the rule:
    # no --all (an --all run finds nothing to retire).
    dry = run.deploy("--prune", "--dry-run")
    run.expect(dry.exit_code == 0, "--prune dry run exits 0", exit_code=dry.exit_code)
    run.expect(
        run.changes_by_uuid(dry).get(rule.uuid, {}).get("retired") is True,
        "the plan names the rule of the deleted file as retired",
        row=str(run.changes_by_uuid(dry).get(rule.uuid))[:300],
    )
    pruned = run.deploy("--prune")
    run.expect(
        pruned.exit_code == 0,
        "--prune exits 0",
        exit_code=pruned.exit_code,
        message=pruned.get("message"),
    )
    row = run.results_by_uuid(pruned).get(rule.uuid, {})
    run.note(prune_row=row)
    run.expect(
        row.get("status") == "skipped" and row.get("action") == "delete",
        "the connector cannot retire a report whose rule file is gone: the delete row is skipped",
        row=str(row)[:400],
    )
    run.expect(
        session.read(rule).present,
        "the report stays on the tenant (remove it in the console)",
    )
    # The step's own mess: the run's cleanup deletes every report of the prefix, this one too.


class CarbonBlackStandIn(Target):
    """The Carbon Black Cloud stand-in."""

    name = "carbon_black-stand-in"
    description = "Carbon Black Cloud: tests/cassettes/carbon_black/tenant.py, through url"

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[Session]:
        with (
            start_tenant(context, "carbon_black", {"CBC_TOKEN": TOKEN}) as tenant,
            # A report is written by title, new or not: the plan and the rows say `upsert`.
            action_alias(
                context,
                "upsert",
                "carbon_black_cloud",
                lambda session: {r.get("title") for r in session._reports()},
            ),
        ):
            yield CarbonBlackSession(tenant)


TARGETS = [CarbonBlackStandIn()]
