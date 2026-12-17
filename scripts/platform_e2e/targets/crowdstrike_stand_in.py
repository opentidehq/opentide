"""CrowdStrike Falcon against ``tests/cassettes/crowdstrike/tenant.py``.

The connector's host is fixed (``api = "EU-1"`` is ``api.eu-1.crowdstrike.com``), so the run goes
through ``cargo xtask route-proxy``, which sends that host to the stand-in over plain HTTP.

The target's own step is the path of #3580 (PR #3978): a rule deployed with a stop bound whose
bound is then removed from the rule file is deleted and created again by the deploy (a ``PATCH``
cannot clear a bound), with a new vendor id, the tenant's start kept and deployment state updated.
"""

from __future__ import annotations

import contextlib
import dataclasses
import secrets
import sys
from collections.abc import Iterator
from typing import Any

from harness import (
    BACKTEST,
    COUNTS_WRITES,
    DELETE,
    DISABLE,
    DRIFT,
    DRIFT_FIX,
    KEEPS_IDS,
    PRUNE,
    QUERY,
    TAMPER_DELETE,
    UNCHANGED,
    AttachContext,
    ExtraStep,
    Observed,
    RouteProxy,
    RuleSpec,
    Session,
    StandIn,
    Target,
)

HOST = "api.eu-1.crowdstrike.com"
RULES = "/correlation-rules/entities/rules/v1"
RULE_IDS = "/correlation-rules/queries/rules/v1"
SEVERITIES = {10: "Informational", 30: "Low", 50: "Medium", 70: "High", 90: "Critical"}
#: Severities by revision: an update changes the severity as well as the query.
REVISION_SEVERITY = ["High", "Medium", "Low", "Critical"]


class CrowdstrikeSession(Session):
    """A CrowdStrike tenant: the stand-in, read and changed through Falcon's own API."""

    platform = "crowdstrike"
    tenant = "lab"
    capabilities = frozenset(
        {
            DRIFT,
            DRIFT_FIX,
            DISABLE,
            DELETE,
            PRUNE,
            UNCHANGED,
            KEEPS_IDS,
            TAMPER_DELETE,
            COUNTS_WRITES,
            QUERY,
            BACKTEST,
        }
    )
    query_for_test = "#event_simpleName=ProcessRollup2"
    platform_toml = (
        '[platform]\nenabled = true\nname = "CrowdStrike stand-in"\n\n'
        '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
        '[tenants.setup]\nssl = true\napi = "EU-1"\nclient_id = "opentide-client"\n'
        'client_secret = "$CROWDSTRIKE_CLIENT_SECRET"\ncustomer_id = "0123456789ABCDEF-12"\n'
    )

    def __init__(self, stand_in: StandIn, secret: str, proxy_env: dict[str, str]) -> None:
        self.stand_in = stand_in
        self.secret = secret
        self.env = {"CROWDSTRIKE_CLIENT_SECRET": secret, **proxy_env}
        self._token: str | None = None

    # -- rules ----------------------------------------------------------------------------

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=(
                f'#event_simpleName=ProcessRollup2 FileName="tool{index:04d}-r{revision}.exe"'
                " | groupBy([aid])"
            ),
            severity=REVISION_SEVERITY[revision % len(REVISION_SEVERITY)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        start, end = rule.extra.get("start"), rule.extra.get("end")
        schedule = "      frequency: 1h\n      lookback: 2h\n"
        if start:
            schedule += f'      start: "{start}"\n'
        if end:
            schedule += f'      end: "{end}"\n'
        query = rule.query.replace("\\", "\\\\").replace('"', '\\"')
        return (
            f"name: {rule.name}\nmetadata:\n  uuid: {rule.uuid}\n  schema: rule::1.0\n"
            f"  version: {rule.revision + 1}\n"
            "  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n"
            f"description: Platform lifecycle rule {rule.index}.\n"
            f"response:\n  alert_severity: {rule.severity}\n"
            f'configurations:\n  crowdstrike:\n    status: {rule.status}\n    query: "{query}"\n'
            "    details:\n      trigger: verbose\n      outcome: detection\n"
            f"    schedule:\n{schedule}"
        )

    # -- the tenant, through Falcon's API ---------------------------------------------------

    def _auth(self) -> dict[str, str]:
        if self._token is None:
            status, body = self.stand_in.http(
                "POST",
                "/oauth2/token",
                form={"client_id": "opentide-client", "client_secret": self.secret},
            )
            if status != 201 or not isinstance(body, dict):
                raise RuntimeError(f"CrowdStrike sign-in answered {status}: {body}")
            self._token = body["access_token"]
        return {"Authorization": f"Bearer {self._token}"}

    def _all(self) -> list[dict[str, Any]]:
        """Every correlation rule the tenant holds, as a read answers it."""
        status, ids = self.stand_in.http("GET", RULE_IDS, headers=self._auth())
        if status != 200:
            raise RuntimeError(f"listing rules answered {status}: {ids}")
        wanted = ids.get("resources", [])
        if not wanted:
            return []
        query = "&".join(f"ids={i}" for i in wanted)
        status, body = self.stand_in.http("GET", f"{RULES}?{query}", headers=self._auth())
        if status != 200:
            raise RuntimeError(f"reading rules answered {status}: {body}")
        return list(body.get("resources", []))

    def _named(self, name: str) -> list[dict[str, Any]]:
        return [rule for rule in self._all() if rule.get("name") == name]

    def read_by_id(self, remote: str) -> Observed:
        """The rule whose stable id is *remote*, for a step that follows an id."""
        found = [r for r in self._all() if r.get("rule_id") == remote]
        return self._observed(found)

    @staticmethod
    def _observed(found: list[dict[str, Any]]) -> Observed:
        if not found:
            return Observed(present=False)
        rule = found[0]
        return Observed(
            present=True,
            enabled=rule.get("status") == "active",
            query=(rule.get("search") or {}).get("filter"),
            name=rule.get("name"),
            severity=SEVERITIES.get(rule.get("severity")),
            vendor_id=rule.get("rule_id"),
            raw=found,
        )

    def read(self, rule: RuleSpec) -> Observed:
        return self._observed(self._named(rule.name))

    def count(self, prefix: str) -> int:
        return sum(1 for rule in self._all() if str(rule.get("name", "")).startswith(prefix))

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        held = self._named(rule.name)
        if not held:
            raise RuntimeError(f"cannot tamper with {rule.name}: not on the tenant")
        remote = held[0]["rule_id"]
        if mode == "delete":
            status, body = self.stand_in.http(
                "DELETE", f"{RULES}?ids={remote}", headers=self._auth()
            )
        else:
            patch = [{"id": remote, "search": {"filter": "#event_simpleName=Tampered"}}]
            status, body = self.stand_in.http("PATCH", RULES, patch, headers=self._auth())
        if status != 200:
            raise RuntimeError(f"tamper ({mode}) answered {status}: {body}")

    def cleanup(self, prefix: str) -> None:
        for rule in self._all():
            if str(rule.get("name", "")).startswith(prefix):
                self.stand_in.http("DELETE", f"{RULES}?ids={rule['rule_id']}", headers=self._auth())

    def write_count(self) -> int | None:
        status, body = self.stand_in.http("GET", "/__stand-in/stats")
        return int(body["writes"]) if status == 200 and isinstance(body, dict) else None

    def request_log(self) -> list[Any] | None:
        status, body = self.stand_in.http("GET", "/__stand-in/requests")
        return list(body["requests"]) if status == 200 and isinstance(body, dict) else None

    def notes(self) -> dict[str, Any]:
        return {"stand_in": self.stand_in.url, "routed_host": HOST}

    # -- the target's own step ---------------------------------------------------------------

    def extra_steps(self) -> list[ExtraStep]:
        return [ExtraStep("crowdstrike_stop_bound_removed", stop_bound_removed)]


def stop_bound_removed(run: Any) -> None:
    """A rule with a stop bound, the bound removed from the file: delete, create again (#3580)."""
    session: CrowdstrikeSession = run.session
    (rule,) = run.new_rules(1, 900)
    bounded = dataclasses.replace(
        rule, extra={"start": "2026-01-02T03:04:05Z", "end": "2099-01-01T00:00:00Z"}
    )
    run.write_rules([bounded])
    run.workspace.commit("e2e: a rule with a stop bound")
    created = run.deploy("--all")
    run.require(
        created.exit_code == 0,
        "the bounded rule deploys",
        exit_code=created.exit_code,
        message=created.get("message"),
    )
    before = session.read(bounded)
    run.require(before.present, "the bounded rule is on the tenant")
    raw = before.raw[0]
    run.expect(
        raw["operation"].get("stop_on") == "2099-01-01T00:00:00Z",
        "the tenant holds the stop bound",
        operation=raw["operation"],
    )
    old_id = before.vendor_id
    run.expect(
        run.workspace.bound_id(bounded.uuid, session.tenant) == old_id,
        "deployment state records its id",
    )
    run.workspace.commit("e2e: deployment state")
    run.expect_in_sync(run.drift(), "with the stop bound")

    # Nothing changed: the deploy sends nothing (the unchanged path, #3580).
    writes = session.write_count()
    again = run.deploy("--all")
    row = run.results_by_uuid(again).get(bounded.uuid, {})
    run.expect(
        row.get("action") == "unchanged", "an unchanged bound rule is reported unchanged", row=row
    )
    run.expect(
        session.write_count() == writes,
        "and nothing was sent to the tenant",
        before=writes,
        after=session.write_count(),
    )

    # The bound leaves the file.
    free = dataclasses.replace(bounded, extra={"start": "2026-01-02T03:04:05Z"})
    run.write_rules([free])
    run.workspace.commit("e2e: remove the stop bound")
    drift = run.drift()
    found = {f["uuid"]: f for f in drift.get("findings", default=[]) or []}
    run.expect(
        found.get(bounded.uuid, {}).get("state") == "drifted",
        "drift reports the held stop bound",
        found=found.get(bounded.uuid),
    )
    paths = [d.get("path") for d in found.get(bounded.uuid, {}).get("differences", [])]
    run.expect("operation.stop_on" in paths, "at operation.stop_on", paths=paths)

    command = run.deploy()
    run.expect(
        command.exit_code == 0,
        "the deploy exits 0",
        exit_code=command.exit_code,
        message=command.get("message"),
    )
    row = run.results_by_uuid(command).get(bounded.uuid, {})
    run.expect(
        row.get("status") == "deployed" and row.get("action") == "update",
        "the rule is deployed as an update",
        row=row,
    )
    after = session.read(free)
    run.require(after.present, "the rule is on the tenant again")
    run.expect(after.vendor_id != old_id, "with a new vendor id", old=old_id, new=after.vendor_id)
    run.expect(
        session.count(run.prefix + " rule 0900") == 1,
        "exactly one rule of that name: the old one was deleted",
    )
    run.expect(
        not session.read_by_id(old_id).present, "the old id is gone from the tenant", old=old_id
    )
    operation = after.raw[0]["operation"]
    run.expect(not operation.get("stop_on"), "the new rule has no stop bound", operation=operation)
    run.expect(
        operation.get("start_on") == "2026-01-02T03:04:05Z",
        "the start bound the file sets is kept",
        operation=operation,
    )
    run.expect(
        run.workspace.bound_id(bounded.uuid, session.tenant) == after.vendor_id,
        "deployment state records the new id",
        recorded=run.workspace.bound_id(bounded.uuid, session.tenant),
    )
    run.expect(
        row.get("external_id") == after.vendor_id,
        "the result reports the new id",
        external_id=row.get("external_id"),
        tenant=after.vendor_id,
    )
    run.workspace.commit("e2e: deployment state")
    run.expect_in_sync(run.drift(), "after the recreation")

    # And a block with no start at all: the tenant's own start is kept, no drift (it is not drift).
    nostart = dataclasses.replace(session.updated(free), extra={})
    run.write_rules([nostart])
    run.workspace.commit("e2e: remove the start bound")
    command = run.deploy()
    run.expect(
        command.exit_code == 0,
        "a removed start deploys",
        exit_code=command.exit_code,
        message=command.get("message"),
    )
    kept = session.read(nostart).raw[0]["operation"].get("start_on")
    run.expect(kept == "2026-01-02T03:04:05Z", "the tenant keeps its start", start=kept)
    run.workspace.commit("e2e: deployment state")
    run.expect_in_sync(run.drift(), "after a removed start")
    run.note(old_id=old_id, new_id=after.vendor_id)


class CrowdstrikeStandIn(Target):
    """The CrowdStrike stand-in behind the route proxy."""

    name = "crowdstrike-stand-in"
    description = (
        "CrowdStrike Falcon: tests/cassettes/crowdstrike/tenant.py behind `cargo xtask route-proxy`"
    )

    def prerequisites(self) -> str | None:
        if RouteProxy.command() is None:
            return "no xtask to start the route proxy: set OPENTIDE_XTASK_BIN or put cargo on PATH"
        return None

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[CrowdstrikeSession]:
        secret = secrets.token_hex(16)
        with StandIn.start(
            "crowdstrike", {"CROWDSTRIKE_CLIENT_SECRET": secret}, sys.executable
        ) as stand_in:
            proxy = context.route_proxy({HOST: stand_in.url})
            yield CrowdstrikeSession(stand_in, secret, proxy.env)


TARGETS = [CrowdstrikeStandIn()]
