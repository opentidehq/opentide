"""Error-path steps: what ``opentide`` does when the tenant refuses, is gone or refuses a rule.

Mixed into :class:`lifecycle.Lifecycle`; every step uses its ``expect``/``run`` helpers and a
scratch workspace of its own (``scenario``), so the main lifecycle's rules stay as they are. The
codes asserted are the documented ones (docs/cli/exit-codes.md, json-output.md, doctor.md,
validate.md, drift.md); the free text of a message is only searched for the HTTP status or the
variable it must name, never compared.
"""

from __future__ import annotations

import dataclasses
import os
import re
from typing import Any

from _util import short
from harness import (
    BACKTEST,
    LIVE_VALIDATE,
    QUERY,
    Command,
)

#: A refused credential says so with the HTTP status (the connectors carry it: #3854).
REFUSED = re.compile(r"\b40[13]\b")


def wrong_value(name: str) -> str:
    """A value for the credential variable *name* that no tenant knows."""
    return f"e2e-wrong-{name.lower()}-{os.urandom(6).hex()}"


def closed_port() -> int:
    """A loopback port nothing listens on, now or later.

    A port bound and let go of is one the system may hand to the next process that asks: the
    "unreachable" tenant then answers. Port 1 is below what the system hands out.
    """
    return 1


class ErrorScenarios:
    """``wrong_credentials``, ``tenant_unreachable``, ``partial_failure`` and ``doctor_live``."""

    # ---------------------------------------------------------------- helpers

    def _nothing_deployed(self, command: Command, what: str) -> None:
        """No result row of *command* is ``deployed`` and its failure is reported."""
        rows = command.get("results", default=[]) or []
        self.expect(
            not any(row.get("status") == "deployed" for row in rows),
            f"{what}: no rule was deployed",
            rows=short([(row.get("name"), row.get("status")) for row in rows]),
        )
        self.expect(command.get("ok") is False, f"{what}: ok is false")
        self.expect(
            command.get("failure", "code") is not None, f"{what}: the document names a failure"
        )

    def _drift_not_reached(self, command: Command, total: int, what: str) -> None:
        """A drift run that could not read the tenant: exit 1 ``drift_incomplete``, every rule
        ``not_reached``, none reported in sync."""
        self.expect(command.exit_code == 1, f"{what}: drift exits 1", exit_code=command.exit_code)
        self.expect(
            command.get("failure", "code") == "drift_incomplete",
            f"{what}: drift's failure is drift_incomplete",
            failure=command.get("failure"),
        )
        summary = command.get("summary", default={}) or {}
        # Every object the workspace holds (the main rules and a target's own steps' rules).
        self.expect(
            (summary.get("not_reached") or 0) >= total
            and summary.get("not_reached") == summary.get("objects")
            and not summary.get("in_sync"),
            f"{what}: every rule is not_reached, none in sync",
            summary=summary,
        )
        findings = command.get("findings", default=[]) or []
        self.expect(
            findings and all(f.get("state") == "not_reached" for f in findings),
            f"{what}: every finding is not_reached",
            states=short(sorted({f.get("state") for f in findings})),
        )

    # ---------------------------------------------------------------- wrong credentials

    def step_wrong_credentials(self) -> None:
        session = self.session
        names = session.credential_env
        self.require(bool(names), "the session names no credential variable (Session.env is empty)")
        wrong = {name: wrong_value(name) for name in names}
        total = len(self.rules)
        before = session.count(self.prefix)
        with self.scenario("cred", rules=2) as scratch:
            refused = scratch.deploy("--all", env=wrong)
            self.expect(
                refused.exit_code == 1,
                "deploy with refused credentials exits 1",
                exit_code=refused.exit_code,
            )
            self._nothing_deployed(refused, "deploy with refused credentials")
            self.expect(
                refused.get("failure", "code") == "authentication_failed"
                and bool(refused.get("tenant")),
                "deploy with refused credentials: the failure is authentication_failed, naming "
                "the tenant",
                failure=refused.get("failure"),
                tenant=refused.get("tenant"),
            )
            self.expect(
                bool(REFUSED.search(refused.stdout)),
                "the refusal carries the HTTP status (401 or 403)",
                message=short(refused.get("message")),
            )
            self.expect(
                session.count(scratch.prefix) == 0,
                "nothing was written: the tenant holds none of the rules",
            )
            self.expect(
                not scratch.workspace.shard_files(), "nothing was recorded: no deployment state"
            )
            unset = scratch.deploy("--all", env=dict.fromkeys(names))
            self.expect(
                unset.exit_code == 1,
                "deploy with unset credentials exits 1",
                exit_code=unset.exit_code,
            )
            self._nothing_deployed(unset, "deploy with unset credentials")
            self.expect(
                any(name in (unset.stdout + unset.stderr) for name in names),
                "the refusal names the unset variable",
                message=short(unset.get("message")),
            )
            self.expect(
                session.count(scratch.prefix) == 0, "unset credentials: nothing was written"
            )
            # The same workspace with the right credentials still deploys: nothing was spoilt.
            good = scratch.deploy("--all")
            self.expect(
                good.exit_code == 0,
                "then the right credentials deploy",
                message=good.get("message"),
            )
            self.expect(session.count(scratch.prefix) == 2, "and create each rule once")
        drift = self.drift(env=wrong)
        self._drift_not_reached(drift, total, "refused credentials")
        reasons = {f.get("reason") for f in (drift.get("findings", default=[]) or [])}
        self.expect(
            all(r and REFUSED.search(str(r)) for r in reasons),
            "drift's reason names the refusal and its HTTP status, never the vendor's text",
            reasons=short(sorted(map(str, reasons))),
        )
        if session.has(LIVE_VALIDATE):
            validate = self.run(
                "validate", "query", "--live", "--platform", session.platform, env=wrong
            )
            self.expect(validate.exit_code == 1, "validate query --live exits 1")
            self.expect(
                validate.get("failure", "code") == "authentication_failed",
                "validate query --live: the failure is authentication_failed",
                failure=validate.get("failure"),
            )
            missing = self.run(
                "validate",
                "query",
                "--live",
                "--platform",
                session.platform,
                env=dict.fromkeys(names),
            )
            self.expect(missing.exit_code == 1, "validate query --live, credentials unset: exit 1")
            self.expect(
                missing.get("failure", "code") == "credential_unset",
                "validate query --live: the failure is credential_unset",
                failure=missing.get("failure"),
            )
        if session.has(QUERY):
            query = self.run(
                "query",
                "--platform",
                session.platform,
                "--tenant",
                session.tenant,
                session.query_for_test,
                env=wrong,
            )
            self.expect(query.exit_code == 1, "query exits 1", exit_code=query.exit_code)
            result = (query.get("results", default=[{}]) or [{}])[0]
            self.expect(
                result.get("status") == "failed" and bool(REFUSED.search(str(result.get("error")))),
                "the tenant's row failed with the HTTP status",
                result=short(result),
            )
            self.expect((query.get("row_count") or 0) == 0, "no row came back")
        if session.has(BACKTEST):
            rule = self.rules[0]
            backtest = self.run(
                "backtest",
                "--uuid",
                rule.uuid,
                "--platform",
                session.platform,
                "--window",
                "1d",
                "--no-base",
                env=wrong,
            )
            self.expect(
                backtest.exit_code == 0,
                "backtest with refused credentials exits 0 (docs/cli/exit-codes.md)",
                exit_code=backtest.exit_code,
            )
            result = (backtest.get("results", default=[{}]) or [{}])[0]
            self.expect(
                result.get("status") == "unreachable",
                "the result is unreachable, not a measurement",
                status=result.get("status"),
            )
        self.expect(session.count(self.prefix) == before, "the tenant is as it was")
        self.confirm_on_tenant(self.rules[-1:], what="after the refused runs", enabled=None)

    # ---------------------------------------------------------------- doctor --live

    def step_doctor_live(self) -> None:
        session = self.session
        subject = f"{session.platform}/{session.tenant}"

        def row(command: Command, code: str) -> dict[str, Any]:
            checks = command.get("checks", default=[]) or []
            return next(
                (
                    c
                    for c in checks
                    if c.get("code") == code and c.get("subject") in (subject, None)
                ),
                {},
            )

        good = self.run("doctor", "--live")
        self.expect(good.exit_code == 0, "doctor --live exits 0", exit_code=good.exit_code)
        self.expect(
            row(good, "connectivity").get("status") == "pass",
            f"connectivity of {subject} passes",
            row=short(row(good, "connectivity")),
        )
        self.expect(
            row(good, "credentials").get("status") == "pass",
            "credentials: every variable is set",
            row=short(row(good, "credentials")),
        )
        self.expect(
            good.get("summary", "failed") == 0, "no check failed", summary=good.get("summary")
        )
        names = session.credential_env
        self.require(bool(names), "the session names no credential variable")
        wrong = self.run("doctor", "--live", env={n: wrong_value(n) for n in names})
        self.expect(wrong.exit_code == 1, "doctor --live with refused credentials exits 1")
        self.expect(
            wrong.get("failure", "code") == "doctor_checks_failed",
            "its failure is doctor_checks_failed",
            failure=wrong.get("failure"),
        )
        connectivity = row(wrong, "connectivity")
        self.expect(
            connectivity.get("status") == "fail", "connectivity fails", row=short(connectivity)
        )
        self.expect(
            "authentication_failed" in str(connectivity.get("message")),
            "and says authentication_failed",
            message=short(connectivity.get("message")),
        )
        unset = self.run("doctor", "--live", env=dict.fromkeys(names))
        self.expect(
            unset.exit_code == 0,
            "doctor --live with the credentials unset exits 0 (a tenant not reached never fails)",
            exit_code=unset.exit_code,
        )
        self.expect(
            row(unset, "connectivity").get("status") == "skip"
            and row(unset, "credentials").get("status") == "warn",
            "connectivity is skipped and credentials warns",
            connectivity=short(row(unset, "connectivity")),
            credentials=short(row(unset, "credentials")),
        )
        both = self.run("doctor", "--live", "--offline")
        self.expect(
            both.exit_code == 2 and both.get("failure", "code") == "usage_error",
            "--live with --offline is a usage error",
            exit_code=both.exit_code,
            failure=both.get("failure"),
        )

    # ---------------------------------------------------------------- unreachable tenant

    def step_tenant_unreachable(self) -> None:
        session = self.session
        port = closed_port()
        closed = session.unreachable_toml(port)
        self.require(
            closed != session.platform_toml, "the unreachable toml differs from the real one"
        )
        with self.scenario("down", rules=3) as scratch:
            # Deployed while the tenant is there: the drift below has state to compare with.
            first = scratch.deploy("--all")
            self.require(first.exit_code == 0, "the rules deploy while the tenant is up")
            scratch.workspace.commit("e2e: deployment state")
            shards = len(scratch.workspace.shard_files())
            scratch.workspace.write(
                f".opentide/configurations/platforms/{session.platform}.toml", closed
            )
            scratch.workspace.commit("e2e: the tenant is unreachable")
            # Three rules with their state: drift cannot read the tenant, so it compares nothing.
            self._drift_not_reached(scratch.drift(), 3, "unreachable")
            extra = scratch.add_rules(1, 7100)
            before = session.count(scratch.prefix)
            down = scratch.deploy("--all")
            self.expect(down.exit_code == 1, "deploy exits 1", exit_code=down.exit_code)
            self._nothing_deployed(down, "deploy to an unreachable tenant")
            self.expect(
                down.get("failure", "code") == "tenant_unreachable" and bool(down.get("tenant")),
                "deploy to an unreachable tenant: the failure is tenant_unreachable, naming the "
                "tenant",
                failure=down.get("failure"),
                tenant=down.get("tenant"),
            )
            self.expect(
                f"127.0.0.1:{port}" in down.stdout or f":{port}" in down.stdout,
                "the failure names the address it could not reach",
                message=short(down.get("message")),
            )
            self.expect(not session.read(extra[0]).present, "the new rule was written nowhere")
            self.expect(session.count(scratch.prefix) == before, "the tenant is as it was")
            self.expect(
                len(scratch.workspace.shard_files()) == shards,
                "no deployment state was recorded",
            )
            if session.has(LIVE_VALIDATE):
                validate = scratch.run(
                    "validate", "query", "--live", "--platform", session.platform
                )
                self.expect(validate.exit_code == 1, "validate query --live exits 1")
                self.expect(
                    validate.get("failure", "code") == "tenant_unreachable",
                    "validate query --live: the failure is tenant_unreachable",
                    failure=validate.get("failure"),
                )
            if session.has(QUERY):
                query = scratch.run(
                    "query",
                    "--platform",
                    session.platform,
                    "--tenant",
                    session.tenant,
                    session.query_for_test,
                )
                self.expect(query.exit_code == 1, "query exits 1", exit_code=query.exit_code)
                result = (query.get("results", default=[{}]) or [{}])[0]
                self.expect(result.get("status") == "failed", "the tenant's row failed")
            if session.has(BACKTEST):
                backtest = scratch.run(
                    "backtest",
                    "--uuid",
                    scratch.rules[0].uuid,
                    "--platform",
                    session.platform,
                    "--window",
                    "1d",
                    "--no-base",
                )
                result = (backtest.get("results", default=[{}]) or [{}])[0]
                self.expect(
                    result.get("status") == "unreachable",
                    "backtest: the result is unreachable",
                    status=result.get("status"),
                )
            doctor = scratch.run("doctor", "--live")
            checks = doctor.get("checks", default=[]) or []
            connectivity = next((c for c in checks if c.get("code") == "connectivity"), {})
            self.expect(doctor.exit_code == 1, "doctor --live exits 1", exit_code=doctor.exit_code)
            self.expect(
                connectivity.get("status") == "fail"
                and "tenant_unreachable" in str(connectivity.get("message")),
                "connectivity fails with tenant_unreachable",
                row=short(connectivity),
            )
            # The tenant comes back: the same workspace deploys and nothing was spoilt.
            scratch.workspace.write(
                f".opentide/configurations/platforms/{session.platform}.toml",
                session.platform_toml,
            )
            scratch.workspace.commit("e2e: the tenant is back")
            again = scratch.deploy("--all")
            self.expect(again.exit_code == 0, "once it is back the deploy goes through")
            self.expect(session.count(scratch.prefix) == 4, "every rule exactly once")
            self.expect_in_sync(scratch.drift(), "once the tenant is back")

    # ---------------------------------------------------------------- a rule the vendor refuses

    def step_partial_failure(self) -> None:
        session = self.session
        self.require(bool(session.bad_query), "the session names no bad_query")
        with self.scenario("batch", rules=4) as scratch:
            good = list(scratch.rules)
            bad = dataclasses.replace(
                session.make_rule(scratch.prefix, 7100),
                query=session.bad_query,
                name=f"{scratch.prefix} rejected 7100",
            )
            scratch.write([bad])
            scratch.workspace.commit("e2e: a rule the tenant refuses")
            command = scratch.deploy("--all")
            self.expect(
                command.exit_code == 1,
                "a batch with a refused rule exits 1",
                exit_code=command.exit_code,
            )
            self.expect(command.get("ok") is False, "ok is false")
            self.expect(
                command.get("failure", "code") is not None,
                "the failure is named",
                failure=command.get("failure"),
            )
            rows = self.results_by_uuid(command)
            for rule in good:
                self.expect(
                    rows.get(rule.uuid, {}).get("status") == "deployed",
                    f"{rule.name}: deployed although another rule of the batch failed",
                    row=short(rows.get(rule.uuid)),
                )
            bad_row = rows.get(bad.uuid, {})
            self.expect(
                bad_row.get("status") == "failed" and bool(bad_row.get("error")),
                "the refused rule is reported failed, with the tenant's reason",
                row=short(bad_row),
            )
            self.expect(
                command.get("summary", "failed") == 1,
                "the tally counts one failure",
                summary=command.get("summary"),
            )
            self.expect(not session.read(bad).present, "the refused rule is not on the tenant")
            self.expect(session.count(scratch.prefix) == len(good), "every good rule is, once")
            self.confirm_on_tenant(good, what="the good rules")
            self.check_shards(good, workspace=scratch.workspace)
            self.expect(
                scratch.workspace.bound_id(bad.uuid, session.tenant) is None,
                "no id is recorded for the refused rule",
            )
            drift = scratch.drift()
            self.expect(
                drift.exit_code == 1 and drift.get("summary", "in_sync") == len(good),
                "drift: the good rules are in sync, the refused one is not",
                summary=drift.get("summary"),
            )
            states = {
                f.get("uuid"): f.get("state") for f in drift.get("findings", default=[]) or []
            }
            self.expect(
                states.get(bad.uuid) in ("not_deployed", "missing"),
                "the refused rule is not_deployed or missing",
                state=states.get(bad.uuid),
            )
            # The author fixes the query: the next deploy lands that rule and only that rule anew.
            fixed = dataclasses.replace(bad, query=session.make_rule(scratch.prefix, 7100).query)
            scratch.write([fixed])
            scratch.workspace.commit("e2e: the rule is fixed")
            again = scratch.deploy("--all")
            self.expect(
                again.exit_code == 0, "the fixed batch exits 0", message=again.get("message")
            )
            self.expect(session.read(fixed).present, "the fixed rule is on the tenant")
            self.expect(
                session.count(scratch.prefix) == len(good) + 1,
                "no rule was duplicated by the second deploy",
                count=session.count(scratch.prefix),
            )
            self.expect_in_sync(scratch.drift(), "after the fix")
