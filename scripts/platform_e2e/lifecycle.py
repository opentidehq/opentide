"""The rule lifecycle: the steps every target runs, in order, and the report each leaves.

``Lifecycle(session, opentide, workspace, options).run()`` returns the list of step results. A step
is a method named ``step_<name>``; :data:`PLAN` orders them, names what each needs (a step whose
need did not pass is *skipped*, with the reason) and which capability of the session it requires
(a step the tenant cannot do is *skipped*, never faked).

A step records *checks* (:meth:`Lifecycle.expect`): every failed check is kept, the step fails at
its end, so one report shows every mismatch. :meth:`Lifecycle.require` stops the step at once.
Assertions are on the ``--json`` documents' fields and on the tenant's own answer, never on wording.
"""

from __future__ import annotations

import dataclasses
import time
import traceback
from collections.abc import Callable, Mapping
from typing import Any

from harness import (
    BACKTEST,
    COUNTS_WRITES,
    DELETE,
    DISABLE,
    DRIFT,
    DRIFT_FIX,
    KEEPS_IDS,
    LIVE_VALIDATE,
    PRUNE,
    PRUNE_BY_DIFF,
    QUERY,
    RECREATES_LOST,
    STATUS_DISABLED,
    STATUS_REMOVED,
    TAMPER_DELETE,
    UNCHANGED,
    Command,
    ExtraStep,
    Opentide,
    RuleSpec,
    Session,
    Workspace,
)

PASSED, FAILED, SKIPPED = "passed", "failed", "skipped"
#: A listed known failure (``Target.known_failures``) that failed as expected: reported only.
KNOWN_FAILURE = "known_failure"
#: A listed known failure that passed: the entry is stale, so it fails the run until it is removed.
FIXED_KNOWN_FAILURE = "fixed_known_failure"
#: The statuses that fail a target.
FAILING = frozenset({FAILED, FIXED_KNOWN_FAILURE})

#: ``deploy``'s default ``max_changed_rules``.
BULK_LIMIT = 50


class StepAbort(Exception):
    """Raised by :meth:`Lifecycle.require`: the step cannot go on."""


@dataclasses.dataclass
class StepResult:
    """One step of the report."""

    name: str
    status: str
    reason: str = ""
    seconds: float = 0.0
    checks: int = 0
    failures: list[str] = dataclasses.field(default_factory=list)
    commands: list[dict[str, Any]] = dataclasses.field(default_factory=list)
    details: dict[str, Any] = dataclasses.field(default_factory=dict)

    def report(self) -> dict[str, Any]:
        """The step as the JSON report holds it."""
        return dataclasses.asdict(self)


@dataclasses.dataclass
class Options:
    """What a run is sized by."""

    #: The rules of the main lifecycle (at least 5: each role below needs its own rule).
    rules: int = 6
    #: The rules of the bulk stress (more than ``max_changed_rules``).
    bulk_rules: int = BULK_LIMIT + 10
    prefix: str = "e2e"


@dataclasses.dataclass
class Plan:
    """A step: its method, what must have passed, the capability it needs."""

    name: str
    needs: tuple[str, ...] = ()
    capability: str | tuple[str, ...] | None = None


PLAN: tuple[Plan, ...] = (
    Plan("validate"),
    Plan("validate_query_live", ("validate",), LIVE_VALIDATE),
    Plan("review", ("validate",)),
    Plan("deploy", ("review",)),
    Plan("confirm", ("deploy",)),
    Plan("confirm_drift", ("confirm",), DRIFT),
    Plan("idempotence", ("confirm",)),
    Plan("update", ("confirm",)),
    Plan("update_drift", ("update",), DRIFT),
    Plan("drift_detect", ("update",), (DRIFT, DRIFT_FIX)),
    Plan("drift_fix", ("update",), DRIFT_FIX),
    Plan("drift_missing", ("update",), (DRIFT, TAMPER_DELETE)),
    # extra steps of the target run here
    Plan("query", ("confirm",), QUERY),
    Plan("backtest", ("confirm",), BACKTEST),
    Plan("disable", ("confirm",), DISABLE),
    Plan("disable_drift", ("disable",), DRIFT),
    Plan("delete", ("confirm",), DELETE),
    Plan("delete_drift", ("delete",), DRIFT),
    Plan("prune", ("confirm",), PRUNE),
    Plan("stress_bulk", ("validate",)),
)


def _norm(text: str | None) -> str | None:
    """*text* with its white space collapsed (a tenant may re-wrap a query)."""
    return None if text is None else " ".join(text.split())


class Lifecycle:
    """Drives ``opentide`` through the rule lifecycle against one session."""

    def __init__(
        self,
        session: Session,
        opentide: Opentide,
        workspace: Workspace,
        options: Options,
        log: Callable[[str], None],
        known_failures: Mapping[str, str] | None = None,
    ) -> None:
        self.session = session
        self.opentide = opentide
        self.workspace = workspace
        self.options = options
        self.log = log
        self.prefix = options.prefix
        #: The main lifecycle's rules, by index; ``self.specs`` is what the repository holds now.
        self.rules: list[RuleSpec] = []
        self.results: dict[str, StepResult] = {}
        self._current: StepResult | None = None
        self._first_command = 0
        self._failures: list[str] = []
        self._checks = 0
        #: Vendor ids by uuid before a step, for "the id did not change" checks.
        self.ids: dict[str, str] = {}
        self.extras = {extra.name: extra for extra in session.extra_steps()}
        self.known_failures = dict(known_failures or {})
        unknown = sorted(set(self.known_failures) - {p.name for p in PLAN} - set(self.extras))
        if unknown:
            raise ValueError(
                f"known_failures names no step of the lifecycle or of the target: {unknown}"
            )

    # ---------------------------------------------------------------- recording

    def expect(self, condition: object, message: str, /, **detail: Any) -> bool:
        """Record a check; a false *condition* makes the step fail at its end."""
        self._checks += 1
        if not condition:
            suffix = f" ({detail})" if detail else ""
            self._failures.append(message + suffix)
            return False
        return True

    def require(self, condition: object, message: str, /, **detail: Any) -> None:
        """Record a check and, when it fails, stop the step."""
        if not self.expect(condition, message, **detail):
            raise StepAbort(message)

    def note(self, **details: Any) -> None:
        """Facts for the step's report entry."""
        if self._current is not None:
            self._current.details.update(details)

    def run(self, *args: str, timeout: float | None = None) -> Command:
        """``opentide --json <args>``; every run is checked to print one JSON document."""
        command = self.opentide.run(*args, timeout=timeout)
        label = " ".join(args[:2])
        self.expect(not command.timed_out, f"`{label}` timed out")
        self.expect(
            command.json is not None or command.timed_out,
            f"`{label}` printed no JSON document on stdout (--json purity)",
            exit_code=command.exit_code,
        )
        return command

    # ---------------------------------------------------------------- helpers for steps

    def deploy(self, *args: str, strategy: str = "RELEASE") -> Command:
        """``deploy --strategy RELEASE <args>`` on the session's platform."""
        return self.run(
            "deploy", "--strategy", strategy, "--platform", self.session.platform, *args
        )

    def results_by_uuid(self, command: Command) -> dict[str, dict[str, Any]]:
        """The ``results`` rows of a deploy document by rule uuid (the row's ``id``)."""
        rows = command.get("results", default=[]) or []
        return {row.get("id"): row for row in rows if isinstance(row, dict)}

    def changes_by_uuid(self, command: Command) -> dict[str, dict[str, Any]]:
        """The ``changes`` rows (the plan) by uuid; Falco definition rows have none (left out)."""
        rows = command.get("changes", default=[]) or []
        return {row["uuid"]: row for row in rows if isinstance(row, dict) and row.get("uuid")}

    def write_rules(self, rules: list[RuleSpec]) -> None:
        """Write (or rewrite) the rule files of *rules*."""
        for rule in rules:
            self.workspace.write_rule(rule, self.session.render_rule(rule))

    def new_rules(self, count: int, first_index: int, prefix_tag: str = "") -> list[RuleSpec]:
        """*count* fresh rules, indexes from *first_index*, named under the run's prefix."""
        prefix = f"{self.prefix}{prefix_tag}"
        return [self.session.make_rule(prefix, first_index + i) for i in range(count)]

    def replace(self, old: RuleSpec, new: RuleSpec) -> None:
        """Track *new* in place of *old* in :attr:`rules`."""
        self.rules = [new if rule.uuid == old.uuid else rule for rule in self.rules]

    def drift(self, *args: str) -> Command:
        """``opentide drift`` on the session's platform."""
        return self.run("drift", "--platform", self.session.platform, *args)

    def expect_in_sync(self, command: Command, what: str) -> None:
        """*command* (a drift run) exits 0 with nothing out of step."""
        self.expect(command.exit_code == 0, f"{what}: drift exits 0", exit_code=command.exit_code)
        findings = command.get("findings", default=None)
        self.expect(findings == [], f"{what}: drift lists no finding", findings=_short(findings))
        summary = command.get("summary", default={}) or {}
        bad = {
            key: summary.get(key)
            for key in (
                "drifted",
                "missing",
                "lingering",
                "not_deployed",
                "unreadable",
                "not_reached",
            )
            if summary.get(key)
        }
        self.expect(not bad, f"{what}: drift counts nothing out of step", counts=bad)
        self.expect(summary.get("in_sync", 0) >= 1, f"{what}: drift compared at least one rule")

    def confirm_on_tenant(
        self,
        rules: list[RuleSpec],
        *,
        enabled: bool | None = True,
        what: str = "tenant",
    ) -> None:
        """Every rule of *rules* is on the tenant as the repository holds it (independent read)."""
        for rule in rules:
            seen = self.session.read(rule)
            where = f"{what}: {rule.name}"
            if not self.expect(seen.present, f"{where} is on the tenant"):
                continue
            self.expect(seen.name == rule.name, f"{where} has its name", seen=seen.name)
            if seen.query is not None:
                want = _norm(self.session.normalise_query(rule.query))
                self.expect(
                    _norm(self.session.normalise_query(seen.query)) == want,
                    f"{where} holds the query that was sent",
                    sent=want,
                    seen=_short(seen.query),
                )
            if seen.severity is not None:
                self.expect(
                    seen.severity.lower() == rule.severity.lower(),
                    f"{where} holds the severity that was sent",
                    sent=rule.severity,
                    seen=seen.severity,
                )
            if enabled is not None and seen.enabled is not None:
                self.expect(
                    seen.enabled is enabled,
                    f"{where} is {'enabled' if enabled else 'disabled'}",
                    seen=seen.enabled,
                )

    def remember_ids(self, rules: list[RuleSpec]) -> None:
        """Remember the vendor id the tenant gives each rule."""
        for rule in rules:
            seen = self.session.read(rule)
            if seen.vendor_id is not None:
                self.ids[rule.uuid] = seen.vendor_id

    def check_shards(self, rules: list[RuleSpec], *, present: bool = True) -> None:
        """For a platform that keeps ids: each rule's shard records the id the tenant reads back."""
        if not self.session.has(KEEPS_IDS):
            return
        for rule in rules:
            bound = self.workspace.bound_id(rule.uuid, self.session.tenant)
            if not present:
                self.expect(bound is None, f"{rule.name}: no id is recorded any more", bound=bound)
                continue
            if not self.expect(bound is not None, f"{rule.name}: deployment state records its id"):
                continue
            seen = self.session.read(rule)
            if seen.vendor_id is not None:
                self.expect(
                    str(bound) == str(seen.vendor_id),
                    f"{rule.name}: the recorded id is the tenant's",
                    recorded=bound,
                    tenant=seen.vendor_id,
                )

    # ---------------------------------------------------------------- the steps

    def step_validate(self) -> None:
        self.rules = [self.session.make_rule(self.prefix, i) for i in range(self.options.rules)]
        self.workspace.write(
            f".opentide/configurations/platforms/{self.session.platform}.toml",
            self.session.platform_toml,
        )
        for path, text in self.session.extra_files.items():
            self.workspace.write(path, text)
        self.write_rules(self.rules)
        self.workspace.commit("e2e: rules")
        command = self.run("validate")
        self.expect(command.exit_code == 0, "validate exits 0", exit_code=command.exit_code)
        self.expect(command.get("ok") is True, "validate: ok")
        self.expect(
            command.get("summary", "errors") == 0,
            "validate: no error",
            summary=command.get("summary"),
        )
        self.expect(
            (command.get("summary", "objects", default=0) or 0) >= len(self.rules),
            "validate checked every rule",
        )

    def step_validate_query_live(self) -> None:
        command = self.run("validate", "query", "--live", "--platform", self.session.platform)
        self.expect(
            command.exit_code == 0, "validate query --live exits 0", exit_code=command.exit_code
        )
        self.expect(command.get("ok") is True, "validate query --live: ok")

    def step_review(self) -> None:
        command = self.deploy("--all", "--dry-run")
        self.expect(command.exit_code == 0, "dry run exits 0", exit_code=command.exit_code)
        self.expect(command.get("dry_run") is True, "dry run says so")
        planned = set((command.get("plan", default={}) or {}).get(self.session.platform, []))
        want = {rule.uuid for rule in self.rules}
        self.expect(
            planned == want,
            "the plan holds every rule and no other",
            missing=sorted(want - planned),
            extra=sorted(planned - want),
        )
        changes = self.changes_by_uuid(command)
        actions = {uuid: row.get("action") for uuid, row in changes.items()}
        self.expect(
            all(actions.get(uuid) == self.session.actions["plan_create"] for uuid in want),
            f"the plan {self.session.actions['plan_create']}s every rule",
            actions=_count(actions.values()),
        )
        self.expect(
            command.get("summary", self.session.actions["plan_create"]) == len(want),
            "the plan's tally counts every create",
            summary=command.get("summary"),
        )
        self.expect(
            self.session.count(self.prefix) == 0, "a dry run sent nothing: the tenant holds no rule"
        )

    def step_deploy(self) -> None:
        command = self.deploy("--all")
        self.expect(
            command.exit_code == 0,
            "deploy exits 0",
            exit_code=command.exit_code,
            message=command.get("message"),
        )
        rows = self.results_by_uuid(command)
        want = {rule.uuid for rule in self.rules}
        self.expect(set(rows) >= want, "every rule has a result", missing=sorted(want - set(rows)))
        for rule in self.rules:
            row = rows.get(rule.uuid, {})
            self.expect(
                row.get("status") == "deployed"
                and row.get("action") == self.session.actions["create"]
                and not row.get("error"),
                f"{rule.name}: created",
                row=_short(row),
            )
        self.expect(
            command.get("summary", self.session.actions["create"]) == len(want),
            "the tally counts every create",
            summary=command.get("summary"),
        )
        self.expect(command.get("summary", "failed") == 0, "no rule failed")
        self.expect(
            self.session.count(self.prefix) == len(want),
            "the tenant holds exactly the rules sent",
            count=self.session.count(self.prefix),
        )
        self.check_shards(self.rules)
        self.remember_ids(self.rules)
        self.workspace.commit("e2e: deployment state")

    def step_confirm(self) -> None:
        self.confirm_on_tenant(self.rules, what="after deploy")

    def step_confirm_drift(self) -> None:
        self.expect_in_sync(self.drift(), "after deploy")

    def step_idempotence(self) -> None:
        before = self.session.write_count() if self.session.has(COUNTS_WRITES) else None
        command = self.deploy("--all")
        self.expect(command.exit_code == 0, "redeploy exits 0", exit_code=command.exit_code)
        rows = self.results_by_uuid(command)
        actions = {
            uuid: row.get("action")
            for uuid, row in rows.items()
            if uuid in {r.uuid for r in self.rules}
        }
        if self.session.actions["create"] != self.session.actions["update"]:
            self.expect(
                not any(a == self.session.actions["create"] for a in actions.values()),
                "a redeploy creates nothing",
                actions=_count(actions.values()),
            )
        if self.session.has(UNCHANGED):
            self.expect(
                all(a == "unchanged" for a in actions.values()) and len(actions) == len(self.rules),
                "a redeploy reports every rule unchanged",
                actions=_count(actions.values()),
            )
            self.expect(
                command.get("summary", "unchanged") == len(self.rules),
                "the tally counts every rule unchanged",
                summary=command.get("summary"),
            )
        if before is not None and self.session.has(UNCHANGED):
            self.expect(
                self.session.write_count() == before,
                "a redeploy sent no write to the tenant",
                before=before,
                after=self.session.write_count(),
            )
        self.expect(
            self.session.count(self.prefix) == len(self.rules),
            "still one rule per rule file on the tenant",
        )
        for rule in self.rules:
            seen = self.session.read(rule)
            self.expect(
                seen.vendor_id == self.ids.get(rule.uuid),
                f"{rule.name}: the vendor id did not change",
                before=self.ids.get(rule.uuid),
                after=seen.vendor_id,
            )
        self.check_shards(self.rules)

    def _subset(self) -> list[RuleSpec]:
        return self.rules[: max(1, len(self.rules) // 3)]

    def step_update(self) -> None:
        subset = self._subset()
        for rule in subset:
            new = self.session.updated(rule)
            self.expect(
                new.query != rule.query or new.severity != rule.severity,
                "an update changes the rule",
            )
            self.replace(rule, new)
        changed = [r for r in self.rules if r.revision > 0]
        self.write_rules(changed)
        self.workspace.commit("e2e: update a subset")
        # No --all: the deploy reads the files the last commit changed.
        command = self.deploy()
        self.expect(
            command.exit_code == 0,
            "deploy of the changed rules exits 0",
            exit_code=command.exit_code,
        )
        planned = set((command.get("plan", default={}) or {}).get(self.session.platform, []))
        self.expect(
            planned == {r.uuid for r in changed},
            "only the changed rules are deployed",
            planned=len(planned),
            changed=len(changed),
        )
        rows = self.results_by_uuid(command)
        for rule in changed:
            row = rows.get(rule.uuid, {})
            self.expect(
                row.get("action") == self.session.actions["update"]
                and row.get("status") == "deployed",
                f"{rule.name}: updated",
                row=_short(row),
            )
        self.confirm_on_tenant(self.rules, what="after update")
        self.expect(
            self.session.count(self.prefix) == len(self.rules),
            "an update adds no rule on the tenant",
        )
        self.check_shards(self.rules)
        self.workspace.commit("e2e: deployment state")

    def step_update_drift(self) -> None:
        self.expect_in_sync(self.drift(), "after update")

    def step_drift_detect(self) -> None:
        target = self.rules[-1]
        self.session.tamper(target, "edit")
        seen = self.session.read(target)
        self.expect(
            self.session.normalise_query(seen.query) != self.session.normalise_query(target.query)
            or seen.enabled is not True,
            "the tamper changed the rule on the tenant",
            seen=_short(seen.brief()),
        )
        command = self.drift()
        self.expect(command.exit_code == 1, "drift exits 1", exit_code=command.exit_code)
        self.expect(
            command.get("failure", "code") == "drift_found",
            "drift's failure is drift_found",
            failure=command.get("failure"),
        )
        findings = command.get("findings", default=[]) or []
        found = {f.get("uuid"): f for f in findings if f.get("kind") == "rule"}
        self.expect(
            set(found) == {target.uuid},
            "drift names the tampered rule and no other",
            found=sorted(found),
        )
        self.expect(
            found.get(target.uuid, {}).get("state") == "drifted",
            "the tampered rule is drifted",
            state=found.get(target.uuid, {}).get("state"),
        )
        self.expect(bool(found.get(target.uuid, {}).get("differences")), "drift lists what differs")

    def step_drift_fix(self) -> None:
        target = self.rules[-1]
        # Normally `drift_detect` tampered with the rule; the fix does not depend on its verdict.
        if self.session.normalise_query(
            self.session.read(target).query
        ) == self.session.normalise_query(target.query):
            self.session.tamper(target, "edit")
        dry = self.run("drift", "fix", "--platform", self.session.platform, "--to", "tenant")
        self.expect(dry.exit_code == 0, "drift fix without --yes exits 0", exit_code=dry.exit_code)
        self.expect(
            self.session.normalise_query(self.session.read(target).query)
            != self.session.normalise_query(target.query),
            "drift fix without --yes writes nothing",
        )
        command = self.run(
            "drift", "fix", "--platform", self.session.platform, "--to", "tenant", "--yes"
        )
        self.expect(
            command.exit_code == 0,
            "drift fix --yes exits 0",
            exit_code=command.exit_code,
            message=command.get("message"),
        )
        fixes = [
            f for f in (command.get("fixes", default=[]) or []) if f.get("uuid") == target.uuid
        ]
        self.expect(
            len(fixes) == 1 and fixes[0].get("result") == "applied",
            "the fix of the tampered rule was applied",
            fixes=_short(fixes),
        )
        self.confirm_on_tenant(self.rules, what="after drift fix")
        self.expect_in_sync(self.drift(), "after drift fix")
        self.expect(
            self.session.count(self.prefix) == len(self.rules), "the fix leaves one rule per file"
        )
        self.check_shards(self.rules)
        self.workspace.commit("e2e: deployment state")

    def step_drift_missing(self) -> None:
        target = self.rules[-1]
        self.session.tamper(target, "delete")
        self.expect(
            not self.session.read(target).present, "the tamper deleted the rule on the tenant"
        )
        command = self.drift()
        self.expect(command.exit_code == 1, "drift exits 1", exit_code=command.exit_code)
        found = {
            f.get("uuid"): f
            for f in (command.get("findings", default=[]) or [])
            if f.get("kind") == "rule"
        }
        self.expect(
            found.get(target.uuid, {}).get("state") == "missing",
            "the deleted rule is missing",
            found=_short(found),
        )
        fix = self.run(
            "drift", "fix", "--platform", self.session.platform, "--to", "tenant", "--yes"
        )
        if self.session.has(RECREATES_LOST):
            self.expect(
                fix.exit_code == 0,
                "drift fix of a missing rule exits 0",
                exit_code=fix.exit_code,
                message=fix.get("message"),
            )
            self.confirm_on_tenant(self.rules, what="after fixing a missing rule")
            self.expect(
                self.session.count(self.prefix) == len(self.rules), "the fix creates the rule once"
            )
            self.expect_in_sync(self.drift(), "after fixing a missing rule")
            self.check_shards(self.rules)
            self.workspace.commit("e2e: deployment state")
        else:
            # The platform does not create again a rule it lost: the deploy fails that rule by name
            # and sends nothing that would duplicate it; the user forgets the id (below).
            mine = [f for f in (fix.get("fixes", default=[]) or []) if f.get("uuid") == target.uuid]
            self.expect(
                fix.exit_code == 1,
                "drift fix cannot bring a lost rule back: exit 1",
                exit_code=fix.exit_code,
                message=fix.get("message"),
            )
            self.expect(
                len(mine) == 1 and mine[0].get("result") == "failed",
                "the lost rule's fix failed",
                fix=_short(mine),
            )
            self.expect(
                not self.session.read(target).present,
                "and the rule is not created behind the recorded id",
            )
            self.expect(
                self.session.count(self.prefix) == len(self.rules) - 1, "no duplicate was created"
            )
        if not self.session.read(target).present:
            # The fix could not bring the rule back (reported above). Recover the way a user would,
            # so that the steps after this one test what they test: forget the lost id and deploy.
            self.note(recovered_by_hand=True)
            self.expect(
                not self.session.has(RECREATES_LOST),
                "a platform that recreates lost rules needs no recovery by hand",
            )
            shard = (
                self.workspace.root / ".opentide" / "states" / "deployment" / f"{target.uuid}.json"
            )
            if shard.is_file():
                shard.unlink()
            self.workspace.commit("e2e: forget the id of the lost rule")
            again = self.deploy("--all")
            self.expect(
                again.exit_code == 0,
                "a deploy creates the lost rule once its id is forgotten",
                exit_code=again.exit_code,
                message=again.get("message"),
            )
            self.expect(self.session.read(target).present, "the lost rule is on the tenant again")
            self.expect(self.session.count(self.prefix) == len(self.rules), "exactly once")
            self.check_shards(self.rules)
            self.workspace.commit("e2e: deployment state")

    def step_query(self) -> None:
        platform, tenant = self.session.platform, self.session.tenant
        adhoc = self.run(
            "query", "--platform", platform, "--tenant", tenant, self.session.query_for_test
        )
        self.expect(
            adhoc.exit_code == 0,
            "query exits 0",
            exit_code=adhoc.exit_code,
            message=adhoc.get("message"),
        )
        result = (adhoc.get("results", default=[{}]) or [{}])[0]
        self.expect(
            result.get("status") == "ok", "the tenant answered the query", result=_short(result)
        )
        self.expect(
            (result.get("row_count") or 0) >= 1,
            "the query returned rows",
            row_count=result.get("row_count"),
        )
        rule = self.rules[0]
        by_rule = self.run("query", "--platform", platform, "--tenant", tenant, "--rule", rule.uuid)
        self.expect(
            by_rule.exit_code == 0,
            "query --rule exits 0",
            exit_code=by_rule.exit_code,
            message=by_rule.get("message"),
        )
        self.expect(
            by_rule.get("results", 0, "status") == "ok",
            "the rule's query ran",
            result=_short(by_rule.get("results")),
        )

    def step_backtest(self) -> None:
        platform = self.session.platform
        plan = self.run("backtest", "--plan", "--uuid", self.rules[0].uuid, "--platform", platform)
        self.expect(plan.exit_code == 0, "backtest --plan exits 0", exit_code=plan.exit_code)
        command = self.run(
            "backtest",
            "--uuid",
            self.rules[0].uuid,
            "--platform",
            platform,
            "--window",
            "1d",
            "--no-base",
        )
        self.expect(
            command.exit_code in (0, 1),
            "backtest exits 0 or 1 (a gate verdict), not 2",
            exit_code=command.exit_code,
            message=command.get("message"),
        )
        result = (command.get("results", default=[{}]) or [{}])[0]
        self.expect(
            result.get("status") != "unreachable",
            "the tenant could be queried for the replay",
            status=result.get("status"),
            cause=result.get("cause"),
            reason=result.get("reason"),
        )
        self.expect(
            (result.get("queries_sent") or 0) >= 1,
            "the replay sent a query",
            result=_short(result.get("queries_sent")),
        )

    def step_disable(self) -> None:
        rule = self.rules[1]
        disabled = rule.with_status(STATUS_DISABLED)
        self.replace(rule, disabled)
        self.write_rules([disabled])
        self.workspace.commit("e2e: disable a rule")
        command = self.deploy()
        self.expect(
            command.exit_code == 0,
            "deploy of a DISABLEMENT status exits 0",
            exit_code=command.exit_code,
            message=command.get("message"),
        )
        row = self.results_by_uuid(command).get(rule.uuid, {})
        self.expect(
            row.get("action") == "disable" and row.get("status") == "deployed",
            f"{rule.name}: disabled",
            row=_short(row),
        )
        seen = self.session.read(rule)
        self.expect(seen.present, f"{rule.name}: a disabled rule stays on the tenant")
        self.expect(
            seen.enabled is False,
            f"{rule.name}: it is disabled on the tenant",
            seen=_short(seen.brief()),
        )
        others = [r for r in self.rules if r.uuid != rule.uuid and r.status == "PRODUCTION"]
        for other in others:
            self.expect(
                self.session.read(other).enabled is not False,
                f"{other.name}: the others stay enabled",
            )
        self.workspace.commit("e2e: deployment state")

    def step_disable_drift(self) -> None:
        self.expect_in_sync(self.drift(), "after disable")

    def step_delete(self) -> None:
        rule = self.rules[2]
        removed = rule.with_status(STATUS_REMOVED)
        self.replace(rule, removed)
        self.write_rules([removed])
        self.workspace.commit("e2e: delete a rule")
        command = self.deploy()
        self.expect(
            command.exit_code == 0,
            "deploy of a DELETION status exits 0",
            exit_code=command.exit_code,
            message=command.get("message"),
        )
        row = self.results_by_uuid(command).get(rule.uuid, {})
        self.expect(
            row.get("action") == "delete" and row.get("status") == "deployed",
            f"{rule.name}: deleted",
            row=_short(row),
        )
        self.expect(not self.session.read(rule).present, f"{rule.name}: gone from the tenant")
        self.check_shards([rule], present=False)
        self.workspace.commit("e2e: deployment state")

    def step_delete_drift(self) -> None:
        self.expect_in_sync(self.drift(), "after delete")

    def step_prune(self) -> None:
        rule = self.rules[3]
        self.workspace.remove_rule(rule)
        self.workspace.commit("e2e: remove a rule file")
        before = self.session.count(self.prefix)
        # Where no state is kept, only the run whose diff deleted the file can find the rule.
        scope = () if self.session.has(PRUNE_BY_DIFF) else ("--all",)
        plain = self.deploy(*scope)
        self.expect(
            plain.exit_code == 0, "a deploy without --prune exits 0", exit_code=plain.exit_code
        )
        self.expect(
            self.session.read(rule).present,
            "without --prune the rule of a removed file stays on the tenant",
        )
        self.expect(self.session.count(self.prefix) == before, "without --prune nothing is deleted")
        dry = self.deploy(*scope, "--prune", "--dry-run")
        self.expect(dry.exit_code == 0, "--prune dry run exits 0", exit_code=dry.exit_code)
        row = self.changes_by_uuid(dry).get(rule.uuid, {})
        self.expect(
            row.get("action") == "delete" and row.get("retired") is True,
            "the plan retires the rule of the removed file",
            row=_short(row),
        )
        self.expect(self.session.read(rule).present, "the --prune dry run deletes nothing")
        command = self.deploy(*scope, "--prune")
        self.expect(
            command.exit_code == 0,
            "deploy --prune exits 0",
            exit_code=command.exit_code,
            message=command.get("message"),
        )
        row = self.results_by_uuid(command).get(rule.uuid, {})
        self.expect(
            row.get("action") == "delete" and row.get("status") == "deployed",
            f"{rule.name}: retired",
            row=_short(row),
        )
        self.expect(not self.session.read(rule).present, f"{rule.name}: gone from the tenant")
        self.check_shards([rule], present=False)
        self.rules = [r for r in self.rules if r.uuid != rule.uuid]
        self.workspace.commit("e2e: deployment state")

    def step_stress_bulk(self) -> None:
        count = max(self.options.bulk_rules, BULK_LIMIT + 1)
        bulk = self.new_rules(count, 5000, prefix_tag="")
        self.write_rules(bulk)
        self.workspace.commit(f"e2e: {count} rules in one commit")
        before = self.session.count(self.prefix)
        writes = self.session.write_count() if self.session.has(COUNTS_WRITES) else None
        refused = self.deploy()
        self.expect(
            refused.exit_code == 2,
            "a deploy over max_changed_rules exits 2",
            exit_code=refused.exit_code,
        )
        self.expect(
            refused.get("failure", "code") == "deploy_bulk_refused",
            "its failure is deploy_bulk_refused",
            failure=refused.get("failure"),
        )
        self.expect(
            refused.get("failure", "argument") == "--allow-bulk",
            "it names --allow-bulk",
            failure=refused.get("failure"),
        )
        tenants = refused.get("bulk", "tenants", default=[]) or []
        self.expect(
            bool(tenants)
            and tenants[0].get("changes", 0) >= count
            and refused.get("bulk", "limit") == BULK_LIMIT,
            "bulk lists the tenant, its changes and the limit",
            bulk=_short(refused.get("bulk")),
        )
        self.expect(
            self.session.count(self.prefix) == before,
            "a refused bulk deploy sent nothing: the tenant is as it was",
        )
        if writes is not None:
            self.expect(self.session.write_count() == writes, "a refused bulk deploy sent no write")
        dry = self.deploy("--dry-run")
        self.expect(
            dry.exit_code == 0, "a dry run over the limit still exits 0", exit_code=dry.exit_code
        )
        self.expect(bool(dry.get("bulk")), "the dry run says the guard would stop a real run")
        allowed = self.deploy("--allow-bulk")
        self.expect(
            allowed.exit_code == 0,
            "deploy --allow-bulk exits 0",
            exit_code=allowed.exit_code,
            message=allowed.get("message"),
        )
        rows = self.results_by_uuid(allowed)
        done = [u for u in (b.uuid for b in bulk) if rows.get(u, {}).get("status") == "deployed"]
        self.expect(
            len(done) == count, "every bulk rule was deployed", deployed=len(done), wanted=count
        )
        self.expect(
            self.session.count(self.prefix) == before + count,
            "the tenant holds every bulk rule",
            count=self.session.count(self.prefix),
        )
        self.confirm_on_tenant([bulk[0], bulk[count // 2], bulk[-1]], what="bulk sample")
        self.check_shards(bulk[:3] + bulk[-3:])
        self.workspace.commit("e2e: deployment state")
        # A second run changes nothing: `--all` is exempt from the guard and sends nothing new.
        again = self.deploy("--all")
        self.expect(
            again.exit_code == 0,
            "--all over the limit needs no --allow-bulk",
            exit_code=again.exit_code,
        )
        self.expect(self.session.count(self.prefix) == before + count, "and creates nothing again")

    # ---------------------------------------------------------------- the runner

    def _run_step(self, name: str, body: Callable[[], None]) -> StepResult:
        result = StepResult(name=name, status=PASSED)
        self._current = result
        self._failures, self._checks = [], 0
        self._first_command = len(self.opentide.history)
        started = time.monotonic()
        try:
            body()
        except StepAbort:
            pass
        except Exception:
            self._failures.append("exception: " + traceback.format_exc(limit=6))
        result.seconds = round(time.monotonic() - started, 3)
        result.checks = self._checks
        result.failures = list(self._failures)
        result.status = FAILED if self._failures else PASSED
        keep = 6000 if self._failures else 1500
        result.commands = [c.report(keep) for c in self.opentide.history[self._first_command :]]
        if self._failures:
            log = self.session.request_log()
            if log is not None:
                result.details["tenant_requests_tail"] = log[-12:]
        self._current = None
        return result

    def _skip(self, name: str, reason: str) -> StepResult:
        return StepResult(name=name, status=SKIPPED, reason=reason)

    def run_all(self) -> list[StepResult]:
        """Every step in :data:`PLAN` order, the target's extras after the drift steps."""
        ordered: list[tuple[str, tuple[str, ...], Any, Callable[[], None]]] = []
        for plan in PLAN:
            ordered.append(
                (plan.name, plan.needs, plan.capability, getattr(self, f"step_{plan.name}"))
            )
            if plan.name == "drift_missing":
                for extra in self.extras.values():
                    ordered.append(
                        (extra.name, tuple(extra.needs), extra.capability, self._bind_extra(extra))
                    )
        results: list[StepResult] = []
        for name, needs, capability, body in ordered:
            blocked = next(
                (
                    n
                    for n in needs
                    if self.results.get(n) is None
                    or self.results[n].status not in (PASSED, FIXED_KNOWN_FAILURE)
                ),
                None,
            )
            capabilities = (capability,) if isinstance(capability, str) else tuple(capability or ())
            lacking = [c for c in capabilities if not self.session.has(c)]
            if blocked is not None:
                have = self.results.get(blocked)
                result = self._skip(
                    name, f"needs step {blocked!r}, which {have.status if have else 'did not run'}"
                )
            elif lacking:
                result = self._skip(name, f"the target has no capability {', '.join(lacking)}")
            else:
                self.log(f"  step {name} ...")
                result = self._known(name, self._run_step(name, body))
            self.results[name] = result
            results.append(result)
            self.log(
                f"  step {name}: {result.status}" + (f" ({result.reason})" if result.reason else "")
            )
            for failure in result.failures[:6]:
                self.log(
                    "      - "
                    + (
                        failure.splitlines()[-1]
                        if failure.startswith("exception:")
                        else failure.splitlines()[0]
                    )[:300]
                )
        return results

    def _known(self, name: str, result: StepResult) -> StepResult:
        """*result* of step *name* judged against the target's known failures.

        A listed step that failed is a ``known_failure`` (its failures stay in the report); one
        that passed is a ``fixed_known_failure``, which fails the run so that the entry goes.
        """
        reason = self.known_failures.get(name)
        if reason is None:
            return result
        if result.status == FAILED:
            result.status = KNOWN_FAILURE
            result.reason = reason
        elif result.status == PASSED:
            result.status = FIXED_KNOWN_FAILURE
            result.reason = (
                f"step {name!r} passed but is listed in known_failures ({reason}): "
                "the defect is fixed, remove the entry"
            )
        return result

    def _bind_extra(self, extra: ExtraStep) -> Callable[[], None]:
        return lambda: extra.run(self)


def _short(value: Any, limit: int = 400) -> Any:
    """*value* for a failure message: long text cut."""
    text = repr(value)
    return value if len(text) <= limit else text[:limit] + "..."


def _count(values: Any) -> dict[str, int]:
    """How many of each of *values*."""
    counted: dict[str, int] = {}
    for value in values:
        counted[str(value)] = counted.get(str(value), 0) + 1
    return counted
