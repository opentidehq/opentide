"""Steps of volume and repetition: a large bulk made, read back, updated and deleted, and cycles.

Mixed into :class:`lifecycle.Lifecycle`. ``--bulk-rules`` sizes the bulk (the nightly runs 200: a
tenant's listing is paged long before that), ``--cycles`` how often ``cycles`` repeats. Every phase
is timed (``Lifecycle.timed``): the seconds, and the rules a second where a count applies, are in
the step's ``details.timings`` and in the report's tables.
"""

from __future__ import annotations

from typing import Any

from _util import StepSkip, short
from harness import DRIFT, KEEPS_IDS, STATUS_REMOVED

#: ``deploy``'s default ``max_changed_rules``.
BULK_LIMIT = 50


class ScaleScenarios:
    """``cycles``, ``stress_bulk``, ``stress_readback``, ``stress_update`` and ``stress_delete``."""

    #: The bulk rules (``stress_bulk`` fills it, the steps after it work on it).
    bulk: tuple[Any, ...] = ()

    # ---------------------------------------------------------------- cycles

    def step_cycles(self) -> None:
        count = self.options.cycles
        if count <= 0:
            raise StepSkip("--cycles is 0")
        session = self.session
        for cycle in range(1, count + 1):
            subset = self._subset()
            for rule in subset:
                self.replace(rule, session.updated(rule))
            changed = [r for r in self.rules if r.uuid in {s.uuid for s in subset}]
            self.write_rules(changed)
            self.workspace.commit(f"e2e: cycle {cycle}")
            with self.timed(f"cycle {cycle}: update", rules=len(changed)):
                update = self.deploy()
            rows = self.results_by_uuid(update)
            self.expect(
                update.exit_code == 0
                and all(
                    rows.get(r.uuid, {}).get("action") == session.actions["update"]
                    and rows.get(r.uuid, {}).get("status") == "deployed"
                    for r in changed
                ),
                f"cycle {cycle}: the changed rules are updated",
                exit_code=update.exit_code,
                rows=short({u: (r.get("action"), r.get("status")) for u, r in rows.items()}),
            )
            self.confirm_on_tenant(changed, what=f"cycle {cycle}")
            self.workspace.commit(f"e2e: cycle {cycle} state")
            with self.timed(f"cycle {cycle}: redeploy", rules=len(self.rules)):
                again = self.deploy("--all")
            self.expect(again.exit_code == 0, f"cycle {cycle}: the redeploy exits 0")
            self.expect(
                not any(
                    row.get("action") == session.actions["create"]
                    for row in self.results_by_uuid(again).values()
                )
                or session.actions["create"] == session.actions["update"],
                f"cycle {cycle}: the redeploy creates nothing",
            )
            held = session.count(self.prefix)
            self.expect(
                held == len(self.rules),
                f"cycle {cycle}: one rule per file on the tenant",
                count=held,
                rules=len(self.rules),
                **self.strays(held),
            )
            if session.has(DRIFT):
                with self.timed(f"cycle {cycle}: drift", rules=len(self.rules)):
                    drift = self.drift()
                self.expect_in_sync(drift, f"cycle {cycle}")
            self.check_shards(self.rules)
            self.workspace.commit(f"e2e: cycle {cycle} deployment state")
        self.note(cycles=count)

    # ---------------------------------------------------------------- the bulk

    def step_stress_bulk(self) -> None:
        count = max(self.options.bulk_rules, BULK_LIMIT + 1)
        bulk = self.new_rules(count, 5000, prefix_tag="")
        self.bulk = bulk
        self._bulk_before = self.session.count(self.prefix)
        self.write_rules(bulk)
        self.workspace.commit(f"e2e: {count} rules in one commit")
        before = self._bulk_before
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
            bulk=short(refused.get("bulk")),
        )
        self.expect(
            self.session.count(self.prefix) == before,
            "a refused bulk deploy sent nothing: the tenant is as it was",
        )
        dry = self.deploy("--dry-run")
        self.expect(
            dry.exit_code == 0, "a dry run over the limit still exits 0", exit_code=dry.exit_code
        )
        self.expect(bool(dry.get("bulk")), "the dry run says the guard would stop a real run")
        with self.timed("create", rules=count):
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
            all(rows.get(b.uuid, {}).get("action") == self.session.actions["create"] for b in bulk),
            "as a create",
        )
        self.expect(
            self.session.count(self.prefix) == before + count,
            "the tenant holds every bulk rule",
            count=self.session.count(self.prefix),
        )
        self.workspace.commit("e2e: deployment state")
        # A second run changes nothing: `--all` is exempt from the guard and sends nothing new.
        with self.timed("redeploy", rules=len(self.rules) + count):
            again = self.deploy("--all")
        self.expect(
            again.exit_code == 0,
            "--all over the limit needs no --allow-bulk",
            exit_code=again.exit_code,
        )
        self.expect(self.session.count(self.prefix) == before + count, "and creates nothing again")

    def strays(self, held: int) -> dict[str, Any]:
        """When the tenant holds another number of the run's rules than the run has files: what
        it holds, where the session can list it (``names(prefix)``), for the report."""
        lister = getattr(self.session, "names", None)
        if held == len(self.rules) or lister is None:
            return {}
        return {"held": sorted(lister(self.prefix))[:60]}

    def _sample(self, rules: list, size: int = 20) -> list:
        """About *size* rules spread over *rules*, first and last included."""
        if len(rules) <= size:
            return list(rules)
        step = (len(rules) - 1) / (size - 1)
        return [rules[round(i * step)] for i in range(size)]

    def step_stress_readback(self) -> None:
        session = self.session
        bulk, before = self.bulk, self._bulk_before
        # The tenant's own listing, in full (paged where the product pages).
        with self.timed("tenant listing", rules=len(bulk)):
            held = session.count(self.prefix)
        self.expect(
            held == before + len(bulk),
            "the tenant lists every rule: the main ones and the bulk",
            held=held,
            wanted=before + len(bulk),
        )
        self.confirm_on_tenant(self._sample(bulk), what="bulk sample")
        if session.has(KEEPS_IDS):
            shards = {p.stem for p in self.workspace.shard_files()}
            self.expect(
                {b.uuid for b in bulk} <= shards,
                "a shard for every bulk rule",
                missing=len({b.uuid for b in bulk} - shards),
            )
            self.check_shards(self._sample(bulk, 10))
        if session.has(DRIFT):
            # opentide's own read of the whole tenant: every rule, however many pages.
            with self.timed("drift", rules=len(bulk) + len(self.rules)):
                drift = self.drift()
            self.expect_in_sync(drift, "after the bulk")
            self.expect(
                (drift.get("summary", "in_sync", default=0) or 0) >= len(bulk),
                "drift compared every bulk rule",
                in_sync=drift.get("summary", "in_sync"),
                wanted=len(bulk),
            )

    def step_stress_update(self) -> None:
        session = self.session
        bulk, before = self.bulk, self._bulk_before
        changed = []
        for rule in bulk:
            new = session.updated(rule)
            changed.append(new)
        self.expect(
            changed[0].query != bulk[0].query or changed[0].severity != bulk[0].severity,
            "an update changes the rule",
        )
        self.bulk = changed
        self.write_rules(changed)
        self.workspace.commit(f"e2e: {len(changed)} rules updated")
        refused = self.deploy()
        self.expect(
            refused.get("failure", "code") == "deploy_bulk_refused",
            "a bulk update is guarded like a bulk create",
            failure=refused.get("failure"),
        )
        with self.timed("update", rules=len(changed)):
            command = self.deploy("--allow-bulk")
        self.expect(
            command.exit_code == 0,
            "the bulk update exits 0",
            exit_code=command.exit_code,
            message=command.get("message"),
        )
        rows = self.results_by_uuid(command)
        updated = [
            c
            for c in changed
            if rows.get(c.uuid, {}).get("action") == session.actions["update"]
            and rows.get(c.uuid, {}).get("status") == "deployed"
        ]
        self.expect(
            len(updated) == len(changed),
            "every bulk rule was updated",
            updated=len(updated),
            wanted=len(changed),
        )
        self.expect(
            session.count(self.prefix) == before + len(changed),
            "the update added no rule on the tenant",
            count=session.count(self.prefix),
        )
        self.confirm_on_tenant(self._sample(changed), what="after the bulk update")
        self.workspace.commit("e2e: deployment state")
        if session.has(DRIFT):
            with self.timed("drift", rules=len(changed) + len(self.rules)):
                drift = self.drift()
            self.expect_in_sync(drift, "after the bulk update")

    def step_stress_delete(self) -> None:
        session = self.session
        bulk, before = self.bulk, self._bulk_before
        removed = [rule.with_status(STATUS_REMOVED) for rule in bulk]
        self.bulk = removed
        self.write_rules(removed)
        self.workspace.commit(f"e2e: {len(removed)} rules removed")
        with self.timed("delete", rules=len(removed)):
            command = self.deploy("--allow-bulk")
        self.expect(
            command.exit_code == 0,
            "the bulk delete exits 0",
            exit_code=command.exit_code,
            message=command.get("message"),
        )
        rows = self.results_by_uuid(command)
        gone = [
            r
            for r in removed
            if rows.get(r.uuid, {}).get("action") == "delete"
            and rows.get(r.uuid, {}).get("status") == "deployed"
        ]
        self.expect(
            len(gone) == len(removed),
            "every bulk rule was deleted",
            deleted=len(gone),
            wanted=len(removed),
        )
        with self.timed("tenant listing", rules=before):
            held = session.count(self.prefix)
        self.expect(
            held == before,
            "the tenant is back to the rules it held before the bulk",
            held=held,
            wanted=before,
        )
        for rule in self._sample(removed, 8):
            self.expect(not session.read(rule).present, f"{rule.name}: gone from the tenant")
        if session.has(KEEPS_IDS):
            shards = {p.stem for p in self.workspace.shard_files()}
            self.expect(
                not ({r.uuid for r in removed} & shards),
                "no shard is left for a deleted rule",
            )
        self.workspace.commit("e2e: deployment state")
        if session.has(DRIFT):
            self.expect_in_sync(self.drift(), "after the bulk delete")
