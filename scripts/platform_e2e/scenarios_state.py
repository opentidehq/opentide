"""Deployment-state and concurrency steps: a checkout that lost its state, a pre-1.0 workspace,
two ``deploy`` processes at once.

Mixed into :class:`lifecycle.Lifecycle`. Each step works on rules of its own in a scratch workspace
(``scenario``) and leaves none on the tenant. The behaviour asserted is the documented one:
docs/usage/concepts/deployment-state.md and docs/cli/deploy-state.md (``deploy replay-state``,
``deploy migrate-state``, "Deleted rule files"); where the docs promise nothing, the step asserts
what a user would call safe: no rule twice on the tenant.
"""

from __future__ import annotations

import threading
from collections.abc import Callable
from typing import Any

from _util import count_by, short
from harness import ADOPTS_BY_MARKER, DRIFT, KEEPS_IDS, Command, git


def _barrier_run(calls: list[Callable[[], Command]]) -> list[Command]:
    """Run *calls* in threads released at the same moment: their commands, in call order."""
    barrier = threading.Barrier(len(calls))
    results: list[Command | None] = [None] * len(calls)

    def work(index: int) -> None:
        barrier.wait()
        results[index] = calls[index]()

    threads = [threading.Thread(target=work, args=(i,)) for i in range(len(calls))]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join()
    return [r for r in results if r is not None]


class StateScenarios:
    """``state_loss``, ``migrate_state``, ``concurrent_disjoint`` and ``concurrent_same``."""

    # ---------------------------------------------------------------- lost deployment state

    def step_state_loss(self) -> None:
        session = self.session
        keeps = session.has(KEEPS_IDS)
        with self.scenario("loss", rules=3) as scratch:
            workspace = scratch.workspace
            rules = list(scratch.rules)
            first = scratch.deploy("--all")
            self.require(first.exit_code == 0, "the rules deploy", message=first.get("message"))
            self.require(session.count(scratch.prefix) == 3, "the tenant holds the three rules")
            ids = {r.uuid: session.read(r).vendor_id for r in rules}
            before = {p.name: p.read_text(encoding="utf-8") for p in workspace.shard_files()}
            if keeps:
                self.expect(len(before) == 3, "a shard per rule", shards=sorted(before))
            else:
                self.expect(
                    not before, "the platform keeps no state: no shard", shards=sorted(before)
                )
            state_commit = workspace.commit("e2e: deployment state")
            # The state is lost: a checkout without the write-back commit.
            git(workspace.root, "reset", "-q", "--hard", "HEAD~1")
            self.expect(not workspace.shard_files(), "the checkout holds no shard")
            drift = scratch.drift()
            if keeps:
                self.expect(
                    drift.exit_code == 1 and drift.get("failure", "code") == "drift_found",
                    "drift without state: drift_found",
                    exit_code=drift.exit_code,
                )
                states = count_by(f.get("state") for f in drift.get("findings", default=[]) or [])
                self.expect(
                    states == {"not_deployed": 3},
                    "every rule is not_deployed (its state was lost)",
                    states=states,
                )
            elif session.has(DRIFT):
                self.expect_in_sync(drift, "no state to lose")
            replay = scratch.run("deploy", "replay-state", state_commit)
            self.expect(
                replay.exit_code == 0, "replay-state exits 0", message=replay.get("message")
            )
            self.expect(
                replay.get("state_commit") == state_commit, "it names the commit it replayed"
            )
            self.expect(
                replay.get("conflicts") == [], "no conflict", conflicts=replay.get("conflicts")
            )
            written = replay.get("written", default=[]) or []
            self.expect(
                len(written) == (3 if keeps else 0),
                "replay-state wrote the three shards" if keeps else "replay-state wrote nothing",
                written=len(written),
            )
            after = {p.name: p.read_text(encoding="utf-8") for p in workspace.shard_files()}
            self.expect(after == before, "the replayed shards are the ones that were lost")
            if session.has(DRIFT):
                self.expect_in_sync(scratch.drift(), "after replay-state")
            again = scratch.deploy("--all")
            self.expect(again.exit_code == 0, "a redeploy exits 0", message=again.get("message"))
            self.expect(
                session.count(scratch.prefix) == 3,
                "a redeploy after replay-state creates no second rule",
                count=session.count(scratch.prefix),
            )
            self.expect(
                {r.uuid: session.read(r).vendor_id for r in rules} == ids,
                "the vendor ids did not change",
            )
            # The state is lost and nothing replays it.
            self.expect(workspace.drop_state() == (3 if keeps else 0), "the shards are dropped")
            lost = scratch.deploy("--all")
            self.expect(
                lost.exit_code == 0, "deploy without state exits 0", message=lost.get("message")
            )
            count = session.count(scratch.prefix)
            if session.has(ADOPTS_BY_MARKER):
                # docs/cli/deploy-cleanup.md, "Rules found by their marker": each rule is found on
                # the tenant by its marker and adopted under the id it has.
                self.expect(
                    count == 3,
                    "without the state a deploy adopts each rule and creates none",
                    count=count,
                )
                rows = self.results_by_uuid(lost)
                self.expect(
                    all(rows.get(r.uuid, {}).get("adopted") is True for r in rules),
                    "every row says adopted",
                    rows=short(rows),
                )
                self.expect(
                    {r.uuid: workspace.bound_id(r.uuid, session.tenant) for r in rules} == ids,
                    "and records the ids the rules had",
                )
            elif keeps:
                # docs/usage/concepts/deployment-state.md, "Commit the shards": with no shard the
                # next deploy "creates a second live rule beside the first".
                self.expect(
                    count == 6,
                    "without the state a deploy creates a second rule per rule (documented)",
                    count=count,
                )
                new_ids = {workspace.bound_id(r.uuid, session.tenant) for r in rules}
                self.expect(
                    None not in new_ids and new_ids.isdisjoint(ids.values()),
                    "and records the new ids",
                    new=sorted(map(str, new_ids)),
                )
                self.note(duplicates_without_state=count - 3)
            else:
                self.expect(
                    count == 3,
                    "a platform that addresses its rules by name or uuid creates no duplicate",
                    count=count,
                )
                self.expect(not workspace.shard_files(), "and keeps no state")

    # ---------------------------------------------------------------- a pre-1.0 workspace

    def step_migrate_state(self) -> None:
        session = self.session
        keeps = session.has(KEEPS_IDS)
        marker = "rule_id:"
        with self.scenario("migrate", rules=1) as scratch:
            rule = scratch.rules[0]
            workspace = scratch.workspace
            tenant = session.tenant
            if keeps:
                # A rule the tenant holds, whose id an old workspace kept in the rule file.
                first = scratch.deploy("--all")
                self.require(first.exit_code == 0, "the rule deploys", message=first.get("message"))
                vendor_id = session.read(rule).vendor_id
                self.require(vendor_id is not None, "the tenant gives the rule an id")
                workspace.drop_state()
            else:
                vendor_id = f"legacy-{rule.uuid[:8]}"
            text = session.render_rule(rule)
            block = f"  {session.platform}:\n"
            self.require(block in text, "the rule file has its platform block to edit")
            legacy = text.replace(block, f"{block}    {marker}\n      {tenant}: {vendor_id}\n", 1)
            workspace.write_rule(rule, legacy)
            workspace.commit("e2e: a rule with its vendor id in the file")
            validate = scratch.run("validate")
            self.expect(validate.exit_code == 1, "validate refuses the rule: exit 1")
            self.expect(
                "external_id_in_rule" in validate.stdout,
                "validate reports external_id_in_rule",
                summary=validate.get("summary"),
            )
            deploy = scratch.deploy("--all")
            self.expect(deploy.exit_code == 1, "deploy refuses the rule: exit 1")
            self.expect(
                "external_id_in_rule" in deploy.stdout,
                "deploy names external_id_in_rule",
                message=short(deploy.get("message")),
            )
            self.expect(
                session.count(scratch.prefix) == (1 if keeps else 0),
                "the refused rule was not sent: the tenant is as it was",
            )
            migrate = scratch.run("deploy", "migrate-state")
            self.expect(
                migrate.exit_code == 0,
                "migrate-state exits 0",
                message=short(migrate.get("message")),
            )
            self.expect(
                migrate.get("errors", default=[]) in ([], None), "no rule failed to migrate"
            )
            text_now = workspace.rule_path(rule).read_text(encoding="utf-8")
            self.expect(marker not in text_now, "the id is gone from the rule file")
            if keeps:
                self.expect(
                    workspace.bound_id(rule.uuid, tenant) == str(vendor_id),
                    "the shard records the id the file held",
                    recorded=workspace.bound_id(rule.uuid, tenant),
                )
                self.expect(
                    bool(migrate.get("migrated")),
                    "migrate-state reports what it moved",
                    migrated=short(migrate.get("migrated")),
                )
            else:
                self.expect(
                    not workspace.shard_files(), "a platform with no vendor id stores nothing"
                )
                self.expect(
                    bool(migrate.get("unused")),
                    "the dropped key is reported as unused",
                    unused=short(migrate.get("unused")),
                )
            workspace.commit("e2e: migrated")
            again = scratch.run("deploy", "migrate-state")
            self.expect(again.exit_code == 0, "a second migrate-state exits 0")
            self.expect(not again.get("migrated"), "and has nothing left to move")
            redeploy = scratch.deploy("--all")
            self.expect(
                redeploy.exit_code == 0,
                "the migrated rule deploys",
                message=redeploy.get("message"),
            )
            row = self.results_by_uuid(redeploy).get(rule.uuid, {})
            if keeps:
                self.expect(
                    row.get("action") == session.actions["update"],
                    "the deploy updates the rule the id names (no create)",
                    row=short(row),
                )
            self.expect(
                session.count(scratch.prefix) == 1,
                "one rule on the tenant, however it got there",
                count=session.count(scratch.prefix),
            )
            if keeps:
                self.expect(
                    session.read(rule).vendor_id == vendor_id, "the rule kept its vendor id"
                )

    # ---------------------------------------------------------------- two deploys at once

    def step_concurrent_disjoint(self) -> None:
        session = self.session
        with self.scenario("par", rules=6) as scratch:
            rules = list(scratch.rules)
            halves = [rules[:3], rules[3:]]

            def deploy(half: list[Any]) -> Callable[[], Command]:
                args: list[str] = []
                for rule in half:
                    args += ["--uuid", rule.uuid]
                return lambda: scratch.deploy(*args)

            with self.timed("two disjoint deploys", rules=6):
                runs = _barrier_run([deploy(h) for h in halves])
            for index, run in enumerate(runs):
                self.expect(
                    run.exit_code == 0,
                    f"deploy {index + 1} exits 0",
                    exit_code=run.exit_code,
                    message=short(run.get("message")),
                )
            self.expect(
                session.count(scratch.prefix) == 6,
                "every rule is on the tenant exactly once",
                count=session.count(scratch.prefix),
            )
            self.confirm_on_tenant(rules, what="after two deploys at once")
            self.check_shards(rules, workspace=scratch.workspace)
            if session.has(KEEPS_IDS):
                self.expect(
                    len(scratch.workspace.shard_files()) == 6,
                    "a shard per rule: neither process lost the other's",
                    shards=len(scratch.workspace.shard_files()),
                )
            if session.has(DRIFT):
                self.expect_in_sync(scratch.drift(), "after two deploys at once")

    def step_concurrent_same(self) -> None:
        """Two ``deploy --all`` of the same new rules from one workspace at once.

        The second deploy waits for the first (docs/cli/deploy-results.md, "Two deploys of one
        workspace", #4023), so the step asks what a user would: no rule twice on the tenant, a
        clean result (a document and an exit code) from each process, and a workspace the next
        deploy puts right.
        """
        session = self.session
        with self.scenario("race", rules=4) as scratch:
            rules = list(scratch.rules)
            runs = _barrier_run([lambda: scratch.deploy("--all"), lambda: scratch.deploy("--all")])
            for index, run in enumerate(runs):
                self.expect(
                    run.json is not None and run.exit_code in (0, 1),
                    f"deploy {index + 1} ends cleanly: a document and exit 0 or 1",
                    exit_code=run.exit_code,
                    message=short(run.get("message")),
                )
            count = session.count(scratch.prefix)
            self.expect(
                count == len(rules),
                "no rule is created twice on the tenant",
                count=count,
                wanted=len(rules),
                outcomes=short([r.get("summary") for r in runs]),
            )
            self.check_shards(rules, workspace=scratch.workspace)
            settle = scratch.deploy("--all")
            self.expect(
                settle.exit_code == 0,
                "a deploy afterwards exits 0",
                message=short(settle.get("message")),
            )
            if count == len(rules):
                self.expect(
                    session.count(scratch.prefix) == len(rules), "and still holds each rule once"
                )
                if session.has(DRIFT):
                    self.expect_in_sync(scratch.drift(), "after the race")
