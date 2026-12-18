"""Steps on the surfaces around ``deploy``: the drift reports, the MCP server, an HTTP proxy.

Mixed into :class:`lifecycle.Lifecycle`. They work on rules of their own in a scratch workspace
(``scenario``) and leave none on the tenant.
"""

from __future__ import annotations

import json
import os
import shutil
from pathlib import Path
from typing import Any

import proxy
from _util import StepSkip, short
from harness import KEEPS_IDS, LIVE_VALIDATE, QUERY, Command
from mcp_client import McpClient, McpError
from targets._containers import free_port

#: The tools of docs/mcp/tools.md the step uses.
MCP_TOOLS = (
    "search",
    "validate_rule",
    "validation_report",
    "validate_query",
    "run_query",
    "deploy_rule",
    "deployment_status",
)


def _plan_rows(document: dict[str, Any]) -> list[tuple[Any, ...]]:
    """The rows of a deploy plan as comparable tuples (the MCP tool and the command agree)."""
    rows = document.get("changes") or []
    return sorted(
        (r.get("platform"), r.get("tenant"), r.get("uuid"), r.get("status"), r.get("action"))
        for r in rows
    )


class SurfaceScenarios:
    """``drift_reports``, ``mcp`` and ``proxy``."""

    # ---------------------------------------------------------------- drift's reports and options

    def step_drift_reports(self) -> None:
        session = self.session
        with self.scenario("report", rules=3) as scratch:
            first = scratch.deploy("--all")
            self.require(first.exit_code == 0, "the rules deploy", message=first.get("message"))
            scratch.workspace.commit("e2e: deployment state")
            root = scratch.root

            def files(name: str) -> tuple[Path, Path]:
                return root / "reports" / f"{name}.md", root / "reports" / f"{name}.json"

            # In sync: the reports say so and agree with --json.
            md, js = files("sync")
            direct = scratch.drift()
            self.expect_in_sync(direct, "in sync")
            written = scratch.drift("--format", "markdown", "--output", str(md))
            self.expect(written.exit_code == 0, "drift --format markdown --output exits 0")
            self.expect(md.is_file(), "the markdown report was written")
            text = md.read_text(encoding="utf-8") if md.is_file() else ""
            self.expect(
                text.startswith("<!-- opentide-drift -->"),
                "the markdown report starts with its marker",
                head=short(text[:60]),
            )
            self.expect(
                "0 objects out of step" in text or "in sync" in text.lower(),
                "and says nothing is out of step",
                head=short(text[:200]),
            )
            as_json = scratch.drift("--format", "json", "--output", str(js))
            self.expect(as_json.exit_code == 0, "drift --format json --output exits 0")
            report = self._read_json(js)
            self.expect(
                report.get("summary") == direct.get("summary"),
                "the json report's summary is the --json document's",
                report=short(report.get("summary")),
                document=short(direct.get("summary")),
            )
            self.expect(report.get("findings") == [], "the json report lists no finding")
            # Drifted: one rule edited on the tenant.
            target = scratch.rules[0]
            session.tamper(target, "edit")
            md, js = files("drifted")
            direct = scratch.drift()
            self.expect(direct.exit_code == 1, "drift exits 1", exit_code=direct.exit_code)
            self.expect(
                direct.get("failure", "code") == "drift_found", "its failure is drift_found"
            )
            md_run = scratch.drift("--format", "markdown", "--output", str(md))
            js_run = scratch.drift("--format", "json", "--output", str(js))
            self.expect(
                md_run.exit_code == 1 and js_run.exit_code == 1,
                "writing a report does not change the exit code",
                markdown=md_run.exit_code,
                json=js_run.exit_code,
            )
            text = md.read_text(encoding="utf-8") if md.is_file() else ""
            self.expect(
                text.startswith("<!-- opentide-drift -->")
                and target.name in text
                and target.uuid in text,
                "the markdown report names the drifted rule and its uuid",
                head=short(text[:300]),
            )
            self.expect(
                "Generated" in text or "nothing was written" in text.lower(),
                "and ends by saying it wrote nothing to a tenant",
                tail=short(text[-200:]),
            )
            report = self._read_json(js)
            self.expect(
                report.get("summary") == direct.get("summary"),
                "the json report's summary matches --json",
                report=short(report.get("summary")),
            )
            ours = {
                f.get("uuid"): (f.get("state"), [d.get("path") for d in f.get("differences", [])])
                for f in report.get("findings", [])
            }
            theirs = {
                f.get("uuid"): (f.get("state"), [d.get("path") for d in f.get("differences", [])])
                for f in direct.get("findings", default=[]) or []
            }
            self.expect(
                ours == theirs and set(ours) == {target.uuid},
                "and its findings: the one drifted rule, the same fields",
                report=short(ours),
                document=short(theirs),
            )
            self.expect(ours.get(target.uuid, ("", []))[0] == "drifted", "the rule is drifted")
            # --allow-drift: reported, not failed.
            allowed = scratch.drift("--allow-drift")
            self.expect(
                allowed.exit_code == 0 and allowed.get("failure") is None,
                "--allow-drift exits 0 with no failure",
                exit_code=allowed.exit_code,
            )
            self.expect(
                allowed.get("status") == "issues" and allowed.get("summary", "drifted") == 1,
                "but still says status issues and counts the drift",
                status=allowed.get("status"),
                summary=allowed.get("summary"),
            )
            # Narrowing.
            by_kind = scratch.drift("--kind", "rule")
            self.expect(
                by_kind.exit_code == 1 and by_kind.get("summary") == direct.get("summary"),
                "--kind rule compares the same rules",
            )
            by_tenant = scratch.drift("--tenant", session.tenant)
            self.expect(
                by_tenant.exit_code == 1 and by_tenant.get("summary") == direct.get("summary"),
                "--tenant <the tenant> compares the same rules",
            )
            twice = self.run(
                "drift",
                "--platform",
                session.platform,
                "--platform",
                session.platform,
                cwd=root,
            )
            self.expect(
                twice.get("summary") == direct.get("summary"),
                "a platform named twice counts once",
            )
            unknown = scratch.drift("--tenant", "no-such-tenant")
            self.expect(
                unknown.exit_code == 2, "an unknown --tenant exits 2", exit_code=unknown.exit_code
            )
            self.expect(
                unknown.get("failure", "code") == "usage_invalid_value"
                and unknown.get("failure", "argument") == "--tenant",
                "usage_invalid_value on --tenant",
                failure=unknown.get("failure"),
            )
            self.expect(
                session.tenant in str(unknown.get("message")),
                "the message names the configured tenant",
                message=short(unknown.get("message")),
            )
            bad_kind = scratch.drift("--kind", "no-such-kind")
            self.expect(
                bad_kind.exit_code == 2
                and str(bad_kind.get("failure", "code")).startswith("usage_"),
                "an unknown --kind is a usage error",
                exit_code=bad_kind.exit_code,
                failure=bad_kind.get("failure"),
            )
            bad_format = scratch.drift("--format", "html")
            self.expect(
                bad_format.exit_code == 2
                and str(bad_format.get("failure", "code")).startswith("usage_"),
                "an unknown --format is a usage error",
                exit_code=bad_format.exit_code,
            )
            blocker = root / "not-a-folder"
            blocker.write_text("x", encoding="utf-8")
            unwritable = scratch.drift("--format", "markdown", "--output", str(blocker / "d.md"))
            self.expect(
                unwritable.exit_code == 2,
                "a report that cannot be written exits 2 (not 1: nothing finished)",
                exit_code=unwritable.exit_code,
                failure=unwritable.get("failure"),
            )

    @staticmethod
    def _read_json(path: Path) -> dict[str, Any]:
        try:
            value = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return {}
        return value if isinstance(value, dict) else {}

    # ---------------------------------------------------------------- the MCP server

    def _mcp(self, scratch: Any, env: dict[str, str | None] | None = None) -> McpClient:
        process = self.opentide.spawn("mcp", "start", cwd=scratch.root, env=env)
        client = McpClient(process)
        self._mcp_clients.append(client)
        return client

    def step_mcp(self) -> None:
        session = self.session
        platform, tenant = session.platform, session.tenant
        self._mcp_clients: list[McpClient] = []
        try:
            with self.scenario("mcp", rules=3) as scratch:
                self._mcp_session(scratch, platform, tenant)
        finally:
            for client in self._mcp_clients:
                client.close()

    def _mcp_session(self, scratch: Any, platform: str, tenant: str) -> None:
        session = self.session
        rules = list(scratch.rules)
        client = self._mcp(scratch)
        try:
            info = client.initialize()
        except McpError as error:
            self.require(False, f"initialize failed: {error}")
        self.expect(
            (info.get("serverInfo") or {}).get("name") == "opentide",
            "the server says it is opentide",
            info=short(info.get("serverInfo")),
        )
        tools = {t["name"]: t for t in client.list_tools()}
        missing = [name for name in MCP_TOOLS if name not in tools]
        self.expect(not missing, "tools/list holds the documented tools", missing=missing)
        for name in ("search", "deployment_status", "validate_query"):
            hints = (tools.get(name) or {}).get("annotations") or {}
            self.expect(
                hints.get("readOnlyHint") is True, f"{name} is annotated read only", hints=hints
            )
        self.expect(
            ((tools.get("deploy_rule") or {}).get("annotations") or {}).get("readOnlyHint")
            is False,
            "deploy_rule is not annotated read only",
        )
        # The dry run says what the command line's dry run says.
        cli_plan = scratch.deploy("--dry-run", "--uuid", rules[0].uuid)
        payload, is_error = client.call(
            "deploy_rule", uuid=rules[0].uuid, platform=platform, dry_run=True
        )
        self.expect(not is_error, "deploy_rule dry_run is an answer, not an error")
        self.expect(
            payload.get("action") == "dry-run" and payload.get("would_deploy") is True,
            "it is a dry run that would deploy",
            payload=short({k: payload.get(k) for k in ("action", "would_deploy", "message")}),
        )
        self.expect(
            _plan_rows(payload) == _plan_rows(cli_plan.json or {}) and bool(_plan_rows(payload)),
            "the plan is the command line's plan",
            mcp=short(_plan_rows(payload)),
            cli=short(_plan_rows(cli_plan.json or {})),
        )
        self.expect(
            payload.get("plan") == (cli_plan.get("plan")),
            "and so is its per-platform list of rules",
        )
        self.expect(session.count(scratch.prefix) == 0, "a dry run sent nothing")
        # A real deploy through the tool, then again.
        payload, is_error = client.call(
            "deploy_rule", uuid=rules[0].uuid, platform=platform, dry_run=False
        )
        self.expect(
            not is_error and payload.get("action") == "deploy",
            "deploy_rule dry_run=false deploys",
            payload=short(payload),
        )
        self.expect(session.read(rules[0]).present, "the rule is on the tenant")
        self.confirm_on_tenant(rules[:1], what="after the MCP deploy")
        status, is_error = client.call("deployment_status", uuid=rules[0].uuid)
        self.expect(
            not is_error and status.get("found") is True, "deployment_status finds the rule"
        )
        entry = (status.get("platforms") or {}).get(platform, {})
        if session.has(KEEPS_IDS):
            vendor = session.read(rules[0]).vendor_id
            self.expect(
                entry.get("rule_id") == vendor
                and entry.get("rule_id") == scratch.workspace.bound_id(rules[0].uuid, tenant),
                "deployment_status gives the id the tenant and the shard hold",
                status=short(entry),
                tenant=vendor,
            )
        else:
            self.expect(
                bool(entry.get("note")),
                "deployment_status says the platform keeps no state",
                status=short(entry),
            )
        payload, is_error = client.call(
            "deploy_rule", uuid=rules[0].uuid, platform=platform, dry_run=False
        )
        self.expect(not is_error, "deploying the same rule again is not an error")
        self.expect(
            session.count(scratch.prefix) == 1,
            "and creates no second rule",
            count=session.count(scratch.prefix),
        )
        # The tenant checks through the tools match the command line's.
        cli_deploy = scratch.deploy("--uuid", rules[1].uuid, "--uuid", rules[2].uuid)
        self.expect(cli_deploy.exit_code == 0, "the command line deploys the other rules")
        if session.has(LIVE_VALIDATE):
            cli = scratch.run("validate", "query", "--live", "--platform", platform)
            payload, is_error = client.call(
                "validate_query", query="x", platform=platform, live=True
            )
            self.expect(
                not is_error and payload.get("valid") is True and cli.get("ok") is True,
                "validate_query live and the command both pass",
                mcp=short({k: payload.get(k) for k in ("valid", "status", "message")}),
            )
            self.expect(
                payload.get("queries_validated") == cli.get("queries_validated"),
                "they validated the same number of queries",
                mcp=payload.get("queries_validated"),
                cli=cli.get("queries_validated"),
            )
        if session.has(QUERY):
            cli = scratch.run(
                "query", "--platform", platform, "--tenant", tenant, session.query_for_test
            )
            payload, is_error = client.call(
                "run_query",
                query=session.query_for_test,
                platform=platform,
                tenant=tenant,
                live=True,
            )
            self.expect(
                not is_error and payload.get("status") == "completed",
                "run_query live completes",
                payload=short({k: payload.get(k) for k in ("status", "message")}),
            )
            self.expect(
                (payload.get("row_count") or 0) >= 1
                and payload.get("row_count") == cli.get("row_count"),
                "and returns the rows the command returns",
                mcp=payload.get("row_count"),
                cli=cli.get("row_count"),
            )
            refused, is_error = client.call(
                "run_query", query=session.query_for_test, platform=platform
            )
            self.expect(
                is_error and refused.get("status") == "failed",
                "run_query without live refuses and sends nothing",
                payload=short(refused),
            )
        missing_rule, is_error = client.call(
            "deploy_rule", uuid="00000000-0000-4000-8000-00000000dead", platform=platform
        )
        self.expect(
            is_error and missing_rule.get("action") == "error",
            "deploy_rule of an unknown rule is an error as data",
            payload=short(missing_rule),
        )
        self.expect(not client.stray, "stdout held nothing but JSON-RPC", stray=client.stray[:3])
        code = client.close()
        self.expect(code == 0, "the server ends cleanly when stdin closes", exit_code=code)
        # With a refused credential the tool fails as data and writes nothing.
        names = session.credential_env
        wrong = {name: f"e2e-wrong-{name.lower()}" for name in names}
        refused_client = self._mcp(scratch, wrong)
        refused_client.initialize()
        before = session.count(scratch.prefix)
        extra = scratch.add_rules(1, 7200)[0]
        payload, is_error = refused_client.call(
            "deploy_rule", uuid=extra.uuid, platform=platform, dry_run=False
        )
        self.expect(
            is_error
            and payload.get("action") == "error"
            and payload.get("error") == "deployment_failed",
            "deploy_rule with a refused credential: isError, deployment_failed",
            payload=short(payload),
        )
        self.expect(session.count(scratch.prefix) == before, "and nothing was written")
        self.expect(not refused_client.stray, "the stream stayed clean on a failure too")

    # ---------------------------------------------------------------- an HTTP proxy

    def step_proxy(self) -> None:
        session = self.session
        platform = session.platform
        if shutil.which("docker") is None:
            raise StepSkip("docker is not installed: no proxy container")
        toml = session.proxied_toml(proxy.TENANT_HOST)
        self.require(toml != session.platform_toml, "the proxied toml names the tenant another way")
        port = free_port()
        prefix = os.environ.get("E2E_CONTAINER_PREFIX", "opentide-e2e")
        with (
            proxy.running(self.workdir, port, self.log, prefix) as server,
            self.scenario("proxy", toml=toml, rules=3) as scratch,
        ):
            rules = list(scratch.rules)

            def seen() -> int:
                return len(server.requests())

            flag = ["--proxy", server.url]
            retries: list[str] = []

            def via(*args: str) -> Command:
                """A run through the proxy, run again once when the proxy closed a connection
                opentide meant to reuse ("closed before message completed"): a race between
                the two, recorded in the step's details. opentide sends a read again itself
                (#4025); a create is never sent twice, so a run that failed on one is run
                again here."""
                done = self.run(*flag, *args, cwd=scratch.root)
                if done.exit_code != 0 and "closed before message completed" in done.stdout:
                    retries.append(args[0])
                    done = self.run(*flag, *args, cwd=scratch.root)
                return done

            # Without --proxy the tenant's name resolves nowhere: nothing reaches it.
            direct = scratch.deploy("--all")
            self.expect(direct.exit_code == 1, "without --proxy the tenant cannot be found")
            self.expect(session.count(scratch.prefix) == 0, "and nothing was written")
            self.expect(seen() == 0, "and the proxy saw nothing")
            deploy = via("deploy", "--strategy", "RELEASE", "--platform", platform, "--all")
            self.expect(
                deploy.exit_code == 0,
                "deploy through --proxy exits 0",
                message=short(deploy.get("message")),
            )
            self.expect(session.count(scratch.prefix) == 3, "and creates each rule once")
            after_deploy = seen()
            # over HTTPS the proxy sees one CONNECT per connection, and opentide reuses one
            tunnelled = any("CONNECT" in line for line in server.requests())
            self.expect(
                after_deploy >= (1 if tunnelled else 3),
                "the proxy logged the deploy's requests to the tenant (or their tunnel)",
                requests=after_deploy,
            )
            self.expect(
                any(w in line for line in server.requests() for w in ("POST", "PUT", "CONNECT")),
                "among them a write (or the tunnel that carries it)",
                lines=short(server.requests()[:3]),
            )
            scratch.workspace.commit("e2e: deployment state")
            drift = via("drift", "--platform", platform)
            self.expect_in_sync(drift, "through the proxy")
            after_drift = seen()
            self.expect(after_drift > after_deploy, "drift went through the proxy")
            skipped = dict(session.proxy_skips)
            if skipped:
                self.note(proxy_skips=skipped)
            if session.has(QUERY) and "query" not in skipped:
                query = via(
                    "query",
                    "--platform",
                    platform,
                    "--tenant",
                    session.tenant,
                    session.query_for_test,
                )
                self.expect(query.exit_code == 0, "query through --proxy exits 0")
                self.expect(
                    (query.get("row_count") or 0) >= 1,
                    "and returns rows",
                    row_count=query.get("row_count"),
                )
                self.expect(seen() > after_drift, "query went through the proxy")
            if session.has(LIVE_VALIDATE) and "validate" not in skipped:
                validate = via("validate", "query", "--live", "--platform", platform)
                self.expect(validate.exit_code == 0, "validate query --live through --proxy passes")
            doctor = via("doctor", "--live")
            checks = {
                c.get("code"): c.get("status") for c in doctor.get("checks", default=[]) or []
            }
            self.expect(
                checks.get("connectivity") == "pass" and checks.get("proxy") == "pass",
                "doctor --live: connectivity and the proxy check pass",
                checks=short({k: checks.get(k) for k in ("connectivity", "proxy")}),
            )
            # The variable does what the flag does.
            before = seen()
            env_run = scratch.drift(env={"OPENTIDE_PROXY": server.url})
            self.expect(env_run.exit_code == 0, "OPENTIDE_PROXY works as --proxy")
            self.expect(seen() > before, "and the proxy saw it")
            # A proxy that is not there is not bypassed.
            dead = self.run(
                "--proxy",
                "http://127.0.0.1:1",
                "drift",
                "--platform",
                platform,
                cwd=scratch.root,
            )
            self.expect(
                dead.exit_code == 1 and dead.get("summary", "in_sync") == 0,
                "a dead proxy fails the run: the tenant is not reached around it",
                exit_code=dead.exit_code,
                summary=dead.get("summary"),
            )
            self.expect(session.count(scratch.prefix) == len(rules), "the tenant is as it was")
            self.note(proxy_retries=retries, proxy_requests=seen())
