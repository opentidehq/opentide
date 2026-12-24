"""Unit tests of the harness's pure parts (no process, no OPENTIDE_BIN).

Run: ``python3 -I -m unittest discover -s scripts/platform_e2e/tests``.
"""

from __future__ import annotations

import contextlib
import io
import json
import sys
import tempfile
import unittest
import unittest.mock as mock
from pathlib import Path
from typing import ClassVar

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import _util
import harness
import lifecycle
import mcp_client
import plan
import proxy
import report
import run
import targets


class CommandTests(unittest.TestCase):
    def command(self, document: object) -> harness.Command:
        return harness.Command(["opentide"], 0, "", "", 0.1, json=document)

    def test_get_walks_keys_and_indexes(self) -> None:
        command = self.command({"results": [{"action": "create"}]})
        self.assertEqual(command.get("results", 0, "action"), "create")

    def test_get_returns_the_default_where_the_path_is_absent(self) -> None:
        command = self.command({"results": []})
        self.assertIsNone(command.get("results", 0, "action"))
        self.assertEqual(command.get("nope", default=7), 7)
        self.assertEqual(self.command(None).get("a", default="d"), "d")

    def test_report_cuts_long_output(self) -> None:
        command = harness.Command(["opentide"], 1, "x" * 100, "", 0.0)
        cut = command.report(limit=10)
        self.assertTrue(cut["stdout"].startswith("x" * 10))
        self.assertIn("90 more bytes", cut["stdout"])


class WorkspaceTests(unittest.TestCase):
    def test_a_workspace_is_a_git_checkout_with_its_state_readable(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            workspace = harness.Workspace(Path(directory) / "ws", "sysdig")
            rule = harness.RuleSpec(
                "11111111-1111-4111-8111-111111111111", "p rule 1", "q", "low", 1
            )
            workspace.write_rule(rule, "name: p rule 1\n")
            self.assertEqual(len(workspace.commit("add")), 40)
            self.assertTrue(workspace.rule_path(rule).is_file())
            self.assertIsNone(workspace.shard(rule.uuid))
            self.assertIsNone(workspace.bound_id(rule.uuid, "lab"))
            state = Path(directory) / "ws" / ".opentide" / "states" / "deployment"
            state.mkdir(parents=True)
            (state / f"{rule.uuid}.json").write_text(
                json.dumps({"platforms": {"sysdig": {"lab": {"id": 42, "name": "n"}}}})
            )
            self.assertEqual(workspace.bound_id(rule.uuid, "lab"), "42")
            (state / f"{rule.uuid}.json").write_text(
                json.dumps({"platforms": {"sysdig": {"lab": "cs-rule-1"}}})
            )
            self.assertEqual(workspace.bound_id(rule.uuid, "lab"), "cs-rule-1")
            workspace.remove_rule(rule)
            self.assertFalse(workspace.rule_path(rule).exists())


class RuleTests(unittest.TestCase):
    def test_with_status_changes_only_the_status(self) -> None:
        rule = harness.RuleSpec("u", "n", "q", "low", 3, revision=2)
        disabled = rule.with_status(harness.STATUS_DISABLED)
        self.assertEqual(disabled.status, "DISABLED")
        self.assertEqual((disabled.uuid, disabled.revision), ("u", 2))

    def test_observed_brief_leaves_raw_out(self) -> None:
        observed = harness.Observed(present=True, query="q", raw={"big": 1})
        self.assertNotIn("raw", observed.brief())
        self.assertTrue(observed.brief()["present"])


class RunTests(unittest.TestCase):
    def test_headline_is_the_first_line_or_an_exceptions_last(self) -> None:
        self.assertEqual(run._headline("a check failed\nmore"), "a check failed")
        trace = "exception: boom\nTraceback...\n  File x\nValueError: bad"
        self.assertEqual(run._headline(trace), "exception: ValueError: bad")

    def test_the_registry_names_every_target_once_and_covers_the_plan(self) -> None:
        found = targets.registry()
        self.assertEqual(
            sorted(found),
            [
                "elastic-8.19",
                "elastic-8.19-trial",
                "elastic-9.5",
                "elastic-9.5-trial",
                "graylog-6.3",
                "graylog-7.2",
                "splunk-10.6",
                "splunk-9.4",
            ],
        )
        for name, target in found.items():
            self.assertEqual(name, target.name)
        names = [step.name for step in lifecycle.PLAN]
        self.assertEqual(len(names), len(set(names)))
        for step in lifecycle.PLAN:
            self.assertTrue(hasattr(lifecycle.Lifecycle, f"step_{step.name}"), step.name)
            for need in step.needs:
                self.assertIn(need, names[: names.index(step.name)])
            for capability in (
                (step.capability,) if isinstance(step.capability, str) else step.capability or ()
            ):
                self.assertIn(capability, harness.ALL_CAPABILITIES, step.name)

    def test_the_documented_steps_are_the_plan(self) -> None:
        readme = (Path(__file__).resolve().parents[1] / "README.md").read_text(encoding="utf-8")
        for step in lifecycle.PLAN:
            self.assertIn(f"| `{step.name}` |", readme, step.name)


class KnownFailureTests(unittest.TestCase):
    def cycle(self, known: dict[str, str]) -> lifecycle.Lifecycle:
        session = mock.MagicMock()
        session.extra_steps.return_value = []
        return lifecycle.Lifecycle(
            session, mock.MagicMock(), mock.MagicMock(), lifecycle.Options(), lambda _: None, known
        )

    def result(self, status: str) -> lifecycle.StepResult:
        return lifecycle.StepResult(name="confirm_drift", status=status, failures=["x"])

    def test_a_listed_step_that_fails_is_a_known_failure_and_does_not_fail_the_run(self) -> None:
        cycle = self.cycle({"confirm_drift": "why, TODO-ISSUE"})
        judged = cycle._known("confirm_drift", self.result(lifecycle.FAILED))
        self.assertEqual(judged.status, lifecycle.KNOWN_FAILURE)
        self.assertEqual(judged.reason, "why, TODO-ISSUE")
        self.assertEqual(judged.failures, ["x"])
        self.assertNotIn(judged.status, lifecycle.FAILING)

    def test_a_listed_step_that_passes_fails_the_run_until_the_entry_goes(self) -> None:
        cycle = self.cycle({"confirm_drift": "why"})
        judged = cycle._known("confirm_drift", self.result(lifecycle.PASSED))
        self.assertEqual(judged.status, lifecycle.FIXED_KNOWN_FAILURE)
        self.assertIn("remove the entry", judged.reason)
        self.assertIn(judged.status, lifecycle.FAILING)

    def test_a_step_that_is_not_listed_and_a_listed_skip_are_left_alone(self) -> None:
        cycle = self.cycle({"confirm_drift": "why"})
        self.assertEqual(
            cycle._known("deploy", self.result(lifecycle.FAILED)).status, lifecycle.FAILED
        )
        self.assertEqual(
            cycle._known("confirm_drift", self.result(lifecycle.SKIPPED)).status,
            lifecycle.SKIPPED,
        )

    def test_an_entry_naming_no_step_is_refused(self) -> None:
        with self.assertRaises(ValueError):
            self.cycle({"no_such_step": "why"})


class GroupTests(unittest.TestCase):
    def test_a_name_suffix_or_the_groups_attribute_puts_a_target_in_a_group(self) -> None:
        found = targets.registry()
        by_group = targets.groups(found)
        self.assertEqual(sorted(by_group), ["containers", "elastic", "graylog", "splunk"])
        self.assertEqual(
            by_group["elastic"],
            ["elastic-8.19", "elastic-8.19-trial", "elastic-9.5", "elastic-9.5-trial"],
        )
        self.assertEqual(len(by_group["containers"]), 8)

    def test_expand_takes_targets_groups_and_all_and_reports_the_unknown(self) -> None:
        found = targets.registry()
        names, unknown = targets.expand(["splunk", "elastic-9.5", "nope"], found)
        self.assertEqual(names, ["splunk-10.6", "splunk-9.4", "elastic-9.5"])
        self.assertEqual(unknown, ["nope"])
        self.assertEqual(targets.expand(["all"], found)[0], sorted(found))

    def test_an_empty_known_group_expands_to_nothing_and_is_not_unknown(self) -> None:
        names, unknown = targets.expand(["graylog"], {})
        self.assertEqual((names, unknown), ([], []))

    def test_the_retired_groups_are_unknown(self) -> None:
        for token in ("stand-ins", "real-tenants", "falco"):
            _, unknown = targets.expand([token], targets.registry())
            self.assertEqual(unknown, [token])

    def test_every_container_target_names_a_job_and_a_pinned_version(self) -> None:
        for name in targets.groups(targets.registry())["containers"]:
            entry = targets.registry()[name].job_entry()
            assert entry is not None
            self.assertTrue(entry["version"].startswith(name.split("-")[1] + "."), entry)
            self.assertIn(entry["product"], name)


class PlanTests(unittest.TestCase):
    def test_empty_filter_runs_every_container_target_and_nothing_else(self) -> None:
        outputs = plan.plan("")
        self.assertEqual(
            sorted(c["target"] for c in outputs["containers"]),  # type: ignore[union-attr]
            [
                "elastic-8.19",
                "elastic-8.19-trial",
                "elastic-9.5",
                "elastic-9.5-trial",
                "graylog-6.3",
                "graylog-7.2",
                "splunk-10.6",
                "splunk-9.4",
            ],
        )
        self.assertEqual(sorted(outputs), ["any", "containers"])
        self.assertTrue(outputs["any"])

    def test_a_filter_narrows_to_its_targets(self) -> None:
        outputs = plan.plan("graylog-7.2, splunk")
        self.assertEqual(
            [c["target"] for c in outputs["containers"]],  # type: ignore[union-attr]
            ["graylog-7.2", "splunk-10.6", "splunk-9.4"],
        )

    def test_an_unknown_token_is_an_error(self) -> None:
        for token in ("elastic-1.0", "falco-0.45.2", "stand-ins", "real-tenants"):
            with self.assertRaises(ValueError):
                plan.plan(token)

    def test_the_outputs_are_written_as_the_workflow_reads_them(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "out"
            with contextlib.redirect_stdout(io.StringIO()):
                status = plan.main(["--filter", "elastic-9.5", "--github-output", str(out)])
            self.assertEqual(status, 0)
            lines = out.read_text(encoding="utf-8").splitlines()
        self.assertEqual(lines[1], "any=true")
        self.assertEqual(json.loads(lines[0].split("=", 1)[1])[0]["target"], "elastic-9.5")


class ContainerHelperTests(unittest.TestCase):
    def test_exports_are_read_from_start_script_output(self) -> None:
        text = "export A=1\nexport E2E_X=http://h:1/p\nnot an export\nexport E2E_EMPTY=\n"
        self.assertEqual(
            targets._containers.parse_exports(text),
            {"A": "1", "E2E_X": "http://h:1/p", "E2E_EMPTY": ""},
        )

    def test_a_running_container_must_be_of_the_named_line(self) -> None:
        product = targets._containers.Product(
            "elastic", "elasticsearch/elasticsearch", "E2E_V", required=("E2E_URL",)
        )
        environ = {"E2E_URL": "u", "E2E_V": "9.5.6", "OTHER": "x"}
        self.assertEqual(
            targets._containers.running(product, "9.5", environ), {"E2E_URL": "u", "E2E_V": "9.5.6"}
        )
        self.assertIsNone(targets._containers.running(product, "8.19", environ))
        self.assertIsNone(targets._containers.running(product, "9.5", {"E2E_V": "9.5.6"}))
        # 9.5 is not 9.50
        self.assertIsNone(
            targets._containers.running(product, "9.5", {**environ, "E2E_V": "9.50.1"})
        )

    def test_the_pinned_version_of_a_line_is_found_in_images_txt(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            images = Path(directory) / "images.txt"
            images.write_text(
                "splunk/splunk:10.6.1 sha256:a\nsplunk/splunk:9.4.18 sha256:b\n", encoding="utf-8"
            )
            self.assertEqual(
                targets._containers.pinned_version(images, "splunk/splunk", "9.4"), "9.4.18"
            )
            with self.assertRaises(RuntimeError):
                targets._containers.pinned_version(images, "splunk/splunk", "8.2")

    def test_a_free_port_is_a_port(self) -> None:
        self.assertGreater(targets._containers.free_port(), 1023)


def planned(*names: str) -> dict[str, object]:
    """The `plan` job of needs.json, with these targets in its matrix."""
    containers = json.dumps([{"target": name} for name in names])
    return {"result": "success", "outputs": {"containers": containers}}


class ReportTests(unittest.TestCase):
    def document(self, steps: list[dict[str, object]], status: str = "failed") -> dict[str, object]:
        return {
            "schema": report.SCHEMA,
            "targets": [{"target": "graylog-6.3", "status": status, "steps": steps, "summary": {}}],
        }

    def analyse(self, document: dict[str, object], needs: dict[str, object] | None = None):
        with tempfile.TemporaryDirectory() as directory:
            (Path(directory) / "a.json").write_text(json.dumps(document), encoding="utf-8")
            (Path(directory) / "other.json").write_text("[1]", encoding="utf-8")
            targets_ = report.load_reports(Path(directory))
        return report.analyse(targets_, needs or {})

    def test_failing_steps_stale_known_failures_and_failed_jobs_fail_the_night(self) -> None:
        steps = [
            {"name": "deploy", "status": "failed", "failures": ["boom\nmore"], "reason": ""},
            {"name": "confirm_drift", "status": "fixed_known_failure", "reason": "remove it"},
        ]
        problems, known, skipped = self.analyse(
            self.document(steps),
            {"containers": {"result": "failure"}, "plan": planned("graylog-6.3")},
        )
        self.assertEqual(len(problems), 3)
        self.assertIn("boom", problems[0])
        self.assertEqual((known, skipped), ([], []))

    def test_known_failures_and_skipped_targets_do_not_fail_the_night(self) -> None:
        steps = [{"name": "drift", "status": "known_failure", "reason": "r TODO-ISSUE"}]
        problems, known, _ = self.analyse(self.document(steps, "passed"))
        self.assertEqual(problems, [])
        self.assertEqual(len(known), 1)
        problems, _, skipped = self.analyse(
            {
                "schema": report.SCHEMA,
                "targets": [{"target": "x-tenant", "status": "skipped", "reason": "no docker"}],
            },
            {"build": {"result": "skipped"}},
        )
        self.assertEqual((problems, len(skipped)), ([], 1))

    def test_a_planned_target_without_a_report_fails_the_night(self) -> None:
        empty = self.document([], "passed")
        problems, _, _ = self.analyse(empty, {"plan": planned("graylog-6.3")})
        self.assertEqual(problems, ["`graylog-6.3` reported no step: nothing was checked"])
        document = self.document([{"name": "deploy", "status": "passed"}], "passed")
        problems, _, _ = self.analyse(document, {"plan": planned("graylog-6.3")})
        self.assertEqual(problems, [])
        problems, _, _ = self.analyse(document, {"plan": planned("graylog-6.3", "splunk-10.6")})
        self.assertEqual(problems, ["`splunk-10.6` was planned and left no readable report"])

    def test_an_unreadable_report_is_a_target_without_one(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            (Path(directory) / "graylog-6.3.json").write_text('{"schema": "opent', encoding="utf-8")
            targets_ = report.load_reports(Path(directory))
        problems, _, _ = report.analyse(targets_, {"plan": planned("graylog-6.3")})
        self.assertIn("`graylog-6.3` was planned and left no readable report", problems)

    def test_no_report_at_all_and_an_unreadable_plan_are_problems(self) -> None:
        problems, _, _ = report.analyse([], {})
        self.assertEqual(problems, ["no report from any target: nothing was checked"])
        problems, _, _ = report.analyse([], {"plan": {"result": "success", "outputs": {}}})
        self.assertIn("the plan left no readable list of targets", problems)
        problems, _, _ = report.analyse([], {"plan": planned()})
        self.assertIn("the plan named no target", problems)

    def test_the_command_says_failing_when_nothing_reported(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "output"
            args = ["--reports", directory, "--github-output", str(output)]
            with contextlib.redirect_stdout(io.StringIO()) as printed:
                self.assertEqual(report.main(args), 0)
            self.assertEqual(output.read_text(encoding="utf-8"), "failing=true\n")
        self.assertIn("FAILING", printed.getvalue())

    def test_the_summary_says_whether_it_is_failing(self) -> None:
        text = report.render([], ["a"], [], [], "ctx")
        self.assertTrue(text.startswith("Nightly platform end-to-end: FAILING"))
        self.assertTrue(
            report.render([], [], [], [], "").startswith("Nightly platform end-to-end: passing")
        )


def make_session(**attributes: object) -> harness.Session:
    """A Session whose class attributes are *attributes* (a target sets them in its subclass)."""
    attributes.setdefault("platform", "x")
    for name in ("make_rule", "render_rule", "read", "count", "tamper", "cleanup"):
        attributes.setdefault(name, lambda *args, **kwargs: None)
    return type("TestSession", (harness.Session,), attributes)()


SPLUNK_TOML = """\
[platforms.splunk]
enabled = true

[platforms.splunk.tenants.lab]
url = "https://127.0.0.1"
port = 28089
token = "$E2E_SPLUNK_TOKEN"
"""

GRAYLOG_TOML = """\
[platforms.graylog.tenants.lab]
url = "http://127.0.0.1:29000"
token = "$E2E_GRAYLOG_TOKEN"
"""


class TomlRewriteTests(unittest.TestCase):
    def test_a_url_with_a_port_goes_to_the_closed_port(self) -> None:
        text = harness.closed_port_toml(GRAYLOG_TOML, 5)
        self.assertIn('url = "http://127.0.0.1:5"', text)
        self.assertIn("$E2E_GRAYLOG_TOKEN", text)

    def test_a_setup_with_a_port_line_keeps_its_urls_host_only(self) -> None:
        text = harness.closed_port_toml(SPLUNK_TOML, 7)
        self.assertIn('url = "https://127.0.0.1"', text)
        self.assertIn("port = 7", text)
        self.assertNotIn("28089", text)

    def test_a_bare_host_url_is_renamed_and_pointed_at_the_loopback(self) -> None:
        bare = '[tenants.setup]\nurl = "10.1.2.3"\nport = "8089"\n'
        self.assertIn('url = "tenant.test"', harness.renamed_host_toml(bare, "tenant.test"))
        self.assertIn('port = "8089"', harness.renamed_host_toml(bare, "tenant.test"))
        closed = harness.closed_port_toml(bare, 7)
        self.assertIn('url = "127.0.0.1"', closed)
        self.assertIn('port = "7"', closed)

    def test_the_tenant_is_renamed_whatever_its_port(self) -> None:
        text = harness.renamed_host_toml(GRAYLOG_TOML, "tenant.e2e.test")
        self.assertIn('url = "http://tenant.e2e.test:29000"', text)
        self.assertIn(
            'url = "https://tenant.e2e.test"',
            harness.renamed_host_toml(SPLUNK_TOML, "tenant.e2e.test"),
        )

    def test_a_session_defaults_to_these_rewrites(self) -> None:
        session = make_session(
            platform="graylog", platform_toml=GRAYLOG_TOML, env={"A": "1", "B": "2"}
        )
        self.assertEqual(session.unreachable_toml(9), harness.closed_port_toml(GRAYLOG_TOML, 9))
        self.assertEqual(
            session.proxied_toml("h.test"), harness.renamed_host_toml(GRAYLOG_TOML, "h.test")
        )
        self.assertEqual(session.credential_env, ("A", "B"))


class CapabilityTests(unittest.TestCase):
    def test_default_on_capabilities_are_had_unless_listed_in_lacks(self) -> None:
        session = make_session()
        for capability in harness.DEFAULT_CAPABILITIES:
            self.assertTrue(session.has(capability), capability)
        lacking = make_session(platform="x", lacks=frozenset({harness.MCP}))
        self.assertFalse(lacking.has(harness.MCP))
        self.assertTrue(lacking.has(harness.PROXY))

    def test_opt_in_capabilities_must_be_claimed(self) -> None:
        self.assertFalse(make_session().has(harness.REJECTS_BAD_RULE))
        claimed = make_session(platform="x", capabilities=frozenset({harness.REJECTS_BAD_RULE}))
        self.assertTrue(claimed.has(harness.REJECTS_BAD_RULE))

    def test_every_default_capability_is_known(self) -> None:
        self.assertLessEqual(harness.DEFAULT_CAPABILITIES, harness.ALL_CAPABILITIES)
        for gone in ("counts_writes", "stand_in"):
            self.assertNotIn(gone, harness.ALL_CAPABILITIES)
        for gone in ("StandIn", "RouteProxy", "COUNTS_WRITES"):
            self.assertFalse(hasattr(harness, gone), gone)


class WorkspaceStateTests(unittest.TestCase):
    def test_the_shards_are_listed_and_dropped(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            workspace = harness.Workspace(Path(directory) / "ws", "graylog")
            self.assertEqual(workspace.shard_files(), [])
            workspace.state_dir.mkdir(parents=True)
            for name in ("b", "a"):
                (workspace.state_dir / f"{name}.json").write_text("{}", encoding="utf-8")
            self.assertEqual([p.name for p in workspace.shard_files()], ["a.json", "b.json"])
            self.assertEqual(workspace.drop_state(), 2)
            self.assertEqual(workspace.shard_files(), [])


class EnvironmentTests(unittest.TestCase):
    def test_an_overlay_sets_and_unsets_variables_for_one_run(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            workspace = harness.Workspace(Path(directory) / "ws", "graylog")
            runner = harness.Opentide(
                "opentide", workspace, {"TOKEN": "t", "KEEP": "k"}, Path(directory) / "h"
            )
            merged = runner.environment({"TOKEN": "wrong", "NEW": "n", "KEEP": None})
            self.assertEqual(merged["TOKEN"], "wrong")
            self.assertEqual(merged["NEW"], "n")
            self.assertNotIn("KEEP", merged)
            self.assertEqual(runner.env["TOKEN"], "t")


class McpClientTests(unittest.TestCase):
    def test_a_tool_result_is_its_structured_content_or_its_json_text(self) -> None:
        self.assertEqual(mcp_client.payload_of({"structuredContent": {"a": 1}}), {"a": 1})
        text = {"content": [{"type": "text", "text": '{"b": 2}'}]}
        self.assertEqual(mcp_client.payload_of(text), {"b": 2})
        self.assertEqual(
            mcp_client.payload_of({"content": [{"type": "text", "text": "plain"}]}),
            {"text": "plain"},
        )
        self.assertEqual(
            mcp_client.payload_of({"content": [{"type": "text", "text": "[1]"}]}), {"value": [1]}
        )
        self.assertEqual(mcp_client.payload_of({}), {})


class ProxyTests(unittest.TestCase):
    def test_the_image_is_pinned_by_digest(self) -> None:
        self.assertRegex(proxy.IMAGE_DIGEST, r"^sha256:[0-9a-f]{64}$")

    def test_the_proxy_listens_on_the_loopback_and_logs_requests(self) -> None:
        text = proxy.CONFIG.format(port=1234)
        self.assertIn("http_port 127.0.0.1:1234", text)
        self.assertIn("access_log stdio:" + proxy.ACCESS_LOG, text)
        self.assertIn("logformat e2e %rm %ru %>Hs", text)

    def test_the_proxy_speaks_http_1_1_to_the_tenant(self) -> None:
        # tinyproxy forwards as HTTP/1.0, and Elasticsearch then answers `_query` with
        # `Transfer-Encoding: chunked` on an HTTP/1.0 response (#4025): the step's proxy is not it.
        self.assertNotIn("tinyproxy", proxy.IMAGE_REPOSITORY)

    def test_a_request_line_is_counted_and_a_start_up_line_is_not(self) -> None:
        for line in (
            "GET http://tenant.e2e.test:29000/api 200",
            "POST http://tenant.e2e.test:29000/_query 200",
            "CONNECT tenant.e2e.test:443 200",
        ):
            self.assertTrue(proxy.REQUEST.match(line), line)
        for line in (
            "2026/12/18 11:16:33| Accepting HTTP Socket connections at conn2",
            "2026/12/18 11:16:34| storeLateRelease: released 0 objects",
        ):
            self.assertFalse(proxy.REQUEST.match(line), line)


class SelectionTests(unittest.TestCase):
    def cycle(self, only: tuple[str, ...]) -> lifecycle.Lifecycle:
        session = mock.MagicMock()
        session.extra_steps.return_value = []
        return lifecycle.Lifecycle(
            session,
            mock.MagicMock(),
            mock.MagicMock(),
            lifecycle.Options(only=only),
            lambda _: None,
        )

    def ordered(self) -> list[tuple[str, tuple[str, ...], object, object]]:
        return [(plan_.name, plan_.needs, plan_.capability, None) for plan_ in lifecycle.PLAN]

    def test_no_selection_runs_every_step(self) -> None:
        self.assertIsNone(self.cycle(())._selected(self.ordered()))  # type: ignore[arg-type]

    def test_a_step_brings_what_it_needs(self) -> None:
        chosen = self.cycle(("proxy",))._selected(self.ordered())  # type: ignore[arg-type]
        self.assertEqual(chosen, {"proxy", "validate"})
        chosen = self.cycle(("stress_update",))._selected(self.ordered())  # type: ignore[arg-type]
        self.assertEqual(chosen, {"stress_update", "stress_readback", "stress_bulk", "validate"})

    def test_an_unknown_step_is_refused(self) -> None:
        with self.assertRaises(ValueError):
            self.cycle(("nope",))._selected(self.ordered())  # type: ignore[arg-type]


class SummaryTests(unittest.TestCase):
    TARGET: ClassVar[dict[str, object]] = {
        "target": "graylog-7.2",
        "status": "failed",
        "seconds": 12.34,
        "notes": {"image": "graylog:7.2"},
        "summary": {},
        "steps": [
            {"name": "deploy", "status": "passed", "seconds": 1.25, "checks": 9, "commands": [{}]},
            {
                "name": "stress_bulk",
                "status": "passed",
                "seconds": 9.0,
                "checks": 4,
                "commands": [{}, {}],
                "details": {"timings": {"create 200": {"seconds": 4.0, "rules": 200}}},
            },
            {"name": "proxy", "status": "skipped", "reason": "docker | missing", "seconds": 0.0},
            {"name": "mcp", "status": "failed", "failures": ["tools differ\nmore"], "seconds": 2.0},
        ],
    }

    def test_cells_cannot_break_a_table(self) -> None:
        self.assertEqual(report.cell("a|b\nc"), "a\\|b c")
        self.assertEqual(report.seconds(1.26), "1.3")
        self.assertEqual(report.seconds(None), "-")

    def test_the_step_table_has_a_row_a_step_with_its_seconds(self) -> None:
        rows = report.step_table(self.TARGET)
        self.assertEqual(len(rows), 2 + 4)
        self.assertIn("| `deploy` | passed | 1.2 | 9 | 1 |", rows)
        self.assertTrue(any("skipped (docker \\| missing)" in row for row in rows))

    def test_the_slowest_steps_come_first(self) -> None:
        self.assertEqual(report.slowest(self.TARGET, 2), ["`stress_bulk` 9.0 s", "`mcp` 2.0 s"])

    def test_volume_timings_give_a_rate(self) -> None:
        rows = report.timing_rows(self.TARGET)
        self.assertIn("| `stress_bulk` | create 200 | 4.0 | 200 | 50.0 |", rows)
        self.assertEqual(report.timing_rows({"steps": [{"name": "x"}]}), [])

    def test_the_summary_holds_each_targets_tables_and_failures(self) -> None:
        text = report.render_summary(
            [self.TARGET], ["graylog-7.2: mcp: tools differ"], [], [], "ctx"
        )
        self.assertIn("## `graylog-7.2`", text)
        self.assertIn("| Step | Result | Seconds | Checks | Commands |", text)
        self.assertIn("Volume and repetition:", text)
        self.assertIn("<code>mcp</code> failed", text)
        self.assertIn("tools differ", text)

    def test_an_issue_body_is_cut_to_the_limit_with_a_line_saying_so(self) -> None:
        text = "\n".join(f"line {i}" for i in range(20000))
        cut = report.fit(text, 1000)
        self.assertLess(len(cut), 1200)
        self.assertIn("The rest is in the run's summary", cut)
        self.assertEqual(report.fit("short"), "short")


class VerificationTests(unittest.TestCase):
    """``verification_problems``: a deploy's written rows must all be read back as sent."""

    ARGV = ("deploy", "--strategy", "RELEASE", "--platform", "elastic", "--all")

    @staticmethod
    def row(**fields: object) -> dict[str, object]:
        return {"id": "u1", "name": "r1", "status": "deployed", "action": "create", **fields}

    def problems(self, rows: list[object], argv: tuple[str, ...] = ARGV) -> list[str]:
        return _util.verification_problems(argv, {"results": rows})

    def test_a_verified_row_of_every_write_action_is_fine(self) -> None:
        rows = [
            self.row(action=action, verified=True, verification="verified")
            for action in ("create", "update", "upsert", "disable", "delete")
        ]
        self.assertEqual(self.problems(rows), [])

    def test_an_unverified_row_is_a_problem_with_its_differences(self) -> None:
        row = self.row(
            verified=False,
            verification="unverified",
            differences=[{"path": "query", "expected": "a", "held": "b"}],
        )
        [problem] = self.problems([row])
        self.assertIn("r1", problem)
        self.assertIn("unverified", problem)
        self.assertIn("query", problem)

    def test_an_unreadable_row_is_a_problem_with_its_reason(self) -> None:
        row = self.row(verified=None, verification="unreadable", verify_reason="HTTP 503")
        [problem] = self.problems([row])
        self.assertIn("unreadable", problem)
        self.assertIn("HTTP 503", problem)

    def test_unsupported_and_a_missing_verdict_are_problems(self) -> None:
        self.assertEqual(
            len(self.problems([self.row(verified=None, verification="unsupported")])), 1
        )
        [problem] = self.problems([self.row()])
        self.assertIn("no verdict", problem)

    def test_rows_that_wrote_nothing_are_not_read(self) -> None:
        rows = [
            self.row(status="failed"),
            self.row(status="not_attempted"),
            self.row(action="unchanged"),
            self.row(status="skipped", action="skip"),
        ]
        self.assertEqual(self.problems(rows), [])

    def test_runs_without_a_read_back_are_not_checked(self) -> None:
        bad = [self.row()]
        for argv in (
            (*self.ARGV, "--dry-run"),
            (*self.ARGV, "--no-verify"),
            ("deploy", "replay-state", "abc123"),
            ("deploy", "migrate-state"),
            ("drift", "--platform", "elastic"),
        ):
            self.assertEqual(self.problems(bad, argv), [], argv)

    def test_the_count_is_the_rows_written_whatever_their_verdict(self) -> None:
        rows = [
            self.row(verified=True, verification="verified"),
            self.row(action="update", verified=False, verification="unverified"),
            self.row(status="failed"),
            self.row(action="unchanged"),
        ]
        written, problems = _util.verification(self.ARGV, {"results": rows})
        self.assertEqual((written, len(problems)), (2, 1))
        self.assertEqual(_util.verification((*self.ARGV, "--dry-run"), {"results": rows}), (0, []))

    def test_a_document_that_is_not_a_deploy_result_is_left_alone(self) -> None:
        for document in (None, [], {"results": None}, {"results": ["x"]}, {}):
            self.assertEqual(_util.verification_problems(self.ARGV, document), [])


if __name__ == "__main__":
    unittest.main()
