"""Unit tests of the harness's pure parts (no process, no OPENTIDE_BIN).

Run: ``python3 -I -m unittest discover -s scripts/platform_e2e/tests``.
"""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import harness
import lifecycle
import plan
import report
import run
import targets
from targets import _containers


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
        self.assertIn("crowdstrike-stand-in", found)
        for name, target in found.items():
            self.assertEqual(name, target.name)
        names = [step.name for step in lifecycle.PLAN]
        self.assertEqual(len(names), len(set(names)))
        for step in lifecycle.PLAN:
            self.assertTrue(hasattr(lifecycle.Lifecycle, f"step_{step.name}"), step.name)
            for need in step.needs:
                self.assertIn(need, names[: names.index(step.name)])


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
        self.assertIn("sysdig-stand-in", by_group["stand-ins"])
        self.assertEqual(by_group["elastic"], ["elastic-8.19", "elastic-9.5"])
        self.assertEqual(len(by_group["containers"]), 6)
        self.assertEqual(by_group["real-tenants"] or [], by_group["real-tenants"])

    def test_expand_takes_targets_groups_and_all_and_reports_the_unknown(self) -> None:
        found = targets.registry()
        names, unknown = targets.expand(["splunk", "elastic-9.5", "nope"], found)
        self.assertEqual(names, ["splunk-10.6", "splunk-9.4", "elastic-9.5"])
        self.assertEqual(unknown, ["nope"])
        self.assertEqual(targets.expand(["all"], found)[0], sorted(found))

    def test_an_empty_known_group_expands_to_nothing_and_is_not_unknown(self) -> None:
        names, unknown = targets.expand(["real-tenants"], {})
        self.assertEqual((names, unknown), ([], []))

    def test_every_container_target_names_a_job_and_a_pinned_version(self) -> None:
        for name in targets.groups(targets.registry())["containers"]:
            entry = targets.registry()[name].job_entry()
            assert entry is not None
            self.assertTrue(entry["version"].startswith(name.split("-", 1)[1] + "."), entry)
            self.assertIn(entry["product"], name)


class PlanTests(unittest.TestCase):
    def test_empty_filter_runs_everything_but_never_a_real_tenant_on_a_pull_request(self) -> None:
        outputs = plan.plan("", "pull_request")
        self.assertEqual(len(outputs["containers"]), 6)  # type: ignore[arg-type]
        self.assertEqual(outputs["falco"], ["0.45.2", "0.40.0"])
        self.assertTrue(outputs["stand_ins"])
        self.assertFalse(outputs["real_tenants"])
        self.assertTrue(plan.plan("real-tenants", "schedule")["real_tenants"])
        self.assertFalse(plan.plan("real-tenants", "pull_request")["real_tenants"])

    def test_a_filter_narrows_to_its_targets_and_a_falco_version(self) -> None:
        outputs = plan.plan("graylog-7.2, falco-0.40.0", "workflow_dispatch")
        self.assertEqual([c["target"] for c in outputs["containers"]], ["graylog-7.2"])  # type: ignore[union-attr]
        self.assertEqual(outputs["falco"], ["0.40.0"])
        self.assertFalse(outputs["stand_ins"])
        self.assertTrue(outputs["any"])

    def test_an_unknown_token_is_an_error(self) -> None:
        with self.assertRaises(ValueError):
            plan.plan("elastic-1.0", "")


class ContainerHelperTests(unittest.TestCase):
    def test_exports_are_read_from_start_script_output(self) -> None:
        text = "export A=1\nexport E2E_X=http://h:1/p\nnot an export\nexport E2E_EMPTY=\n"
        self.assertEqual(
            _containers.parse_exports(text), {"A": "1", "E2E_X": "http://h:1/p", "E2E_EMPTY": ""}
        )

    def test_a_running_container_must_be_of_the_named_line(self) -> None:
        product = _containers.Product(
            "elastic", "elasticsearch/elasticsearch", "E2E_V", required=("E2E_URL",)
        )
        environ = {"E2E_URL": "u", "E2E_V": "9.5.6", "OTHER": "x"}
        self.assertEqual(
            _containers.running(product, "9.5", environ), {"E2E_URL": "u", "E2E_V": "9.5.6"}
        )
        self.assertIsNone(_containers.running(product, "8.19", environ))
        self.assertIsNone(_containers.running(product, "9.5", {"E2E_V": "9.5.6"}))
        # 9.5 is not 9.50
        self.assertIsNone(_containers.running(product, "9.5", {**environ, "E2E_V": "9.50.1"}))

    def test_the_pinned_version_of_a_line_is_found_in_images_txt(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            images = Path(directory) / "images.txt"
            images.write_text(
                "splunk/splunk:10.6.1 sha256:a\nsplunk/splunk:9.4.18 sha256:b\n", encoding="utf-8"
            )
            self.assertEqual(_containers.pinned_version(images, "splunk/splunk", "9.4"), "9.4.18")
            with self.assertRaises(RuntimeError):
                _containers.pinned_version(images, "splunk/splunk", "8.2")

    def test_a_free_port_is_a_port(self) -> None:
        self.assertGreater(_containers.free_port(), 1023)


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
            self.document(steps), {"falco": {"result": "failure"}, "plan": {"result": "success"}}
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
                "targets": [{"target": "x-tenant", "status": "skipped", "reason": "no secret"}],
            },
            {"build": {"result": "skipped"}},
        )
        self.assertEqual((problems, len(skipped)), ([], 1))

    def test_the_summary_says_whether_it_is_failing(self) -> None:
        text = report.render([], ["a"], [], [], "ctx")
        self.assertTrue(text.startswith("Nightly platform end-to-end: FAILING"))
        self.assertTrue(
            report.render([], [], [], [], "").startswith("Nightly platform end-to-end: passing")
        )


if __name__ == "__main__":
    unittest.main()
