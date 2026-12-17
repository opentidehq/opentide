"""Unit tests of the harness's pure parts (no process, no OPENTIDE_BIN).

Run: ``python3 -I -m unittest discover -s scripts/platform_e2e/tests``.
"""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import harness
import lifecycle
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
        self.assertIn("crowdstrike-stand-in", found)
        for name, target in found.items():
            self.assertEqual(name, target.name)
        names = [step.name for step in lifecycle.PLAN]
        self.assertEqual(len(names), len(set(names)))
        for step in lifecycle.PLAN:
            self.assertTrue(hasattr(lifecycle.Lifecycle, f"step_{step.name}"), step.name)
            for need in step.needs:
                self.assertIn(need, names[: names.index(step.name)])


if __name__ == "__main__":
    unittest.main()
