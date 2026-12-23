"""Unit tests of the Graylog steps' pure helpers (no process, no network).

Run: ``python3 -I -m unittest discover -s scripts/platform_e2e/tests``.
"""

from __future__ import annotations

import sys
import tomllib
import unittest
from pathlib import Path
from typing import ClassVar

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from targets import _graylog_lib as lib

UUID = "00000000-0000-4000-8000-000000000001"


class VersionTests(unittest.TestCase):
    def test_parse(self) -> None:
        self.assertEqual(lib.parse_version("7.2.2+94adc86"), (7, 2, 2))
        with self.assertRaises(ValueError):
            lib.parse_version("seven")

    def test_what_a_version_takes(self) -> None:
        self.assertFalse(lib.takes_tags((7, 1, 9)))
        self.assertTrue(lib.takes_tags((7, 2, 0)))
        self.assertFalse(lib.takes_summary((7, 0, 5)))
        self.assertTrue(lib.takes_summary((7, 1, 0)))
        self.assertEqual(lib.informational((6, 3, 5)), 1)
        self.assertEqual(lib.informational((7, 1, 0)), 0)

    def test_vulnerable(self) -> None:
        self.assertTrue(lib.vulnerable((6, 3, 5)))
        self.assertFalse(lib.vulnerable((6, 3, 12)))
        self.assertTrue(lib.vulnerable((7, 0, 15)))
        self.assertFalse(lib.vulnerable((7, 1, 12)))
        self.assertFalse(lib.vulnerable((7, 2, 2)))


class AdaptTests(unittest.TestCase):
    entity: ClassVar[dict[str, object]] = {
        "title": "t",
        "description": "d",
        "priority": 0,
        "tags": [f"opentide.{UUID}"],
        "tactics_techniques": ["T1218.005"],
        "event_summary_template": "s",
        "config": {"query": "EventID:1"},
    }

    def test_newest_server_keeps_everything(self) -> None:
        self.assertEqual(lib.adapt(self.entity, (7, 2, 2)), self.entity)

    def test_before_7_2_the_ids_move_into_the_description_and_a_field(self) -> None:
        held = lib.adapt(self.entity, (7, 1, 0))
        self.assertNotIn("tags", held)
        self.assertNotIn("tactics_techniques", held)
        self.assertEqual(held["description"], f"d\n\nATT&CK: T1218.005\n\nopentide: {UUID}")
        self.assertIn("attack_techniques", held["field_spec"])
        self.assertEqual(held["priority"], 0)

    def test_before_7_2_the_marker_ends_the_description_and_from_7_2_it_is_the_tag(self) -> None:
        entity = {"description": "d", "tags": [f"opentide.{UUID}", "opentide"]}
        self.assertEqual(lib.adapt(entity, (7, 1, 9)), {"description": f"d\n\nopentide: {UUID}"})
        self.assertEqual(lib.adapt(entity, (7, 2, 0)), entity)

    def test_before_7_1_no_summary_and_informational_is_low(self) -> None:
        held = lib.adapt(self.entity, (6, 3, 5))
        self.assertNotIn("event_summary_template", held)
        self.assertEqual(held["priority"], 1)

    def test_the_entity_is_not_changed(self) -> None:
        before = dict(self.entity)
        lib.adapt(self.entity, (6, 3, 5))
        self.assertEqual(self.entity, before)


class DiffTests(unittest.TestCase):
    def test_equal_up_to_server_members_and_defaults(self) -> None:
        sent = {"title": "t", "config": {"query": "q", "series": [{"id": "a", "type": "avg"}]}}
        held = {
            "id": "x",
            "state": "ENABLED",
            "title": "t",
            "config": {
                "query": "q",
                "event_limit": 0,
                "series": [{"id": "a", "type": "avg", "whole_number": False}],
            },
        }
        self.assertEqual(lib.diff(sent, held), [])

    def test_a_changed_value_is_named(self) -> None:
        out = lib.diff({"config": {"query": "q"}}, {"config": {"query": "other"}})
        self.assertEqual(len(out), 1)
        self.assertIn("config.query", out[0])

    def test_sets_ignore_order_and_lists_do_not(self) -> None:
        self.assertEqual(lib.diff({"tags": ["a", "b"]}, {"tags": ["b", "a"]}), [])
        self.assertEqual(
            lib.diff({"config": {"streams": ["a", "b"]}}, {"config": {"streams": ["b", "a"]}}), []
        )
        self.assertTrue(
            lib.diff(
                {"notifications": [{"id": "a"}, {"id": "b"}]},
                {"notifications": [{"id": "b"}, {"id": "a"}]},
            )
        )

    def test_a_member_graylog_adds_is_a_difference(self) -> None:
        self.assertTrue(lib.diff({"title": "t"}, {"title": "t", "extra": "x"}))

    def test_a_missing_member_is_a_difference(self) -> None:
        self.assertTrue(lib.diff({"title": "t", "priority": 2}, {"title": "t"}))


class FileTests(unittest.TestCase):
    def test_platform_toml_parses_with_two_tenants(self) -> None:
        text = lib.platform_toml(
            url="http://127.0.0.1:9000",
            tenants=[
                {
                    "name": "a",
                    "strategies": ["PREVIEW"],
                    "streams": ["s"],
                    "stream_ids": {"s": "1" * 24},
                },
                {"name": "b", "strategies": ["RELEASE"], "token_variable": "TOKEN_B"},
            ],
            ssl=True,
        )
        data = tomllib.loads(text)
        self.assertEqual([t["name"] for t in data["tenants"]], ["a", "b"])
        self.assertEqual(data["tenants"][1]["setup"]["token"], "$TOKEN_B")
        self.assertTrue(data["tenants"][0]["setup"]["ssl"])
        self.assertEqual(data["tenants"][0]["setup"]["stream_ids"], {"s": "1" * 24})

    def test_rule_yaml_carries_the_block(self) -> None:
        text = lib.rule_yaml(UUID, "A rule", {"query": "EventID:1", "priority": "Low"})
        self.assertIn(f"uuid: {UUID}", text)
        self.assertIn('query: "EventID:1"', text)
        self.assertIn("status: PRODUCTION", text)


if __name__ == "__main__":
    unittest.main()
