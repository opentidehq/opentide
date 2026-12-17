"""The Datadog stand-in's own tests: its API, then the real ``opentide`` against it.

Plain ``python3 -I -m unittest`` runs the API tests. The CLI class needs ``OPENTIDE_BIN``.
"""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from stand_in_cli import (
    FIXTURES,
    OPENTIDE_BIN,
    StandIn,
    clone_rule,
    set_status,
    workspace,
)

KEYS = {"DD-API-KEY": "dd-api-key", "DD-APPLICATION-KEY": "dd-app-key"}
RULES = "/api/v2/security_monitoring/rules"


def rule_body(name: str = "Failed console logins", **extra: object) -> dict[str, object]:
    return {
        "name": name,
        "type": "log_detection",
        "isEnabled": True,
        "queries": [
            {
                "name": "a",
                "query": "source:cloudtrail @evt.outcome:Failure",
                "dataSource": "logs",
                "aggregation": "count",
                "groupByFields": [],
                "distinctFields": [],
            }
        ],
        "cases": [{"name": "", "status": "info", "condition": "a > 5", "notifications": []}],
        "options": {
            "detectionMethod": "threshold",
            "evaluationWindow": 300,
            "keepAlive": 3600,
            "maxSignalDuration": 86400,
        },
        "message": "Too many failed logins.",
        "tags": ["source:cloudtrail"],
        **extra,
    }


class DatadogApi(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tenant = StandIn("datadog", {"STAND_IN_PAGE_MAX": "50"}).__enter__()

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tenant.__exit__()

    def setUp(self) -> None:
        self.tenant.reset()

    def call(self, method: str, path: str, body: object = None):
        return self.tenant.call(method, path, body, KEYS)

    def test_wrong_keys_are_forbidden(self) -> None:
        for headers in ({}, {**KEYS, "DD-API-KEY": "nope"}, {**KEYS, "DD-APPLICATION-KEY": "nope"}):
            reply = self.tenant.call("GET", RULES, None, headers)
            self.assertEqual(reply.status, 403, headers)
            self.assertEqual(reply.body, {"errors": ["Forbidden"]})

    def test_a_malformed_rule_is_a_400_and_stores_nothing(self) -> None:
        bad = rule_body()
        del bad["cases"]
        self.assertEqual(self.call("POST", RULES, bad).status, 400)
        self.assertEqual(self.call("POST", RULES + "/validation", bad).status, 400)
        self.assertEqual(self.call("POST", RULES + "/validation", rule_body()).status, 204)
        self.assertEqual(self.tenant.state()["rules"], [])

    def test_the_whole_lifecycle(self) -> None:
        created = self.call("POST", RULES, rule_body())
        self.assertEqual(created.status, 200, created.text)
        rule_id = created.body["id"]
        self.assertEqual(
            self.call("GET", f"{RULES}/{rule_id}").body["name"], "Failed console logins"
        )

        updated = self.call(
            "PUT", f"{RULES}/{rule_id}", {"name": "Renamed", "version": created.body["version"]}
        )
        self.assertEqual(updated.status, 200, updated.text)
        self.assertEqual(self.call("GET", f"{RULES}/{rule_id}").body["name"], "Renamed")
        self.assertGreater(updated.body["version"], created.body["version"])
        stale = self.call(
            "PUT", f"{RULES}/{rule_id}", {"name": "Again", "version": created.body["version"]}
        )
        self.assertEqual(stale.status, 409)

        disabled = self.call("PUT", f"{RULES}/{rule_id}", {"isEnabled": False})
        self.assertEqual(disabled.status, 200, disabled.text)
        self.assertFalse(self.call("GET", f"{RULES}/{rule_id}").body["isEnabled"])

        self.assertEqual(self.call("DELETE", f"{RULES}/{rule_id}").status, 204)
        gone = self.call("GET", f"{RULES}/{rule_id}")
        self.assertEqual((gone.status, gone.body), (404, {"errors": ["Not Found"]}))
        self.assertEqual(self.call("DELETE", f"{RULES}/{rule_id}").status, 404)

    def test_listing_crosses_the_page_boundary(self) -> None:
        for index in range(120):
            self.assertEqual(self.call("POST", RULES, rule_body(f"rule {index:03d}")).status, 200)
        seen, number = [], 0
        while True:
            page = self.call("GET", f"{RULES}?page[size]=100&page[number]={number}")
            self.assertEqual(page.status, 200)
            seen.extend(rule["name"] for rule in page.body["data"])
            self.assertLessEqual(
                len(page.body["data"]), 50, "the stand-in caps a page at STAND_IN_PAGE_MAX"
            )
            if len(page.body["data"]) < 50:
                break
            number += 1
        self.assertEqual(sorted(seen), [f"rule {i:03d}" for i in range(120)])
        self.assertEqual(number, 2)

    def test_tamper_changes_the_tenant_behind_the_cli(self) -> None:
        rule_id = self.call("POST", RULES, rule_body()).body["id"]
        self.assertEqual(self.tenant.tamper(id=rule_id, merge={"tags": ["x"]}).status, 200)
        self.assertEqual(self.call("GET", f"{RULES}/{rule_id}").body["tags"], ["x"])
        self.assertEqual(self.tenant.tamper(id=rule_id, delete=True).status, 200)
        self.assertEqual(self.call("GET", f"{RULES}/{rule_id}").status, 404)

    def test_logs_search_answers_and_refuses_a_bad_query(self) -> None:
        ok = self.call(
            "POST",
            "/api/v2/logs/events/search",
            {
                "filter": {"query": "source:cloudtrail", "from": "now-1d", "to": "now"},
                "page": {"limit": 3},
            },
        )
        self.assertEqual(ok.status, 200, ok.text)
        self.assertEqual(len(ok.body["data"]), 3)
        bad = self.call("POST", "/api/v2/logs/events/search", {"filter": {"query": "a AND ("}})
        self.assertEqual(bad.status, 400)
        self.assertIn("errors", bad.body)


@unittest.skipUnless(OPENTIDE_BIN, "set OPENTIDE_BIN to drive the real opentide")
class DatadogCli(unittest.TestCase):
    """create, read back, update, tamper, drift fix, query, disable, delete, prune, bulk."""

    def toml(self, url: str) -> str:
        return (
            '[platform]\nenabled = true\nname = "Datadog Cloud SIEM"\n\n'
            '[[tenants]]\nname = "us"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nsite = "datadoghq.com"\napi_url = "{url}"\n'
            'api_key = "$DATADOG_US_API_KEY"\napp_key = "$DATADOG_US_APP_KEY"\n'
            '[tenants.setup.notifications]\nsoc = "@slack-soc-alerts"\n'
        )

    def test_lifecycle(self) -> None:
        env = {"DATADOG_US_API_KEY": "dd-api-key", "DATADOG_US_APP_KEY": "dd-app-key"}
        threshold = (FIXTURES / "datadog" / "rule-datadog-threshold-1.0.yaml").read_text()
        minimal = (FIXTURES / "datadog" / "rule-datadog-minimal-1.0.yaml").read_text()
        with StandIn("datadog") as tenant, workspace("datadog", self.toml(tenant.url), env) as ws:
            ws.write_rule("threshold.yaml", threshold)
            ws.write_rule("minimal.yaml", minimal)
            ws.commit()

            dry = ws.deploy("--dry-run")
            self.assertEqual(dry.code, 0, dry)
            self.assertEqual(tenant.state()["rules"], [], "a dry run writes nothing")

            first = ws.deploy()
            self.assertEqual((first.code, first.summary("create")), (0, 2), first)
            self.assertEqual(len(tenant.state()["rules"]), 2)
            again = ws.deploy()
            self.assertEqual((again.code, again.summary("unchanged")), (0, 2), again)
            self.assertEqual(ws.drift().doc["summary"]["in_sync"], 2)

            ws.write_rule("minimal.yaml", minimal.replace("name: ", "name: Renamed ", 1))
            ws.commit("update")
            self.assertEqual(ws.deploy().summary("update"), 1)

            victim = next(r for r in tenant.state()["rules"] if "Renamed" not in r["name"])
            tenant.tamper(id=victim["id"], merge={"tags": ["tampered:yes"]})
            report = ws.drift()
            self.assertEqual(report.doc["summary"]["drifted"], 1, report)
            fixed = ws.run("drift", "fix", "--platform", "datadog", "--to", "tenant", "--yes")
            self.assertEqual(fixed.code, 0, fixed)
            self.assertEqual(ws.drift().doc["summary"]["drifted"], 0)

            rows = ws.run("query", "--platform", "datadog", "@evt.outcome:Failure", "--limit", "3")
            self.assertEqual(rows.code, 0, rows)
            refused = ws.run("query", "--platform", "datadog", "a AND (", "--limit", "3")
            self.assertEqual(refused.code, 1, refused)

            ws.write_rule("minimal.yaml", set_status(minimal, "DISABLED"))
            ws.commit("disable")
            self.assertEqual(ws.deploy("--keep-deprecated").summary("disable"), 1)
            self.assertTrue(any(r["isEnabled"] is False for r in tenant.state()["rules"]))

            ws.remove_rule("minimal.yaml")
            ws.commit("remove file")
            pruned = ws.deploy("--prune")
            self.assertEqual(pruned.code, 0, pruned)
            self.assertEqual(len(tenant.state()["rules"]), 1)

    def test_bulk_needs_allow_bulk_and_prune_removes_the_gone(self) -> None:
        env = {"DATADOG_US_API_KEY": "dd-api-key", "DATADOG_US_APP_KEY": "dd-app-key"}
        template = (FIXTURES / "datadog" / "rule-datadog-threshold-1.0.yaml").read_text()
        with StandIn("datadog") as tenant, workspace("datadog", self.toml(tenant.url), env) as ws:
            for index in range(60):
                ws.write_rule(f"bulk-{index:03d}.yaml", clone_rule(template, index))
            ws.commit()
            refused = ws.deploy(all_rules=False)
            self.assertEqual(refused.code, 2, refused)
            self.assertEqual(tenant.state()["rules"], [])
            done = ws.deploy("--allow-bulk", all_rules=False)
            self.assertEqual((done.code, done.summary("create")), (0, 60), done)
            self.assertEqual(ws.drift().doc["summary"]["in_sync"], 60)
            for index in range(10):
                ws.remove_rule(f"bulk-{index:03d}.yaml")
            ws.commit("remove ten")
            self.assertEqual(ws.deploy("--prune").summary("delete"), 10)
            self.assertEqual(len(tenant.state()["rules"]), 50)


if __name__ == "__main__":
    unittest.main()
