"""The Exabeam stand-in's own tests: its API, then the real ``opentide`` against it.

Plain ``python3 -I -m unittest`` runs the API tests. The CLI class needs ``OPENTIDE_BIN``; its
bulk run is paced by the connector at Exabeam's 100 requests a minute, so it needs
``OPENTIDE_E2E_SLOW=1`` too.
"""

from __future__ import annotations

import os
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from stand_in_cli import (
    FIXTURES,
    OPENTIDE_BIN,
    StandIn,
    Workspace,
    clone_rule,
    set_status,
    workspace,
)

RULES = "/correlation-rules/v2/rules"


def rule_body(name: str = "Failed logins", **extra: object) -> dict[str, object]:
    return {
        "name": name,
        "description": "d",
        "severity": "high",
        "enabled": True,
        "testMode": False,
        "sequencesConfig": {
            "sequences": [
                {
                    "name": "failed",
                    "query": 'activity_type:"app-login" AND outcome:"fail"',
                    "condition": {
                        "triggerOnAnyMatch": False,
                        "groupByOption": True,
                        "groupBy": ["src_ip"],
                        "functionType": "count",
                        "subject": "field",
                        "operator": "more_than",
                        "value": "5",
                        "time": 30,
                        "unit": "minutes",
                    },
                }
            ],
            "outcomes": {
                "sendAlertTriage": False,
                "createCase": True,
                "sendEmail": False,
                "case": {"description": "c"},
            },
        },
        **extra,
    }


class ExabeamApi(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tenant = StandIn("exabeam").__enter__()

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tenant.__exit__()

    def setUp(self) -> None:
        self.tenant.reset()
        token = self.tenant.call(
            "POST",
            "/auth/v1/token",
            {
                "client_id": "stand-in-id",
                "client_secret": "stand-in-secret",
                "grant_type": "client_credentials",
            },
        )
        self.assertEqual(token.status, 200, token.text)
        self.auth = {"Authorization": f"Bearer {token.body['access_token']}"}

    def call(self, method: str, path: str, body: object = None):
        return self.tenant.call(method, path, body, self.auth)

    def test_a_wrong_secret_or_token_is_refused(self) -> None:
        bad = self.tenant.call(
            "POST",
            "/auth/v1/token",
            {
                "client_id": "stand-in-id",
                "client_secret": "wrong",
                "grant_type": "client_credentials",
            },
        )
        self.assertEqual(bad.status, 401)
        for headers in ({}, {"Authorization": "Bearer nope"}):
            self.assertEqual(self.tenant.call("GET", RULES, None, headers).status, 401, headers)

    def test_a_malformed_rule_is_a_400_with_errors(self) -> None:
        bad = rule_body(severity="catastrophic")
        reply = self.call("POST", RULES, bad)
        self.assertEqual(reply.status, 400, reply.text)
        self.assertIn("errors", reply.body)
        self.assertEqual(self.tenant.state()["rules"], [])
        self.assertEqual(self.call("POST", RULES, rule_body("")).status, 400)

    def test_the_whole_lifecycle(self) -> None:
        created = self.call("POST", RULES, rule_body())
        self.assertIn(created.status, (200, 201), created.text)
        rule_id = created.body.get("id") or created.body.get("ruleId")
        self.assertTrue(rule_id, created.text)
        self.assertEqual(self.call("POST", RULES, rule_body()).status, 400, "a name is unique")

        self.assertEqual(self.call("GET", f"{RULES}/{rule_id}").body["name"], "Failed logins")
        replaced = self.call("PUT", f"{RULES}/{rule_id}", rule_body("Renamed", enabled=False))
        self.assertEqual(replaced.status, 200, replaced.text)
        read = self.call("GET", f"{RULES}/{rule_id}").body
        self.assertEqual((read["name"], read["enabled"]), ("Renamed", False))
        listed = self.call("GET", RULES).body
        self.assertEqual(
            [r["name"] for r in (listed if isinstance(listed, list) else listed["rules"])],
            ["Renamed"],
        )

        self.assertEqual(self.call("DELETE", f"{RULES}/{rule_id}").status, 204)
        gone = self.call("GET", f"{RULES}/{rule_id}")
        self.assertEqual(gone.status, 404)
        self.assertEqual(gone.body["errors"][0]["code"], "NOT_FOUND")

    def test_tamper_changes_the_tenant_behind_the_cli(self) -> None:
        rule_id = (
            self.call("POST", RULES, rule_body()).body.get("id")
            or self.tenant.state()["rules"][0]["id"]
        )
        self.assertEqual(self.tenant.tamper(id=rule_id, merge={"severity": "low"}).status, 200)
        self.assertEqual(self.call("GET", f"{RULES}/{rule_id}").body["severity"], "low")

    def test_search_answers_aggregates_and_refuses_a_syntax_error(self) -> None:
        window = {"startTime": "2000-01-01T00:00:00Z", "endTime": "2100-01-01T00:00:00Z"}
        ok = self.call(
            "POST",
            "/search/v2/events",
            {
                "fields": ["activity_type"],
                "filter": 'activity_type:"app-login"',
                "limit": 3,
                **window,
            },
        )
        self.assertEqual(ok.status, 200, ok.text)
        self.assertLessEqual(len(ok.body["rows"]), 3)
        bad = self.call(
            "POST",
            "/search/v2/events",
            {"fields": ["a"], "filter": "a AND (", "limit": 3, **window},
        )
        self.assertEqual(bad.status, 400, bad.text)


def count_rule() -> str:
    """The threshold fixture as a plain count rule, which the offline backtest can replay."""
    text = (FIXTURES / "exabeam" / "rule-exabeam-threshold-1.0.yaml").read_text()
    text = text.replace("function: unique_count\n          field: user\n", "function: count\n")
    return text.replace("value: 3\n", "value: 5\n")


@unittest.skipUnless(OPENTIDE_BIN, "set OPENTIDE_BIN to drive the real opentide")
class ExabeamCli(unittest.TestCase):
    ENV = {"EXABEAM_CLIENT_ID": "stand-in-id", "EXABEAM_CLIENT_SECRET": "stand-in-secret"}

    def toml(self, url: str) -> str:
        return (
            '[platform]\nenabled = true\nname = "Exabeam New-Scale SIEM"\n\n'
            '[[tenants]]\nname = "exabeam-eu"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nregion = "eu"\napi_url = "{url}"\n'
            'client_id = "$EXABEAM_CLIENT_ID"\nclient_secret = "$EXABEAM_CLIENT_SECRET"\n'
        )

    def test_lifecycle(self) -> None:
        threshold = (FIXTURES / "exabeam" / "rule-exabeam-threshold-1.0.yaml").read_text()
        sequence = (FIXTURES / "exabeam" / "rule-exabeam-sequence-1.0.yaml").read_text()
        with (
            StandIn("exabeam") as tenant,
            workspace("exabeam", self.toml(tenant.url), self.ENV) as ws,
        ):
            ws.write_rule("threshold.yaml", threshold)
            ws.write_rule("sequence.yaml", sequence)
            ws.commit()

            dry = ws.deploy("--dry-run")
            self.assertEqual(dry.code, 0, dry)
            self.assertEqual(tenant.state()["rules"], [])

            first = ws.deploy()
            self.assertEqual((first.code, first.summary("create")), (0, 2), first)
            self.assertEqual(len(tenant.state()["rules"]), 2)
            self.assertEqual(ws.drift().doc["summary"]["in_sync"], 2)
            # The connector never reads before it writes: a second deploy replaces both rules.
            again = ws.deploy()
            self.assertEqual((again.code, again.summary("update")), (0, 2), again)

            ws.write_rule("threshold.yaml", threshold.replace("value: 3", "value: 4"))
            ws.commit("update")
            self.assertEqual(ws.deploy().code, 0)
            self.assertEqual(ws.drift().doc["summary"]["in_sync"], 2)

            victim = next(r for r in tenant.state()["rules"] if r["name"].startswith("Password"))
            tenant.tamper(id=victim["id"], merge={"severity": "low", "enabled": False})
            report = ws.drift()
            self.assertEqual(report.doc["summary"]["drifted"], 1, report)
            fixed = ws.run("drift", "fix", "--platform", "exabeam", "--to", "tenant", "--yes")
            self.assertEqual(fixed.code, 0, fixed)
            self.assertEqual(ws.drift().doc["summary"]["drifted"], 0)

            rows = ws.run(
                "query", "--platform", "exabeam", 'activity_type:"app-login"', "--limit", "3"
            )
            self.assertEqual(rows.code, 0, rows)
            self.assertEqual(
                ws.run("query", "--platform", "exabeam", "a AND (", "--limit", "3").code, 1
            )
            live = ws.run("validate", "query", "--platform", "exabeam", "--live")
            self.assertIn(live.code, (0, 2), live)

            ws.write_rule("sequence.yaml", set_status(sequence, "DISABLED"))
            ws.commit("disable")
            self.assertEqual(ws.deploy("--keep-deprecated").summary("disable"), 1)
            ws.write_rule("sequence.yaml", set_status(sequence, "REMOVED"))
            ws.commit("remove")
            self.assertEqual(ws.deploy("--keep-deprecated").summary("delete"), 1)
            self.assertEqual(len(tenant.state()["rules"]), 1)

    def test_backtest_of_a_count_rule(self) -> None:
        with (
            StandIn("exabeam") as tenant,
            workspace("exabeam", self.toml(tenant.url), self.ENV) as ws,
        ):
            ws.write_rule("count.yaml", count_rule())
            ws.commit()
            result = ws.run("backtest", "--platform", "exabeam", "--all", "--window", "7d")
            self.assertIn(result.code, (0, 1), result)
            row = result.doc["results"][0]
            self.assertEqual(row["status"], "over", row)
            self.assertGreater(row["alerts"], 0)

    @unittest.skipUnless(
        os.environ.get("OPENTIDE_E2E_SLOW"),
        "paced at 100 requests a minute: set OPENTIDE_E2E_SLOW=1",
    )
    def test_bulk_needs_allow_bulk_and_prune_removes_the_gone(self) -> None:
        template = (FIXTURES / "exabeam" / "rule-exabeam-threshold-1.0.yaml").read_text()
        with (
            StandIn("exabeam") as tenant,
            workspace("exabeam", self.toml(tenant.url), self.ENV) as ws,
        ):
            self.bulk(tenant, ws, template)

    def bulk(self, tenant: StandIn, ws: Workspace, template: str) -> None:
        for index in range(60):
            ws.write_rule(f"bulk-{index:03d}.yaml", clone_rule(template, index))
        ws.commit()
        refused = ws.deploy(all_rules=False)
        self.assertEqual(refused.code, 2, refused)
        self.assertEqual(tenant.state()["rules"], [])
        done = ws.deploy("--allow-bulk", all_rules=False)
        self.assertEqual((done.code, done.summary("create")), (0, 60), done)
        for index in range(10):
            ws.remove_rule(f"bulk-{index:03d}.yaml")
        ws.commit("remove ten")
        self.assertEqual(ws.deploy("--prune").summary("delete"), 10)
        self.assertEqual(len(tenant.state()["rules"]), 50)


if __name__ == "__main__":
    unittest.main()
