"""The Bitdefender GravityZone stand-in's own tests: its JSON-RPC API, then the real ``opentide``.

Plain ``python3 -I -m unittest`` runs the API tests. The CLI class needs ``OPENTIDE_BIN``. The
connector paces ``createCustomRule`` and ``deleteCustomRule`` at 5 a minute a key (real time), so
the CLI walk keeps to three of them, the bulk refusal sends none, and the 60-rule bulk run
(about twelve minutes) needs ``OPENTIDE_E2E_SLOW=1`` as well.
"""

from __future__ import annotations

import base64
import os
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

KEY = "gz-stand-in-key"
ENDPOINT = "/api/v1.0/jsonrpc/incidents"
BASIC = {"Authorization": "Basic " + base64.b64encode(f"{KEY}:".encode()).decode()}


def params(name: str = "Stand-in rule", **extra: object) -> dict[str, object]:
    return {
        "type": 1,
        "subtype": 0,
        "name": name,
        "description": "d",
        "tags": ["managed-by-opentide"],
        "returnRuleId": True,
        "settings": {
            "status": 1,
            "severity": 3,
            "target": "process",
            "criteriaList": [
                {"field": "Process.Name", "relation": "is", "value": "powershell.exe"}
            ],
            "automaticActions": [{"type": 1, "enabled": False}],
        },
        **extra,
    }


class BitdefenderApi(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tenant = StandIn("bitdefender", {"STAND_IN_PAGE_MAX": "50"}).__enter__()

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tenant.__exit__()

    def setUp(self) -> None:
        self.tenant.reset()
        self.next_id = 0

    def rpc(self, method: str, body: dict[str, object], headers: dict[str, str] | None = None):
        self.next_id += 1
        return self.tenant.call(
            "POST",
            ENDPOINT,
            {"jsonrpc": "2.0", "id": self.next_id, "method": method, "params": body},
            BASIC if headers is None else headers,
        )

    def test_a_wrong_key_is_unauthorized(self) -> None:
        wrong = {"Authorization": "Basic " + base64.b64encode(b"nope:").decode()}
        for headers in ({}, wrong):
            reply = self.rpc("getCustomRulesList", {"type": 1}, headers)
            self.assertEqual(reply.status, 401, headers)
        self.assertEqual(
            self.rpc("getCustomRulesList", {"type": 1}, {"X-API-Key": KEY}).status, 200
        )

    def test_a_malformed_rule_is_a_json_rpc_error(self) -> None:
        bad = params()
        del bad["settings"]
        reply = self.rpc("createCustomRule", bad)
        self.assertEqual(reply.body["error"]["code"], -32602, reply.text)
        self.assertEqual(self.tenant.state()["rules"], [])
        self.assertEqual(self.rpc("noSuchMethod", {}).body["error"]["code"], -32601)

    def test_the_whole_lifecycle(self) -> None:
        created = self.rpc("createCustomRule", params())
        rule_id = created.body["result"]
        self.assertRegex(rule_id, r"^[0-9a-f]{24}$")
        duplicate = self.rpc("createCustomRule", params())
        self.assertEqual(duplicate.body["error"]["code"], -32602)
        self.assertIn("already exists", duplicate.body["error"]["data"]["details"])

        listed = self.rpc("getCustomRulesList", {"type": 1}).body["result"]
        self.assertEqual([r["id"] for r in listed["items"]], [rule_id])

        updated = self.rpc("updateCustomRule", {"type": 1, "ruleId": rule_id, "name": "Renamed"})
        self.assertTrue(updated.body["result"], updated.text)
        settings = dict(params()["settings"], status=0)
        self.assertTrue(
            self.rpc("updateCustomRule", {"type": 1, "ruleId": rule_id, "settings": settings}).body[
                "result"
            ]
        )
        read = self.rpc("getCustomRulesList", {"type": 1}).body["result"]["items"][0]
        self.assertEqual((read["name"], read["settings"]["status"]), ("Renamed", 0))

        self.assertTrue(self.rpc("deleteCustomRule", {"type": 1, "ruleId": rule_id}).body["result"])
        again = self.rpc("deleteCustomRule", {"type": 1, "ruleId": rule_id})
        self.assertEqual(again.body["error"]["code"], -32002)
        self.assertEqual(self.rpc("getCustomRulesList", {"type": 1}).body["result"]["total"], 0)

    def test_listing_crosses_the_page_boundary(self) -> None:
        for index in range(120):
            self.assertIn("result", self.rpc("createCustomRule", params(f"rule {index:03d}")).body)
        names, page = [], 1
        while True:
            answer = self.rpc("getCustomRulesList", {"type": 1, "page": page, "perPage": 100}).body[
                "result"
            ]
            self.assertLessEqual(len(answer["items"]), 50, "capped at STAND_IN_PAGE_MAX")
            names += [r["name"] for r in answer["items"]]
            if page >= answer["pagesCount"]:
                break
            page += 1
        self.assertEqual((page, len(set(names))), (3, 120))

    def test_tamper_changes_the_tenant_behind_the_cli(self) -> None:
        rule_id = self.rpc("createCustomRule", params()).body["result"]
        self.assertEqual(self.tenant.tamper(id=rule_id, merge={"tags": ["x"]}).status, 200)
        item = self.rpc("getCustomRulesList", {"type": 1}).body["result"]["items"][0]
        self.assertEqual(item["tags"], ["x"])
        self.tenant.tamper(id=rule_id, delete=True)
        self.assertEqual(self.rpc("getCustomRulesList", {"type": 1}).body["result"]["total"], 0)


@unittest.skipUnless(OPENTIDE_BIN, "set OPENTIDE_BIN to drive the real opentide")
class BitdefenderCli(unittest.TestCase):
    ENV = {"GRAVITYZONE_API_KEY": KEY}

    def toml(self, url: str) -> str:
        return (
            '[platform]\nenabled = true\nname = "Bitdefender GravityZone"\n\n'
            '[[tenants]]\nname = "gravityzone-eu"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nurl = "{url}/api"\napi_key = "$GRAVITYZONE_API_KEY"\n'
            'key_type = "personal"\nautomatic_actions = true\ntags = ["managed-by-opentide"]\n\n'
            "[tenants.setup.endpoint_tags]\n"
            'tier0-servers = { tag_id = "5b680f6fb1a43d860a7b23c8", '
            'company_id = "61827b8036492c2fc0718722" }\n'
        )

    def test_lifecycle(self) -> None:
        detection = (FIXTURES / "bitdefender" / "rule-bitdefender-detection-1.0.yaml").read_text()
        yara = (FIXTURES / "bitdefender" / "rule-bitdefender-yara-1.0.yaml").read_text()
        with (
            StandIn("bitdefender") as tenant,
            workspace("bitdefender", self.toml(tenant.url), self.ENV) as ws,
        ):
            ws.write_rule("detection.yaml", detection)
            ws.write_rule("yara.yaml", yara)
            ws.commit()
            dry = ws.deploy("--dry-run")
            self.assertEqual(dry.code, 0, dry)
            self.assertEqual(tenant.state()["rules"], [])

            first = ws.deploy()
            self.assertEqual((first.code, first.summary("create")), (0, 2), first)
            self.assertEqual(ws.drift().doc["summary"]["in_sync"], 2)
            # The connector does not read before it writes: a second deploy updates both.
            again = ws.deploy()
            self.assertEqual((again.code, again.summary("update")), (0, 2), again)
            self.assertEqual(ws.drift().doc["summary"]["in_sync"], 2)

            victim = next(r for r in tenant.state()["rules"] if r["subtype"] == 0)
            tenant.tamper(id=victim["id"], merge={"tags": ["tampered"]})
            self.assertEqual(ws.drift().doc["summary"]["drifted"], 1)
            fixed = ws.run("drift", "fix", "--platform", "bitdefender", "--to", "tenant", "--yes")
            self.assertEqual(fixed.code, 0, fixed)
            self.assertEqual(ws.drift().doc["summary"]["drifted"], 0)

            ws.write_rule("detection.yaml", set_status(detection, "DISABLED"))
            ws.commit("disable")
            self.assertEqual(ws.deploy("--keep-deprecated").summary("disable"), 1)
            self.assertEqual(
                next(r for r in tenant.state()["rules"] if r["subtype"] == 0)["settings"]["status"],
                0,
            )

            ws.write_rule("detection.yaml", set_status(detection, "REMOVED"))
            ws.commit("remove")
            self.assertEqual(ws.deploy("--keep-deprecated").summary("delete"), 1)
            self.assertEqual(len(tenant.state()["rules"]), 1)

    def test_bulk_is_refused_without_allow_bulk(self) -> None:
        template = (FIXTURES / "bitdefender" / "rule-bitdefender-detection-1.0.yaml").read_text()
        with (
            StandIn("bitdefender") as tenant,
            workspace("bitdefender", self.toml(tenant.url), self.ENV) as ws,
        ):
            for index in range(60):
                ws.write_rule(f"bulk-{index:03d}.yaml", clone_rule(template, index))
            ws.commit()
            refused = ws.deploy(all_rules=False)
            self.assertEqual(refused.code, 2, refused)
            self.assertEqual(tenant.state()["rules"], [])

    @unittest.skipUnless(
        os.environ.get("OPENTIDE_E2E_SLOW"), "paced at 5 creates a minute: set OPENTIDE_E2E_SLOW=1"
    )
    def test_bulk_with_allow_bulk_and_prune(self) -> None:
        template = (FIXTURES / "bitdefender" / "rule-bitdefender-detection-1.0.yaml").read_text()
        with (
            StandIn("bitdefender") as tenant,
            workspace("bitdefender", self.toml(tenant.url), self.ENV) as ws,
        ):
            for index in range(60):
                ws.write_rule(f"bulk-{index:03d}.yaml", clone_rule(template, index))
            ws.commit()
            done = ws.deploy("--allow-bulk", all_rules=False)
            self.assertEqual((done.code, done.summary("create")), (0, 60), done)
            self.assertEqual(len(tenant.state()["rules"]), 60)
            for index in range(10):
                ws.remove_rule(f"bulk-{index:03d}.yaml")
            ws.commit("remove ten")
            self.assertEqual(ws.deploy("--prune").summary("delete"), 10)
            self.assertEqual(len(tenant.state()["rules"]), 50)


if __name__ == "__main__":
    unittest.main()
