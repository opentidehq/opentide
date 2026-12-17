"""The Google SecOps stand-in's own tests: its API, then the real ``opentide`` against it.

Plain ``python3 -I -m unittest`` runs the API tests. The CLI class needs ``OPENTIDE_BIN``.
The service-account key is built from the throwaway RSA key the connector's own tests use
(the stand-in does not verify the JWT signature), with ``token_uri`` at the stand-in.
"""

from __future__ import annotations

import base64
import json
import sys
import textwrap
import unittest
from pathlib import Path
from urllib.parse import urlencode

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

REPO = Path(__file__).resolve().parents[3]
TEST_KEY = REPO / "crates" / "opentide-connectors" / "src" / "google_secops" / "test_key.b64"
BASE = "/v1/projects/acme-secops/locations/eu/instances/inst-1"
ALPHA = BASE.replace("/v1/", "/v1alpha/")
PROCESS = (FIXTURES / "google_secops" / "rule-google-secops-process-1.0.yaral").read_text()


def service_account_key(token_uri: str) -> str:
    der = TEST_KEY.read_text().strip()
    pem = (
        "-----BEGIN PRIVATE KEY-----\n"
        + "\n".join(textwrap.wrap(der, 64))
        + "\n-----END PRIVATE KEY-----\n"
    )
    return json.dumps(
        {
            "type": "service_account",
            "project_id": "acme",
            "private_key_id": "kid-1",
            "private_key": pem,
            "client_email": "deploy@acme.iam.gserviceaccount.com",
            "token_uri": token_uri,
        }
    )


def jwt(claims: dict[str, object]) -> str:
    def part(value: object) -> str:
        return base64.urlsafe_b64encode(json.dumps(value).encode()).rstrip(b"=").decode()

    return f"{part({'alg': 'RS256', 'typ': 'JWT'})}.{part(claims)}.{part('sig')}"


def rule_text(name: str = "stand_in_rule") -> str:
    return (
        f'rule {name} {{\n  meta:\n    severity = "LOW"\n  events:\n'
        '    $e.metadata.event_type = "USER_LOGIN"\n    $e.principal.hostname = $host\n'
        "  condition:\n    $e\n}\n"
    )


class GoogleSecOpsApi(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tenant = StandIn("google_secops", {"STAND_IN_PAGE_MAX": "50"}).__enter__()

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tenant.__exit__()

    def setUp(self) -> None:
        import time

        self.tenant.reset()
        form = urlencode(
            {
                "grant_type": "urn:ietf:params:oauth:grant-type:jwt-bearer",
                "assertion": jwt(
                    {
                        "iss": "deploy@acme.iam.gserviceaccount.com",
                        "scope": "https://www.googleapis.com/auth/cloud-platform",
                        "aud": self.tenant.url + "/token",
                        "iat": int(time.time()),
                        "exp": int(time.time()) + 3600,
                    }
                ),
            }
        )
        token = self.tenant.call(
            "POST",
            "/token",
            headers={"Content-Type": "application/x-www-form-urlencoded"},
            raw=form.encode(),
        )
        self.assertEqual(token.status, 200, token.text)
        self.auth = {"Authorization": f"Bearer {token.body['access_token']}"}

    def call(self, method: str, path: str, body: object = None):
        return self.tenant.call(method, path, body, self.auth)

    def test_a_missing_or_wrong_token_is_unauthenticated(self) -> None:
        for headers in ({}, {"Authorization": "Bearer nope"}):
            reply = self.tenant.call("GET", BASE + "/rules", None, headers)
            self.assertEqual(reply.status, 401)
            self.assertEqual(reply.body["error"]["status"], "UNAUTHENTICATED")
        bad = self.tenant.call(
            "POST",
            "/token",
            headers={"Content-Type": "application/x-www-form-urlencoded"},
            raw=urlencode(
                {
                    "grant_type": "urn:ietf:params:oauth:grant-type:jwt-bearer",
                    "assertion": jwt({"iss": "x"}),
                }
            ).encode(),
        )
        self.assertEqual(bad.status, 400)

    def test_a_malformed_rule_is_invalid_argument(self) -> None:
        verify = self.call("POST", BASE + ":verifyRuleText", {"ruleText": "rule x { nonsense }"})
        self.assertEqual(verify.status, 200)
        self.assertFalse(verify.body["success"])
        reply = self.call("POST", BASE + "/rules", {"text": "rule x { nonsense }"})
        self.assertEqual((reply.status, reply.body["error"]["status"]), (400, "INVALID_ARGUMENT"))
        self.assertTrue(
            self.call("POST", BASE + ":verifyRuleText", {"ruleText": rule_text()}).body["success"]
        )

    def test_the_whole_lifecycle(self) -> None:
        created = self.call("POST", BASE + "/rules", {"text": rule_text()})
        self.assertEqual(created.status, 200, created.text)
        rule = created.body["name"].rsplit("/", 1)[1]
        self.assertTrue(rule.startswith("ru_"))
        self.assertEqual(self.call("POST", BASE + "/rules", {"text": rule_text()}).status, 409)

        deployment = f"{BASE}/rules/{rule}/deployment"
        self.assertFalse(self.call("GET", deployment).body["enabled"])
        on = self.call(
            "PATCH",
            deployment + "?updateMask=enabled,alerting",
            {"enabled": True, "alerting": True},
        )
        self.assertEqual(on.status, 200, on.text)
        self.assertTrue(self.call("GET", deployment).body["enabled"])

        edited = rule_text().replace("LOW", "HIGH")
        patched = self.call(
            "PATCH",
            f"{BASE}/rules/{rule}?updateMask=text",
            {"text": edited, "etag": created.body["etag"]},
        )
        self.assertEqual(patched.status, 200, patched.text)
        self.assertIn("HIGH", self.call("GET", f"{BASE}/rules/{rule}?view=FULL").body["text"])
        stale = self.call(
            "PATCH",
            f"{BASE}/rules/{rule}?updateMask=text",
            {"text": rule_text(), "etag": created.body["etag"]},
        )
        self.assertEqual((stale.status, stale.body["error"]["status"]), (409, "ABORTED"))

        refused = self.call("PATCH", deployment + "?updateMask=enabled", {"enabled": False})
        self.assertEqual(
            (refused.status, refused.body["error"]["status"]), (400, "FAILED_PRECONDITION")
        )
        self.call(
            "PATCH",
            deployment + "?updateMask=enabled,alerting",
            {"enabled": False, "alerting": False},
        )
        self.assertFalse(self.call("GET", deployment).body["enabled"])
        self.assertEqual(self.call("DELETE", f"{BASE}/rules/{rule}?force=true").status, 200)
        gone = self.call("GET", f"{BASE}/rules/{rule}")
        self.assertEqual((gone.status, gone.body["error"]["status"]), (404, "NOT_FOUND"))

    def test_listing_pages_by_token(self) -> None:
        for index in range(120):
            self.assertEqual(
                self.call("POST", BASE + "/rules", {"text": rule_text(f"r{index:03d}")}).status, 200
            )
        names, token, pages = [], "", 0
        while True:
            page = self.call(
                "GET", f"{BASE}/rules?pageSize=1000" + (f"&pageToken={token}" if token else "")
            )
            self.assertEqual(page.status, 200)
            self.assertLessEqual(len(page.body["rules"]), 50)
            names += [r["displayName"] for r in page.body["rules"]]
            pages += 1
            token = page.body.get("nextPageToken", "")
            if not token:
                break
        self.assertEqual((pages, len(set(names))), (3, 120))

    def test_tamper_edits_the_deployment_behind_the_cli(self) -> None:
        rule = (
            self.call("POST", BASE + "/rules", {"text": rule_text()}).body["name"].rsplit("/", 1)[1]
        )
        self.assertEqual(self.tenant.tamper(id=rule, deployment={"enabled": True}).status, 200)
        self.assertTrue(self.call("GET", f"{BASE}/rules/{rule}/deployment").body["enabled"])
        self.assertEqual(self.tenant.tamper(id=rule, delete=True).status, 200)
        self.assertEqual(self.call("GET", f"{BASE}/rules/{rule}").status, 404)

    def test_udm_search_and_test_run(self) -> None:
        query = urlencode(
            {
                "query": 'metadata.event_type = "USER_LOGIN"',
                "limit": "3",
                "queryDialect": "YL2",
                "timeRange.startTime": "2000-01-01T00:00:00Z",
                "timeRange.endTime": "2100-01-01T00:00:00Z",
            }
        )
        ok = self.call("GET", f"{BASE}:udmSearch?{query}")
        self.assertEqual(ok.status, 200, ok.text)
        self.assertLessEqual(len(ok.body["events"]), 3)
        bad = self.call("GET", f"{BASE}:udmSearch?" + urlencode({"query": "((("}))
        self.assertEqual((bad.status, bad.body["error"]["status"]), (400, "INVALID_ARGUMENT"))
        run = self.call(
            "POST", f"{ALPHA}/legacy:legacyRunTestRule", {"text": rule_text(), "maxResults": 5}
        )
        self.assertEqual(run.status, 200, run.text)
        self.assertEqual(run.body[-1]["progressPercent"], 100)


@unittest.skipUnless(OPENTIDE_BIN, "set OPENTIDE_BIN to drive the real opentide")
class GoogleSecOpsCli(unittest.TestCase):
    def toml(self, url: str, deletion: str = "delete") -> str:
        return (
            '[platform]\nenabled = true\nname = "Google Security Operations"\n\n'
            '[[tenants]]\nname = "secops-eu"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            '[tenants.setup]\nproject = "acme-secops"\nlocation = "eu"\n'
            f'instance = "3f0ac524-5ae1-4bfd-b86d-53afc953e7e6"\nendpoint = "{url}"\n'
            f'credentials = "$GOOGLE_SECOPS_CREDENTIALS"\ndeletion = "{deletion}"\n'
        )

    def workspace(self, tenant: StandIn, deletion: str = "delete"):
        import tempfile

        key = Path(tempfile.mkdtemp(prefix="gso-key-")) / "key.json"
        key.write_text(service_account_key(tenant.url + "/token"))
        self.addCleanup(key.unlink)
        return workspace(
            "google_secops",
            self.toml(tenant.url, deletion),
            {"GOOGLE_SECOPS_CREDENTIALS": str(key)},
        )

    @staticmethod
    def rules(tenant: StandIn) -> list[dict]:
        return [entry for store in tenant.state().values() for entry in store]

    def test_lifecycle(self) -> None:
        process = (FIXTURES / "google_secops" / "rule-google-secops-process-1.0.yaml").read_text()
        with StandIn("google_secops") as tenant, self.workspace(tenant) as ws:
            ws.write_rule("process.yaml", process)
            ws.commit()
            dry = ws.deploy("--dry-run")
            self.assertEqual(dry.code, 0, dry)
            self.assertEqual(self.rules(tenant), [])

            first = ws.deploy()
            self.assertEqual((first.code, first.summary("create")), (0, 1), first)
            again = ws.deploy()
            self.assertEqual((again.code, again.summary("unchanged")), (0, 1), again)
            self.assertEqual(ws.drift().doc["summary"]["in_sync"], 1)

            ws.write_rule("process.yaml", process.replace("-enc", "-encodedcommand", 1))
            ws.commit("update")
            self.assertEqual(ws.deploy().summary("update"), 1)

            rule = self.rules(tenant)[0]["rule"]["name"].rsplit("/", 1)[1]
            tenant.tamper(id=rule, deployment={"enabled": False})
            self.assertEqual(ws.drift().doc["summary"]["drifted"], 1)
            fixed = ws.run("drift", "fix", "--platform", "google_secops", "--to", "tenant", "--yes")
            self.assertEqual(fixed.code, 0, fixed)
            self.assertEqual(ws.drift().doc["summary"]["drifted"], 0)

            rows = ws.run(
                "query",
                "--platform",
                "google_secops",
                'metadata.event_type = "USER_LOGIN"',
                "--limit",
                "3",
            )
            self.assertEqual(rows.code, 0, rows)
            self.assertEqual(
                ws.run("query", "--platform", "google_secops", "(((", "--limit", "3").code, 1
            )
            self.assertEqual(
                ws.run("validate", "query", "--platform", "google_secops", "--live").code, 0
            )

            ws.write_rule("process.yaml", set_status(process, "DISABLED"))
            ws.commit("disable")
            self.assertEqual(ws.deploy("--keep-deprecated").summary("disable"), 1)
            self.assertFalse(self.rules(tenant)[0]["deployment"]["enabled"])
            self.assertEqual(ws.drift().doc["summary"]["drifted"], 0)

            ws.write_rule("process.yaml", set_status(process, "REMOVED"))
            ws.commit("remove")
            self.assertEqual(ws.deploy("--keep-deprecated").summary("delete"), 1)
            self.assertEqual(self.rules(tenant), [])

    def test_archive_keeps_the_rule(self) -> None:
        process = (FIXTURES / "google_secops" / "rule-google-secops-process-1.0.yaml").read_text()
        with StandIn("google_secops") as tenant, self.workspace(tenant, "archive") as ws:
            ws.write_rule("process.yaml", process)
            ws.commit()
            self.assertEqual(ws.deploy().code, 0)
            ws.write_rule("process.yaml", set_status(process, "REMOVED"))
            ws.commit("remove")
            self.assertEqual(ws.deploy("--keep-deprecated").code, 0)
            kept = self.rules(tenant)
            self.assertEqual(len(kept), 1)
            self.assertTrue(kept[0]["deployment"]["archived"])

    def test_backtest_of_a_rule_with_no_matching_events(self) -> None:
        process = (FIXTURES / "google_secops" / "rule-google-secops-process-1.0.yaml").read_text()
        with StandIn("google_secops") as tenant, self.workspace(tenant) as ws:
            ws.write_rule("process.yaml", process)
            ws.commit()
            result = ws.run("backtest", "--platform", "google_secops", "--all", "--window", "14d")
            self.assertEqual(result.code, 0, result)

    def test_bulk_needs_allow_bulk_and_prune_removes_the_gone(self) -> None:
        template = (FIXTURES / "google_secops" / "rule-google-secops-process-1.0.yaml").read_text()
        with StandIn("google_secops") as tenant, self.workspace(tenant) as ws:
            self.bulk(tenant, ws, template)

    def bulk(self, tenant: StandIn, ws: Workspace, template: str) -> None:
        for index in range(60):
            ws.write_rule(f"bulk-{index:03d}.yaml", clone_rule(template, index))
        ws.commit()
        refused = ws.deploy(all_rules=False)
        self.assertEqual(refused.code, 2, refused)
        self.assertEqual(self.rules(tenant), [])
        done = ws.deploy("--allow-bulk", all_rules=False)
        self.assertEqual((done.code, done.summary("create")), (0, 60), done)
        self.assertEqual(ws.drift().doc["summary"]["in_sync"], 60)
        for index in range(10):
            ws.remove_rule(f"bulk-{index:03d}.yaml")
        ws.commit("remove ten")
        self.assertEqual(ws.deploy("--prune").summary("delete"), 10)
        self.assertEqual(len(self.rules(tenant)), 50)


if __name__ == "__main__":
    unittest.main()
