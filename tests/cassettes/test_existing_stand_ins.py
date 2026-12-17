"""The recorded stand-ins, audited for the rule lifecycle.

``tests/cassettes/<name>/tenant.py`` for graylog, harfanglab, elastic, carbon_black, splunk,
sentinel and defender were written to record cassettes. Their lifecycle additions
(``/__stand-in/{reset,state,tamper}``, reads, listings, ``STAND_IN_LIFECYCLE=1``) must leave every
recorded request answering as recorded: :class:`RecordedCassettes` replays them all. The API
classes test the additions; the CLI classes (``OPENTIDE_BIN`` set) walk the real ``opentide``
through deploy, drift, tamper and fix, disable, delete, prune and a bulk of 60 against the
stand-ins whose host the connector lets a tenant set. Sentinel and Defender (fixed Azure and
Graph hosts) and Splunk (TLS only) need ``cargo xtask route-proxy`` for the CLI, so only their
API is tested here.
"""

from __future__ import annotations

import base64
import os
import re
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import replay_check
from stand_in_cli import (
    OPENTIDE_BIN,
    StandIn,
    Workspace,
    clone_rule,
    set_status,
    workspace,
)

CORPUS = (
    Path(__file__).resolve().parents[1] / "golden" / "payloads" / "corpus" / "objects" / "rules"
)
FIXTURES = Path(__file__).resolve().parents[1] / "fixtures"
LIFECYCLE = {"STAND_IN_LIFECYCLE": "1"}


def uuid_of(text: str) -> str:
    found = re.search(r"uuid: (\S+)", text)
    assert found is not None
    return found.group(1)


class RecordedCassettes(unittest.TestCase):
    def test_every_recorded_request_still_answers_as_recorded(self) -> None:
        problems = []
        for name, path in replay_check.cassettes():
            if name in replay_check.SECRETS:
                problems += replay_check.replay(name, path)
        self.assertEqual(problems, [])


class GraylogApi(unittest.TestCase):
    def setUp(self) -> None:
        self.tenant = StandIn("graylog", {"GRAYLOG_TOKEN": "tok"}).__enter__()
        self.addCleanup(self.tenant.__exit__)
        basic = base64.b64encode(b"tok:token").decode()
        self.auth = {"Authorization": f"Basic {basic}", "X-Requested-By": "t"}

    def create(self, title: str):
        return self.tenant.call(
            "POST",
            "/api/events/definitions?schedule=true",
            {"title": title, "config": {}},
            self.auth,
        )

    def test_a_definition_is_read_listed_disabled_and_deleted(self) -> None:
        ids = [self.create(f"rule {n}").body["id"] for n in range(20)]
        self.assertEqual(len(set(ids)), 20, "ids past the third are new ones")
        one = self.tenant.call("GET", f"/api/events/definitions/{ids[0]}", None, self.auth)
        self.assertEqual(
            (one.status, one.body["state"], one.body["title"]), (200, "ENABLED", "rule 0")
        )
        put = self.tenant.call(
            "PUT",
            f"/api/events/definitions/{ids[0]}?schedule=false",
            {"title": "rule 0"},
            self.auth,
        )
        self.assertEqual(put.status, 200)
        self.assertEqual(
            self.tenant.call("GET", f"/api/events/definitions/{ids[0]}", None, self.auth).body[
                "state"
            ],
            "DISABLED",
        )
        seen, page = [], 1
        while True:
            listed = self.tenant.call(
                "GET", f"/api/events/definitions?page={page}", None, self.auth
            )
            self.assertEqual(listed.body["total"], 20)
            seen += [d["id"] for d in listed.body["event_definitions"]]
            if listed.body["count"] < listed.body["per_page"]:
                break
            page += 1
        self.assertEqual((sorted(seen), page), (sorted(ids), 2))
        self.assertEqual(
            self.tenant.call("DELETE", f"/api/events/definitions/{ids[0]}", None, self.auth).status,
            204,
        )
        self.assertEqual(
            self.tenant.call("GET", f"/api/events/definitions/{ids[0]}", None, self.auth).status,
            404,
        )
        self.assertEqual(self.tenant.call("GET", "/api/events/definitions", None, {}).status, 401)

    def test_tamper_reset_and_a_regex_with_parentheses_is_not_unbalanced(self) -> None:
        made = self.create("rule").body["id"]
        self.tenant.tamper(id=made, merge={"description": "edited"}, state="DISABLED")
        held = self.tenant.call("GET", f"/api/events/definitions/{made}", None, self.auth).body
        self.assertEqual((held["description"], held["state"]), ("edited", "DISABLED"))
        verdict = self.tenant.call(
            "POST",
            "/api/search/validate",
            {"query": r"a:/.*\\(winword|excel)\.exe/ AND b"},
            self.auth,
        )
        self.assertEqual(verdict.body["status"], "OK")
        bad = self.tenant.call("POST", "/api/search/validate", {"query": "a AND ("}, self.auth)
        self.assertEqual(bad.body["status"], "ERROR")
        self.tenant.reset()
        self.assertEqual(self.tenant.state()["definitions"], [])


class HarfanglabApi(unittest.TestCase):
    def setUp(self) -> None:
        self.tenant = StandIn(
            "harfanglab", {"HARFANGLAB_API_TOKEN": "tok", **LIFECYCLE}
        ).__enter__()
        self.addCleanup(self.tenant.__exit__)
        self.auth = {"Authorization": "Token tok"}
        self.sigma = "/api/data/threat_intelligence/SigmaRule/"

    def test_read_list_delete_then_404(self) -> None:
        content = "title: t\nid: 11111111-0000-4000-8000-000000000001\n"
        body = {"name": "r", "content": content, "enabled": True}
        self.assertEqual(
            self.tenant.call(
                "PUT", f"{self.sigma}11111111-0000-4000-8000-000000000001/", body, self.auth
            ).status,
            404,
        )
        self.assertEqual(
            self.tenant.call("POST", self.sigma, body, self.auth).body["id"],
            "11111111-0000-4000-8000-000000000001",
        )
        one = self.tenant.call(
            "GET", f"{self.sigma}11111111-0000-4000-8000-000000000001/", None, self.auth
        )
        self.assertEqual((one.status, one.body["name"]), (200, "r"))
        for n in range(2, 46):
            more = {
                **body,
                "name": f"r{n}",
                "content": f"title: t\nid: 11111111-0000-4000-8000-{n:012d}\n",
            }
            self.assertEqual(self.tenant.call("POST", self.sigma, more, self.auth).status, 201)
        names, offset = [], 0
        while True:
            page = self.tenant.call(
                "GET", f"{self.sigma}?limit=20&offset={offset}", None, self.auth
            ).body
            names += [r["name"] for r in page["results"]]
            if not page["next"]:
                break
            offset += 20
        self.assertEqual((len(names), page["count"]), (45, 45))
        gone = f"{self.sigma}11111111-0000-4000-8000-000000000001/"
        self.assertEqual(self.tenant.call("DELETE", gone, None, self.auth).status, 204)
        self.assertEqual(self.tenant.call("DELETE", gone, None, self.auth).status, 404)
        self.assertEqual(self.tenant.call("GET", gone, None, self.auth).status, 404)
        never = f"{self.sigma}never-held/"
        self.assertEqual(
            self.tenant.call("DELETE", never, None, self.auth).status, 204, "as recorded"
        )

    def test_tamper_and_reset(self) -> None:
        rule = {"name": "r", "content": "id: abc\n", "enabled": True}
        self.tenant.call("POST", self.sigma, rule, self.auth)
        self.assertEqual(self.tenant.tamper(id="abc", merge={"enabled": False}).status, 200)
        self.assertFalse(self.tenant.state()["sigma"]["abc"]["enabled"])
        self.tenant.reset()
        self.assertEqual(self.tenant.state(), {"sigma": {}, "yara": {}})


class ElasticApi(unittest.TestCase):
    def setUp(self) -> None:
        self.tenant = StandIn("elastic", {"ELASTIC_API_KEY": "k", **LIFECYCLE}).__enter__()
        self.addCleanup(self.tenant.__exit__)
        self.auth = {"Authorization": "ApiKey k"}
        self.rules = "/s/soc/api/detection_engine/rules"

    def test_find_lists_what_is_held_in_pages_and_a_delete_leaves_no_duplicate_id(self) -> None:
        for n in range(60):
            made = self.tenant.call(
                "POST", self.rules, {"rule_id": f"r-{n:03d}", "name": "n"}, self.auth
            )
            self.assertEqual(made.status, 200)
        found = []
        for page in (1, 2, 3):
            answer = self.tenant.call(
                "GET", f"{self.rules}/_find?page={page}&per_page=25", None, self.auth
            ).body
            found += [r["rule_id"] for r in answer["data"]]
        self.assertEqual(answer["total"], 63, "the three seeded rules and 60 new ones")
        self.assertEqual(len(found), 63)
        self.assertEqual(
            self.tenant.call("DELETE", f"{self.rules}?rule_id=r-000", None, self.auth).status, 200
        )
        again = self.tenant.call(
            "POST", self.rules, {"rule_id": "r-new", "name": "n"}, self.auth
        ).body
        ids = [r["id"] for r in self.tenant.state()["rules"]]
        self.assertEqual((len(ids), len(set(ids)), again["id"] in ids), (63, 63, True))

    def test_tamper_and_reset_restore_the_seeded_rules(self) -> None:
        rule_id = "6b2e9c14-7a31-4f58-9d0c-1e8a4b7c0002"
        self.assertEqual(self.tenant.tamper(rule_id=rule_id, merge={"severity": "low"}).status, 200)
        read = self.tenant.call("GET", f"{self.rules}?rule_id={rule_id}", None, self.auth).body
        self.assertEqual(read["severity"], "low")
        self.tenant.call("POST", self.rules, {"rule_id": "x", "name": "n"}, self.auth)
        self.tenant.reset()
        self.assertEqual(len(self.tenant.state()["rules"]), 3)


class CarbonBlackApi(unittest.TestCase):
    def setUp(self) -> None:
        self.tenant = StandIn("carbon_black", {"CBC_TOKEN": "t", **LIFECYCLE}).__enter__()
        self.addCleanup(self.tenant.__exit__)
        self.auth = {"X-Auth-Token": "t"}
        self.reports = "/threathunter/watchlistmgr/v3/orgs/ORGKEY01/reports"

    def test_report_ids_stay_unique_after_a_delete(self) -> None:
        first = self.tenant.call("POST", self.reports, {"title": "a"}, self.auth).body["id"]
        second = self.tenant.call("POST", self.reports, {"title": "b"}, self.auth).body["id"]
        self.assertEqual(
            self.tenant.call("DELETE", f"{self.reports}/{first}", None, self.auth).status, 204
        )
        third = self.tenant.call("POST", self.reports, {"title": "c"}, self.auth).body["id"]
        self.assertEqual(len({first, second, third}), 3)
        self.assertEqual(
            self.tenant.call("GET", f"{self.reports}/{first}", None, self.auth).status, 404
        )

    def test_tamper_and_reset(self) -> None:
        report = self.tenant.call(
            "POST", self.reports, {"title": "a", "severity": 5}, self.auth
        ).body["id"]
        self.tenant.tamper(id=report, merge={"severity": 1})
        self.assertEqual(
            self.tenant.call("GET", f"{self.reports}/{report}", None, self.auth).body["severity"], 1
        )
        self.tenant.reset()
        self.assertEqual(list(self.tenant.state()["reports"]), ["report-other"])


class SplunkApi(unittest.TestCase):
    def test_paging_tamper_and_reset(self) -> None:
        with StandIn("splunk", {"SPLUNK_TOKEN": "t"}) as tenant:
            auth = {"Authorization": "Splunk t"}
            path = "/servicesNS/nobody/search/saved/searches"
            for n in range(5):
                made = tenant.call(
                    "POST",
                    path,
                    raw=f"name=s{n}&search=index%3Dx".encode(),
                    headers={**auth, "Content-Type": "application/x-www-form-urlencoded"},
                )
                self.assertEqual(made.status, 201)
            everything = tenant.call("GET", f"{path}?search=index&count=0", None, auth).text
            two = tenant.call("GET", f"{path}?search=index&count=2&offset=1", None, auth).text
            self.assertEqual((everything.count("<entry>"), two.count("<entry>")), (5, 2))
            self.assertEqual(tenant.tamper(name="s0", merge={"disabled": "1"}).status, 200)
            self.assertEqual(tenant.state()["saved_searches"]["s0"]["disabled"], "1")
            tenant.reset()
            self.assertEqual(tenant.state(), {"saved_searches": {}})


class SentinelApi(unittest.TestCase):
    RULES = (
        "/subscriptions/s/resourceGroups/g/providers/Microsoft.OperationalInsights/workspaces/w"
        "/providers/Microsoft.SecurityInsights/alertRules"
    )

    def test_paging_by_size_tamper_and_reset(self) -> None:
        with StandIn(
            "sentinel", {"AZURE_CLIENT_SECRET": "s", "STAND_IN_PAGE_SIZE": "50"}
        ) as tenant:
            auth = {"Authorization": "Bearer arm-access-token-for-the-stand-in"}
            for n in range(120):
                body = {
                    "kind": "Scheduled",
                    "properties": {"displayName": f"r{n}", "enabled": True},
                }
                self.assertIn(
                    tenant.call(
                        "PUT", f"{self.RULES}/rule-{n:03d}?api-version=x", body, auth
                    ).status,
                    (200, 201),
                )
            names, skip = [], ""
            while True:
                page = tenant.call("GET", f"{self.RULES}?api-version=x{skip}", None, auth).body
                names += [r["name"] for r in page["value"]]
                if "nextLink" not in page:
                    break
                skip = "&$skipToken=" + page["nextLink"].rsplit("=", 1)[1]
            self.assertEqual(len(names), 120)
            self.assertEqual(
                tenant.tamper(name="rule-000", merge={"properties": {"enabled": False}}).status, 200
            )
            held = tenant.call("GET", f"{self.RULES}/rule-000?api-version=x", None, auth).body
            self.assertEqual(
                (held["properties"]["enabled"], held["properties"]["displayName"]), (False, "r0")
            )
            self.assertEqual(
                tenant.call("DELETE", f"{self.RULES}/rule-000?api-version=x", None, auth).status,
                200,
            )
            self.assertEqual(
                tenant.call("GET", f"{self.RULES}/rule-000?api-version=x", None, auth).status, 404
            )
            tenant.reset()
            self.assertEqual(tenant.state(), {"rules": {}})


class DefenderApi(unittest.TestCase):
    RULES = "/beta/security/rules/detectionRules"

    def test_lifecycle_list_pages_the_held_rules_tamper_and_reset(self) -> None:
        env = {"DEFENDER_CLIENT_SECRET": "s", "STAND_IN_PAGE_SIZE": "3", **LIFECYCLE}
        with StandIn("defender", env) as tenant:
            auth = {"Authorization": "Bearer graph-access-token-for-the-stand-in"}
            for n in range(5):
                rule = {
                    "id": f"opentide-new-{n}",
                    "displayName": f"new {n}",
                    "isEnabled": True,
                    "queryCondition": {"queryText": "DeviceProcessEvents | take 1"},
                    "schedule": {"period": "1H"},
                    "detectionAction": {"alertTemplate": {"title": f"t{n}", "severity": "low"}},
                }
                self.assertEqual(tenant.call("POST", self.RULES, rule, auth).status, 201)
            ids, url = [], self.RULES
            while url:
                page = tenant.call("GET", url, None, auth).body
                ids += [r["id"] for r in page["value"]]
                nxt = page.get("@odata.nextLink")
                url = nxt.removeprefix("https://graph.microsoft.com") if nxt else ""
            self.assertEqual(len(ids), len(set(ids)))
            self.assertTrue({f"opentide-new-{n}" for n in range(5)} <= set(ids))
            self.assertEqual(
                tenant.tamper(id="opentide-new-0", merge={"displayName": "edited"}).status, 200
            )
            self.assertEqual(
                tenant.call("GET", f"{self.RULES}/opentide-new-0", None, auth).body["displayName"],
                "edited",
            )
            self.assertEqual(
                tenant.call("DELETE", f"{self.RULES}/opentide-new-0", None, auth).status, 204
            )
            self.assertEqual(
                tenant.call("GET", f"{self.RULES}/opentide-new-0", None, auth).status, 404
            )
            tenant.reset()
            self.assertNotIn("opentide-new-1", tenant.state()["rules"])


def bulk(
    test: unittest.TestCase,
    ws: Workspace,
    template: str,
    held,
    *,
    created: int = 60,
    retires: bool = True,
) -> None:
    """60 clones of *template*: refused without ``--allow-bulk``, deployed with it, 10 pruned.

    *retires* is False for a platform whose connector cannot retire a deleted rule (Carbon Black:
    the prune skips the ten, and the tenant keeps them).
    """
    for index in range(created):
        ws.write_rule(f"bulk-{index:03d}.yaml", clone_rule(template, index))
    ws.commit()
    refused = ws.deploy(all_rules=False)
    test.assertEqual(refused.code, 2, refused)
    before = held()
    done = ws.deploy("--allow-bulk", all_rules=False)
    test.assertEqual((done.code, done.summary("failed")), (0, 0), done)
    test.assertEqual(held() - before, created)
    test.assertEqual(ws.drift().doc["summary"]["in_sync"], created)
    for index in range(10):
        ws.remove_rule(f"bulk-{index:03d}.yaml")
    ws.commit("remove ten")
    pruned = ws.prune()
    if retires:
        test.assertEqual((pruned.code, pruned.summary("delete")), (0, 10), pruned)
        test.assertEqual(held() - before, created - 10)
    else:
        test.assertEqual((pruned.code, pruned.summary("failed")), (0, 0), pruned)
        test.assertEqual(pruned.doc["status"], "completed", pruned)
        test.assertEqual(held() - before, created)


@unittest.skipUnless(OPENTIDE_BIN, "set OPENTIDE_BIN to drive the real opentide")
class GraylogCli(unittest.TestCase):
    ENV = {"GRAYLOG_TOKEN": "tok"}

    def toml(self, url: str) -> str:
        return (
            '[platform]\nenabled = true\nname = "Graylog"\n\n'
            '[[tenants]]\nname = "graylog-prod"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nurl = "{url}"\ntoken = "$GRAYLOG_TOKEN"\n'
            "allow_leading_wildcard = false\n"
            'streams = ["sysmon"]\ntags = ["managed-by-opentide"]\n\n'
            '[tenants.setup.stream_ids]\nsysmon = "65f0c0ffee0123456789abcd"\n'
            'windows-security = "65f0c0ffee0123456789abce"\n\n'
            '[tenants.setup.notification_ids]\nsoc-slack = "65f0c0ffee0123456789abcf"\n'
        )

    def test_lifecycle(self) -> None:
        aggregation = (FIXTURES / "graylog" / "rule-graylog-aggregation-1.0.yaml").read_text()
        filter_rule = (FIXTURES / "graylog" / "rule-graylog-filter-1.1.yaml").read_text()
        with (
            StandIn("graylog", self.ENV) as tenant,
            workspace("graylog", self.toml(tenant.url), self.ENV) as ws,
        ):
            ws.write_rule("aggregation.yaml", aggregation)
            ws.write_rule("filter.yaml", filter_rule)
            ws.commit()
            self.assertEqual(ws.deploy("--dry-run").code, 0)
            self.assertEqual(tenant.state()["definitions"], [])
            first = ws.deploy()
            self.assertEqual((first.code, first.summary("create")), (0, 2), first)
            self.assertEqual(ws.drift().doc["summary"]["in_sync"], 2)
            self.assertEqual(ws.deploy().summary("update"), 2, "the connector always writes")

            victim = tenant.state()["definitions"][0]["id"]
            tenant.tamper(id=victim, merge={"description": "edited on the console"})
            self.assertEqual(ws.drift().doc["summary"]["drifted"], 1)
            fixed = ws.run("drift", "fix", "--platform", "graylog", "--to", "tenant", "--yes")
            self.assertEqual(fixed.code, 0, fixed)
            self.assertEqual(ws.drift().doc["summary"]["drifted"], 0)

            ws.write_rule("filter.yaml", set_status(filter_rule, "DISABLED"))
            ws.commit("disable")
            self.assertEqual(ws.deploy("--keep-deprecated").summary("disable"), 1)
            self.assertIn("DISABLED", [d["state"] for d in tenant.state()["definitions"]])
            self.assertEqual(ws.drift().doc["summary"]["drifted"], 0)
            ws.write_rule("filter.yaml", set_status(filter_rule, "REMOVED"))
            ws.commit("remove")
            self.assertEqual(ws.deploy("--keep-deprecated").summary("delete"), 1)
            self.assertEqual(len(tenant.state()["definitions"]), 1)

            rows = ws.run("query", "--platform", "graylog", "EventID:1", "--limit", "2")
            self.assertEqual(rows.code, 0, rows)

    def test_bulk(self) -> None:
        template = (FIXTURES / "graylog" / "rule-graylog-filter-1.1.yaml").read_text()
        with (
            StandIn("graylog", self.ENV) as tenant,
            workspace("graylog", self.toml(tenant.url), self.ENV) as ws,
        ):
            bulk(self, ws, template, lambda: len(tenant.state()["definitions"]))


@unittest.skipUnless(OPENTIDE_BIN, "set OPENTIDE_BIN to drive the real opentide")
class HarfanglabCli(unittest.TestCase):
    ENV = {"HARFANGLAB_API_TOKEN": "tok"}

    def toml(self, url: str) -> str:
        return (
            '[platform]\nenabled = true\n\n[[tenants]]\nname = "sigma"\n'
            'strategies = ["PREVIEW", "RELEASE"]\n[tenants.setup]\n'
            f'url = "{url}"\napi_token = "$HARFANGLAB_API_TOKEN"\nsource_id = "sigma-source"\n'
        )

    def test_lifecycle(self) -> None:
        sigma = (CORPUS / "harfanglab-sigma.yaml").read_text()
        yara = (CORPUS / "harfanglab-yara.yaml").read_text()
        with (
            StandIn("harfanglab", {**self.ENV, **LIFECYCLE}) as tenant,
            workspace("harfanglab", self.toml(tenant.url), self.ENV) as ws,
        ):
            ws.write_rule("sigma.yaml", sigma)
            ws.write_rule("yara.yaml", yara)
            ws.commit()
            self.assertEqual(ws.deploy("--dry-run").code, 0)
            self.assertEqual(tenant.state(), {"sigma": {}, "yara": {}})
            self.assertEqual(ws.deploy().code, 0)
            self.assertEqual(ws.deploy().code, 0, "a second deploy updates in place (PUT 200)")
            state = tenant.state()
            self.assertEqual((len(state["sigma"]), len(state["yara"])), (1, 1))
            self.assertEqual(ws.drift().doc["summary"]["in_sync"], 2)

            tenant.tamper(id=uuid_of(sigma), merge={"enabled": False})
            self.assertEqual(ws.drift().doc["summary"]["drifted"], 1)
            fixed = ws.run("drift", "fix", "--platform", "harfanglab", "--to", "tenant", "--yes")
            self.assertEqual(fixed.code, 0, fixed)
            self.assertEqual(ws.drift().doc["summary"]["in_sync"], 2)

            ws.write_rule("sigma.yaml", set_status(sigma, "DISABLED"))
            ws.commit("disable")
            self.assertEqual(ws.deploy("--keep-deprecated").summary("disable"), 1)
            ws.write_rule("sigma.yaml", set_status(sigma, "REMOVED"))
            ws.commit("remove")
            self.assertEqual(ws.deploy("--keep-deprecated").summary("delete"), 1)
            self.assertEqual(tenant.state()["sigma"], {})
            gone = ws.drift()
            self.assertEqual(gone.doc["summary"]["drifted"], 0, gone)

            rows = ws.run(
                "query",
                "--platform",
                "harfanglab",
                "processes process_name=cmd.exe",
                "--limit",
                "2",
            )
            self.assertEqual(rows.code, 0, rows)

    def test_bulk(self) -> None:
        template = (CORPUS / "harfanglab-sigma.yaml").read_text()
        with (
            StandIn("harfanglab", {**self.ENV, **LIFECYCLE}) as tenant,
            workspace("harfanglab", self.toml(tenant.url), self.ENV) as ws,
        ):
            bulk(self, ws, template, lambda: len(tenant.state()["sigma"]))


@unittest.skipUnless(OPENTIDE_BIN, "set OPENTIDE_BIN to drive the real opentide")
class ElasticCli(unittest.TestCase):
    ENV = {"ELASTIC_API_KEY": "tok"}

    def toml(self, url: str) -> str:
        return (
            '[platform]\nenabled = true\n\n[[tenants]]\nname = "indexed"\n'
            'strategies = ["PREVIEW", "RELEASE"]\n[tenants.setup]\n'
            f'url = "{url}"\nelasticsearch_url = "{url}"\n'
            'api_key = "$ELASTIC_API_KEY"\nspace = "soc"\n'
        )

    def held(self, tenant: StandIn) -> int:
        return len(tenant.state()["rules"])

    def test_lifecycle(self) -> None:
        full = (CORPUS / "elastic-full.yaml").read_text()
        eql = (CORPUS / "elastic-eql.yaml").read_text()
        with (
            StandIn("elastic", {**self.ENV, **LIFECYCLE}) as tenant,
            workspace("elastic", self.toml(tenant.url), self.ENV) as ws,
        ):
            ws.write_rule("full.yaml", full)
            ws.write_rule("eql.yaml", eql)
            ws.commit()
            base = self.held(tenant)
            self.assertEqual(ws.deploy("--dry-run").code, 0)
            self.assertEqual(self.held(tenant), base)
            first = ws.deploy()
            self.assertEqual((first.code, first.summary("create")), (0, 2), first)
            again = ws.deploy()
            self.assertEqual((again.code, again.summary("unchanged")), (0, 2), again)
            self.assertEqual(ws.drift().doc["summary"]["in_sync"], 2)

            ws.write_rule(
                "full.yaml",
                full.replace("Elastic Full Override", "Elastic Full Override renamed", 1),
            )
            ws.commit("update")
            self.assertEqual(ws.deploy().summary("update"), 1)

            tenant.tamper(rule_id=uuid_of(eql), merge={"severity": "low"})
            self.assertEqual(ws.drift().doc["summary"]["drifted"], 1)
            fixed = ws.run("drift", "fix", "--platform", "elastic", "--to", "tenant", "--yes")
            self.assertEqual(fixed.code, 0, fixed)
            self.assertEqual(ws.drift().doc["summary"]["drifted"], 0)

            ws.write_rule("eql.yaml", set_status(eql, "DISABLED"))
            ws.commit("disable")
            self.assertEqual(ws.deploy("--keep-deprecated").summary("disable"), 1)
            held = next(r for r in tenant.state()["rules"] if r["rule_id"] == uuid_of(eql))
            self.assertFalse(held["enabled"])
            ws.write_rule("eql.yaml", set_status(eql, "REMOVED"))
            ws.commit("remove")
            self.assertEqual(ws.deploy("--keep-deprecated").summary("delete"), 1)
            self.assertEqual(self.held(tenant), base + 1)

    def test_bulk(self) -> None:
        template = (CORPUS / "elastic-eql.yaml").read_text()
        with (
            StandIn("elastic", {**self.ENV, **LIFECYCLE}) as tenant,
            workspace("elastic", self.toml(tenant.url), self.ENV) as ws,
        ):
            bulk(self, ws, template, lambda: self.held(tenant))


@unittest.skipUnless(OPENTIDE_BIN, "set OPENTIDE_BIN to drive the real opentide")
class CarbonBlackCli(unittest.TestCase):
    ENV = {"CBC_TOKEN": "tok"}

    def toml(self, url: str) -> str:
        return (
            '[platform]\nenabled = true\n\n[[tenants]]\nname = "org1"\n'
            'strategies = ["PREVIEW", "RELEASE"]\n[tenants.setup]\n'
            f'url = "{url}"\norg_key = "ORGKEY01"\ntoken = "$CBC_TOKEN"\nwatchlist = "opentide"\n'
        )

    def test_lifecycle(self) -> None:
        minimal = (CORPUS / "carbon-black-minimal.yaml").read_text()
        with (
            StandIn("carbon_black", {**self.ENV, **LIFECYCLE}) as tenant,
            workspace("carbon_black_cloud", self.toml(tenant.url), self.ENV) as ws,
        ):
            ws.write_rule("minimal.yaml", minimal)
            ws.commit()
            self.assertEqual(ws.deploy("--dry-run").code, 0)
            first = ws.deploy()
            self.assertEqual((first.code, first.summary("upsert")), (0, 1), first)
            again = ws.deploy()
            self.assertEqual((again.code, again.summary("unchanged")), (0, 1), again)
            self.assertEqual(ws.drift().doc["summary"]["in_sync"], 1)

            report = next(k for k in tenant.state()["reports"] if k != "report-other")
            tenant.tamper(id=report, merge={"severity": 1})
            self.assertEqual(ws.drift().doc["summary"]["drifted"], 1)
            fixed = ws.run(
                "drift", "fix", "--platform", "carbon_black_cloud", "--to", "tenant", "--yes"
            )
            self.assertEqual(fixed.code, 0, fixed)
            self.assertEqual(ws.drift().doc["summary"]["drifted"], 0)

            ws.write_rule("minimal.yaml", set_status(minimal, "REMOVED"))
            ws.commit("remove")
            self.assertEqual(ws.deploy("--keep-deprecated").summary("delete"), 1)
            self.assertEqual(list(tenant.state()["reports"]), ["report-other"])

            rows = ws.run(
                "query", "--platform", "carbon_black_cloud", "process_name:cmd.exe", "--limit", "2"
            )
            self.assertEqual(rows.code, 0, rows)

    @unittest.skipUnless(
        os.environ.get("OPENTIDE_E2E_SLOW"),
        "about 90 s for 60 rules (a watchlist rewrite for each): set OPENTIDE_E2E_SLOW=1",
    )
    def test_bulk(self) -> None:
        template = (CORPUS / "carbon-black-minimal.yaml").read_text()
        with (
            StandIn("carbon_black", {**self.ENV, **LIFECYCLE}) as tenant,
            workspace("carbon_black_cloud", self.toml(tenant.url), self.ENV) as ws,
        ):
            bulk(self, ws, template, lambda: len(tenant.state()["reports"]), retires=False)


if __name__ == "__main__":
    unittest.main()
