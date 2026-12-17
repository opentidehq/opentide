"""Unit tests of the stand-in and real-tenant targets' shared support (no process, no tenant).

Run: ``python3 -I -m unittest discover -s scripts/platform_e2e/tests``.
"""

from __future__ import annotations

import http.server
import os
import sys
import threading
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import harness
import lifecycle
import targets
from targets import _real_tenants as real
from targets import _stand_ins as stand_ins


class Upstream:
    """A one-route HTTP server answering 200 with the method and the path."""

    def __enter__(self) -> Upstream:
        class Handler(http.server.BaseHTTPRequestHandler):
            def log_message(self, format: str, *args: Any) -> None:
                return

            def _answer(self) -> None:
                length = int(self.headers.get("Content-Length") or 0)
                if length:
                    self.rfile.read(length)
                body = f"{self.command} {self.path}".encode()
                self.send_response(200)
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            do_GET = do_POST = do_PUT = do_DELETE = _answer

        self.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        threading.Thread(target=self.server.serve_forever, daemon=True).start()
        return self

    def __exit__(self, *exc: object) -> None:
        self.server.shutdown()
        self.server.server_close()

    @property
    def url(self) -> str:
        return f"http://127.0.0.1:{self.server.server_address[1]}"


class RecorderTests(unittest.TestCase):
    def test_it_forwards_and_records_in_order(self) -> None:
        with Upstream() as upstream:
            recorder = stand_ins.Recorder(upstream.url)
            with recorder.running():
                status, body = harness.http_call(f"{recorder.url}/a?x=1", "GET")
                self.assertEqual(status, 200)
                mark = recorder.mark()
                harness.http_call(f"{recorder.url}/b", "PUT", {"k": 1})
                harness.http_call(f"{recorder.url}/c", "POST", {"q": "read"})
            self.assertEqual(body, "GET /a?x=1")
            self.assertEqual([s.method for s in recorder.since(0)], ["GET", "PUT", "POST"])
            self.assertEqual([s.path for s in recorder.since(mark)], ["/b", "/c"])
            self.assertEqual(recorder.since(mark)[0].body, '{"k": 1}')

    def test_writes_are_what_the_platform_says(self) -> None:
        with Upstream() as upstream:
            recorder = stand_ins.Recorder(upstream.url)
            with recorder.running():
                for method, path in (
                    ("GET", "/x"),
                    ("PUT", "/x"),
                    ("POST", "/search"),
                    ("DELETE", "/x"),
                ):
                    harness.http_call(
                        f"{recorder.url}{path}", method, {} if method != "GET" else None
                    )
            everything = recorder.writes(stand_ins.default_is_write)
            self.assertEqual(len(everything), 3)
            only = recorder.writes(lambda m, p: stand_ins.default_is_write(m, p) and p != "/search")
            self.assertEqual([s.method for s in only], ["PUT", "DELETE"])


class SessionTests(unittest.TestCase):
    def session(self, **kwargs: Any) -> stand_ins.StandInSession:
        class Fake(stand_ins.StandInSession):
            platform = "fake"
            read_posts = (r"/_search",)

            def make_rule(self, prefix: str, index: int, revision: int = 0) -> harness.RuleSpec:
                raise NotImplementedError

            def render_rule(self, rule: harness.RuleSpec) -> str:
                raise NotImplementedError

            def read(self, rule: harness.RuleSpec) -> harness.Observed:
                raise NotImplementedError

            def count(self, prefix: str) -> int:
                raise NotImplementedError

            def tamper(self, rule: harness.RuleSpec, mode: str = "edit") -> None:
                raise NotImplementedError

            def cleanup(self, prefix: str) -> None:
                raise NotImplementedError

        tenant = mock.Mock()
        return Fake(tenant)

    def test_a_post_that_reads_is_not_a_write(self) -> None:
        session = self.session()
        self.assertTrue(session.is_write("POST", "/rules"))
        self.assertFalse(session.is_write("POST", "/index/_search"))
        self.assertFalse(session.is_write("GET", "/rules"))
        self.assertTrue(session.is_write("DELETE", "/rules/1"))

    def test_the_rule_envelope_holds_the_platform_block(self) -> None:
        spec = harness.RuleSpec(
            uuid="00000000-0000-4000-8000-000000000001",
            name="e2eabc rule 0001",
            query="q",
            severity="High",
            index=1,
            revision=2,
        )
        text = stand_ins.render_rule(spec, "  fake:\n    query: q\n")
        self.assertIn("schema: rule::1.0", text)
        self.assertIn("name: e2eabc rule 0001", text)
        self.assertIn("version: 3", text)
        self.assertTrue(text.endswith("configurations:\n  fake:\n    query: q\n"))


class ActionAliasTests(unittest.TestCase):
    """``action_alias`` reads ``upsert`` as create or update for the run, and puts the run back."""

    def command(self, rows: list[dict[str, Any]]) -> Any:
        return mock.Mock(
            json={
                "results": rows,
                "summary": {"create": 0, "update": 0, "upsert": len(rows), "disable": 0},
            }
        )

    def test_rows_become_create_or_update_by_what_the_tenant_held(self) -> None:
        original = lifecycle.Lifecycle.run
        document = self.command(
            [{"name": "held", "action": "upsert"}, {"name": "new", "action": "upsert"}]
        )
        deploy = mock.Mock(return_value=document)
        session = mock.Mock(platform="p")
        fake = mock.Mock(session=session)
        try:
            lifecycle.Lifecycle.run = lambda self, *a, **k: deploy(*a, **k)  # type: ignore[method-assign]
            with stand_ins.action_alias(mock.Mock(), "upsert", "p", lambda s: {"held"}):
                result = lifecycle.Lifecycle.run(fake, "deploy", "--all")
            self.assertEqual([r["action"] for r in result.json["results"]], ["update", "create"])
            self.assertEqual(result.json["summary"], {"create": 1, "update": 1, "disable": 0})
            self.assertIsNot(lifecycle.Lifecycle.run, original)
        finally:
            lifecycle.Lifecycle.run = original  # type: ignore[method-assign]
        self.assertIs(lifecycle.Lifecycle.run, original)

    def test_another_platform_or_command_is_left_alone(self) -> None:
        original = lifecycle.Lifecycle.run
        document = self.command([{"name": "n", "action": "upsert"}])
        try:
            lifecycle.Lifecycle.run = lambda self, *a, **k: document  # type: ignore[method-assign]
            with stand_ins.action_alias(mock.Mock(), "upsert", "p", lambda s: set()):
                other = lifecycle.Lifecycle.run(
                    mock.Mock(session=mock.Mock(platform="q")), "deploy"
                )
                drift = lifecycle.Lifecycle.run(mock.Mock(session=mock.Mock(platform="p")), "drift")
            self.assertEqual(other.json["results"][0]["action"], "upsert")
            self.assertEqual(drift.json["results"][0]["action"], "upsert")
        finally:
            lifecycle.Lifecycle.run = original  # type: ignore[method-assign]


class RealTenantSupportTests(unittest.TestCase):
    def test_only_the_runs_own_names_are_mine(self) -> None:
        self.assertTrue(real.mine("e2e0a1b2c3 rule 0001"))
        self.assertTrue(real.mine("e2e0a1b2c3 rule 0001", "e2e0a1b2c3"))
        self.assertFalse(real.mine("e2e0a1b2c3 rule 0001", "e2effffff"))
        for name in ("Production rule", "", None, "e2e rule", "xe2e0a1b2c3", "e2eXYZ123 rule"):
            self.assertFalse(real.mine(name), name)

    def test_missing_names_the_absent_secrets(self) -> None:
        with mock.patch.dict(os.environ, {"E2E_A": "x", "E2E_B": ""}, clear=False):
            self.assertIsNone(real.missing(["E2E_A"]))
            reason = real.missing(["E2E_A", "E2E_B", "E2E_C"])
        self.assertEqual(reason, "secrets not set: E2E_B, E2E_C")

    def test_read_only_and_bulk_flags(self) -> None:
        with mock.patch.dict(os.environ, {}, clear=True):
            self.assertFalse(real.read_only("datadog"))
            self.assertFalse(real.bulk("datadog"))
        with mock.patch.dict(os.environ, {"OPENTIDE_E2E_DATADOG_READ_ONLY": "1"}, clear=True):
            self.assertTrue(real.read_only("datadog"))
            self.assertFalse(real.read_only("sysdig"))
        with mock.patch.dict(os.environ, {"OPENTIDE_E2E_REAL_READ_ONLY": "1"}, clear=True):
            self.assertTrue(real.read_only("sysdig"))
        with mock.patch.dict(os.environ, {"OPENTIDE_E2E_SENTINEL_ONE_BULK": "1"}, clear=True):
            self.assertTrue(real.bulk("sentinel_one"))

    def test_a_read_only_api_refuses_a_write_before_it_sends_anything(self) -> None:
        with Upstream() as upstream:
            api = real.RealApi(upstream.url, read_only=True)
            for method in ("POST", "PUT", "PATCH", "DELETE"):
                with self.assertRaises(RuntimeError):
                    api.http(method, "/x", {"a": 1})
            status, _ = api.http("GET", "/x")
            self.assertEqual(status, 200)
            writer = real.RealApi(upstream.url)
            self.assertEqual(writer.http("DELETE", "/x")[0], 200)

    def test_the_plan_is_swapped_for_the_run_and_put_back(self) -> None:
        full = lifecycle.PLAN
        with real.plan(read_only_run=True, bulk_run=False):
            names = [p.name for p in lifecycle.PLAN]
            self.assertEqual(names[:2], ["validate", "validate_query_live"])
            self.assertNotIn("deploy", names)
            self.assertNotIn("stress_bulk", names)
            self.assertIn("drift_missing", names)  # the anchor of a target's own steps
        self.assertIs(lifecycle.PLAN, full)
        with real.plan(read_only_run=False, bulk_run=False):
            names = [p.name for p in lifecycle.PLAN]
            self.assertIn("deploy", names)
            self.assertNotIn("stress_bulk", names)
        with real.plan(read_only_run=False, bulk_run=True):
            self.assertIs(lifecycle.PLAN, full)
        self.assertIs(lifecycle.PLAN, full)


class RegistryTests(unittest.TestCase):
    def test_every_target_of_this_tier_declares_a_group(self) -> None:
        import importlib
        import pkgutil

        modules = {
            info.name: importlib.import_module(f"targets.{info.name}")
            for info in pkgutil.iter_modules(targets.__path__)
        }
        tiered = {
            name: module
            for name, module in modules.items()
            if name.endswith(("_stand_in", "_tenant")) and hasattr(module, "TARGETS")
        }
        self.assertGreaterEqual(len(tiered), 16)
        for name, module in tiered.items():
            groups = getattr(module, "GROUPS", None)
            if name in ("crowdstrike_stand_in", "sentinel_one_stand_in", "sysdig_stand_in"):
                continue  # the harness's own three: their group is the harness's to name
            expected = {"real-tenants"} if name.endswith("_tenant") else {"stand-ins"}
            self.assertEqual(groups, expected, name)

    def test_a_real_tenant_without_secrets_is_skipped_not_failed(self) -> None:
        registry = targets.registry()
        scrubbed = {k: v for k, v in os.environ.items() if not k.startswith("OPENTIDE_")}
        with mock.patch.dict(os.environ, scrubbed, clear=True):
            for name, target in registry.items():
                if name.endswith("-tenant"):
                    reason = target.prerequisites()
                    self.assertIsNotNone(reason, name)
                    self.assertIn("secrets not set", reason or "")


if __name__ == "__main__":
    unittest.main()
