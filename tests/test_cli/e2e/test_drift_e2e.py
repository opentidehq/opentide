"""`opentide drift` end to end (specifications drift-1.0, #3477).

The installed console script reads a Datadog rule back from a stand-in
tenant on localhost: the rule's id comes from deployment state, the tenant
answers the rule as Datadog holds it, and the run reports `in_sync` or
`drifted` with the property that differs. The stand-in records every
request, so the run is seen to only read.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import threading
from collections.abc import Iterator
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, ClassVar

import pytest

pytestmark = pytest.mark.cli_smoke

UUID = "00000000-0000-4000-8051-0000000000e2"
RULE_ID = "e2e-drf-001"
RULES = "/api/v2/security_monitoring/rules"

RULE = f"""name: Console login failures
metadata:
  uuid: {UUID}
  schema: rule::1.0
  version: 1
  created: 2026-12-01
  modified: 2026-12-01
  tlp: clear
  author: Detection Engineering
description: Repeated console login failures.
configurations:
  datadog:
    schema: platform::datadog::1.0
    status: PRODUCTION
    queries:
      - query: source:cloudtrail @evt.name:ConsoleLogin @evt.outcome:Failure
    cases:
      - condition: a > 5
"""


class _Tenant(BaseHTTPRequestHandler):
    """A Datadog tenant that holds one rule and records each request."""

    held: ClassVar[dict[str, Any]] = {}
    seen: ClassVar[list[str]] = []

    def _answer(self, status: int, body: object) -> None:
        data = json.dumps(body).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self) -> None:
        type(self).seen.append(f"GET {self.path}")
        if self.path == f"{RULES}/{RULE_ID}" and self.headers.get("DD-API-KEY") == "api-key":
            self._answer(200, type(self).held)
        else:
            self._answer(404, {"errors": ["Not found"]})

    def _write(self) -> None:
        type(self).seen.append(f"{self.command} {self.path}")
        self._answer(500, {"errors": ["drift must not write"]})

    do_POST = do_PUT = do_PATCH = do_DELETE = _write

    def log_message(self, format: str, *args: object) -> None:
        del format, args


@pytest.fixture
def tenant() -> Iterator[str]:
    server = ThreadingHTTPServer(("127.0.0.1", 0), _Tenant)
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    _Tenant.seen.clear()
    try:
        yield f"http://127.0.0.1:{server.server_address[1]}"
    finally:
        server.shutdown()
        server.server_close()


def _workspace(root: Path, api_url: str) -> Path:
    (root / "objects" / "rules").mkdir(parents=True)
    (root / "objects" / "rules" / "datadog-console-login.yaml").write_text(RULE, encoding="utf-8")
    platforms = root / ".opentide" / "configurations" / "platforms"
    platforms.mkdir(parents=True)
    (platforms / "datadog.toml").write_text(
        '[platform]\nenabled = true\n\n[[tenants]]\nname = "prod"\n'
        'strategies = ["RELEASE"]\n[tenants.setup]\nsite = "datadoghq.eu"\n'
        f'api_url = "{api_url}/"\napi_key = "$E2E_DD_API_KEY"\n'
        'app_key = "$E2E_DD_APP_KEY"\n',
        encoding="utf-8",
    )
    states = root / ".opentide" / "states" / "deployment"
    states.mkdir(parents=True)
    (states / f"{UUID}.json").write_text(
        json.dumps(
            {
                "object_uuid": UUID,
                "platforms": {"datadog": {"prod": RULE_ID}},
                "schema": "deployment.state::1.0",
            }
        ),
        encoding="utf-8",
    )
    return root


def _run(args: list[str], cwd: Path) -> subprocess.CompletedProcess[str]:
    script = Path(sys.executable).parent / (
        "opentide.exe" if sys.platform == "win32" else "opentide"
    )
    assert script.is_file(), f"{script}: the console script is not installed (uv sync)"
    no_proxy = ",".join(filter(None, [os.environ.get("NO_PROXY", ""), "127.0.0.1"]))
    env = os.environ | {
        "E2E_DD_API_KEY": "api-key",
        "E2E_DD_APP_KEY": "app-key",
        "NO_PROXY": no_proxy,
        "no_proxy": no_proxy,
    }
    return subprocess.run(
        [str(script), *args],
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
        timeout=120,
    )


def _held(cwd: Path) -> dict[str, Any]:
    """The rule as Datadog holds it once deployed: the compiled body with what Datadog adds."""
    plan = _run(["--json", "deploy", "--dry-run", "--all", "--strategy", "RELEASE"], cwd)
    assert plan.returncode == 0, plan.stdout + plan.stderr
    entry = json.loads(plan.stdout)["payloads"]["datadog"][0]
    body: dict[str, Any] = dict(entry["bodies"]["prod"]["body"])
    body.update(
        {
            "id": RULE_ID,
            "version": 2,
            "isDefault": False,
            "isDeleted": False,
            "creator": {"handle": "someone@example.org"},
            "defaultTags": [],
            "filters": [],
        }
    )
    body["tags"] = list(reversed(body["tags"]))
    for query in body["queries"]:
        query["hasOptionalGroupByFields"] = False
    return body


def test_drift_reads_the_bound_rule_and_finds_it_in_sync(tmp_path: Path, tenant: str) -> None:
    ws = _workspace(tmp_path, tenant)
    _Tenant.held = _held(ws)
    result = _run(["--json", "drift"], ws)
    assert result.returncode == 0, result.stdout + result.stderr
    payload = json.loads(result.stdout)
    assert payload["status"] == "passed"
    assert payload["summary"]["in_sync"] == 1
    assert payload["summary"]["rules"] == 1
    assert payload["findings"] == []
    assert _Tenant.seen == [f"GET {RULES}/{RULE_ID}"]


def test_drift_reports_a_rule_disabled_on_the_tenant_and_writes_nothing(
    tmp_path: Path, tenant: str
) -> None:
    ws = _workspace(tmp_path, tenant)
    _Tenant.held = {**_held(ws), "isEnabled": False}
    result = _run(["--json", "drift", "--format", "markdown", "--output", "drift.md"], ws)
    assert result.returncode == 1, result.stdout + result.stderr
    payload = json.loads(result.stdout)
    assert payload["failure"]["code"] == "drift_found"
    [finding] = payload["findings"]
    assert finding["state"] == "drifted"
    assert finding["remote_id"] == RULE_ID
    assert finding["differences"] == [
        {"path": "isEnabled", "kind": "changed", "expected": True, "observed": False}
    ]
    report = (ws / "drift.md").read_text(encoding="utf-8")
    assert report.startswith("<!-- opentide-drift -->\n# opentide drift: 1 rule out of step\n")
    assert "| `isEnabled` | changed | `true` | `false` |" in report
    assert "someone@example.org" not in report
    assert [request.split(" ")[0] for request in _Tenant.seen] == ["GET"]

    allowed = _run(["--json", "drift", "--allow-drift"], ws)
    assert allowed.returncode == 0, allowed.stdout + allowed.stderr
    assert json.loads(allowed.stdout)["status"] == "issues"
