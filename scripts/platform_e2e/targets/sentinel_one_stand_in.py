"""SentinelOne against ``tests/cassettes/sentinel_one/tenant.py``.

The connector takes the console's URL from the tenant's ``url``, so the stand-in is reached
directly, with no proxy. The rules are read and changed through the console's own API
(``/web/api/v2.1/cloud-detection/rules``) with the API token.
"""

from __future__ import annotations

import contextlib
import secrets
import sys
from collections.abc import Iterator
from typing import Any

from harness import (
    BACKTEST,
    COUNTS_WRITES,
    DELETE,
    DISABLE,
    DRIFT,
    DRIFT_FIX,
    KEEPS_IDS,
    LIVE_VALIDATE,
    PRUNE,
    QUERY,
    TAMPER_DELETE,
    AttachContext,
    Observed,
    RuleSpec,
    Session,
    StandIn,
    Target,
)

RULES = "/web/api/v2.1/cloud-detection/rules"
SEVERITIES = ["High", "Medium", "Low", "Critical"]
ACCOUNT = "1001"


class SentinelOneSession(Session):
    """A SentinelOne console: the stand-in, read and changed through the management API."""

    platform = "sentinel_one"
    tenant = "lab"
    # `UNCHANGED` is absent on purpose: see the README ("what a target may leave out"), the report's
    # `idempotence` step, which then checks that a redeploy creates nothing and keeps every id.
    capabilities = frozenset(
        {
            LIVE_VALIDATE,
            QUERY,
            BACKTEST,
            DRIFT,
            DRIFT_FIX,
            DISABLE,
            DELETE,
            PRUNE,
            KEEPS_IDS,
            TAMPER_DELETE,
            COUNTS_WRITES,
        }
    )
    query_for_test = "src.process.name = 'cmd.exe'"

    def __init__(self, stand_in: StandIn, token: str) -> None:
        self.stand_in = stand_in
        self.token = token
        self.env = {"S1_API_TOKEN": token}
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "SentinelOne stand-in"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nurl = "{stand_in.url}"\naccount_id = {ACCOUNT}\n'
            'api_token = "$S1_API_TOKEN"\n'
        )

    # -- rules ----------------------------------------------------------------------------

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=f"src.process.name = 'tool{index:04d}-r{revision}.exe'",
            severity=SEVERITIES[revision % len(SEVERITIES)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        return (
            f"name: {rule.name}\nmetadata:\n  uuid: {rule.uuid}\n  schema: rule::1.0\n"
            f"  version: {rule.revision + 1}\n"
            "  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n"
            f"description: Platform lifecycle rule {rule.index}.\n"
            f"response:\n  alert_severity: {rule.severity}\n"
            f"configurations:\n  sentinel_one:\n    status: {rule.status}\n    condition:\n"
            "      type: Single Event\n      single_event:\n"
            f'        query: "{rule.query}"\n'
            "    response:\n      treat_as_threat: Malicious\n      network_quarantine: false\n"
        )

    # -- the tenant, through the console's API -----------------------------------------------

    def _headers(self) -> dict[str, str]:
        return {"Authorization": f"ApiToken {self.token}"}

    def _all(self) -> list[dict[str, Any]]:
        status, body = self.stand_in.http("GET", f"{RULES}?limit=1000", headers=self._headers())
        if status != 200 or not isinstance(body, dict):
            raise RuntimeError(f"listing rules answered {status}: {body}")
        return list(body.get("data", []))

    def _named(self, name: str) -> list[dict[str, Any]]:
        return [rule for rule in self._all() if rule.get("name") == name]

    def read(self, rule: RuleSpec) -> Observed:
        found = self._named(rule.name)
        if not found:
            return Observed(present=False)
        held = found[0]
        # The console's statuses: Active and Draft run, Disabled does not.
        return Observed(
            present=True,
            enabled=held.get("status") not in ("Disabled", "Deleted"),
            query=held.get("s1ql"),
            name=held.get("name"),
            severity=held.get("severity"),
            vendor_id=str(held.get("id")),
            raw=found,
        )

    def count(self, prefix: str) -> int:
        return sum(1 for rule in self._all() if str(rule.get("name", "")).startswith(prefix))

    def _delete(self, remote: str) -> None:
        body = {"filter": {"ids": [remote]}}
        status, answer = self.stand_in.http("DELETE", RULES, body, headers=self._headers())
        if status not in (200, 400):
            raise RuntimeError(f"delete answered {status}: {answer}")

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        held = self._named(rule.name)
        if not held:
            raise RuntimeError(f"cannot tamper with {rule.name}: not on the tenant")
        current = held[0]
        if mode == "delete":
            self._delete(str(current["id"]))
            return
        data = {
            k: v
            for k, v in current.items()
            if k
            not in (
                "id",
                "createdAt",
                "updatedAt",
                "creator",
                "creatorId",
                "generatedAlerts",
                "scope",
                "accountId",
                "siteId",
                "groupId",
            )
        }
        data["s1ql"] = "src.process.name = 'tampered.exe'"
        status, answer = self.stand_in.http(
            "PUT",
            f"{RULES}/{current['id']}",
            {"data": data, "filter": {"accountIds": [ACCOUNT]}},
            headers=self._headers(),
        )
        if status != 200:
            raise RuntimeError(f"tamper answered {status}: {answer}")

    def cleanup(self, prefix: str) -> None:
        for rule in self._all():
            if str(rule.get("name", "")).startswith(prefix):
                self._delete(str(rule["id"]))

    def write_count(self) -> int | None:
        status, body = self.stand_in.http("GET", "/__stand-in/stats")
        return int(body["writes"]) if status == 200 and isinstance(body, dict) else None

    def request_log(self) -> list[Any] | None:
        status, body = self.stand_in.http("GET", "/__stand-in/requests")
        return list(body["requests"]) if status == 200 and isinstance(body, dict) else None

    def notes(self) -> dict[str, Any]:
        return {"stand_in": self.stand_in.url}


class SentinelOneStandIn(Target):
    """The SentinelOne stand-in."""

    name = "sentinel_one-stand-in"
    description = (
        "SentinelOne: tests/cassettes/sentinel_one/tenant.py, reached through the tenant's url"
    )

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[SentinelOneSession]:
        token = secrets.token_hex(16)
        with StandIn.start("sentinel_one", {"S1_API_TOKEN": token}, sys.executable) as stand_in:
            yield SentinelOneSession(stand_in, token)


TARGETS = [SentinelOneStandIn()]
