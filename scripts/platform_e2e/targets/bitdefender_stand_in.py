"""Bitdefender GravityZone against ``tests/cassettes/bitdefender/tenant.py``.

The tenant's ``url`` is the recorder's, ``<url>/api/v1.0/jsonrpc/incidents`` being the one endpoint
(JSON-RPC 2.0). The rules are basic detection rules (subtype 0, a ``criteriaList``): a YARA rule has
a limit of 50 per company, which the bulk step (51 rules) would hit. GravityZone has no read of one
rule, so :meth:`BitdefenderSession.read` reads the stand-in's state.

Pacing: the connector is held to GravityZone's five creates, updates and deletes a minute, in real
time, whatever the tenant does (``bitdefender.rs`` ``PACE_WINDOW``). One run is about 80 writes: the
run takes 15 to 20 minutes, almost all of it the connector waiting. The bulk step cannot be made
smaller from here: the lifecycle sends more rules than ``max_changed_rules`` (50) by design.
"""

from __future__ import annotations

import contextlib
from collections.abc import Iterator
from typing import Any

from harness import (
    DELETE,
    DISABLE,
    DRIFT,
    DRIFT_FIX,
    KEEPS_IDS,
    PRUNE,
    RECREATES_LOST,
    TAMPER_DELETE,
    AttachContext,
    Observed,
    RuleSpec,
    Session,
    Target,
)

from ._stand_ins import SEVERITIES, StandInSession, Tenant, render_rule, start_tenant

GROUPS = {"stand-ins"}

KEY = "gz-e2e-key"


def criterion_value(settings: dict[str, Any]) -> str | None:
    """The command line criterion the rule files carry (the lifecycle's query)."""
    for criterion in settings.get("criteriaList") or []:
        if criterion.get("field") == "Process.CommandLine":
            value = criterion.get("value")
            return value[0] if isinstance(value, list) else value
    return None


class BitdefenderSession(StandInSession):
    """A GravityZone company: the stand-in, read through its state."""

    platform = "bitdefender"
    capabilities = StandInSession.capabilities | {
        DRIFT,
        DRIFT_FIX,
        DISABLE,
        DELETE,
        PRUNE,
        KEEPS_IDS,
        RECREATES_LOST,
        TAMPER_DELETE,
    }
    # No LIVE_VALIDATE (`supported: false`), QUERY (no query runner) or BACKTEST (none); no
    # UNCHANGED
    # (the connector does not read before it writes: every redeploy is an update).

    def __init__(self, tenant: Tenant) -> None:
        super().__init__(tenant)
        self.env = {"GRAVITYZONE_API_KEY": KEY, **tenant.proxy_env}
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "Bitdefender stand-in"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nurl = "{tenant.url}/api"\napi_key = "$GRAVITYZONE_API_KEY"\n'
            'key_type = "personal"\nautomatic_actions = false\n'
        )

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=f"*tool{index:04d}r{revision}*",
            severity=SEVERITIES[revision % len(SEVERITIES)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        block = (
            "  bitdefender:\n    enabled: true\n    schema: platform::bitdefender::1.0\n"
            f"    status: {rule.status}\n"
            "    detection:\n      target: process\n      criteria:\n"
            "        - field: Process.Name\n          is: powershell.exe\n"
            "        - field: Process.CommandLine\n"
            f'          contains: "{rule.query}"\n'
        )
        return render_rule(rule, block)

    def _rules(self) -> list[dict[str, Any]]:
        return list(self.state()["rules"])

    def _named(self, name: str) -> list[dict[str, Any]]:
        return [r for r in self._rules() if r.get("name") == name]

    def read(self, rule: RuleSpec) -> Observed:
        found = self._named(rule.name)
        if not found:
            return Observed(present=False)
        held = found[0]
        settings = held.get("settings") or {}
        return Observed(
            present=True,
            enabled=settings.get("status") == 1,
            query=criterion_value(settings),
            name=held.get("name"),
            vendor_id=str(held.get("id")),
            raw=found,
        )

    def count(self, prefix: str) -> int:
        return sum(1 for r in self._rules() if str(r.get("name", "")).startswith(prefix))

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        found = self._named(rule.name)
        if not found:
            raise RuntimeError(f"cannot tamper with {rule.name}: not on the tenant")
        if mode == "delete":
            self.out_of_band(id=found[0]["id"], delete=True)
            return
        settings = dict(found[0]["settings"])
        settings["criteriaList"] = [
            {**c, "value": "*tampered*"} if c.get("field") == "Process.CommandLine" else c
            for c in settings["criteriaList"]
        ]
        self.out_of_band(id=found[0]["id"], merge={"settings": settings})

    def cleanup(self, prefix: str) -> None:
        for held in self._rules():
            if str(held.get("name", "")).startswith(prefix):
                self.out_of_band(id=held["id"], delete=True)


class BitdefenderStandIn(Target):
    """The Bitdefender stand-in."""

    name = "bitdefender-stand-in"
    description = (
        "Bitdefender GravityZone: tests/cassettes/bitdefender/tenant.py, through url (slow: paced)"
    )

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[Session]:
        with start_tenant(context, "bitdefender", {"GRAVITYZONE_STAND_IN_KEY": KEY}) as tenant:
            yield BitdefenderSession(tenant)


TARGETS = [BitdefenderStandIn()]
