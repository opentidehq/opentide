"""Exabeam New-Scale SIEM against ``tests/cassettes/exabeam/tenant.py``.

The schema wants ``api_url`` to be ``https://``, so the tenant names ``region = "eu"`` and the route
proxy sends ``api.eu.exabeam.cloud`` to the stand-in (behind the recorder). The rules are plain
count rules (a ``count`` threshold on one sequence), which the offline backtest can replay.

The connector never reads before it writes: every redeploy replaces the rule (``update``), so the
target leaves the ``unchanged`` capability out; the idempotence step then checks that a redeploy
creates nothing and keeps every id. The connector is paced at Exabeam's 100 requests a minute of
real time (``pace.rs``), which the 51-rule bulk step needs about a minute for.
"""

from __future__ import annotations

import contextlib
from collections.abc import Iterator
from typing import Any

from harness import (
    BACKTEST,
    DELETE,
    DISABLE,
    DRIFT,
    DRIFT_FIX,
    KEEPS_IDS,
    LIVE_VALIDATE,
    PRUNE,
    QUERY,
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

HOST = "api.eu.exabeam.cloud"
CLIENT_ID, CLIENT_SECRET = "e2e-client", "e2e-secret"


class ExabeamSession(StandInSession):
    """An Exabeam tenant: the stand-in, read through its state."""

    platform = "exabeam"
    capabilities = StandInSession.capabilities | {
        LIVE_VALIDATE,
        QUERY,
        BACKTEST,
        DRIFT,
        DRIFT_FIX,
        DISABLE,
        DELETE,
        PRUNE,
        KEEPS_IDS,
        RECREATES_LOST,
        TAMPER_DELETE,
    }
    # The search is a POST, and so is the token.
    read_posts = (r"/search/", r"/auth/")
    query_for_test = 'activity_type:"app-login"'

    def __init__(self, tenant: Tenant) -> None:
        super().__init__(tenant)
        self.env = {
            "EXABEAM_CLIENT_ID": CLIENT_ID,
            "EXABEAM_CLIENT_SECRET": CLIENT_SECRET,
            **tenant.proxy_env,
        }
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "Exabeam stand-in"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            '[tenants.setup]\nregion = "eu"\n'
            'client_id = "$EXABEAM_CLIENT_ID"\nclient_secret = "$EXABEAM_CLIENT_SECRET"\n'
        )

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=(
                f'activity_type:"app-login" AND outcome:"fail" '
                f'AND user:"tool{index:04d}r{revision}"'
            ),
            severity=SEVERITIES[revision % len(SEVERITIES)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        query = rule.query.replace("\\", "\\\\").replace('"', '\\"')
        block = (
            "  exabeam:\n    enabled: true\n    schema: platform::exabeam::1.0\n"
            f"    status: {rule.status}\n    outcome: case\n    sequences:\n"
            f'      - name: Failed logins\n        query: "{query}"\n'
            "        group_by: [src_ip]\n"
            "        threshold:\n          function: count\n          operator: more_than\n"
            "          value: 5\n          within: 30m\n"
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
        sequences = (held.get("sequencesConfig") or {}).get("sequences") or [{}]
        return Observed(
            present=True,
            enabled=bool(held.get("enabled")),
            query=sequences[0].get("query"),
            name=held.get("name"),
            severity=held.get("severity"),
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
        config = dict(found[0]["sequencesConfig"])
        sequences = [dict(s) for s in config["sequences"]]
        sequences[0]["query"] = 'activity_type:"app-login" AND user:"tampered"'
        config["sequences"] = sequences
        self.out_of_band(id=found[0]["id"], merge={"sequencesConfig": config})

    def cleanup(self, prefix: str) -> None:
        for held in self._rules():
            if str(held.get("name", "")).startswith(prefix):
                self.out_of_band(id=held["id"], delete=True)


class ExabeamStandIn(Target):
    """The Exabeam stand-in."""

    name = "exabeam-stand-in"
    description = "Exabeam New-Scale: tests/cassettes/exabeam/tenant.py, through the route proxy"

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[Session]:
        with start_tenant(
            context,
            "exabeam",
            {
                "EXABEAM_STAND_IN_CLIENT_ID": CLIENT_ID,
                "EXABEAM_STAND_IN_CLIENT_SECRET": CLIENT_SECRET,
            },
            hosts=[HOST],
        ) as tenant:
            yield ExabeamSession(tenant)


TARGETS = [ExabeamStandIn()]
