"""Graylog against ``tests/cassettes/graylog/tenant.py`` (event definitions through ``/api``).

The tenant's ``url`` is the recorder's; the token is sent as HTTP Basic ``<token>:token``. A rule is
a filter event definition on the stream alias ``sysmon`` (the tenant maps it to a stream id). The
stand-in holds a definition's scheduling as ``state`` (``ENABLED`` or ``DISABLED``), which is what a
disable changes.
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

TOKEN = "graylog-e2e-token"
STREAM_ID = "65f0c0ffee0123456789abcd"


class GraylogSession(StandInSession):
    """A Graylog server: the stand-in, read through its state."""

    platform = "graylog"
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
    # `search/validate` and `search/messages` are POSTs that read.
    # No UNCHANGED: a redeploy is a `PUT` of every definition (Graylog is read before a delete
    # only).
    read_posts = (r"/api/search/",)
    query_for_test = "EventID:1"

    def __init__(self, tenant: Tenant) -> None:
        super().__init__(tenant)
        self.env = {"GRAYLOG_E2E_TOKEN": TOKEN, **tenant.proxy_env}
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "Graylog stand-in"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nssl = false\nurl = "{tenant.url}"\ntoken = "$GRAYLOG_E2E_TOKEN"\n'
            'streams = ["sysmon"]\n\n'
            f'[tenants.setup.stream_ids]\nsysmon = "{STREAM_ID}"\n'
        )

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=f"EventID:1 AND process_name:tool{index:04d}r{revision}",
            severity=SEVERITIES[revision % len(SEVERITIES)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        block = (
            "  graylog:\n    enabled: true\n    schema: platform::graylog::1.0\n"
            f"    status: {rule.status}\n    streams: sysmon\n"
            f"    query: '{rule.query}'\n"
        )
        return render_rule(rule, block)

    def _definitions(self) -> list[dict[str, Any]]:
        return list(self.state()["definitions"])

    def _named(self, title: str) -> list[dict[str, Any]]:
        return [d for d in self._definitions() if d.get("title") == title]

    def read(self, rule: RuleSpec) -> Observed:
        found = self._named(rule.name)
        if not found:
            return Observed(present=False)
        held = found[0]
        return Observed(
            present=True,
            enabled=held.get("state") == "ENABLED",
            query=(held.get("config") or {}).get("query"),
            name=held.get("title"),
            vendor_id=str(held.get("id")),
            raw=found,
        )

    def count(self, prefix: str) -> int:
        return sum(1 for d in self._definitions() if str(d.get("title", "")).startswith(prefix))

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        found = self._named(rule.name)
        if not found:
            raise RuntimeError(f"cannot tamper with {rule.name}: not on the tenant")
        if mode == "delete":
            self.out_of_band(id=found[0]["id"], delete=True)
            return
        config = dict(found[0]["config"])
        config["query"] = "EventID:1 AND process_name:tampered"
        self.out_of_band(id=found[0]["id"], merge={"config": config})

    def cleanup(self, prefix: str) -> None:
        for held in self._definitions():
            if str(held.get("title", "")).startswith(prefix):
                self.out_of_band(id=held["id"], delete=True)


class GraylogStandIn(Target):
    """The Graylog stand-in."""

    name = "graylog-stand-in"
    description = "Graylog: tests/cassettes/graylog/tenant.py, through url"

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[Session]:
        with start_tenant(context, "graylog", {"GRAYLOG_TOKEN": TOKEN}) as tenant:
            yield GraylogSession(tenant)


TARGETS = [GraylogStandIn()]
