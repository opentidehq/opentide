"""Splunk against ``tests/cassettes/splunk/tenant.py`` (the management port's saved searches).

The connector always speaks TLS to ``<url>:<port>``, so the run goes through ``cargo xtask
route-proxy``, which sends the host ``splunk.e2e.invalid`` to the stand-in (behind the recorder) over
plain HTTP. A rule is a saved search called by the rule's name (the tenant is set to save plain
searches: ``correlation_searches = false``); its description ends with ``opentide rule <uuid>``.

Splunk keeps no vendor id in deployment state, so ``--prune`` finds a deleted file only from the diff:
``splunk_prune_from_diff`` replaces the shared ``prune`` step.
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
    LIVE_VALIDATE,
    QUERY,
    RECREATES_LOST,
    TAMPER_DELETE,
    UNCHANGED,
    AttachContext,
    ExtraStep,
    Observed,
    RuleSpec,
    Session,
    Target,
)

from ._stand_ins import (
    SEVERITIES,
    StandInSession,
    Tenant,
    action_alias,
    prune_from_diff,
    render_rule,
    start_tenant,
)

GROUPS = {"stand-ins"}

HOST = "splunk.e2e.invalid"
TOKEN = "splunk-e2e-token"
APP = "search"


class SplunkSession(StandInSession):
    """A Splunk management port: the stand-in, read through its state."""

    platform = "splunk"
    capabilities = StandInSession.capabilities | {
        LIVE_VALIDATE,
        QUERY,
        DRIFT,
        DRIFT_FIX,
        DISABLE,
        DELETE,
        UNCHANGED,
        RECREATES_LOST,
        TAMPER_DELETE,
    }
    # The oneshot search and the parser are POSTs that read.
    # BACKTEST is absent on purpose: the replay runs asynchronous search jobs (`search/jobs`, polled,
    # `| rest /services/data/indexes`), which the stand-in does not serve (only oneshot `search/v2/jobs`
    # and the parser); the container target runs it against a real Splunk.
    read_posts = (r"/search/v2/",)
    query_for_test = "index=main | head 5"

    def __init__(self, tenant: Tenant) -> None:
        super().__init__(tenant)
        self.env = {"SPLUNK_E2E_TOKEN": TOKEN, **tenant.proxy_env}
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "Splunk stand-in"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nssl = true\nurl = "{HOST}"\nport = 8089\n'
            f'token = "$SPLUNK_E2E_TOKEN"\napp = "{APP}"\ncorrelation_searches = false\n'
        )

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=f"index=main process_name=tool{index:04d}r{revision}.exe | head 10",
            severity=SEVERITIES[revision % len(SEVERITIES)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        block = (
            "  splunk:\n    enabled: true\n"
            f"    name: {rule.name}\n    status: {rule.status}\n"
            f"    query: {rule.query}\n"
            "    scheduling:\n      timerange:\n        earliest: -1h\n        latest: now\n"
            '      schedule:\n        cron: "0 * * * *"\n'
        )
        return render_rule(rule, block)

    def _saved(self) -> dict[str, dict[str, str]]:
        return dict(self.state()["saved_searches"])

    def read(self, rule: RuleSpec) -> Observed:
        held = self._saved().get(rule.name)
        if held is None:
            return Observed(present=False)
        return Observed(
            present=True,
            enabled=str(held.get("disabled", "0")).lower() in ("0", "false"),
            query=held.get("search"),
            name=rule.name,
            raw=held,
        )

    def count(self, prefix: str) -> int:
        return sum(1 for name in self._saved() if name.startswith(prefix))

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        if rule.name not in self._saved():
            raise RuntimeError(f"cannot tamper with {rule.name}: not on the tenant")
        if mode == "delete":
            self.out_of_band(name=rule.name, delete=True)
            return
        self.out_of_band(name=rule.name, merge={"search": "index=main tampered=1 | head 1"})

    def cleanup(self, prefix: str) -> None:
        for name in self._saved():
            if name.startswith(prefix):
                self.out_of_band(name=name, delete=True)

    def extra_steps(self) -> list[ExtraStep]:
        return [ExtraStep("splunk_prune_from_diff", prune_from_diff("splunk", 970))]


class SplunkStandIn(Target):
    """The Splunk stand-in."""

    name = "splunk-stand-in"
    description = "Splunk: tests/cassettes/splunk/tenant.py, through the route proxy (TLS only)"

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[Session]:
        with (
            start_tenant(context, "splunk", {"SPLUNK_TOKEN": TOKEN}, hosts=[HOST]) as tenant,
            # A saved search is created, or updated when it exists: the plan says `upsert`.
            action_alias(
                context,
                "upsert",
                "splunk",
                lambda session: set(session._saved()),
            ),
        ):
            yield SplunkSession(tenant)


TARGETS = [SplunkStandIn()]
