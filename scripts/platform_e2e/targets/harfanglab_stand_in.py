"""HarfangLab against ``tests/cassettes/harfanglab/tenant.py`` (a Sigma rule per lifecycle rule).

The tenant's ``url`` is the recorder's. A Sigma rule is held by the tenant under its own uuid
(``PUT <endpoint>/<uuid>/``, ``POST`` when that answers 404; the stand-in needs
``STAND_IN_LIFECYCLE``
for the id). HarfangLab keeps no vendor id, so ``--prune`` finds a deleted file only from the diff:
the shared ``prune`` step is left out and ``harfanglab_prune_from_diff`` runs it the way the product
does it. ``query`` runs a telemetry search (canned rows) but cannot run a rule (``--rule`` is a
usage error), so
the shared ``query`` step is left out for ``harfanglab_query``; there is no backtest and no live
validation (``supported: false``).
"""

from __future__ import annotations

import contextlib
import re
from collections.abc import Iterator
from typing import Any

from harness import (
    DELETE,
    DISABLE,
    DRIFT,
    DRIFT_FIX,
    RECREATES_LOST,
    TAMPER_DELETE,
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
    adhoc_query_step,
    prune_from_diff,
    render_rule,
    start_tenant,
)

GROUPS = {"stand-ins"}

TOKEN = "hl-e2e-token"
SIGMA = "/api/data/threat_intelligence/SigmaRule/"


class HarfangLabSession(StandInSession):
    """A HarfangLab manager: the stand-in, read through its REST API."""

    platform = "harfanglab"
    capabilities = StandInSession.capabilities | {
        DRIFT,
        DRIFT_FIX,
        DISABLE,
        DELETE,
        RECREATES_LOST,
        TAMPER_DELETE,
    }
    # PRUNE and QUERY are absent on purpose (see the module's note); so are LIVE_VALIDATE, BACKTEST
    # and
    # UNCHANGED (a redeploy is a `PUT` of every rule: HarfangLab is not read before it is written).

    def __init__(self, tenant: Tenant) -> None:
        super().__init__(tenant)
        self.env = {"HARFANGLAB_E2E_TOKEN": TOKEN, **tenant.proxy_env}
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "HarfangLab stand-in"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nurl = "{tenant.url}"\napi_token = "$HARFANGLAB_E2E_TOKEN"\n'
            'source_id = "e2e-source"\n'
        )

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=f"tool{index:04d}r{revision}.exe",
            severity=SEVERITIES[revision % len(SEVERITIES)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        block = (
            "  harfanglab:\n    enabled: true\n    schema: platform::harfanglab::1.0\n"
            f"    status: {rule.status}\n    maturity: Testing\n    confidence: Strong\n"
            "    action: Alert\n    tags:\n      - attack.execution\n"
            "    sigma:\n      logsource:\n        category: process_creation\n"
            "        product: windows\n      selections:\n        - name: selection\n"
            "          field: Image\n"
            f"          value: {rule.query}\n"
            "          modifiers:\n            - endswith\n      condition: selection\n"
        )
        return render_rule(rule, block)

    def _rules(self) -> list[dict[str, Any]]:
        return list(self.state()["sigma"].values())

    def _named(self, name: str) -> list[dict[str, Any]]:
        return [r for r in self._rules() if r.get("name") == name]

    def read(self, rule: RuleSpec) -> Observed:
        found = self._named(rule.name)
        if not found:
            return Observed(present=False)
        held = found[0]
        content = str(held.get("content", ""))
        match = re.search(r"\|endswith:\s*['\"]?([^\s'\"]+)", content)
        return Observed(
            present=True,
            enabled=bool(held.get("enabled")),
            query=match.group(1) if match else None,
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
        content = re.sub(
            r"(\|endswith:\s*)['\"]?[^\s'\"]+['\"]?",
            r"\1tampered.exe",
            str(found[0]["content"]),
        )
        self.out_of_band(id=found[0]["id"], merge={"content": content})

    def cleanup(self, prefix: str) -> None:
        for held in self._rules():
            if str(held.get("name", "")).startswith(prefix):
                self.out_of_band(id=held["id"], delete=True)

    def extra_steps(self) -> list[ExtraStep]:
        return [
            ExtraStep("harfanglab_prune_from_diff", prune_from_diff("harfanglab", 950)),
            ExtraStep("harfanglab_query", adhoc_query_step("processes process_name=cmd.exe")),
        ]


class HarfangLabStandIn(Target):
    """The HarfangLab stand-in."""

    name = "harfanglab-stand-in"
    description = "HarfangLab: tests/cassettes/harfanglab/tenant.py, through url"

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[Session]:
        with (
            start_tenant(context, "harfanglab", {"HARFANGLAB_API_TOKEN": TOKEN}) as tenant,
            # A rule is put at its uuid, created when the tenant answers 404: the plan says
            # `upsert`.
            action_alias(
                context,
                "upsert",
                "harfanglab",
                lambda session: {r.get("name") for r in session._rules()},
            ),
        ):
            yield HarfangLabSession(tenant)


TARGETS = [HarfangLabStandIn()]
