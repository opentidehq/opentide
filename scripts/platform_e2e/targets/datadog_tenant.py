"""Datadog Cloud SIEM, a real organisation (group ``real-tenants``).

Secrets (``OPENTIDE_E2E_DATADOG_<FIELD>``):

``API_KEY``, ``APP_KEY``
    An API key and an application key of a service account whose application key is scoped to
    ``security_monitoring_rules_read``, ``security_monitoring_rules_write`` (``validate query
    --live``
    validates every rule whole, which needs write) and ``logs_read_data`` (searches). Nothing else.
``SITE`` (optional)
    The Datadog site, ``datadoghq.com`` by default (``datadoghq.eu``, ``us3.datadoghq.com``, ...).

The run's rules are named ``e2e<hex> rule NNNN``; the tenant is read and cleaned through Cloud
SIEM's own
API (``/api/v2/security_monitoring/rules``) and only a rule whose name carries that prefix is
edited or
deleted. The organisation's own rules (default and custom) are never touched.

Capabilities: the stand-in target's, but ``BACKTEST`` and the shared ``query`` (which reads 24
hours: ``real_query`` reads 30 days) (Datadog's historical detection jobs create jobs
in the organisation, and the lifecycle's one-day replay is not what they take), and a backtest is
also
paced at four queries a minute. With ``OPENTIDE_E2E_DATADOG_READ_ONLY=1`` only ``validate``,
``validate query --live`` and ``query`` run.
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
    LIVE_VALIDATE,
    PRUNE,
    RECREATES_LOST,
    TAMPER_DELETE,
    UNCHANGED,
    AttachContext,
    ExtraStep,
    RuleSpec,
    Session,
    Target,
)

from . import _real_tenants as real
from .datadog_stand_in import RULES, DatadogSession, rule_versions

GROUPS = {"real-tenants"}

SECRETS = ["OPENTIDE_E2E_DATADOG_API_KEY", "OPENTIDE_E2E_DATADOG_APP_KEY"]
PAGE = 1000


class DatadogTenantSession(DatadogSession):
    """A real Datadog organisation, read and changed through Cloud SIEM's API."""

    def __init__(self, site: str, api_key: str, app_key: str, *, read_only: bool) -> None:
        # Not the stand-in's __init__: there is no recorder, so no write count.
        self.read_only = read_only
        self.api = real.RealApi(f"https://api.{site}", read_only=read_only)
        self.stand_in = self.api  # the stand-in session reads through `self.stand_in.http`
        self._api_key, self._app_key = api_key, app_key
        self.capabilities = frozenset(
            {LIVE_VALIDATE}
            if read_only
            else {
                LIVE_VALIDATE,
                DRIFT,
                DRIFT_FIX,
                DISABLE,
                DELETE,
                PRUNE,
                UNCHANGED,
                KEEPS_IDS,
                TAMPER_DELETE,
                RECREATES_LOST,
            }
        )
        self.env = {
            "DD_E2E_API_KEY": api_key,
            "DD_E2E_APP_KEY": app_key,
            **real.proxy_env(),
        }
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "Datadog e2e"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nsite = "{site}"\n'
            'api_key = "$DD_E2E_API_KEY"\napp_key = "$DD_E2E_APP_KEY"\n'
        )

    def api_headers(self) -> dict[str, str]:
        return {
            "DD-API-KEY": self._api_key,
            "DD-APPLICATION-KEY": self._app_key,
            "Content-Type": "application/json",
        }

    # -- the tenant: only what the run made -------------------------------------------------

    def _rules(self) -> list[dict[str, Any]]:
        """Every custom rule of the organisation (the default ones are never the run's), paged."""
        found: list[dict[str, Any]] = []
        page = 0
        while True:
            status, body = self.api.http(
                "GET",
                f"{RULES}?page%5Bsize%5D={PAGE}&page%5Bnumber%5D={page}",
                headers=self.api_headers(),
            )
            if status != 200 or not isinstance(body, dict):
                raise RuntimeError(f"listing rules answered {status}: {str(body)[:200]}")
            data = body.get("data") or []
            found += [r for r in data if not r.get("isDefault") and not r.get("isDeleted")]
            if len(data) < PAGE:
                return found
            page += 1

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        found = self._named(rule.name)
        if not found:
            raise RuntimeError(f"cannot tamper with {rule.name}: not on the tenant")
        held = found[0]
        if not real.mine(held.get("name")):
            raise RuntimeError(f"refusing to touch {held.get('name')!r}: not the run's")
        if mode == "delete":
            status, body = self.api.http(
                "DELETE", f"{RULES}/{held['id']}", headers=self.api_headers()
            )
        else:
            queries = [dict(q) for q in held["queries"]]
            queries[0]["query"] = "source:cloudtrail @evt.name:Tampered"
            status, body = self.api.http(
                "PUT",
                f"{RULES}/{held['id']}",
                {"queries": queries, "version": held.get("version")},
                headers=self.api_headers(),
            )
        if status not in (200, 204):
            raise RuntimeError(f"tamper ({mode}) answered {status}: {body}")

    def cleanup(self, prefix: str) -> None:
        for held in self._rules():
            if real.mine(held.get("name"), prefix):
                self.api.http("DELETE", f"{RULES}/{held['id']}", headers=self.api_headers())

    def write_count(self) -> int | None:
        return None

    def request_log(self) -> list[Any] | None:
        return None

    def notes(self) -> dict[str, Any]:
        return {"site": self.api.url, "read_only": self.read_only}

    def extra_steps(self) -> list[ExtraStep]:
        # The shared `query` step reads 24 hours and wants a row; an organisation can be quiet that
        # long.
        steps = [real.windowed_query("*")]
        if not self.read_only:
            steps.append(ExtraStep("datadog_rule_versions", rule_versions, capability=KEEPS_IDS))
        return steps


class DatadogTenant(Target):
    """A real Datadog organisation."""

    name = "datadog-tenant"
    description = "Datadog Cloud SIEM, a real organisation (OPENTIDE_E2E_DATADOG_*)"

    def prerequisites(self) -> str | None:
        return real.missing(SECRETS)

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[Session]:
        site = real.secret("OPENTIDE_E2E_DATADOG_SITE") or "datadoghq.com"
        api_key = real.secret(SECRETS[0]) or ""
        app_key = real.secret(SECRETS[1]) or ""
        only_reads = real.read_only("datadog")
        context.log(f"datadog-tenant: {site}, {'read only' if only_reads else 'full lifecycle'}")
        with real.plan(read_only_run=only_reads, bulk_run=real.bulk("datadog")):
            yield DatadogTenantSession(site, api_key, app_key, read_only=only_reads)


TARGETS = [DatadogTenant()]
