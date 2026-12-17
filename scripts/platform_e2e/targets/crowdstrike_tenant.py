"""CrowdStrike Falcon, a real customer (group ``real-tenants``).

Secrets (``OPENTIDE_E2E_CROWDSTRIKE_<FIELD>``):

``CLIENT_ID``, ``CLIENT_SECRET``
    An API client with the scopes **Correlation Rules: Read** and **Correlation Rules: Write** (deploy,
    drift), and **NGSIEM: Read** (``opentide query`` and ``opentide backtest``). Nothing else. Use a
    client made for this target.
``CUSTOMER_ID``
    The customer id (CID) with its checksum, as the tenant's ``customer_id`` takes it.
``API`` (optional)
    Falcon's cloud: ``US-1`` (default), ``US-2``, ``EU-1``, ``US-GOV-1`` or ``US-GOV-2``.

The rules are read and changed through ``/correlation-rules/entities/rules/v1`` (the ids from
``/correlation-rules/queries/rules/v1``, paged); only a rule named ``e2e<hex> rule NNNN`` is edited or
deleted. The rules of the customer are never touched.

Capabilities: the stand-in target's, and the shared ``query`` step is replaced by ``real_query`` (30 days
instead of 24 hours). ``crowdstrike_stop_bound_removed`` (#3580) runs as on the stand-in: a rule with a stop
bound loses it, which a ``PATCH`` cannot do, so the deploy deletes and creates it again. A real tenant
has no write counter, so its "nothing was sent" check is vacuous here; the stand-in target holds it.

**Not verified against a Falcon tenant** (the sandbox this was written in has no CrowdStrike credential): the
stand-in target's reads are Falcon's own API, but a real answer may differ in a member the stand-in
fixes (the paging, ``severity``, the start bound's format).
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
    PRUNE,
    TAMPER_DELETE,
    UNCHANGED,
    AttachContext,
    ExtraStep,
    RuleSpec,
    Session,
    Target,
)

from . import _real_tenants as real
from .crowdstrike_stand_in import RULE_IDS, RULES, CrowdstrikeSession, stop_bound_removed

GROUPS = {"real-tenants"}

SECRETS = [
    "OPENTIDE_E2E_CROWDSTRIKE_CLIENT_ID",
    "OPENTIDE_E2E_CROWDSTRIKE_CLIENT_SECRET",
    "OPENTIDE_E2E_CROWDSTRIKE_CUSTOMER_ID",
]
CLOUDS = {
    "US-1": "https://api.crowdstrike.com",
    "US-2": "https://api.us-2.crowdstrike.com",
    "EU-1": "https://api.eu-1.crowdstrike.com",
    "US-GOV-1": "https://api.laggar.gcw.crowdstrike.com",
    "US-GOV-2": "https://api.falcon.us-gov-2.crowdstrike.mil",
}
PAGE = 500
CHUNK = 100


class CrowdstrikeTenantSession(CrowdstrikeSession):
    """A real Falcon customer, read and changed through the correlation rules API."""

    def __init__(
        self, cloud: str, client_id: str, secret: str, customer_id: str, *, read_only: bool
    ) -> None:
        self.read_only = read_only
        self.client_id = client_id
        self.secret = secret
        # The token request is a POST, which a read-only API would refuse: it has its own client.
        self.sign_in = real.RealApi(CLOUDS[cloud])
        self.stand_in = real.RealApi(CLOUDS[cloud], read_only=read_only)
        self._token: str | None = None
        self.capabilities = frozenset(
            {BACKTEST}
            if read_only
            else {
                BACKTEST,
                DRIFT,
                DRIFT_FIX,
                DISABLE,
                DELETE,
                PRUNE,
                UNCHANGED,
                KEEPS_IDS,
                TAMPER_DELETE,
            }
        )
        self.env = {
            "OPENTIDE_E2E_CROWDSTRIKE_CLIENT_SECRET": secret,
            **real.proxy_env(),
        }
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "CrowdStrike e2e"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nssl = true\napi = "{cloud}"\nclient_id = "{client_id}"\n'
            'client_secret = "$OPENTIDE_E2E_CROWDSTRIKE_CLIENT_SECRET"\n'
            f'customer_id = "{customer_id}"\n'
        )

    def _auth(self) -> dict[str, str]:
        if self._token is None:
            status, body = self.sign_in.http(
                "POST",
                "/oauth2/token",
                form={"client_id": self.client_id, "client_secret": self.secret},
            )
            if status not in (200, 201) or not isinstance(body, dict):
                raise RuntimeError(f"CrowdStrike sign-in answered {status}")
            self._token = body["access_token"]
        return {"Authorization": f"Bearer {self._token}"}

    def _all(self) -> list[dict[str, Any]]:
        """Every correlation rule of the customer, by id, in chunks."""
        ids: list[str] = []
        offset = 0
        while True:
            status, body = self.stand_in.http(
                "GET", f"{RULE_IDS}?limit={PAGE}&offset={offset}", headers=self._auth()
            )
            if status != 200 or not isinstance(body, dict):
                raise RuntimeError(f"listing rule ids answered {status}")
            page = body.get("resources") or []
            ids += page
            if len(page) < PAGE:
                break
            offset += PAGE
        found: list[dict[str, Any]] = []
        for start in range(0, len(ids), CHUNK):
            query = "&".join(f"ids={i}" for i in ids[start : start + CHUNK])
            status, body = self.stand_in.http("GET", f"{RULES}?{query}", headers=self._auth())
            if status != 200 or not isinstance(body, dict):
                raise RuntimeError(f"reading rules answered {status}")
            found += body.get("resources") or []
        return found

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        if not real.mine(rule.name):
            raise RuntimeError(f"refusing to touch {rule.name!r}: not the run's")
        super().tamper(rule, mode)

    def cleanup(self, prefix: str) -> None:
        for held in self._all():
            if real.mine(held.get("name"), prefix):
                self.stand_in.http(
                    "DELETE", f"{RULES}?ids={held['rule_id']}", headers=self._auth()
                )

    def write_count(self) -> int | None:
        return None

    def request_log(self) -> list[Any] | None:
        return None

    def notes(self) -> dict[str, Any]:
        return {"api": self.stand_in.url, "read_only": self.read_only}

    def extra_steps(self) -> list[ExtraStep]:
        steps = [real.windowed_query("#event_simpleName=ProcessRollup2")]
        if not self.read_only:
            steps.append(ExtraStep("crowdstrike_stop_bound_removed", stop_bound_removed))
        return steps


class CrowdstrikeTenant(Target):
    """A real CrowdStrike Falcon customer."""

    name = "crowdstrike-tenant"
    description = "CrowdStrike Falcon, a real customer (OPENTIDE_E2E_CROWDSTRIKE_*)"

    def prerequisites(self) -> str | None:
        return real.missing(SECRETS)

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[Session]:
        cloud = real.secret("OPENTIDE_E2E_CROWDSTRIKE_API") or "US-1"
        if cloud not in CLOUDS:
            raise RuntimeError(f"OPENTIDE_E2E_CROWDSTRIKE_API is one of {', '.join(CLOUDS)}")
        only_reads = real.read_only("crowdstrike")
        context.log(f"crowdstrike-tenant: {cloud}, {'read only' if only_reads else 'full lifecycle'}")
        with real.plan(read_only_run=only_reads, bulk_run=real.bulk("crowdstrike")):
            yield CrowdstrikeTenantSession(
                cloud,
                real.secret(SECRETS[0]) or "",
                real.secret(SECRETS[1]) or "",
                real.secret(SECRETS[2]) or "",
                read_only=only_reads,
            )


TARGETS = [CrowdstrikeTenant()]
