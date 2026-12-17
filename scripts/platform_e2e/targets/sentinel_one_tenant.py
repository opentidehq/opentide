"""SentinelOne, a real console (group ``real-tenants``).

Secrets (``OPENTIDE_E2E_SENTINEL_ONE_<FIELD>``):

``URL``
    The console's URL (``https://<name>.sentinelone.net``).
``ACCOUNT_ID``
    The id of the account the rules belong to (the tenant's ``account_id``): use a **test account**
    or a
    site of its own, never the production one.
``API_TOKEN``
    The API token of a service user scoped to that account (or its site) whose role may view,
    create, edit
    and delete STAR custom rules (``/web/api/v2.1/cloud-detection/rules``) and run Deep Visibility
    queries
    (``/web/api/v2.1/dv/events/pq``: ``opentide query``, ``validate query --live``, ``backtest``).
    The
    endpoints are what the connector calls; SentinelOne's role names for them are the console's, not
    checked here.

A rule is named ``e2e<hex> rule NNNN``; the console is read and changed through the management API
with
the scope ``accountIds``, and only a rule with the run's prefix is edited or deleted.

Capabilities: the stand-in target's, the shared ``query`` step replaced by ``real_query`` (30
days), and no
write counter (so the "nothing was sent" checks are by the commands' own answers).

**Not verified against a console** (the sandbox this was written in has no SentinelOne credential).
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
    TAMPER_DELETE,
    AttachContext,
    ExtraStep,
    RuleSpec,
    Session,
    Target,
)

from . import _real_tenants as real
from .sentinel_one_stand_in import RULES, SentinelOneSession

GROUPS = {"real-tenants"}

SECRETS = [
    "OPENTIDE_E2E_SENTINEL_ONE_URL",
    "OPENTIDE_E2E_SENTINEL_ONE_ACCOUNT_ID",
    "OPENTIDE_E2E_SENTINEL_ONE_API_TOKEN",
]
PAGE = 1000
#: What the console writes itself: left out of an edit's body.
READ_ONLY_MEMBERS = (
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


class SentinelOneTenantSession(SentinelOneSession):
    """A real SentinelOne console, read and changed through the management API."""

    def __init__(self, url: str, account: str, token: str, *, read_only: bool) -> None:
        self.read_only = read_only
        self.account = account
        self.token = token
        self.api = real.RealApi(url, read_only=read_only)
        self.stand_in = self.api  # the stand-in session calls `self.stand_in.http`
        self.env = {"OPENTIDE_E2E_S1_API_TOKEN": token, **real.proxy_env()}
        self.capabilities = frozenset(
            {LIVE_VALIDATE, BACKTEST}
            if read_only
            else {
                LIVE_VALIDATE,
                BACKTEST,
                DRIFT,
                DRIFT_FIX,
                DISABLE,
                DELETE,
                PRUNE,
                KEEPS_IDS,
                TAMPER_DELETE,
            }
        )
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "SentinelOne e2e"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nurl = "{url}"\naccount_id = "{account}"\n'
            'api_token = "$OPENTIDE_E2E_S1_API_TOKEN"\n'
        )

    def _all(self) -> list[dict[str, Any]]:
        """The account's rules (``accountIds``), paged by cursor."""
        found: list[dict[str, Any]] = []
        cursor = ""
        while True:
            path = f"{RULES}?limit={PAGE}&accountIds={self.account}{cursor}"
            status, body = self.api.http("GET", path, headers=self._headers())
            if status != 200 or not isinstance(body, dict):
                raise RuntimeError(f"listing rules answered {status}: {str(body)[:200]}")
            found += list(body.get("data") or [])
            nxt = (body.get("pagination") or {}).get("nextCursor")
            if not nxt:
                return found
            cursor = f"&cursor={nxt}"

    def _delete(self, remote: str) -> None:
        body = {"filter": {"ids": [remote], "accountIds": [self.account]}}
        status, answer = self.api.http("DELETE", RULES, body, headers=self._headers())
        if status not in (200, 400):
            raise RuntimeError(f"delete answered {status}: {answer}")

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        if not real.mine(rule.name):
            raise RuntimeError(f"refusing to touch {rule.name!r}: not the run's")
        held = self._named(rule.name)
        if not held:
            raise RuntimeError(f"cannot tamper with {rule.name}: not on the tenant")
        current = held[0]
        if mode == "delete":
            self._delete(str(current["id"]))
            return
        data = {k: v for k, v in current.items() if k not in READ_ONLY_MEMBERS}
        data["s1ql"] = "src.process.name = 'tampered.exe'"
        status, answer = self.api.http(
            "PUT",
            f"{RULES}/{current['id']}",
            {"data": data, "filter": {"accountIds": [self.account]}},
            headers=self._headers(),
        )
        if status != 200:
            raise RuntimeError(f"tamper answered {status}: {answer}")

    def cleanup(self, prefix: str) -> None:
        for held in self._all():
            if real.mine(held.get("name"), prefix):
                self._delete(str(held["id"]))

    def write_count(self) -> int | None:
        return None

    def request_log(self) -> list[Any] | None:
        return None

    def notes(self) -> dict[str, Any]:
        return {"url": self.api.url, "account": self.account, "read_only": self.read_only}

    def extra_steps(self) -> list[ExtraStep]:
        return [real.windowed_query("src.process.name = 'cmd.exe'")]


class SentinelOneTenant(Target):
    """A real SentinelOne console."""

    name = "sentinel_one-tenant"
    description = "SentinelOne, a real console (OPENTIDE_E2E_SENTINEL_ONE_*)"

    def prerequisites(self) -> str | None:
        return real.missing(SECRETS)

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[Session]:
        url = (real.secret(SECRETS[0]) or "").rstrip("/")
        only_reads = real.read_only("sentinel_one")
        context.log(
            f"sentinel_one-tenant: {url}, {'read only' if only_reads else 'full lifecycle'}"
        )
        with real.plan(read_only_run=only_reads, bulk_run=real.bulk("sentinel_one")):
            yield SentinelOneTenantSession(
                url,
                real.secret(SECRETS[1]) or "",
                real.secret(SECRETS[2]) or "",
                read_only=only_reads,
            )


TARGETS = [SentinelOneTenant()]
