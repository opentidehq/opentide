"""Sysdig Secure, a real account (group ``real-tenants``).

Secrets (``OPENTIDE_E2E_SYSDIG_<FIELD>``):

``URL``
    The region's API URL (``https://app.eu3.sysdig.com``, ``https://secure.sysdig.com``, ...).
``API_TOKEN``
    A Sysdig Secure API token of a service user whose role may *create, edit and delete custom rules*
    and *edit runtime policies* (``Policies: Write`` and ``Rules: Write`` in the Secure role) and read
    them. Use a dedicated service user: the token is read from a ``$NAME`` placeholder, never stored.
``POLICY_ID``
    The id of a runtime policy made **for this target only** (type ``falco``, no rule in it). The run's
    rules join it (and leave it) and nothing else: no policy that is not this one is ever written.

A custom rule is named ``e2e<hex> rule NNNN`` and found through ``rules/groups?name=`` and the rule
summaries (``/api/secure/rules/summaries``); only a rule with the run's prefix is edited, left out of the
policy or deleted. The Falco macros and lists of ``sysdig_stand_in``'s ``sysdig_falco_definitions`` step are
not run here: they need the tenant's macro and list reads in a shape the stand-in alone models.

Sysdig has no live validation and no query runner (``supported: false``), so ``OPENTIDE_E2E_SYSDIG_READ_ONLY=1``
runs ``validate`` and the target's ``sysdig_sync`` step: ``opentide sync sysdig`` reads the account's runtime
policies, macros, lists and rule names, read-only, so a wrong URL or token, or a missing policy id, is found.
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
    UNCHANGED,
    AttachContext,
    ExtraStep,
    RuleSpec,
    Session,
    Target,
)

from . import _real_tenants as real
from .sysdig_stand_in import SysdigSession

GROUPS = {"real-tenants"}

SECRETS = [
    "OPENTIDE_E2E_SYSDIG_URL",
    "OPENTIDE_E2E_SYSDIG_API_TOKEN",
    "OPENTIDE_E2E_SYSDIG_POLICY_ID",
]


class SysdigTenantSession(SysdigSession):
    """A real Sysdig Secure account, read and changed through the runtime API."""

    def __init__(self, url: str, token: str, policy_id: int, *, read_only: bool) -> None:
        self.read_only = read_only
        self.api = real.RealApi(url, read_only=read_only)
        self.stand_in = self.api  # the stand-in session calls `self.stand_in.http`
        self.token = token
        self.env = {"OPENTIDE_E2E_SYSDIG_API_TOKEN": token, **real.proxy_env()}
        self.capabilities = frozenset(
            set()
            if read_only
            else {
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
        self.base_toml = (
            '[platform]\nenabled = true\nname = "Sysdig e2e"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nurl = "{url}"\napi_token = "$OPENTIDE_E2E_SYSDIG_API_TOKEN"\n'
            f"policies = [{{ id = {policy_id} }}]\n"
        )
        self.platform_toml = self.base_toml

    # -- the account: only what the run made --------------------------------------------------

    def _admin(self) -> dict[str, Any]:
        status, body = self._call("GET", "/api/secure/rules/summaries")
        if status != 200 or not isinstance(body, list):
            raise RuntimeError(f"rules/summaries answered {status}: {str(body)[:200]}")
        rules = [
            {"name": r["name"], "id": r["ids"][0]}
            for r in body
            if real.mine(r.get("name")) and r.get("ids")
        ]
        return {"rules": rules, "macros": [], "lists": []}

    def _held(self, name: str) -> list[dict[str, Any]]:
        status, body = self._call("GET", f"/api/secure/rules/groups?name={_quote(name)}")
        if status != 200 or not isinstance(body, list):
            raise RuntimeError(f"rules/groups answered {status}: {str(body)[:200]}")
        return [rule for rule in body if rule.get("name") == name]

    def _leave_policies(self, name: str) -> None:
        if not real.mine(name):
            raise RuntimeError(f"refusing to touch {name!r}: not the run's")
        super()._leave_policies(name)

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        if not real.mine(rule.name):
            raise RuntimeError(f"refusing to touch {rule.name!r}: not the run's")
        super().tamper(rule, mode)

    def cleanup(self, prefix: str) -> None:
        for rule in self._admin()["rules"]:
            if real.mine(rule["name"], prefix):
                self._leave_policies(rule["name"])
                self._call("DELETE", f"/api/secure/rules/{rule['id']}")

    def write_count(self) -> int | None:
        return None

    def request_log(self) -> list[Any] | None:
        return None

    def notes(self) -> dict[str, Any]:
        return {"url": self.api.url, "read_only": self.read_only}

    def extra_steps(self) -> list[ExtraStep]:
        return [ExtraStep("sysdig_sync", sync_reads_the_account, needs=("validate",))]


def _quote(text: str) -> str:
    from urllib.parse import quote

    return quote(text, safe="")


def sync_reads_the_account(run: Any) -> None:
    """``opentide sync sysdig`` reads the account's policies and writes a snapshot; nothing is written."""
    session: SysdigTenantSession = run.session
    command = run.run("sync", "sysdig", "--tenant", session.tenant)
    run.expect(
        command.exit_code == 0,
        "sync sysdig exits 0",
        exit_code=command.exit_code,
        message=command.get("message"),
    )
    catalog = run.workspace.root / ".opentide" / "catalogs" / "sysdig" / session.tenant
    run.expect(catalog.is_dir(), "the tenant's snapshot is written", path=str(catalog))
    run.expect(
        any(catalog.iterdir()) if catalog.is_dir() else False, "and it holds files"
    )
    # The policy the run joins exists on the account (a wrong id is an error at the first deploy).
    status, body = session._call("GET", "/api/v2/policies")
    run.expect(status == 200, "the account lists its policies", status=status)
    ids = {p.get("id") for p in body} if isinstance(body, list) else set()
    wanted = int(real.secret("OPENTIDE_E2E_SYSDIG_POLICY_ID") or 0)
    run.expect(wanted in ids, "the target's policy exists", policy=wanted)


class SysdigTenant(Target):
    """A real Sysdig Secure account."""

    name = "sysdig-tenant"
    description = "Sysdig Secure, a real account (OPENTIDE_E2E_SYSDIG_*)"

    def prerequisites(self) -> str | None:
        return real.missing(SECRETS)

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[Session]:
        url = (real.secret(SECRETS[0]) or "").rstrip("/")
        token = real.secret(SECRETS[1]) or ""
        policy = int(real.secret(SECRETS[2]) or 0)
        only_reads = real.read_only("sysdig")
        context.log(f"sysdig-tenant: {url}, {'read only' if only_reads else 'full lifecycle'}")
        with real.plan(read_only_run=only_reads, bulk_run=real.bulk("sysdig")):
            yield SysdigTenantSession(url, token, policy, read_only=only_reads)


TARGETS = [SysdigTenant()]
