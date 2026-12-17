"""Carbon Black Cloud, a real organisation (group ``real-tenants``).

Two modes, by the secrets that are set:

**Read only** (the secrets the repository already has, ``oracle.yml`` and ``nightly.yml`` pass
them):
``OPENTIDE_CBC_URL`` (the API URL, ``https://defense.conferdeploy.net``), ``OPENTIDE_CBC_ORG_KEY``
and
``OPENTIDE_CBC_TOKEN`` (``<api secret>/<api id>``, an API key with ``org.search.events`` **READ**).
The run
makes the rule files in a workspace and runs ``validate``, ``validate query --live`` (search
validation),
``query`` and ``backtest`` (process searches). Nothing is created, changed or deleted.

**Full lifecycle**, when two more secrets are set:

``OPENTIDE_E2E_CBC_WATCHLIST``
    The name (or the id) of a watchlist **dedicated to this run**. A deploy takes a rule's IOC out
    of every
    other report of the watchlist that holds it, and a report is added to it, so a shared watchlist
    would be
    changed. Its reports are never deleted by the target unless their title carries the run's
    prefix.
``OPENTIDE_E2E_CBC_WRITE_TOKEN``
    ``<api secret>/<api id>`` of a **custom** API key (access level) with ``org.search.events``
    READ and
    ``org.feeds.watchlists`` (the watchlist manager) READ, CREATE, UPDATE and DELETE, and
    ``org.feeds``
    (reports) READ, CREATE, UPDATE, DELETE. A key with more is refused by nobody, so make this one
    for the
    target.

With them the target runs the lifecycle on that watchlist and deletes every report titled with the
run's
prefix at the end (``cleanup``). Carbon Black keeps no vendor id and has no disabled state, so
``disable``
and the shared ``prune`` are absent (``carbon_black_retire`` and ``carbon_black_prune`` assert what
the
connector does: a ``DISABLED`` rule's report is deleted, and ``--prune`` of a deleted file leaves
its report:
the delete row is ``skipped``). The deploy rewrites the whole watchlist for each rule: with the
bulk step on
(``OPENTIDE_E2E_CARBON_BLACK_BULK=1``) 61 rules take about two minutes.

The shared ``query`` step needs a row in the last 24 hours; ``real_query`` reads 30 days.
"""

from __future__ import annotations

import contextlib
from collections.abc import Iterator
from typing import Any

from harness import (
    BACKTEST,
    DELETE,
    DRIFT,
    DRIFT_FIX,
    LIVE_VALIDATE,
    RECREATES_LOST,
    TAMPER_DELETE,
    AttachContext,
    ExtraStep,
    RuleSpec,
    Session,
    Target,
)

from . import _real_tenants as real
from ._stand_ins import action_alias
from .carbon_black_stand_in import CarbonBlackSession, prune_leaves_reports, retire

GROUPS = {"real-tenants"}

READ_SECRETS = ["OPENTIDE_CBC_URL", "OPENTIDE_CBC_ORG_KEY", "OPENTIDE_CBC_TOKEN"]
WRITE_SECRETS = ["OPENTIDE_E2E_CBC_WATCHLIST", "OPENTIDE_E2E_CBC_WRITE_TOKEN"]
#: What a rule's report holds that the console writes: left out of an edit's body.
BASE = "/threathunter/watchlistmgr/v3/orgs"


class CarbonBlackTenantSession(CarbonBlackSession):
    """A real Carbon Black Cloud organisation (the watchlist manager's own API)."""

    def __init__(
        self, url: str, org: str, token: str, watchlist: str | None, *, read_only: bool
    ) -> None:
        self.read_only = read_only
        self.org = org
        self.token = token
        self.watchlist = watchlist
        self.api = real.RealApi(url, read_only=read_only)
        self.stand_in = self.api
        self.env = {"OPENTIDE_E2E_CBC_TOKEN": token, **real.proxy_env()}
        self.capabilities = frozenset(
            {LIVE_VALIDATE, BACKTEST}
            if read_only
            else {
                LIVE_VALIDATE,
                BACKTEST,
                DRIFT,
                DRIFT_FIX,
                DELETE,
                RECREATES_LOST,
                TAMPER_DELETE,
            }
        )
        # A read-only run never touches a watchlist, but the rule must compile for a tenant
        # (backtest).
        extra = f'watchlist = "{watchlist or "e2e-read-only"}"\n'
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "Carbon Black e2e"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nurl = "{url}"\norg_key = "{org}"\n'
            f'token = "$OPENTIDE_E2E_CBC_TOKEN"\n{extra}'
        )
        self.query_for_test = "process_name:cmd.exe"

    # -- the tenant, through the watchlist manager ---------------------------------------------

    def _headers(self) -> dict[str, str]:
        return {"X-Auth-Token": self.token}

    def _get(self, path: str) -> Any:
        status, body = self.api.http("GET", f"{BASE}/{self.org}{path}", headers=self._headers())
        if status != 200 or not isinstance(body, dict):
            raise RuntimeError(f"GET {path} answered {status}: {str(body)[:200]}")
        return body

    def state(self) -> Any:
        """The stand-in's shape: ``reports`` and ``watchlists`` by id, from the real API."""
        if self.read_only:
            return {"reports": {}, "watchlists": {}}
        watchlists = {w["id"]: w for w in self._get("/watchlists").get("results", [])}
        # The watchlist manager lists no reports: the run's are the ones its dedicated watchlist
        # holds
        # (a report no watchlist holds is not found; it is not running either).
        reports: dict[str, Any] = {}
        for item in watchlists.values():
            if self.watchlist not in (item.get("id"), item.get("name")):
                continue
            for report_id in item.get("report_ids") or []:
                status, body = self.api.http(
                    "GET", f"{BASE}/{self.org}/reports/{report_id}", headers=self._headers()
                )
                if status == 200 and isinstance(body, dict) and real.mine(body.get("title")):
                    reports[str(body["id"])] = body
        return {"reports": reports, "watchlists": watchlists}

    def out_of_band(self, **body: Any) -> Any:
        report_id = str(body["id"])
        held = self.state()["reports"].get(report_id)
        if held is None or not real.mine(held.get("title")):
            raise RuntimeError(f"refusing to touch report {report_id}: not the run's")
        if body.get("delete"):
            status, answer = self.api.http(
                "DELETE", f"{BASE}/{self.org}/reports/{report_id}", headers=self._headers()
            )
        else:
            merged = {**held, **(body.get("merge") or {})}
            status, answer = self.api.http(
                "PUT", f"{BASE}/{self.org}/reports/{report_id}", merged, headers=self._headers()
            )
        if status not in (200, 204):
            raise RuntimeError(f"report {report_id}: {body} answered {status}: {answer}")
        return answer

    def write_count(self) -> int | None:
        return None

    def request_log(self) -> list[Any] | None:
        return None

    def notes(self) -> dict[str, Any]:
        return {"url": self.api.url, "org": self.org, "read_only": self.read_only}

    def extra_steps(self) -> list[ExtraStep]:
        steps = [real.windowed_query("process_name:cmd.exe")]
        if not self.read_only:
            steps += [
                ExtraStep("carbon_black_retire", retire),
                ExtraStep("carbon_black_prune", prune_leaves_reports),
            ]
        return steps

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return super().make_rule(prefix, index, revision)


class CarbonBlackTenant(Target):
    """A real Carbon Black Cloud organisation."""

    name = "carbon_black-tenant"
    description = (
        "Carbon Black Cloud, a real organisation (OPENTIDE_CBC_*; the full lifecycle with "
        "OPENTIDE_E2E_CBC_*)"
    )

    def prerequisites(self) -> str | None:
        return real.missing(READ_SECRETS)

    @staticmethod
    def _full() -> bool:
        return not real.read_only("carbon_black") and real.missing(WRITE_SECRETS) is None

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[Session]:
        url = (real.secret(READ_SECRETS[0]) or "").rstrip("/")
        org = real.secret(READ_SECRETS[1]) or ""
        full = self._full()
        if full:
            token = real.secret(WRITE_SECRETS[1]) or ""
            watchlist = real.secret(WRITE_SECRETS[0])
        else:
            token = real.secret(READ_SECRETS[2]) or ""
            watchlist = None
        context.log(f"carbon_black-tenant: {url}, {'full lifecycle' if full else 'read only'}")
        session = CarbonBlackTenantSession(url, org, token, watchlist, read_only=not full)
        if full:
            session.watchlist = self._watchlist_name(session, watchlist or "")
            session.platform_toml = session.platform_toml.replace(
                f'watchlist = "{watchlist}"', f'watchlist = "{session.watchlist}"'
            )
        with (
            real.plan(read_only_run=not full, bulk_run=real.bulk("carbon_black")),
            action_alias(
                context,
                "upsert",
                "carbon_black_cloud",
                lambda s: {r.get("title") for r in s._reports()},
            ),
        ):
            yield session

    @staticmethod
    def _watchlist_name(session: CarbonBlackTenantSession, wanted: str) -> str:
        """The watchlist's name (the tenant's ``watchlist`` is a name) given its name or id."""
        for item in session._get("/watchlists").get("results", []):
            if wanted in (item.get("id"), item.get("name")):
                return str(item["name"])
        raise RuntimeError("OPENTIDE_E2E_CBC_WATCHLIST names no watchlist of the organisation")


TARGETS = [CarbonBlackTenant()]
