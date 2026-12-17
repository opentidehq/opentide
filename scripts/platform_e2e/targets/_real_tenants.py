"""Support for the real-tenant targets (group ``real-tenants``): a vendor's own SaaS, with secrets.

A real tenant is shared with people, so these targets are careful in ways a stand-in need not be:

* every target is gated on secrets (:func:`missing`); without them it is reported ``skipped`` and
never
  fails the run, unless ``OPENTIDE_E2E_REQUIRED=1``;
* every object the run makes carries the run's unique prefix (``e2e<hex>``, drawn per run by the
  harness); :func:`mine` is the one test of a name that every delete or edit of a session passes
  first, so a name without the prefix is never touched, whatever the tenant holds;
* a target's secrets are named ``OPENTIDE_E2E_<PLATFORM>_<FIELD>``; the ones that name a *write*
  credential are separate from read credentials where the platform allows (Carbon Black);
* ``OPENTIDE_E2E_<PLATFORM>_READ_ONLY=1`` (or ``OPENTIDE_E2E_REAL_READ_ONLY=1`` for all) runs only
the
  read steps (``validate``, ``validate query --live``, ``query``, ``backtest``) and its API client
  (:class:`RealApi`) refuses any request but a ``GET`` (``HEAD``), so a run that was told to read
  cannot
  write through the target's own reads either (``opentide`` itself never deploys: the plan has no
  deploy step);
* the bulk step (more than ``max_changed_rules`` rules, 61 by default) is off unless
  ``OPENTIDE_E2E_<PLATFORM>_BULK=1`` or ``OPENTIDE_E2E_REAL_BULK=1``: it creates that many rules on
  a
  shared tenant.

The harness has no knob for a shorter plan, so :func:`plan` swaps ``lifecycle.PLAN`` for the run (as
``_stand_ins.action_alias`` swaps ``Lifecycle.run``); the README lists both as harness knobs.
"""

from __future__ import annotations

import contextlib
import json
import os
import re
import time
import urllib.error
import urllib.parse
import urllib.request
from collections.abc import Iterator, Mapping, Sequence
from typing import Any

from harness import (
    BACKTEST,
    DRIFT,
    LIVE_VALIDATE,
    QUERY,
    TAMPER_DELETE,
    ExtraStep,
)

#: The prefix of a run: ``e2e`` and hex digits (the harness draws them per run).
PREFIX = re.compile(r"^e2e[0-9a-f]{6,}")


def secret(name: str) -> str | None:
    """The value of the secret *name*, or ``None`` when it is unset or empty."""
    return os.environ.get(name) or None


def missing(names: Sequence[str]) -> str | None:
    """Why a target cannot run (the secrets it lacks), or ``None`` when every one is set."""
    absent = [name for name in names if not secret(name)]
    if absent:
        return f"secrets not set: {', '.join(absent)}"
    return None


def flag(*names: str) -> bool:
    """Whether any of the environment variables *names* is ``1``."""
    return any(os.environ.get(name) == "1" for name in names)


def read_only(platform: str) -> bool:
    """Whether the run reads only (``OPENTIDE_E2E_<PLATFORM>_READ_ONLY`` or the global one)."""
    return flag(f"OPENTIDE_E2E_{platform.upper()}_READ_ONLY", "OPENTIDE_E2E_REAL_READ_ONLY")


def bulk(platform: str) -> bool:
    """Whether the bulk step is on for *platform*."""
    return flag(f"OPENTIDE_E2E_{platform.upper()}_BULK", "OPENTIDE_E2E_REAL_BULK")


def mine(name: object, prefix: str | None = None) -> bool:
    """Whether *name* is one of this run's objects: it starts with the run's prefix.

    With no *prefix* it only has to look like any run's (``e2e`` and hex); a target passes the run's
    own where it knows it (``cleanup``) and the shape where it does not (``tamper``).
    """
    text = str(name or "")
    if prefix:
        return text.startswith(prefix) and bool(PREFIX.match(text))
    return bool(PREFIX.match(text))


def proxy_env() -> dict[str, str]:
    """``OPENTIDE_PROXY`` and ``SSL_CERT_FILE`` for ``opentide`` when the machine uses a proxy.

    The harness scrubs the machine's proxy variables from the binary's environment (a stand-in must
    never go through one); a real tenant behind a corporate or sandbox proxy needs it back. On a
    runner with no proxy this is empty.
    """
    env: dict[str, str] = {}
    proxy = os.environ.get("HTTPS_PROXY") or os.environ.get("https_proxy")
    if proxy:
        env["OPENTIDE_PROXY"] = proxy
    for name in ("SSL_CERT_FILE", "REQUESTS_CA_BUNDLE"):
        if os.environ.get(name):
            env["SSL_CERT_FILE"] = os.environ[name]
            break
    return env


class RealApi:
    """A vendor's HTTPS API: the :meth:`StandIn.http` signature, through the machine's proxy.

    Used for the independent reads of a session (they share no code with ``opentide``). With
    *read_only* any method but ``GET`` and ``HEAD`` raises. A ``429`` or a gateway error on a read
    is
    tried again twice.
    """

    def __init__(self, url: str, *, read_only: bool = False, timeout: float = 60) -> None:
        self.url = url.rstrip("/")
        self.read_only = read_only
        self.timeout = timeout

    def http(
        self,
        method: str,
        path: str,
        body: Any = None,
        headers: Mapping[str, str] | None = None,
        form: Mapping[str, str] | None = None,
    ) -> tuple[int, Any]:
        """One request: the status and the parsed JSON body (``None`` when empty or not JSON)."""
        if self.read_only and method.upper() not in ("GET", "HEAD"):
            raise RuntimeError(f"read-only run: refusing {method} {path}")
        data: bytes | None = None
        request_headers = dict(headers or {})
        if form is not None:
            data = urllib.parse.urlencode(form).encode()
            request_headers.setdefault("Content-Type", "application/x-www-form-urlencoded")
        elif body is not None:
            data = json.dumps(body).encode()
            request_headers.setdefault("Content-Type", "application/json")
        request_headers.setdefault("Accept", "application/json")
        attempts = 3 if method.upper() in ("GET", "HEAD") else 1
        for attempt in range(attempts):
            request = urllib.request.Request(
                f"{self.url}{path}", data=data, method=method, headers=request_headers
            )
            try:
                with urllib.request.urlopen(request, timeout=self.timeout) as answer:
                    status, raw = answer.status, answer.read()
            except urllib.error.HTTPError as error:
                status, raw = error.code, error.read()
            if status in (429, 502, 503, 504) and attempt + 1 < attempts:
                time.sleep(2 * (attempt + 1))
                continue
            break
        try:
            return status, (json.loads(raw) if raw else None)
        except ValueError:
            return status, raw.decode("utf-8", "replace")


@contextlib.contextmanager
def plan(*, read_only_run: bool, bulk_run: bool) -> Iterator[None]:
    """For the run, the lifecycle's plan: all of it, or only its reads (no bulk step unless asked).

    The reads are ``validate``, ``validate query --live``, ``query`` and ``backtest``: none writes
    to
    the tenant, and none needs a deployed rule (the rule files are in the workspace).
    """
    import lifecycle

    original = lifecycle.PLAN
    Plan = lifecycle.Plan
    if read_only_run:
        chosen: tuple[Any, ...] = (
            Plan("validate"),
            Plan("validate_query_live", ("validate",), LIVE_VALIDATE),
            Plan("query", ("validate",), QUERY),
            Plan("backtest", ("validate",), BACKTEST),
            # The anchor of the target's own steps (they run after this one); a read-only session
            # has
            # neither capability, so it is reported skipped.
            Plan("drift_missing", ("validate",), (DRIFT, TAMPER_DELETE)),
        )
    elif not bulk_run:
        chosen = tuple(p for p in original if p.name != "stress_bulk")
    else:
        chosen = original
    lifecycle.PLAN = chosen  # ty: ignore[invalid-assignment]
    try:
        yield
    finally:
        lifecycle.PLAN = original  # ty: ignore[invalid-assignment]


def windowed_query(query: str, since: str = "30d") -> ExtraStep:
    """A target's own ``query`` step for a tenant that may be quiet for a day.

    The shared ``query`` step reads the last 24 hours and wants a row; a real organisation may have
    had no event that day. This one reads *since* back, wants a row, and runs ``--rule`` over the
    same
    window (the rule's query, whatever it returns: it only has to be accepted and run).
    """

    def step(run: Any) -> None:
        platform, tenant = run.session.platform, run.session.tenant
        adhoc = run.run(
            "query", "--platform", platform, "--tenant", tenant, "--since", since, query
        )
        run.expect(
            adhoc.exit_code == 0,
            "query exits 0",
            exit_code=adhoc.exit_code,
            message=adhoc.get("message"),
        )
        result = (adhoc.get("results", default=[{}]) or [{}])[0]
        run.expect(result.get("status") == "ok", "the tenant answered the query", result=result)
        run.expect(
            (result.get("row_count") or 0) >= 1,
            f"the query returned rows over {since}",
            row_count=result.get("row_count"),
        )
        by_rule = run.run(
            "query",
            "--platform",
            platform,
            "--tenant",
            tenant,
            "--since",
            since,
            "--rule",
            run.rules[0].uuid,
        )
        run.expect(
            by_rule.exit_code == 0,
            "query --rule exits 0",
            exit_code=by_rule.exit_code,
            message=by_rule.get("message"),
        )
        run.expect(
            by_rule.get("results", 0, "status") == "ok",
            "the rule's query ran",
            result=by_rule.get("results"),
        )

    return ExtraStep("real_query", step, needs=("validate",))
