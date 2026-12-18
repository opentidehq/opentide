"""The Graylog steps of the platform end-to-end tier, part three: the server and its transport.

TLS (a TLS-terminating proxy in front of the container, ``_graylog_tls``) and a restart of the
Graylog container in the middle of the run. Each step runs in a ``Space`` (``_graylog_space``).
"""

from __future__ import annotations

import subprocess
import time
import uuid as uuid_module
from collections.abc import Callable
from pathlib import Path
from typing import Any

from harness import ExtraStep
from vendor import _http, graylog

from targets import _graylog_tls as tls
from targets._graylog_space import space, toml_for
from targets._graylog_steps import deploy_and_compare, expect_in_sync, server_version, warned


def trust(ca: Path) -> dict[str, str]:
    """The environment that makes a process trust *ca*: opentide reads ``SSL_CERT_FILE``,
    ``REQUESTS_CA_BUNDLE`` and ``CURL_CA_BUNDLE`` (there is no per-tenant CA setting)."""
    return {name: str(ca) for name in ("SSL_CERT_FILE", "REQUESTS_CA_BUNDLE", "CURL_CA_BUNDLE")}


def tls_tenant(run: Any) -> None:
    """Graylog behind HTTPS (a proxy with a certificate of a throwaway CA). ``ssl = false`` deploys
    without checking it. ``ssl = true`` with the CA named in ``SSL_CERT_FILE`` (and the two other
    bundle variables) deploys, reads drift, validates live and queries; ``ssl = true`` without it,
    with another CA's bundle, or against a certificate for another name fails
    ``graylog_tenant_unreachable`` and writes nothing."""
    version = server_version(run)
    pki = tls.make_pki(run.workspace.root.parent / f"pki-{uuid_module.uuid4().hex[:6]}")
    with tls.tls_proxy(run.session.exports["E2E_GRAYLOG_URL"], pki.cert, pki.key) as url:
        run.expect(url.startswith("https://"), "the tenant is served over HTTPS", url=url)
        # ssl = false: the certificate is not checked
        with space(run, "tls off", toml_for(run.session, ssl=False, url=url)) as sp:
            rule = sp.rule("a", {"query": "EventID:1"})
            found = deploy_and_compare(run, sp, [rule], version, what="ssl = false over HTTPS")
            run.expect(rule.uuid in found, "deployed through the proxy")
            expect_in_sync(run, sp, version, [rule], "ssl = false")
        # ssl = true with the CA
        secure = toml_for(run.session, ssl=True, url=url)
        with space(run, "tls ca", secure, trust(pki.ca)) as sp:
            rule = sp.rule("a", {"query": "EventID:1"})
            found = deploy_and_compare(run, sp, [rule], version, what="ssl = true with the CA")
            run.expect(rule.uuid in found, "deployed with the CA")
            expect_in_sync(run, sp, version, [rule], "ssl = true")
            live = sp.cmd("validate", "query", "--live", "--platform", "graylog")
            run.expect(live.exit_code == 0, "validate --live over verified TLS")
            asked = sp.cmd("query", "--platform", "graylog", "EventID:1", "--since", "10d")
            run.expect(
                asked.exit_code == 0, "query over verified TLS", message=asked.get("message")
            )
        # ssl = true and a certificate nobody trusts
        cases: list[tuple[str, dict[str, str], str | None]] = [
            ("no CA of ours", {}, None),
            ("another CA", trust(pki.other_ca), None),
            ("the right CA, a certificate for another name", trust(pki.ca), "wrong"),
        ]
        for key, env, cert in cases:
            if cert is None:
                case_url, serve = url, None
            else:
                serve = tls.tls_proxy(
                    run.session.exports["E2E_GRAYLOG_URL"], pki.wrong_cert, pki.wrong_key
                )
                case_url = serve.__enter__()
            try:
                with space(
                    run, f"tls {key}", toml_for(run.session, ssl=True, url=case_url), env
                ) as sp:
                    rule = sp.rule("a", {"query": "EventID:1"})
                    sp.put(rule)
                    command = sp.deploy()
                    run.expect(
                        command.exit_code == 1,
                        f"{key}: deploy fails",
                        exit_code=command.exit_code,
                        message=command.get("message"),
                    )
                    run.expect(
                        warned(command, "graylog_tenant_unreachable"),
                        f"{key}: graylog_tenant_unreachable",
                        stderr=command.stderr[:300],
                    )
                    run.expect(sp.titled() == 0, f"{key}: nothing is written")
                    run.expect(sp.bound(rule) is None, f"{key}: nothing is bound")
                    asked = sp.cmd("query", "--platform", "graylog", "EventID:1", "--since", "1h")
                    run.expect(asked.exit_code == 1, f"{key}: query fails too")
            finally:
                if serve is not None:
                    serve.__exit__(None, None, None)


def alive(env: dict[str, str]) -> bool:
    """Whether Graylog answers its load balancer status and the token works."""
    try:
        _http.call("GET", env["E2E_GRAYLOG_URL"] + "/api/system/lbstatus", headers={}, ok=(503,))
        graylog.version(env)
    except Exception:
        return False
    return True


def restart(run: Any) -> None:
    """The Graylog container restarts in the middle of the run. A command that comes while it is
    down fails cleanly (``graylog_tenant_unreachable``, exit 1, nothing written, no state); once
    it answers again the same repository deploys, and the definitions made before are still there
    and in sync. Skipped when the run did not start the container itself."""
    name = run.session.exports.get("E2E_GRAYLOG_CONTAINER", "")
    if not name:
        run.note(skipped="E2E_GRAYLOG_CONTAINER is not exported: the container is not ours")
        return
    version = server_version(run)
    ex = run.session.exports
    with space(run, "restart") as sp:
        before = sp.rule("before", {"query": "EventID:1"})
        found = deploy_and_compare(run, sp, [before], version, what="before the restart")
        run.expect(before.uuid in found, "deployed before the restart")
        stopped = subprocess.run(
            ["docker", "stop", "-t", "30", name], capture_output=True, text=True, check=False
        )
        run.expect(stopped.returncode == 0, "the container stops", stderr=stopped.stderr[:200])
        try:
            during = sp.rule("during", {"query": "EventID:2"})
            sp.put(during)
            command = sp.deploy()
            run.expect(
                command.exit_code == 1,
                "a deploy while it is down fails",
                exit_code=command.exit_code,
            )
            run.expect(
                warned(command, "graylog_tenant_unreachable"),
                "graylog_tenant_unreachable",
                stderr=command.stderr[:300],
            )
            run.expect(sp.bound(during) is None, "no state is written")
            drift = sp.drift()
            run.expect(
                drift.exit_code != 0, "drift does not call it in sync", exit_code=drift.exit_code
            )
            asked = sp.cmd("query", "--platform", "graylog", "EventID:1", "--since", "1h")
            run.expect(asked.exit_code == 1, "query fails", exit_code=asked.exit_code)
        finally:
            started = subprocess.run(
                ["docker", "start", name], capture_output=True, text=True, check=False
            )
            run.expect(started.returncode == 0, "the container starts", stderr=started.stderr[:200])
        deadline = time.monotonic() + 240
        while time.monotonic() < deadline and not alive(ex):
            time.sleep(3)
        run.expect(alive(ex), "Graylog answers again within four minutes")
        held = sp.by_title(before)
        run.expect(held is not None, "the definition made before survived the restart")
        expect_in_sync(run, sp, version, [before], "after the restart")
        command = sp.deploy()
        run.expect(
            command.exit_code == 0,
            "the same repository deploys after the restart",
            message=command.get("message"),
        )
        run.expect(sp.by_title(during) is not None, "the rule that failed is created")
        expect_in_sync(run, sp, version, [before, during], "after the redeploy")


def extra_steps() -> list[Any]:
    """The extra steps of this module, in the order they run (the restart last)."""
    table: list[tuple[str, Callable[[Any], None]]] = [
        ("graylog_tls", tls_tenant),
        ("graylog_restart", restart),
    ]
    return [ExtraStep(name, body) for name, body in table]
