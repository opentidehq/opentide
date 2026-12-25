"""The Splunk steps about the instance rather than the rules: credentials and roles, TLS, a restart
of splunkd, more saved searches than a page, and Enterprise Security's settings on a plain Splunk.

Every step works in a :class:`_splunk_sandbox.Sandbox` and cleans up after itself; the TLS step
changes the container's server certificate (``docker`` and ``openssl`` on the machine) and puts the
product's default one back.
"""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path
from typing import Any

from vendor import splunk

from targets import _splunk_sandbox as sb
from targets._splunk_steps import ACTION_SETUP, _env, _quiet, toml

SCHEDULED = {"schedule": {"cron": "*/5 * * * *"}, "timerange": {"lookback": "5m"}}
QUERY = "index=e2e EventCode=4688"


def _scheduled(name: str, query: str = QUERY, **block: Any) -> sb.Rule:
    return sb.make_rule(name, {"query": query, "scheduling": SCHEDULED, **block})


def _down(env: dict[str, str]) -> bool:
    """Whether splunkd answers nothing now."""
    try:
        splunk.rest(env, "GET", "/services/server/info")
    except Exception:
        return True
    return False


# --------------------------------------------------------------------------------------------
# credentials and roles
# --------------------------------------------------------------------------------------------


def step_auth(lc: Any) -> None:
    """Credentials: a token with Splunk's `Splunk ` prefix works; a refused token (HTTP 401)
    fails each command cleanly (deploy writes nothing, drift is `not_reached`, backtest is
    `unreachable` for `credentials`, `doctor` says `authentication_failed`); an unset variable is
    `credential_unset`; a tenant with no token, or with a user name and password only, fails
    (the connector takes a token only); a role that can search but not write (`e2e_searcher`)
    validates, queries, backtests and reads drift, and its deploys, fixes and deletions are
    refused (HTTP 403 in the failure) with nothing changed."""
    env = _env(lc)
    token = env["E2E_SPLUNK_TOKEN"]
    read_only = env.get("E2E_SPLUNK_TOKEN_RO")
    rule = _scheduled(f"{lc.prefix} auth one")
    with sb.sandbox(lc, toml(lc)) as box:
        box.add(rule)
        box.commit()
        base = ("--platform", "splunk")
        # -- the `Splunk ` prefix
        box.set_env(E2E_SPLUNK_TOKEN=f"Splunk {token}")
        ok = box.run("validate", "query", "--live", *base)
        lc.expect(
            ok.exit_code == 0,
            "auth: a token written with its `Splunk ` prefix is accepted",
            exit_code=ok.exit_code,
            message=_quiet(ok),
        )
        # -- a refused token
        box.set_env(E2E_SPLUNK_TOKEN="not-a-token")
        deploy = box.deploy("--all")
        row = (deploy.get("results", default=[]) or [{}])[0]
        lc.expect(
            deploy.exit_code == 1 and "HTTP 401" in str(deploy.get("message")),
            "auth: a refused token fails the deploy (exit 1) and says HTTP 401",
            exit_code=deploy.exit_code,
            message=_quiet(deploy),
        )
        lc.expect(
            row.get("status") == "not_attempted",
            "auth: the rule was not attempted",
            status=row.get("status"),
        )
        lc.expect(
            not splunk.list_rules(env, rule.name), "auth: nothing was written for the refused token"
        )
        drift = box.drift()
        item = sb.finding(drift, rule.uuid)
        lc.expect(
            drift.exit_code == 1
            and item.get("state") == "not_reached"
            and "401" in str(item.get("reason")),
            "auth: drift cannot reach the tenant and says the credentials were refused",
            state=item.get("state"),
            reason=item.get("reason"),
        )
        query = box.run("query", *base, "index=e2e | head 1")
        lc.expect(
            query.exit_code == 1
            and "401" in str(query.get("results", 0, "detail")) + _quiet(query),
            "auth: query fails with HTTP 401",
            message=_quiet(query),
        )
        backtest = box.run(
            "backtest",
            *base,
            "--uuid",
            rule.uuid,
            "--from",
            "2026-01-01",
            "--to",
            "2026-01-02",
            "--no-base",
        )
        lc.expect(
            backtest.get("results", 0, "status") == "unreachable"
            and backtest.get("results", 0, "cause") == "credentials",
            "auth: backtest is unreachable for credentials",
            status=backtest.get("results", 0, "status"),
            cause=backtest.get("results", 0, "cause"),
        )
        doctor = box.run("doctor", "--live")
        checks = [
            c for c in doctor.get("checks", default=[]) or [] if c.get("code") == "connectivity"
        ]
        lc.expect(
            bool(checks)
            and checks[0].get("status") == "fail"
            and "authentication_failed" in checks[0].get("message", ""),
            "auth: doctor --live reports authentication_failed",
            checks=checks,
        )
        # -- an unset variable
        box.set_env(E2E_SPLUNK_TOKEN=None)
        unset = box.run("validate", "query", "--live", *base)
        lc.expect(
            unset.get("failure", "code") == "credential_unset"
            and "E2E_SPLUNK_TOKEN" in str(unset.get("message")),
            "auth: an unset token variable is credential_unset and named",
            failure=unset.get("failure"),
        )
        deploy = box.deploy("--all")
        lc.expect(
            deploy.exit_code == 1 and "unset" in str(deploy.get("message")),
            "auth: deploy with the variable unset fails and says so",
            message=_quiet(deploy),
        )
        drift = box.drift()
        lc.expect(
            drift.exit_code == 1 and sb.finding(drift, rule.uuid).get("state") == "not_reached",
            "auth: drift with the variable unset is not_reached",
        )
        # -- no token at all, and a user name and password only
        for label, extra, says in (
            ("no token", {}, "token"),
            # The connector takes a token only: these keys stop the run (#5194).
            (
                "user and password",
                {"username": '"admin"', "password": '"x"'},
                "setup.username: unknown key",
            ),
        ):
            box.set_toml(toml(lc, sb.tenant_block(env, "lab", token=None, extra=extra)))
            failed = box.run("validate", "query", "--live", *base)
            lc.expect(
                failed.exit_code == 1 and says in str(failed.get("message")),
                f"auth: a tenant with {label} fails and says {says!r} (token-only connector)",
                message=_quiet(failed),
            )
            written = box.deploy("--all")
            lc.expect(
                written.exit_code == 1 and not splunk.list_rules(env, rule.name),
                f"auth: a deploy to a tenant with {label} writes nothing",
                message=_quiet(written),
            )
        box.set_toml(toml(lc))
        if not read_only:
            lc.note(read_only="no E2E_SPLUNK_TOKEN_RO: the role checks were skipped")
            return
        # -- a role that cannot write
        box.set_env(E2E_SPLUNK_TOKEN=token)
        lc.expect(box.deploy("--all").exit_code == 0, "auth: the admin token deploys the rule")
        held_before = (splunk.saved(env, rule.name) or {}).get("raw", {}).get("content", {})
        box.set_env(E2E_SPLUNK_TOKEN=read_only)
        lc.expect(
            box.run("validate", "query", "--live", *base).exit_code == 0,
            "auth: the searcher validates queries live",
        )
        ran = box.run("query", *base, "--since", "1h", "index=e2e | head 1")
        lc.expect(ran.exit_code == 0, "auth: the searcher runs queries", message=_quiet(ran))
        days = box.run("backtest", *base, "--uuid", rule.uuid, "--window", "1d", "--no-base")
        lc.expect(
            days.get("results", 0, "status") not in ("unreachable", "unsupported"),
            "auth: the searcher backtests",
            status=days.get("results", 0, "status"),
        )
        sync = box.drift()
        lc.expect(
            sync.exit_code == 0 and sync.get("summary", "in_sync") == 1,
            "auth: the searcher reads the saved search back: in sync",
            exit_code=sync.exit_code,
        )
        rule.block["query"] = QUERY + " | head 5"
        box.add(rule)
        rule.document["metadata"]["version"] = 2
        box.add(rule)
        box.commit("edit")
        refused = box.deploy("--all")
        row = (refused.get("results", default=[]) or [{}])[0]
        lc.expect(
            refused.exit_code == 1
            and refused.get("failure", "code") == "issues_found"
            and row.get("status") == "failed"
            and "HTTP 40" in str(row.get("error")),
            "auth: a role without write is refused (exit 1, issues_found) with the HTTP status",
            status=row.get("status"),
            error=str(row.get("error"))[:200],
            failure=refused.get("failure"),
        )
        again = (splunk.saved(env, rule.name) or {}).get("raw", {}).get("content", {})
        lc.expect(
            again.get("search") == held_before.get("search"),
            "auth: the refused update changed nothing on the tenant",
            search=again.get("search"),
        )
        splunk.set_saved(env, rule.name, {"search": QUERY + " | head 9"})
        drift = box.drift()
        lc.expect(
            drift.exit_code == 1 and sb.finding(drift, rule.uuid).get("state") == "drifted",
            "auth: the searcher sees the tampered search as drift",
        )
        fix = box.fix()
        lc.expect(
            fix.exit_code != 0 and "HTTP 40" in str(fix.json),
            "auth: the searcher's drift fix is refused (an HTTP 4xx)",
            exit_code=fix.exit_code,
            message=_quiet(fix),
        )
        now = (splunk.saved(env, rule.name) or {}).get("raw", {}).get("content", {})
        lc.expect(
            now.get("search") == QUERY + " | head 9",
            "auth: the refused fix changed nothing",
            search=now.get("search"),
        )
        rule.document["configurations"]["splunk"]["status"] = "REMOVED"
        box.add(rule)
        box.commit("delete")
        gone = box.deploy("--all", "--keep-deprecated")
        lc.expect(
            gone.exit_code == 1 and splunk.saved(env, rule.name) is not None,
            "auth: the searcher cannot delete the saved search",
            exit_code=gone.exit_code,
        )
        # -- the admin puts it right
        box.set_env(E2E_SPLUNK_TOKEN=token)
        lc.expect(
            box.deploy("--all", "--keep-deprecated").exit_code == 0
            and splunk.saved(env, rule.name) is None,
            "auth: the admin token deletes it",
        )


def _tenant_failure(run: Any) -> dict[str, Any] | None:
    """The entry of a deploy's `failures` that is a tenant's (no rule: no `id`), if any."""
    for failure in run.get("failures", default=[]) or []:
        if failure.get("tenant") and not failure.get("id"):
            return failure
    return None


def step_failure_codes(lc: Any) -> None:
    """The codes the diagnostics page documents for a tenant that refuses or cannot be reached:
    `validate query --live` fails with `authentication_failed` for a refused token (401) and for
    a role it refuses (403), naming the tenant under `tenant` (`refused_tenants` lists them when
    there are several; a refusal is not a rejected query), and with `tenant_unreachable` for a
    certificate that is not trusted. `deploy` reports each the same way (`authentication_failed`
    for a refused token, `tenant_unreachable` for an untrusted certificate, the tenant named, a
    `failures` entry with the tenant and no rule); a role without write fails the rule
    (`issues_found`), as docs/cli/deploy.md says."""
    env = _env(lc)
    read_only = env.get("E2E_SPLUNK_TOKEN_RO")
    rule = _scheduled(f"{lc.prefix} codes one")
    with sb.sandbox(lc, toml(lc), env={"E2E_SPLUNK_TOKEN": "not-a-token"}) as box:
        box.add(rule)
        box.commit()
        live = box.run("validate", "query", "--live", "--platform", "splunk")
        lc.expect(
            live.get("failure", "code") == "authentication_failed"
            and live.get("tenant") == "lab"
            and not live.get("rejected"),
            "codes: validate query --live with a refused token is authentication_failed",
            failure=live.get("failure"),
            tenant=live.get("tenant"),
            rejected=str(live.get("rejected"))[:200],
        )
        deploy = box.deploy("--all")
        lc.expect(
            deploy.exit_code == 1
            and deploy.get("failure", "code") == "authentication_failed"
            and deploy.get("tenant") == "lab"
            and _tenant_failure(deploy) is not None,
            "codes: deploy with a refused token is authentication_failed, naming the tenant",
            failure=deploy.get("failure"),
            tenant=deploy.get("tenant"),
            failures=deploy.get("failures"),
        )
        if read_only:
            box.set_env(E2E_SPLUNK_TOKEN=read_only)
            forbidden = box.deploy("--all")
            lc.expect(
                forbidden.exit_code == 1
                and forbidden.get("failure", "code") == "issues_found"
                and _tenant_failure(forbidden) is None,
                "codes: deploy by a role without write fails the rule (issues_found)",
                failure=forbidden.get("failure"),
                failures=forbidden.get("failures"),
            )
        box.set_env(E2E_SPLUNK_TOKEN=env["E2E_SPLUNK_TOKEN"])
        box.set_toml(toml(lc, sb.tenant_block(env, "lab", ssl="true")))
        tls_live = box.run("validate", "query", "--live", "--platform", "splunk")
        lc.expect(
            tls_live.get("failure", "code") == "tenant_unreachable"
            and not tls_live.get("rejected"),
            "codes: validate query --live to a tenant whose certificate is not trusted is "
            "tenant_unreachable",
            failure=tls_live.get("failure"),
            rejected=str(tls_live.get("rejected"))[:200],
        )
        tls = box.deploy("--all")
        lc.expect(
            tls.exit_code == 1
            and tls.get("failure", "code") == "tenant_unreachable"
            and tls.get("tenant") == "lab"
            and _tenant_failure(tls) is not None,
            "codes: deploy to a tenant whose certificate is not trusted is tenant_unreachable, "
            "naming the tenant",
            failure=tls.get("failure"),
            tenant=tls.get("tenant"),
            failures=tls.get("failures"),
        )


# --------------------------------------------------------------------------------------------
# TLS
# --------------------------------------------------------------------------------------------


def _run(
    *argv: str, stdin: str | None = None, timeout: float = 180
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        argv, input=stdin, capture_output=True, text=True, timeout=timeout, check=False
    )


def _certificate(container: str, folder: Path) -> Path:
    """Put a version 3 server certificate with a subject alternative name (127.0.0.1) for the
    container, signed by its own CA, in place of the default one; returns the CA file."""
    auth = "/opt/splunk/etc/auth"
    for name in ("ca.pem", "cacert.pem"):
        _run("docker", "cp", f"{container}:{auth}/{name}", str(folder / name))
    steps = [
        ["openssl", "pkey", "-in", "ca.pem", "-passin", "pass:password", "-out", "cakey.pem"],
        [
            "openssl",
            "req",
            "-newkey",
            "rsa:2048",
            "-nodes",
            "-keyout",
            "key.pem",
            "-subj",
            "/CN=localhost/O=e2e",
            "-out",
            "req.csr",
        ],
    ]
    (folder / "ext.cnf").write_text(
        "subjectAltName=DNS:localhost,IP:127.0.0.1\nbasicConstraints=CA:FALSE\n"
        "keyUsage=digitalSignature,keyEncipherment\nextendedKeyUsage=serverAuth,clientAuth\n"
    )
    steps.append(
        [
            "openssl",
            "x509",
            "-req",
            "-in",
            "req.csr",
            "-CA",
            "cacert.pem",
            "-CAkey",
            "cakey.pem",
            "-CAcreateserial",
            "-days",
            "30",
            "-sha256",
            "-extfile",
            "ext.cnf",
            "-out",
            "cert.pem",
        ]
    )
    for step in steps:
        done = subprocess.run(step, cwd=folder, capture_output=True, text=True, check=False)
        if done.returncode:
            raise RuntimeError(f"{' '.join(step[:2])}: {done.stderr[:300]}")
    (folder / "e2e-server.pem").write_text(
        "".join((folder / name).read_text() for name in ("cert.pem", "key.pem", "cacert.pem"))
    )
    _run("docker", "cp", str(folder / "e2e-server.pem"), f"{container}:{auth}/e2e-server.pem")
    _run(
        "docker",
        "exec",
        "-u",
        "root",
        container,
        "chown",
        "splunk:splunk",
        f"{auth}/e2e-server.pem",
    )
    _run("docker", "exec", "-u", "root", container, "chmod", "600", f"{auth}/e2e-server.pem")
    conf = "/opt/splunk/etc/system/local/server.conf"
    done = _run(
        "docker",
        "exec",
        "-u",
        "splunk",
        container,
        "bash",
        "-c",
        f"sed -i 's|^\\[sslConfig\\]$|[sslConfig]\\nserverCert = {auth}/e2e-server.pem|' {conf}"
        f" && grep -q e2e-server.pem {conf}",
    )
    if done.returncode:
        raise RuntimeError("could not set the server certificate: " + done.stderr[:300])
    return folder / "cacert.pem"


def _default_certificate(container: str) -> None:
    conf = "/opt/splunk/etc/system/local/server.conf"
    _run(
        "docker",
        "exec",
        "-u",
        "splunk",
        container,
        "bash",
        "-c",
        f"sed -i '/^serverCert = .*e2e-server.pem$/d' {conf}",
    )


def step_tls(lc: Any) -> None:
    """TLS: `ssl = false` accepts the product's default certificate (X.509 version 1 on 9.4) and
    ignores a CA bundle; `ssl = true` without the container's CA fails (`invalid peer
    certificate`, `tenant_unreachable` for the live check, drift `not_reached`) and writes
    nothing; with a version 3 certificate for 127.0.0.1 signed by the container's CA, `ssl = true`
    passes when the CA is given as `SSL_CERT_FILE`, `REQUESTS_CA_BUNDLE` or `CURL_CA_BUNDLE` and
    fails without it or with another CA; the default certificate is put back after."""
    env = _env(lc)
    container = env.get("E2E_SPLUNK_CONTAINER")
    if not container or not shutil.which("docker") or not shutil.which("openssl"):
        lc.note(
            tls="skipped: needs the container's name (E2E_SPLUNK_CONTAINER), docker and openssl"
        )
        return
    rule = _scheduled(f"{lc.prefix} tls one")
    base = ("--platform", "splunk")
    with sb.sandbox(lc, toml(lc)) as box:
        box.add(rule)
        box.commit()
        folder = box.dir / "certs"
        folder.mkdir()
        try:
            # the product's own certificate
            for command in (
                box.run("validate", "query", "--live", *base),
                box.run("query", *base, "--since", "1h", "index=e2e | head 1"),
                box.deploy("--all"),
                box.drift(),
            ):
                lc.expect(
                    command.exit_code == 0,
                    f"tls: ssl = false, default certificate: {' '.join(command.argv[2:4])}",
                    exit_code=command.exit_code,
                    message=_quiet(command),
                )
            lc.expect(splunk.saved(env, rule.name) is not None, "tls: the rule is on the tenant")
            box.set_env(SSL_CERT_FILE="/nonexistent/ca.pem")
            ignored = box.run("validate", "query", "--live", *base)
            lc.expect(
                ignored.exit_code == 0,
                "tls: ssl = false ignores a CA bundle (even a missing one)",
                message=_quiet(ignored),
            )
            box.set_env(SSL_CERT_FILE=None)
            box.set_toml(toml(lc, sb.tenant_block(env, "lab", ssl="true", extra=ACTION_SETUP)))
            self_signed = {}
            self_signed["validate"] = box.run("validate", "query", "--live", *base)
            self_signed["query"] = box.run("query", *base, "--since", "1h", "index=e2e | head 1")
            self_signed["drift"] = box.drift()
            for name, command in self_signed.items():
                lc.expect(
                    command.exit_code == 1,
                    f"tls: ssl = true without the CA fails: {name}",
                    exit_code=command.exit_code,
                )
            lc.expect(
                self_signed["validate"].get("failure", "code") == "tenant_unreachable"
                and "invalid peer certificate" in str(self_signed["validate"].get("message")),
                "tls: the live check says tenant_unreachable and invalid peer certificate",
                failure=self_signed["validate"].get("failure"),
            )
            lc.note(untrusted_default=str(self_signed["validate"].get("message"))[:200])
            item = sb.finding(self_signed["drift"], rule.uuid)
            lc.expect(
                item.get("state") == "not_reached",
                "tls: drift is not_reached",
                state=item.get("state"),
            )
            # a certificate for 127.0.0.1 from the container's CA
            ca = _certificate(container, folder)
            splunk.restart(env)
            for variable in ("SSL_CERT_FILE", "REQUESTS_CA_BUNDLE", "CURL_CA_BUNDLE"):
                box.set_env(SSL_CERT_FILE=None, REQUESTS_CA_BUNDLE=None, CURL_CA_BUNDLE=None)
                box.set_env(**{variable: str(ca)})
                live = box.run("validate", "query", "--live", *base)
                lc.expect(
                    live.exit_code == 0,
                    f"tls: ssl = true with the CA as {variable} passes",
                    exit_code=live.exit_code,
                    message=_quiet(live),
                )
            box.set_env(SSL_CERT_FILE=str(ca), REQUESTS_CA_BUNDLE=None, CURL_CA_BUNDLE=None)
            for command in (
                box.run("query", *base, "--since", "1h", "index=e2e | head 1"),
                box.deploy("--all"),
                box.drift(),
            ):
                lc.expect(
                    command.exit_code == 0,
                    f"tls: ssl = true with the CA: {' '.join(command.argv[2:4])}",
                    exit_code=command.exit_code,
                    message=_quiet(command),
                )
            box.set_env(SSL_CERT_FILE=None)
            without = box.run("validate", "query", "--live", *base)
            lc.expect(
                without.exit_code == 1 and without.get("failure", "code") == "tenant_unreachable",
                "tls: ssl = true without the CA fails with tenant_unreachable",
                failure=without.get("failure"),
            )
            other = folder / "other.pem"
            made = subprocess.run(
                [
                    "openssl",
                    "req",
                    "-x509",
                    "-newkey",
                    "rsa:2048",
                    "-nodes",
                    "-keyout",
                    str(folder / "other.key"),
                    "-subj",
                    "/CN=other",
                    "-days",
                    "2",
                    "-out",
                    str(other),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            if made.returncode == 0:
                box.set_env(SSL_CERT_FILE=str(other))
                wrong = box.run("validate", "query", "--live", *base)
                lc.expect(
                    wrong.exit_code == 1 and wrong.get("failure", "code") == "tenant_unreachable",
                    "tls: ssl = true with another CA fails",
                    failure=wrong.get("failure"),
                )
            box.set_toml(toml(lc))
            box.set_env(SSL_CERT_FILE=None)
            lc.expect(
                box.drift().exit_code == 0, "tls: ssl = false still passes with the new certificate"
            )
        finally:
            _default_certificate(container)
            try:
                splunk.restart(env)
            except TimeoutError:
                lc.expect(
                    False, "tls: splunkd came back after the default certificate was put back"
                )
        box.set_toml(toml(lc))
        box.set_env(SSL_CERT_FILE=None)
        back = box.drift()
        lc.expect(
            back.exit_code == 0,
            "tls: ssl = false works again on the default certificate",
            exit_code=back.exit_code,
            message=_quiet(back),
        )
        box.set_toml(toml(lc, sb.tenant_block(env, "lab", ssl="true", extra=ACTION_SETUP)))
        box.set_env(SSL_CERT_FILE=str(folder / "cacert.pem"))
        named = box.run("validate", "query", "--live", *base)
        lc.expect(
            named.exit_code == 1,
            "tls: the default certificate (no name for 127.0.0.1) fails ssl = true",
            exit_code=named.exit_code,
        )
        lc.note(default_certificate_with_ca=str(named.get("message"))[:200])


# --------------------------------------------------------------------------------------------
# a restart of splunkd
# --------------------------------------------------------------------------------------------


def step_restart(lc: Any) -> None:
    """splunkd restarted through its REST API: commands run while it is down fail cleanly (exit
    1, JSON, no hang, nothing half-written, drift `not_reached`) and the same commands work after
    it is back, a deploy of the second rule included, with nothing lost."""
    env = _env(lc)
    one = _scheduled(f"{lc.prefix} restart one")
    two = _scheduled(f"{lc.prefix} restart two", QUERY + " NewProcessName=cmd.exe")
    base = ("--platform", "splunk")
    with sb.sandbox(lc, toml(lc)) as box:
        box.add(one)
        box.commit()
        lc.expect(box.deploy("--all").exit_code == 0, "restart: the first rule deploys")
        box.add(two)
        box.commit("two")
        splunk.begin_restart(env)
        try:
            during = {}
            if lc.expect(_down(env), "restart: splunkd is down after the restart was asked"):
                during["validate"] = box.run("validate", "query", "--live", *base, timeout=240)
                during["query"] = box.run(
                    "query", *base, "--since", "1h", "index=e2e | head 1", timeout=240
                )
                during["deploy"] = box.deploy("--all", timeout=240)
                during["drift"] = box.drift(timeout=240)
            down_after = _down(env)
        finally:
            splunk.finish_restart(env)
        for name, command in during.items():
            if command is None:
                continue
            if down_after:
                lc.expect(
                    command.exit_code == 1,
                    f"restart: {name} while splunkd is down fails (exit 1)",
                    exit_code=command.exit_code,
                    message=_quiet(command),
                )
            lc.expect(
                command.json is not None and not command.timed_out,
                f"restart: {name} while splunkd is down prints its JSON and does not hang",
            )
        if down_after and "deploy" in during:
            lc.expect(
                during["deploy"].exit_code == 1 and splunk.saved(env, two.name) is None,
                "restart: the deploy during the outage wrote nothing",
                exit_code=during["deploy"].exit_code,
            )
        if down_after and "drift" in during:
            states = {sb.finding(during["drift"], r.uuid).get("state") for r in (one, two)}
            lc.expect(
                "in_sync" not in states,
                "restart: drift during the outage reports no rule in sync",
                states=sorted(str(s) for s in states),
            )
        lc.note(down_for=sorted(during), still_down_after=down_after)
        # after
        live = box.run("validate", "query", "--live", *base)
        lc.expect(live.exit_code == 0, "restart: the live check passes again", message=_quiet(live))
        ran = box.run("query", *base, "--since", "1h", "index=e2e | stats count")
        lc.expect(ran.exit_code == 0, "restart: query passes again", message=_quiet(ran))
        deployed = box.deploy("--all")
        lc.expect(
            deployed.exit_code == 0 and splunk.saved(env, two.name) is not None,
            "restart: the deploy of both rules works",
            message=_quiet(deployed),
        )
        lc.expect(box.drift().exit_code == 0, "restart: both rules are in sync")
        lc.expect(
            splunk.saved(env, one.name) is not None, "restart: the first rule survived the restart"
        )


# --------------------------------------------------------------------------------------------
# more saved searches than a page
# --------------------------------------------------------------------------------------------

PAGE_RULES = 120


def step_pagination(lc: Any) -> None:
    """More than 100 saved searches in the app (Splunk's default page is 30, a client's `count`
    100): drift reads every one back (in sync, the right findings), names a tampered first, middle
    and last, finds one deleted from a late page, and the fix restores all; DELETION then removes
    every one, so none is left."""
    env = _env(lc)
    rules = [
        sb.make_rule(
            f"{lc.prefix} page {i:03d}",
            {"query": f"{QUERY} SubjectUserName=page{i:03d}", "scheduling": SCHEDULED},
        )
        for i in range(PAGE_RULES)
    ]
    with sb.sandbox(lc, toml(lc)) as box:
        for rule in rules:
            box.add(rule)
        box.commit()
        deployed = box.deploy("--all", timeout=1200)
        lc.expect(
            deployed.exit_code == 0,
            f"pagination: {PAGE_RULES} rules deploy",
            exit_code=deployed.exit_code,
            message=_quiet(deployed),
        )
        everything = splunk.listing(env)
        mine = [r for r in everything if (r["name"] or "").startswith(lc.prefix + " page")]
        lc.expect(
            len(mine) == PAGE_RULES and len(everything) > 100,
            "pagination: the app holds more than a hundred saved searches, ours all written",
            total=len(everything),
            ours=len(mine),
        )
        _, first_page = splunk.rest(
            env, "GET", f"/servicesNS/-/{env.get('E2E_SPLUNK_APP', 'search')}/saved/searches"
        )
        lc.note(
            default_page=len(first_page.get("entry", [])),
            total=first_page.get("paging", {}).get("total"),
        )
        drift = box.drift(timeout=600)
        lc.expect(
            drift.exit_code == 0
            and drift.get("summary", "objects") == PAGE_RULES
            and drift.get("summary", "in_sync") == PAGE_RULES,
            f"pagination: drift reads all {PAGE_RULES} back, in sync",
            exit_code=drift.exit_code,
            summary=drift.get("summary"),
        )
        picks = (rules[0], rules[PAGE_RULES // 2], rules[-1])
        for rule in picks:
            splunk.set_saved(env, rule.name, {"search": f"{QUERY} | head 1"})
        late = rules[PAGE_RULES - 5]
        splunk.delete_saved(env, late.name)
        drift = box.drift()
        states = {f.get("uuid"): f.get("state") for f in drift.get("findings", default=[]) or []}
        lc.expect(
            drift.exit_code == 1
            and all(states.get(r.uuid) == "drifted" for r in picks)
            and states.get(late.uuid) == "missing"
            and drift.get("summary", "in_sync") == PAGE_RULES - 4
            and drift.get("summary", "drifted") == 3
            and drift.get("summary", "missing") == 1,
            "pagination: drift names the three tampered and the deleted one, and no other",
            states={k: v for k, v in states.items() if v != "in_sync"},
        )
        fix = box.fix(timeout=1200)
        lc.expect(
            fix.exit_code == 0,
            "pagination: the fix exits 0",
            exit_code=fix.exit_code,
            message=_quiet(fix),
        )
        lc.expect(
            box.drift().exit_code == 0 and splunk.saved(env, late.name) is not None,
            "pagination: everything is back in sync, the deleted one recreated",
        )
        for rule in rules:
            rule.document["configurations"]["splunk"]["status"] = "REMOVED"
            box.add(rule)
        box.commit("delete all")
        removed = box.deploy("--all", "--keep-deprecated", timeout=1200)
        lc.expect(
            removed.exit_code == 0,
            "pagination: DELETION of every rule exits 0",
            exit_code=removed.exit_code,
            message=_quiet(removed),
        )
        left = [r for r in splunk.listing(env) if (r["name"] or "").startswith(lc.prefix + " page")]
        lc.expect(not left, "pagination: none is left on the tenant", left=len(left))


# --------------------------------------------------------------------------------------------
# Enterprise Security's settings
# --------------------------------------------------------------------------------------------


def step_enterprise_security(lc: Any) -> None:
    """A tenant with `enterprise_security = true` (the settings only; the app is not installed on
    this Splunk, which stores any `action.*` key): the correlation search's name ends ` - Rule`,
    its notable and risk actions and ATT&CK annotation are written as planned, read back setting
    by setting, in sync, drift names a tampered notable title and the fix restores it, and an
    action the tenant does not enable is left out."""
    env = _env(lc)
    setup = {
        "enterprise_security": "true",
        "actions_enabled": '["notable", "risk", "email"]',
        "default_actions": '["notable"]',
    }
    block = {
        "query": f"{QUERY}\n| stats count by SubjectUserName, host",
        "scheduling": SCHEDULED,
        "actions": {
            "notable": {
                "event": {"title": "e2e notable $name$", "description": "e2e notable description"},
                "drilldown": {"name": "drill $host$", "search": "index=e2e host=$host$"},
                "security_domain": "Endpoint",
            },
            "risk": {
                "message": "risk of $SubjectUserName$",
                "risk_objects": [{"field": "SubjectUserName", "type": "user", "score": 40}],
                "threat_objects": [{"field": "NewProcessName", "type": "process_name"}],
            },
        },
    }
    with sb.sandbox(lc, toml(lc, sb.tenant_block(env, "lab", extra=setup))) as box:
        rule = box.add(sb.make_rule(f"{lc.prefix} es rule", block, techniques=["T1059.001"]))
        box.commit()
        plan = box.deploy("--all", "--dry-run")
        lc.expect(plan.exit_code == 0, "es: the dry run exits 0", message=_quiet(plan))
        planned = sb.planned_settings(plan, rule.uuid)
        lc.expect(
            planned.get("action.notable.param.rule_title") == "e2e notable $name$"
            and planned.get("action.notable.param.security_domain") == "endpoint"
            and "action.risk.param._risk" in planned
            and "notable" in str(planned.get("actions")),
            "es: the plan carries the notable and risk settings",
            keys=sorted(planned)[:30],
        )
        deployed = box.deploy("--all")
        lc.expect(deployed.exit_code == 0, "es: deploy exits 0", message=_quiet(deployed))
        correlation = splunk.saved(env, f"{rule.name} - Rule")
        lc.expect(
            correlation is not None and splunk.saved(env, rule.name) is None,
            "es: the correlation search is saved as ` - Rule`",
        )
        if correlation is None:
            return
        content = correlation["raw"]["content"]
        rule.name = f"{rule.name} - Rule"
        diffs = sb.settings_differences(planned, content)
        lc.expect(not diffs, "es: the tenant holds every setting the plan sent", differences=diffs)
        lc.expect(
            "T1059" in str(content.get("action.correlationsearch.annotations"))
            or "T1059" in str(content),
            "es: the ATT&CK technique is annotated",
        )
        lc.expect(box.drift().exit_code == 0, "es: in sync")
        splunk.set_saved(
            env, rule.name, {"action.notable.param.rule_title": "edited by an analyst"}
        )
        drift = box.drift()
        item = sb.finding(drift, rule.uuid)
        lc.expect(
            drift.exit_code == 1 and "action.notable.param.rule_title" in sb.difference_paths(item),
            "es: drift names the notable title",
            paths=sorted(sb.difference_paths(item)),
        )
        fixed = box.fix()
        restored = (splunk.saved(env, rule.name) or {"raw": {"content": {}}})["raw"]["content"]
        lc.expect(
            fixed.exit_code == 0
            and restored.get("action.notable.param.rule_title") == "e2e notable $name$",
            "es: the fix restores the notable title",
            exit_code=fixed.exit_code,
        )
        # a tenant that enables no notable action leaves the settings out
        box.set_toml(
            toml(
                lc,
                sb.tenant_block(
                    env,
                    "lab",
                    extra={
                        "enterprise_security": "true",
                        "actions_enabled": '["email"]',
                        "default_actions": "[]",
                    },
                ),
            )
        )
        plain = box.deploy("--all", "--dry-run")
        left = sb.planned_settings(plain, rule.uuid)
        lc.expect(
            plain.exit_code == 0 and "notable" not in str(left.get("actions")),
            "es: an action the tenant does not enable is not in the saved search's actions",
            actions=left.get("actions"),
        )
