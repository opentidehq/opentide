"""Google Security Operations against ``tests/cassettes/google_secops/tenant.py``.

The tenant's ``endpoint`` is the recorder's URL and the service-account key (a throwaway RSA key the
connector's own tests use; the stand-in does not verify its signature) names the stand-in's
``/token``, so no proxy is needed. A rule is a YARA-L text plus a *deployment* (``enabled``,
``alerting``, ``archived``, ``runFrequency``): the lifecycle's disable and delete act on the
deployment, which :meth:`GoogleSecOpsSession.read` reads back.

The target's own step, ``google_secops_deployment``: a rule goes ``enabled`` (status
``PRODUCTION``),
``disabled`` (``DISABLED``: the rule stays, alerting off), and with ``deletion = "archive"`` a
``REMOVED`` rule is *archived*, not deleted (the tenant keeps it, archived and disabled).
"""

from __future__ import annotations

import contextlib
import json
import re
import textwrap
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
    RECREATES_LOST,
    REPO_ROOT,
    TAMPER_DELETE,
    UNCHANGED,
    AttachContext,
    ExtraStep,
    Observed,
    RuleSpec,
    Session,
    Target,
)

from ._stand_ins import SEVERITIES, StandInSession, Tenant, indent, render_rule, start_tenant

GROUPS = {"stand-ins"}

TEST_KEY = REPO_ROOT / "crates" / "opentide-connectors" / "src" / "google_secops" / "test_key.b64"
INSTANCE = "3f0ac524-5ae1-4bfd-b86d-53afc953e7e6"


def service_account_key(token_uri: str) -> str:
    """A service-account key file whose ``token_uri`` is the stand-in's."""
    der = TEST_KEY.read_text().strip()
    pem = (
        "-----BEGIN PRIVATE KEY-----\n"
        + "\n".join(textwrap.wrap(der, 64))
        + "\n-----END PRIVATE KEY-----\n"
    )
    return json.dumps(
        {
            "type": "service_account",
            "project_id": "acme",
            "private_key_id": "kid-1",
            "private_key": pem,
            "client_email": "deploy@acme.iam.gserviceaccount.com",
            "token_uri": token_uri,
        }
    )


def events_of(text: str | None) -> str | None:
    """The ``events:`` section of a YARA-L rule text."""
    if not text:
        return None
    match = re.search(
        r"^\s*events:\s*$(.*?)^\s*(?:match|outcome|condition|options):",
        text,
        re.MULTILINE | re.DOTALL,
    )
    return match.group(1).strip() if match else None


class GoogleSecOpsSession(StandInSession):
    """A Google SecOps instance: the stand-in, read through its state."""

    platform = "google_secops"
    capabilities = StandInSession.capabilities | {
        LIVE_VALIDATE,
        BACKTEST,
        DRIFT,
        DRIFT_FIX,
        DISABLE,
        DELETE,
        PRUNE,
        UNCHANGED,
        KEEPS_IDS,
        RECREATES_LOST,
        TAMPER_DELETE,
    }
    # QUERY is absent on purpose: the shared step also runs `query --rule`, which YARA-L refuses (a
    # rule runs in the detection engine, not a search); `google_secops_query` covers both halves.
    # `:verifyRuleText`, `:udmSearch` (a GET) and the test run are reads; the token is a POST.
    read_posts = (r":verifyRuleText", r"legacyRunTestRule", r"/token")
    query_for_test = 'metadata.event_type = "USER_LOGIN"'

    def __init__(self, tenant: Tenant, key_path: str, deletion: str = "delete") -> None:
        super().__init__(tenant)
        self.key_path = key_path
        self.env = {"GOOGLE_SECOPS_CREDENTIALS": key_path, **tenant.proxy_env}
        self.platform_toml = self.toml(deletion)

    def toml(self, deletion: str) -> str:
        """The platform file, ``deletion`` being what a DELETION status does."""
        return (
            '[platform]\nenabled = true\nname = "Google SecOps stand-in"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            '[tenants.setup]\nproject = "acme-secops"\nlocation = "eu"\n'
            f'instance = "{INSTANCE}"\nendpoint = "{self.backend.url}"\n'
            f'credentials = "$GOOGLE_SECOPS_CREDENTIALS"\ndeletion = "{deletion}"\n'
        )

    # -- rules ----------------------------------------------------------------------------

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=(
                '$e.metadata.event_type = "USER_LOGIN"\n'
                f'$e.principal.hostname = "tool{index:04d}r{revision}"'
            ),
            severity=SEVERITIES[revision % len(SEVERITIES)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        block = (
            "  google_secops:\n    enabled: true\n    schema: platform::google_secops::1.0\n"
            f"    status: {rule.status}\n    run_frequency: LIVE\n"
            f"    events: |\n{indent(rule.query, 6)}\n"
            "    condition: |\n      $e\n"
        )
        return render_rule(rule, block)

    def normalise_query(self, query: str | None) -> str | None:
        if query is None:
            return None
        return (events_of(query) or query).strip()

    # -- the tenant -----------------------------------------------------------------------

    def _entries(self) -> list[dict[str, Any]]:
        return [entry for store in self.state().values() for entry in store]

    def _named(self, rule_name: str) -> list[dict[str, Any]]:
        # The display name is the rule's name as YARA-L writes it (`rule <name> {`): the connector
        # derives it from the rule's name, so find the rule by the events of its file instead when
        # the slug differs. The run prefix is in both.
        slug = re.sub(r"[^A-Za-z0-9_]", "_", rule_name).lower()
        return [e for e in self._entries() if str(e["rule"].get("displayName", "")).lower() == slug]

    def read(self, rule: RuleSpec) -> Observed:
        found = self._named(rule.name)
        if not found:
            return Observed(present=False)
        held = found[0]
        text = held["rule"].get("text")
        deployment = held["deployment"]
        severity = re.search(r'severity\s*=\s*"(\w+)"', text or "")
        return Observed(
            present=True,
            enabled=bool(deployment.get("enabled")) and not deployment.get("archived"),
            query=text,
            name=rule.name,
            severity=severity.group(1) if severity else None,
            vendor_id=str(held["rule"]["name"]).rsplit("/", 1)[-1],
            raw=found,
        )

    def count(self, prefix: str) -> int:
        slug = re.sub(r"[^A-Za-z0-9_]", "_", prefix).lower()
        return sum(
            1
            for e in self._entries()
            if str(e["rule"].get("displayName", "")).lower().startswith(slug)
        )

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        found = self._named(rule.name)
        if not found:
            raise RuntimeError(f"cannot tamper with {rule.name}: not on the tenant")
        rule_id = str(found[0]["rule"]["name"]).rsplit("/", 1)[-1]
        if mode == "delete":
            self.out_of_band(id=rule_id, delete=True)
            return
        text = str(found[0]["rule"]["text"])
        edited = re.sub(r'(\$e\.principal\.hostname = )"[^"]*"', r'\1"tampered"', text)
        self.out_of_band(id=rule_id, text=edited)

    def cleanup(self, prefix: str) -> None:
        slug = re.sub(r"[^A-Za-z0-9_]", "_", prefix).lower()
        for entry in self._entries():
            if str(entry["rule"].get("displayName", "")).lower().startswith(slug):
                self.out_of_band(id=str(entry["rule"]["name"]).rsplit("/", 1)[-1], delete=True)

    def extra_steps(self) -> list[ExtraStep]:
        return [
            ExtraStep("google_secops_deployment", deployment_states),
            ExtraStep("google_secops_query", search),
        ]


def search(run: Any) -> None:
    """``opentide query`` runs a UDM search; ``--rule`` of a YARA-L rule is a usage error."""
    session: GoogleSecOpsSession = run.session
    adhoc = run.run(
        "query", "--platform", session.platform, "--tenant", session.tenant, session.query_for_test
    )
    run.expect(
        adhoc.exit_code == 0,
        "query exits 0",
        exit_code=adhoc.exit_code,
        message=adhoc.get("message"),
    )
    result = (adhoc.get("results", default=[{}]) or [{}])[0]
    run.expect(
        result.get("status") == "ok", "the tenant answered the search", result=str(result)[:300]
    )
    run.expect((result.get("row_count") or 0) >= 1, "the search returned events")
    refused = run.run(
        "query",
        "--platform",
        session.platform,
        "--tenant",
        session.tenant,
        "--rule",
        run.rules[0].uuid,
    )
    run.expect(refused.exit_code == 2, "query --rule is a usage error", exit_code=refused.exit_code)
    run.expect(
        refused.get("failure", "code") == "usage_invalid_value"
        and refused.get("failure", "argument") == "--rule",
        "it names --rule",
        failure=refused.get("failure"),
    )


def deployment_states(run: Any) -> None:
    """Enabled, disabled and, with ``deletion = "archive"``, archived (kept) deployments."""
    session: GoogleSecOpsSession = run.session
    live, quiet = run.new_rules(2, 930)
    run.write_rules([live, quiet])
    run.workspace.commit("e2e: two rules for the deployment states")
    created = run.deploy("--all")
    run.expect(created.exit_code == 0, "the create exits 0", exit_code=created.exit_code)
    for rule in (live, quiet):
        held = session._named(rule.name)
        run.require(len(held) == 1, f"{rule.name} is on the tenant once", found=len(held))
        deployment = held[0]["deployment"]
        run.expect(
            deployment.get("enabled") is True and not deployment.get("archived"),
            f"{rule.name}: a PRODUCTION rule is enabled and not archived",
            deployment=deployment,
        )
    run.workspace.commit("e2e: deployment state")

    # DISABLED: the rule stays on the tenant, its deployment is turned off.
    off = quiet.with_status("DISABLED")
    run.write_rules([off])
    run.workspace.commit("e2e: disable")
    disabled = run.deploy()
    run.expect(disabled.exit_code == 0, "disable exits 0", exit_code=disabled.exit_code)
    held = session._named(quiet.name)[0]["deployment"]
    run.expect(
        held.get("enabled") is False, "the disabled rule's deployment is off", deployment=held
    )
    run.expect(not held.get("archived"), "a disabled rule is not archived", deployment=held)
    run.expect(
        session._named(live.name)[0]["deployment"].get("enabled") is True,
        "the other rule is still enabled",
    )
    run.workspace.commit("e2e: deployment state")

    # Back to PRODUCTION: enabled again.
    run.write_rules([quiet])
    run.workspace.commit("e2e: enable again")
    again = run.deploy()
    run.expect(again.exit_code == 0, "enable exits 0", exit_code=again.exit_code)
    run.expect(
        session._named(quiet.name)[0]["deployment"].get("enabled") is True,
        "the rule is enabled again",
    )
    run.workspace.commit("e2e: deployment state")

    # deletion = "archive": REMOVED archives the rule, which stays on the tenant.
    run.workspace.write(
        f".opentide/configurations/platforms/{session.platform}.toml", session.toml("archive")
    )
    gone = live.with_status("REMOVED")
    run.write_rules([gone])
    run.workspace.commit("e2e: archive instead of delete")
    archived = run.deploy("--keep-deprecated")
    run.expect(
        archived.exit_code == 0,
        "a REMOVED rule under deletion = archive exits 0",
        exit_code=archived.exit_code,
        message=archived.get("message"),
    )
    held_entries = session._named(live.name)
    run.expect(
        len(held_entries) == 1, "the archived rule stays on the tenant", found=len(held_entries)
    )
    if held_entries:
        deployment = held_entries[0]["deployment"]
        run.expect(
            deployment.get("archived") is True and deployment.get("enabled") is False,
            "it is archived and disabled",
            deployment=deployment,
        )
    run.workspace.commit("e2e: deployment state")

    # Back to deletion = "delete" for the steps after this one, and clear what this step made.
    run.workspace.write(
        f".opentide/configurations/platforms/{session.platform}.toml", session.toml("delete")
    )
    for rule in (live, quiet):
        run.workspace.remove_rule(rule)
    run.workspace.commit("e2e: drop the deployment rules")
    pruned = run.deploy("--all", "--prune")
    run.expect(pruned.exit_code == 0, "--prune exits 0", exit_code=pruned.exit_code)
    run.expect(not session.read(quiet).present, "the pruned rule is deleted")
    run.workspace.commit("e2e: deployment state")


class GoogleSecOpsStandIn(Target):
    """The Google SecOps stand-in."""

    name = "google_secops-stand-in"
    description = "Google SecOps: tests/cassettes/google_secops/tenant.py, through endpoint"

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[Session]:
        with start_tenant(context, "google_secops") as tenant:
            key = context.workdir / "gso-key.json"
            key.write_text(service_account_key(tenant.stand_in.url + "/token"), encoding="utf-8")
            yield GoogleSecOpsSession(tenant, str(key))


TARGETS = [GoogleSecOpsStandIn()]
