"""Sysdig Secure against ``tests/cassettes/sysdig/tenant.py``.

The connector takes the API's URL from the tenant's ``url``, so the stand-in is reached directly.
A Sysdig rule is *enabled* when a runtime policy holds it: a deploy joins the tenant's listed policy
(id 7) and a disable leaves it, so :meth:`SysdigSession.read` reads the policies too.

The target's own steps are the Falco macros and lists of ``platforms/sysdig.toml``: created before
the rules that name them, updated, left alone when unchanged, an append deleted when it leaves the
file, and a base retired only by ``deploy --retire-definitions``.
"""

from __future__ import annotations

import contextlib
import json
import secrets
import sys
from collections.abc import Iterator
from typing import Any

from harness import (
    COUNTS_WRITES,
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
    Observed,
    RuleSpec,
    Session,
    StandIn,
    Target,
)

POLICY_ID = 7
SEVERITIES = ["High", "Medium", "Low", "Critical"]


def _condition(index: int, revision: int) -> str:
    return f'spawned_process and container and proc.name = "tool{index:04d}-r{revision}"'


class SysdigSession(Session):
    """A Sysdig Secure tenant: the stand-in, read and changed through the platform's API."""

    platform = "sysdig"
    tenant = "lab"
    capabilities = frozenset(
        {
            DRIFT,
            DRIFT_FIX,
            DISABLE,
            DELETE,
            PRUNE,
            UNCHANGED,
            KEEPS_IDS,
            TAMPER_DELETE,
            RECREATES_LOST,
            COUNTS_WRITES,
        }
    )

    def __init__(self, stand_in: StandIn, token: str) -> None:
        self.stand_in = stand_in
        self.token = token
        self.env = {"SYSDIG_SECURE_API_TOKEN": token}
        self.base_toml = (
            '[platform]\nenabled = true\nname = "Sysdig stand-in"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nurl = "{stand_in.url}"\napi_token = "$SYSDIG_SECURE_API_TOKEN"\n'
            f"policies = [{{ id = {POLICY_ID} }}]\n"
        )
        self.platform_toml = self.base_toml

    def _headers(self) -> dict[str, str]:
        return {"Authorization": f"Bearer {self.token}"}

    def _call(self, method: str, path: str, body: Any = None) -> tuple[int, Any]:
        return self.stand_in.http(method, path, body, headers=self._headers())

    # -- rules ----------------------------------------------------------------------------

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=_condition(index, revision),
            severity=SEVERITIES[revision % len(SEVERITIES)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        condition = rule.query.replace("\\", "\\\\").replace('"', '\\"')
        return (
            f"name: {rule.name}\nmetadata:\n  uuid: {rule.uuid}\n  schema: rule::1.0\n"
            f"  version: {rule.revision + 1}\n"
            "  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n"
            f"description: Platform lifecycle rule {rule.index}.\n"
            f"response:\n  alert_severity: {rule.severity}\n"
            "configurations:\n  sysdig:\n    schema: platform::sysdig::1.0\n"
            f"    status: {rule.status}\n"
            f'    condition: "{condition}"\n    tags: [container]\n'
        )

    # -- the tenant, through the platform's API ----------------------------------------------

    def _admin(self) -> dict[str, Any]:
        status, body = self.stand_in.http("GET", "/__stand-in/rules")
        if status != 200 or not isinstance(body, dict):
            raise RuntimeError(f"stand-in listing answered {status}")
        return body

    def _policies(self) -> list[dict[str, Any]]:
        status, body = self._call("GET", "/api/v2/policies")
        if status != 200:
            raise RuntimeError(f"listing policies answered {status}: {body}")
        return list(body)

    def _held(self, name: str) -> list[dict[str, Any]]:
        status, body = self._call("GET", f"/api/secure/rules/groups?name={_quote(name)}")
        if status != 200:
            raise RuntimeError(f"rules/groups answered {status}: {body}")
        return [rule for rule in body if rule.get("name") == name and rule.get("id", 0) >= 42]

    def read(self, rule: RuleSpec) -> Observed:
        found = self._held(rule.name)
        if not found:
            return Observed(present=False)
        held = found[0]
        in_policy = any(rule.name in policy.get("ruleNames", []) for policy in self._policies())
        return Observed(
            present=True,
            enabled=in_policy,
            query=(held.get("details", {}).get("condition") or {}).get("condition"),
            name=held.get("name"),
            vendor_id=str(held.get("id")),
            raw=found,
        )

    def count(self, prefix: str) -> int:
        return sum(
            1 for rule in self._admin()["rules"] if str(rule.get("name", "")).startswith(prefix)
        )

    def _leave_policies(self, name: str) -> None:
        for policy in self._policies():
            if name in policy.get("ruleNames", []):
                names = [n for n in policy["ruleNames"] if n != name]
                status, body = self._call(
                    "PUT", f"/api/v2/policies/{policy['id']}", {**policy, "ruleNames": names}
                )
                if status != 200:
                    raise RuntimeError(f"leaving policy {policy['id']} answered {status}: {body}")

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        held = self._held(rule.name)
        if not held:
            raise RuntimeError(f"cannot tamper with {rule.name}: not on the tenant")
        current = held[0]
        if mode == "delete":
            self._leave_policies(rule.name)
            status, body = self._call("DELETE", f"/api/secure/rules/{current['id']}")
        else:
            edited = json.loads(json.dumps(current))
            edited["details"]["condition"]["condition"] = (
                'spawned_process and proc.name = "tampered"'
            )
            status, body = self._call("PUT", f"/api/secure/rules/{current['id']}", edited)
        if status not in (200, 204):
            raise RuntimeError(f"tamper ({mode}) answered {status}: {body}")

    def cleanup(self, prefix: str) -> None:
        for rule in self._admin()["rules"]:
            if str(rule.get("name", "")).startswith(prefix):
                self._leave_policies(rule["name"])
                self._call("DELETE", f"/api/secure/rules/{rule['id']}")
        self._clean_definitions(prefix)

    def _clean_definitions(self, prefix: str) -> None:
        held = self._admin()
        for kind in ("macros", "lists"):
            for entry in held[kind]:
                if str(entry.get("name", "")).startswith(prefix.replace("-", "_")):
                    self._call("DELETE", f"/api/secure/falco/{kind}/{entry['id']}")

    def definitions(self, prefix: str) -> list[dict[str, Any]]:
        """The macros and lists the run made, as the tenant holds them (the id and the content)."""
        held = self._admin()
        wanted = prefix.replace("-", "_")
        return [
            {**entry, "kind": kind[:-1]}
            for kind in ("macros", "lists")
            for entry in held[kind]
            if str(entry.get("name", "")).startswith(wanted)
        ]

    def write_count(self) -> int | None:
        status, body = self.stand_in.http("GET", "/__stand-in/stats")
        return int(body["writes"]) if status == 200 and isinstance(body, dict) else None

    def request_log(self) -> list[Any] | None:
        status, body = self.stand_in.http("GET", "/__stand-in/requests")
        return list(body["requests"]) if status == 200 and isinstance(body, dict) else None

    def notes(self) -> dict[str, Any]:
        return {"stand_in": self.stand_in.url, "policy": POLICY_ID}

    def extra_steps(self) -> list[ExtraStep]:
        return [ExtraStep("sysdig_falco_definitions", falco_definitions)]


def _quote(text: str) -> str:
    from urllib.parse import quote

    return quote(text, safe="")


# ----------------------------------------------------------------------------------------------
# Falco macros and lists
# ----------------------------------------------------------------------------------------------


def _definitions_toml(base: str, entries: str) -> str:
    return base + "\n" + entries


def falco_definitions(run: Any) -> None:
    """Falco macros and lists: create, update, unchanged, append, ``--retire-definitions``."""
    session: SysdigSession = run.session
    stem = run.prefix.replace("-", "_")
    shells, spawn = f"{stem}_shells", f"{stem}_spawn"
    base = session.base_toml

    def entries(
        *,
        items: str = '"bash", "sh"',
        condition: str = "proc.name in ({shells})",
        append: bool = True,
    ) -> str:
        text = (
            f'[[lists]]\nname = "{shells}"\ntenants = ["lab"]\nitems = [{items}]\n\n'
            f'[[macros]]\nname = "{spawn}"\ntenants = ["lab"]\n'
            f'condition = "{condition.format(shells=shells)}"\n'
        )
        if append:
            text += f'\n[[macros]]\nname = "{spawn}"\ntenants = ["lab"]\n'
            text += 'append = true\ncondition = "and container"\n'
        return text

    def write(toml_text: str) -> None:
        run.workspace.write(
            f".opentide/configurations/platforms/{session.platform}.toml", toml_text
        )
        run.workspace.commit("e2e: falco definitions")

    def sysdig_rows(command: Any) -> dict[str, dict[str, Any]]:
        rows = command.get("results", default=[]) or command.get("changes", default=[]) or []
        return {row["id"]: row for row in rows if "/" in str(row.get("id", ""))}

    # A rule that names the macro, so the macro is created before the rule and cannot be deleted.
    (rule,) = run.new_rules(1, 910)
    named = dataclasses_replace(rule, query=f"spawned_process and {spawn}")
    run.write_rules([named])
    write(_definitions_toml(base, entries()))

    # 1. the dry run shows one row per entry, then a full run creates them.
    dry = run.deploy("--all", "--dry-run")
    run.expect(
        dry.exit_code == 0,
        "the dry run with definitions exits 0",
        exit_code=dry.exit_code,
        message=dry.get("message"),
    )
    rows = sysdig_rows(dry)
    run.expect(
        set(rows) >= {f"list/{shells}", f"macro/{spawn}", f"macro/{spawn}/append"},
        "one row per entry",
        rows=sorted(rows),
    )
    run.expect(
        all(row.get("action") == "create" for row in rows.values()),
        "each is a create",
        rows={k: v.get("action") for k, v in rows.items()},
    )
    run.expect(not session.definitions(run.prefix), "the dry run created nothing on the tenant")
    done = run.deploy("--all")
    run.expect(
        done.exit_code == 0,
        "the deploy with definitions exits 0",
        exit_code=done.exit_code,
        message=done.get("message"),
    )
    held = {
        (d["kind"], d["name"], bool(d.get("append"))): d for d in session.definitions(run.prefix)
    }
    run.expect(
        set(held) == {("list", shells, False), ("macro", spawn, False), ("macro", spawn, True)},
        "the tenant holds the list, the macro and its append",
        held=sorted(map(str, held)),
    )
    state_path = f".opentide/states/sysdig-falco/{session.tenant}.json"
    state_file = run.workspace.root / state_path
    run.expect(state_file.is_file(), "the tenant's Falco state file is written", path=state_path)
    if state_file.is_file():
        recorded = {
            (e["kind"], e["name"], e["append"]): str(e["id"])
            for e in json.loads(state_file.read_text())["entries"]
        }
        ids = {k: str(v["id"]) for k, v in held.items()}
        run.expect(recorded == ids, "it records each entry's id", recorded=recorded, tenant=ids)
    run.expect(session.read(named).present, "the rule that names the macro is deployed")
    run.workspace.commit("e2e: deployment state")

    # 2. a second run sends nothing for entries that did not change.
    writes = session.write_count()
    again = run.deploy("--all")
    unchanged = {k: v.get("action") for k, v in sysdig_rows(again).items()}
    run.expect(again.exit_code == 0, "a redeploy exits 0", exit_code=again.exit_code)
    run.expect(
        all(a == "unchanged" for a in unchanged.values()) and unchanged,
        "unchanged entries are reported unchanged",
        rows=unchanged,
    )
    run.expect(
        session.write_count() == writes,
        "a redeploy sends no write",
        before=writes,
        after=session.write_count(),
    )

    # 3. a changed list is updated in place (the same id, the next version).
    before = dict(held)
    write(_definitions_toml(base, entries(items='"bash", "sh", "zsh"')))
    updated = run.deploy("--all")
    run.expect(
        updated.exit_code == 0,
        "an update exits 0",
        exit_code=updated.exit_code,
        message=updated.get("message"),
    )
    after = {
        (d["kind"], d["name"], bool(d.get("append"))): d for d in session.definitions(run.prefix)
    }
    list_key = ("list", shells, False)
    run.expect(after[list_key]["id"] == before[list_key]["id"], "the list keeps its id")
    run.expect(
        after[list_key]["items"]["items"] == ["bash", "sh", "zsh"],
        "and holds the new items",
        items=after[list_key].get("items"),
    )
    run.expect(after[list_key]["version"] == before[list_key]["version"] + 1, "at the next version")
    run.workspace.commit("e2e: deployment state")
    run.expect_in_sync(run.drift(), "with definitions")

    # 4. the append leaves the file: it is deleted; the base stays.
    write(_definitions_toml(base, entries(append=False)))
    removed = run.deploy("--all")
    run.expect(
        removed.exit_code == 0,
        "removing an append exits 0",
        exit_code=removed.exit_code,
        message=removed.get("message"),
    )
    kinds = {(d["kind"], d["name"], bool(d.get("append"))) for d in session.definitions(run.prefix)}
    run.expect(
        ("macro", spawn, True) not in kinds,
        "the append is deleted on the tenant",
        kinds=sorted(map(str, kinds)),
    )
    run.expect(("macro", spawn, False) in kinds, "its base stays")
    run.workspace.commit("e2e: deployment state")

    # 5. the macro and the list leave the file: without --retire-definitions they are only reported.
    write(base)
    named_free = dataclasses_replace(named, query="spawned_process and container")
    run.write_rules([named_free])
    run.workspace.commit("e2e: the rule stops naming the macro")
    plain = run.deploy("--all")
    run.expect(
        plain.exit_code == 0,
        "a full run with bases left exits 0",
        exit_code=plain.exit_code,
        message=plain.get("message"),
    )
    still = {(d["kind"], d["name"]) for d in session.definitions(run.prefix)}
    run.expect(
        {("list", shells), ("macro", spawn)} <= still,
        "without --retire-definitions the bases stay on the tenant",
        still=sorted(still),
    )
    retirable = [
        r for r in (plain.get("changes", default=[]) or []) if r.get("action") == "retirable"
    ]
    run.expect(len(retirable) == 2, "both are reported retirable", rows=retirable)
    run.workspace.commit("e2e: deployment state")

    # 6. --retire-definitions deletes a base only after the checks hold (a committed snapshot).
    refused = run.deploy("--all", "--retire-definitions")
    codes = json.dumps(refused.json)
    run.expect(
        "sysdig_falco_unverified" in codes or refused.exit_code != 0,
        "no snapshot: the bases are not retired",
        exit_code=refused.exit_code,
    )
    run.expect(len(session.definitions(run.prefix)) == 2, "so both are still on the tenant")
    sync = run.run("sync", "sysdig", "--tenant", session.tenant)
    run.expect(
        sync.exit_code == 0,
        "sync sysdig writes the snapshot",
        exit_code=sync.exit_code,
        message=sync.get("message"),
    )
    run.workspace.commit("e2e: sysdig snapshot")
    retire = run.deploy("--all", "--retire-definitions")
    run.expect(
        retire.exit_code == 0,
        "--retire-definitions exits 0",
        exit_code=retire.exit_code,
        message=retire.get("message"),
    )
    left = session.definitions(run.prefix)
    run.expect(
        not left,
        "both bases are retired from the tenant",
        left=[(d["kind"], d["name"]) for d in left],
    )
    run.expect(not state_file.is_file(), "and the state file is gone with its last entry")
    run.workspace.commit("e2e: deployment state")
    run.expect_in_sync(run.drift(), "after retiring the definitions")


def dataclasses_replace(rule: RuleSpec, **changes: Any) -> RuleSpec:
    """``dataclasses.replace`` (a frozen spec)."""
    import dataclasses

    return dataclasses.replace(rule, **changes)


class SysdigStandIn(Target):
    """The Sysdig Secure stand-in."""

    name = "sysdig-stand-in"
    description = (
        "Sysdig Secure: tests/cassettes/sysdig/tenant.py, reached through the tenant's url"
    )

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[SysdigSession]:
        token = secrets.token_hex(16)
        with StandIn.start(
            "sysdig", {"SYSDIG_SECURE_API_TOKEN": token}, sys.executable
        ) as stand_in:
            yield SysdigSession(stand_in, token)


TARGETS = [SysdigStandIn()]
