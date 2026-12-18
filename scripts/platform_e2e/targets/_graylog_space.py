"""A workspace of its own for one Graylog step: its own repository, its own platform file and
credentials, its own deployment state, and a title prefix that is only its own.

The lifecycle's extra steps run in the main workspace, with the main rules deployed. A step that
needs another tenant file (two tenants, TLS, a reader's token, a stream that does not exist) would
have to rewrite it and put it back; a ``Space`` is a new repository instead, so nothing a step does
reaches the shared steps that come after it. Its commands go through the same recorder as the
step's own (``run.opentide.history``), so the report shows every one of them.

Only the lifecycle's public surface is used: ``run.expect``, ``run.note``, ``run.prefix``,
``run.session``, ``run.workspace.root`` and ``run.opentide`` (its ``binary`` and ``history``).
"""

from __future__ import annotations

import contextlib
import dataclasses
import json
import uuid as uuid_module
from collections.abc import Iterator, Mapping
from typing import Any

import harness
from vendor import graylog

from targets import _graylog_lib as lib

#: Titles of the definitions a space makes start with the run's prefix and this letter, so that a
#: space deletes its own and never the lifecycle's (``<prefix> rule 0001``).
TITLE_MARK = "x"


def toml_for(
    session: Any,
    tenants: list[dict[str, Any]] | None = None,
    *,
    ssl: bool = False,
    url: str | None = None,
) -> str:
    """The platform file of a space: the tenants (default one, ``lab``, on ``sysmon``) of the
    container, with the container's stream and notification ids as aliases."""
    ex = session.exports
    ids = {
        "sysmon": ex["E2E_GRAYLOG_STREAM_ID"],
        "network": ex["E2E_GRAYLOG_STREAM2_ID"],
        "quiet": ex["E2E_GRAYLOG_STREAM_QUIET_ID"],
    }
    notifications = {
        "soc-slack": ex["E2E_GRAYLOG_NOTIFICATION_ID"],
        "pager": ex["E2E_GRAYLOG_NOTIFICATION2_ID"],
    }
    base = {
        "streams": ["sysmon"],
        "tags": ["managed-by-opentide"],
        "stream_ids": ids,
        "notification_ids": notifications,
    }
    full = [{**base, **tenant} for tenant in (tenants or [{"name": "lab"}])]
    return lib.platform_toml(url=url or ex["E2E_GRAYLOG_URL"], tenants=full, ssl=ssl)


@dataclasses.dataclass
class Rule:
    """A rule file a space holds."""

    uuid: str
    title: str
    block: dict[str, Any]
    description: str = "An end-to-end rule."
    techniques: list[str] | None = None
    severity: str | None = "High"
    status: str = "PRODUCTION"

    def yaml(self) -> str:
        """The rule file."""
        return lib.rule_yaml(
            self.uuid,
            self.title,
            self.block,
            description=self.description,
            techniques=self.techniques,
            severity=self.severity,
            status=self.status,
        )

    def with_status(self, status: str) -> Rule:
        """The same rule at another status."""
        return dataclasses.replace(self, status=status)


class Space:
    """A repository, a platform file and an environment for opentide."""

    def __init__(
        self,
        run: Any,
        label: str,
        toml: str | None = None,
        env: Mapping[str, str] | None = None,
    ) -> None:
        self.run = run
        self.session = run.session
        self.label = label
        root = run.workspace.root.parent / f"gl-{label}-{uuid_module.uuid4().hex[:6]}"
        self.workspace = harness.Workspace(root, "graylog")
        self.toml = toml if toml is not None else toml_for(self.session)
        self.workspace.write(".opentide/configurations/platforms/graylog.toml", self.toml)
        self.env = {**self.session.env, **(env or {})}
        self.opentide = harness.Opentide(
            run.opentide.binary, self.workspace, self.env, root.parent / f"home-{root.name}"
        )
        # One record for the step: the commands of a space are the step's commands.
        self.opentide.history = run.opentide.history
        self.rules: list[Rule] = []
        self.workspace.commit("e2e: the tenant")

    # -- the title prefix ---------------------------------------------------------------------

    @property
    def title_prefix(self) -> str:
        """What the titles of this run's step definitions start with."""
        return f"{self.run.prefix}{TITLE_MARK}"

    @property
    def own_prefix(self) -> str:
        """What the titles of this space's definitions start with."""
        return f"{self.title_prefix} {self.label}"

    def rule(self, key: str, block: Mapping[str, Any], **fields: Any) -> Rule:
        """A new rule (not yet written). The title is ``<prefix>x <label> <key>`` unless the block
        names one (it must start with ``title_prefix``)."""
        title = block.get("name") or f"{self.title_prefix} {self.label} {key}"
        if not str(title).startswith(self.title_prefix):
            raise ValueError(f"title {title!r} does not start with {self.title_prefix!r}")
        made = Rule(str(uuid_module.uuid4()), str(title), dict(block), **fields)
        return made

    # -- files --------------------------------------------------------------------------------

    def write(self, *rules: Rule) -> None:
        """Write (or rewrite) the files of *rules* and remember them for the cleanup."""
        for rule in rules:
            self.workspace.write(f"objects/rules/{rule.uuid}.yaml", rule.yaml())
            if all(held.uuid != rule.uuid for held in self.rules):
                self.rules.append(rule)

    def commit(self, message: str = "e2e: rules") -> None:
        """Commit everything: ``deploy`` without ``--all`` reads the last commit's files."""
        self.workspace.commit(message)

    def put(self, *rules: Rule, message: str = "e2e: rules") -> None:
        """``write`` and ``commit``."""
        self.write(*rules)
        self.commit(message)

    def remove(self, rule: Rule) -> None:
        """Delete the rule's file (not the definition)."""
        (self.workspace.root / "objects" / "rules" / f"{rule.uuid}.yaml").unlink()

    # -- the binary ---------------------------------------------------------------------------

    def cmd(self, *args: str, timeout: float | None = None) -> harness.Command:
        """``opentide --json <args>`` in this space; it must print one JSON document."""
        command = self.opentide.run(*args, timeout=timeout)
        label = " ".join(args[:2])
        self.run.expect(not command.timed_out, f"`{label}` timed out")
        self.run.expect(
            command.json is not None or command.timed_out,
            f"`{label}` printed no JSON document on stdout (--json purity)",
            exit_code=command.exit_code,
        )
        return command

    def deploy(self, *args: str, strategy: str = "RELEASE") -> harness.Command:
        """``deploy --strategy <strategy> --platform graylog <args>``."""
        return self.cmd("deploy", "--strategy", strategy, "--platform", "graylog", *args)

    def drift(self, *args: str) -> harness.Command:
        """``drift --platform graylog <args>``."""
        return self.cmd("drift", "--platform", "graylog", *args)

    def fix(self, *args: str) -> harness.Command:
        """``drift fix --platform graylog --to tenant --yes <args>``."""
        return self.cmd("drift", "fix", "--platform", "graylog", "--to", "tenant", "--yes", *args)

    # -- what deploy and the tenant say -------------------------------------------------------

    def row(self, command: harness.Command, rule: Rule) -> dict[str, Any]:
        """The result row of *rule* in a deploy document."""
        for row in command.get("results", default=[]) or []:
            if row.get("id") == rule.uuid:
                return dict(row)
        return {}

    def entity(
        self, dry: harness.Command, rule: Rule, tenant: str = "lab"
    ) -> dict[str, Any] | None:
        """The definition the dry run shows for *rule* on *tenant*, or None."""
        for entry in dry.get("payloads", "graylog", default=[]) or []:
            if entry.get("uuid") != rule.uuid:
                continue
            body = ((entry.get("bodies") or {}).get(tenant) or entry.get("api_request") or {}).get(
                "body"
            )
            if isinstance(body, dict):
                return dict(body.get("entity") or body)
        return None

    def bound(self, rule: Rule, tenant: str = "lab") -> str | None:
        """The definition id deployment state records for *rule* on *tenant*."""
        return self.workspace.bound_id(rule.uuid, tenant)

    def held(self, rule: Rule, tenant: str = "lab") -> dict[str, Any] | None:
        """The definition Graylog holds for *rule*: read by the recorded id, else by title."""
        recorded = self.bound(rule, tenant)
        if recorded:
            found = graylog.get_rule(self.session.exports, recorded)
        else:
            found = graylog.get_rule(self.session.exports, "title", title=rule.title)
        return None if found is None else dict(found)

    def by_title(self, rule: Rule) -> dict[str, Any] | None:
        """The definition Graylog holds under the rule's title (the independent read)."""
        found = graylog.get_rule(self.session.exports, "title", title=rule.title)
        return None if found is None else dict(found)

    def titled(self, prefix: str | None = None) -> int:
        """How many definitions Graylog holds titled with *prefix* (default: the space's)."""
        return len(graylog.list_rules(self.session.exports, prefix or self.own_prefix))

    # -- the end ------------------------------------------------------------------------------

    def close(self) -> None:
        """Delete every definition of the space's titles (by title: the state may be lost)."""
        with contextlib.suppress(Exception):
            graylog.delete_all(self.session.exports, self.own_prefix)


@contextlib.contextmanager
def space(
    run: Any,
    label: str,
    toml: str | None = None,
    env: Mapping[str, str] | None = None,
) -> Iterator[Space]:
    """A :class:`Space` whose definitions are deleted on exit, whatever happened."""
    made = Space(run, label, toml, env)
    try:
        yield made
    finally:
        made.close()


def dump(value: Any, limit: int = 600) -> str:
    """*value* as short JSON, for a failure message."""
    text = json.dumps(value, default=str, sort_keys=True)
    return text if len(text) <= limit else text[:limit] + "..."
