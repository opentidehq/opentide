"""The shared core of the nightly platform lifecycle: what a target implements and what drives it.

Stdlib only (Python 3.12+), run as ``python3 -I scripts/platform_e2e/run.py``. Nothing here
knows a vendor: a *target* (``targets/``) brings a product up in a container and answers the
questions below; ``lifecycle.py`` drives the real ``opentide`` binary against it, step by step,
and reports every step.

The contract is in ``README.md``; this module holds its code:

* :class:`Target` and :class:`Session`, what a target author implements;
* :class:`RuleSpec` and :class:`Observed`, the rule the repository holds and the rule the tenant
  holds (read straight from the vendor's API, never through ``opentide``);
* :class:`Workspace` and :class:`Opentide`, the temporary repository and the runner of the binary.
"""

from __future__ import annotations

import abc
import contextlib
import dataclasses
import json
import os
import re
import subprocess
import sys
import threading
import time
import uuid as uuid_module
from collections.abc import Callable, Mapping, Sequence
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]

# --------------------------------------------------------------------------------------------
# Capabilities
# --------------------------------------------------------------------------------------------

#: ``validate query --live`` reaches the tenant (the tenant check is not ``supported: false``).
LIVE_VALIDATE = "live_validate"
#: ``opentide query`` runs on the platform.
QUERY = "query"
#: ``opentide backtest`` measures the platform's rules.
BACKTEST = "backtest"
#: ``opentide drift`` reads the platform back.
DRIFT = "drift"
#: ``opentide drift fix --to tenant`` realigns a drifted rule (needs :data:`DRIFT` and ``tamper``).
DRIFT_FIX = "drift_fix"
#: A status of ``DISABLEMENT`` disables the rule on the tenant.
DISABLE = "disable"
#: A status of ``DELETION`` deletes the rule on the tenant.
DELETE = "delete"
#: ``deploy --prune`` retires the rule whose file is gone.
PRUNE = "prune"
#: A redeploy of a rule the tenant already holds reports ``unchanged`` (read before write).
UNCHANGED = "unchanged"
#: ``deploy --prune`` finds a deleted rule file only in the run's diff (the platform keeps no
#: state: Sentinel, Elastic, Splunk), so the prune step deploys without ``--all``. Needs
#: :data:`PRUNE`.
PRUNE_BY_DIFF = "prune_by_diff"
#: The platform assigns the rule's id, kept in ``.opentide/states/deployment/<uuid>.json``.
KEEPS_IDS = "keeps_ids"
#: A rule with no recorded id is looked up on the tenant by its opentide marker before a create,
#: and the one found is adopted (docs/cli/deploy-cleanup.md, "Rules found by their marker"): a
#: deploy whose state was lost makes no second rule. Needs :data:`KEEPS_IDS`.
ADOPTS_BY_MARKER = "adopts_by_marker"
#: ``Session.tamper(rule, "delete")`` removes the rule on the tenant: drift reports ``missing``.
TAMPER_DELETE = "tamper_delete"
#: A deploy creates again a rule the tenant lost (its recorded id answers ``404``): Sysdig's
#: ``sysdig_rule_recreated``. Without it the rule fails (``sentinel_one_rule_not_found``) and the
#: id is forgotten by hand, which the ``drift_missing`` step then does.
RECREATES_LOST = "recreates_lost"
#: The tenant refuses, at deploy time, a rule whose query is ``Session.bad_query`` (a query the
#: offline engine accepts and the product rejects): the ``partial_failure`` step then proves the
#: good rules of a batch still land. Claim it only after seeing the product refuse such a rule on
#: ``deploy``; a product that stores any text (Splunk's saved searches) does not.
REJECTS_BAD_RULE = "rejects_bad_rule"

#: Capabilities a session has unless it lists them in ``Session.lacks``: the steps they gate run
#: on every platform with no more than a tenant and its credentials. A platform that truly cannot
#: do one says so, once, with its reason.
#:
#: ``doctor_live``: ``doctor --live`` has a read-only request for the platform (docs/cli/doctor.md,
#: Bitdefender has none); ``mcp``: the MCP tools run against the tenant; ``proxy``: the tenant is
#: reached through an HTTP proxy listening on the loopback (``--proxy``); ``wrong_credentials``:
#: the credentials in ``Session.credential_env`` are what the tenant authenticates; ``unreachable``:
#: ``Session.unreachable_toml`` points the tenant at a closed port; ``state_loss`` and
#: ``migrate_state``: the deployment-state steps (``deploy replay-state``,
#: ``deploy migrate-state``);
#: ``concurrency``: two ``deploy`` processes at once.
DOCTOR_LIVE = "doctor_live"
MCP = "mcp"
PROXY = "proxy"
WRONG_CREDENTIALS = "wrong_credentials"
UNREACHABLE = "unreachable"
STATE_LOSS = "state_loss"
MIGRATE_STATE = "migrate_state"
CONCURRENCY = "concurrency"

DEFAULT_CAPABILITIES = frozenset(
    {
        DOCTOR_LIVE,
        MCP,
        PROXY,
        WRONG_CREDENTIALS,
        UNREACHABLE,
        STATE_LOSS,
        MIGRATE_STATE,
        CONCURRENCY,
    }
)

ALL_CAPABILITIES = (
    frozenset(
        {
            LIVE_VALIDATE,
            QUERY,
            BACKTEST,
            DRIFT,
            DRIFT_FIX,
            DISABLE,
            DELETE,
            PRUNE,
            PRUNE_BY_DIFF,
            UNCHANGED,
            KEEPS_IDS,
            ADOPTS_BY_MARKER,
            TAMPER_DELETE,
            RECREATES_LOST,
            REJECTS_BAD_RULE,
        }
    )
    | DEFAULT_CAPABILITIES
)

#: The statuses of the default ``deployment.toml``: a status per strategy the lifecycle uses.
STATUS_RELEASE = "PRODUCTION"
STATUS_DISABLED = "DISABLED"
STATUS_REMOVED = "REMOVED"

# --------------------------------------------------------------------------------------------
# Rules
# --------------------------------------------------------------------------------------------


@dataclasses.dataclass(frozen=True)
class RuleSpec:
    """One rule the repository holds, as the lifecycle tracks it.

    ``index`` and ``revision`` make the rule reproducible: a session's ``make_rule(prefix, index,
    revision)`` derives ``query`` and ``severity`` from them, so ``revision + 1`` is "the rule
    after an update" (a different query and severity) and nothing else about it moves.
    ``name`` starts with the run's prefix, which is what ``cleanup`` finds the run's rules by.
    """

    uuid: str
    name: str
    query: str
    severity: str
    index: int
    revision: int = 0
    status: str = STATUS_RELEASE
    #: Anything a target needs to render or read the rule that the fields above do not hold.
    extra: Mapping[str, Any] = dataclasses.field(default_factory=dict)

    def with_status(self, status: str) -> RuleSpec:
        """The same rule at another status."""
        return dataclasses.replace(self, status=status)


@dataclasses.dataclass
class Observed:
    """A rule as the tenant holds it, read through the vendor's own API.

    ``present`` is the one field every read fills. The others are ``None`` when the vendor does not
    say (or the rule is absent); the lifecycle compares only what is filled.
    ``vendor_id`` is the id the tenant gave the rule, as text; ``raw`` keeps the vendor's answer
    for the report.
    """

    present: bool
    enabled: bool | None = None
    query: str | None = None
    name: str | None = None
    severity: str | None = None
    vendor_id: str | None = None
    raw: Any = None

    def brief(self) -> dict[str, Any]:
        """The fields without ``raw``, for a report."""
        return {
            "present": self.present,
            "enabled": self.enabled,
            "query": self.query,
            "name": self.name,
            "severity": self.severity,
            "vendor_id": self.vendor_id,
        }


@dataclasses.dataclass
class ExtraStep:
    """A step only one target has (Graylog's aggregation rule, Elastic's ES|QL and EQL rules).

    ``run`` receives the lifecycle (``lifecycle.Lifecycle``): it deploys, reads and records checks
    through it exactly as the shared steps do. It runs after the shared drift steps, with a
    workspace in which the main rules are deployed; it must leave nothing the cleanup cannot find
    (rules named with the run's prefix).
    """

    name: str
    run: Callable[[Any], None]
    needs: Sequence[str] = ("confirm",)
    #: The capability the step needs; the step is skipped when the session lacks it.
    capability: str | None = None


# --------------------------------------------------------------------------------------------
# The target interface
# --------------------------------------------------------------------------------------------


class Session(abc.ABC):
    """A tenant the lifecycle runs against, attached for one run.

    A target's :meth:`Target.attach` yields one. Everything here talks to the *tenant*: the
    checks on what ``opentide`` did read the tenant through :meth:`read`, which must not go
    through ``opentide`` (a bug in the command would then hide in both).

    Attributes a target sets:

    ``platform``
        The platform id of ``--platform`` and ``configurations.<platform>`` (``crowdstrike``).
    ``tenant``
        The tenant's name in :attr:`platform_toml` (default ``lab``).
    ``capabilities``
        A subset of :data:`ALL_CAPABILITIES`. A step whose capability is missing is *skipped*
        with the reason, never faked.
    ``lacks``
        Capabilities of :data:`DEFAULT_CAPABILITIES` the tenant truly cannot do (with the reason in
        a comment): everything else of that set is assumed.
    ``env``
        Environment variables ``opentide`` runs with: the credentials the toml names as
        ``$NAME`` (every variable of ``env`` is taken for a credential: :attr:`credential_env`).
    ``platform_toml``
        The text of ``.opentide/configurations/platforms/<platform>.toml``: the platform enabled,
        one tenant ``lab`` taking ``PREVIEW`` and ``RELEASE`` runs, its setup pointing at the
        tenant. It names credentials as ``$NAME``, never as values.
    ``query_for_test``
        The text ``opentide query`` is run with (``capabilities`` has :data:`QUERY`).
    """

    platform: str
    tenant: str = "lab"
    capabilities: frozenset[str] = frozenset()
    #: Default-on capabilities (:data:`DEFAULT_CAPABILITIES`) the platform cannot do.
    lacks: frozenset[str] = frozenset()
    env: Mapping[str, str] = {}
    platform_toml: str = ""
    query_for_test: str = ""
    #: A query the product's own parser refuses and the offline engine does not (an unclosed
    #: parenthesis): ``validate query --live`` rejects it, and with :data:`REJECTS_BAD_RULE`
    #: ``deploy`` does too. Empty: the steps that need it are skipped.
    bad_query: str = ""
    #: Commands the ``proxy`` step must not run through the proxy, with the reason (an issue):
    #: ``"query"`` and ``"validate"`` (``validate query --live``). A product defect with the
    #: proxy that the tier found, kept visible in the step's details, not a pass.
    proxy_skips: Mapping[str, str] = {}
    #: Extra files of the workspace, path (relative to its root) to text.
    extra_files: Mapping[str, str] = {}
    #: The ``action`` ``opentide`` reports for a rule it creates and for one it updates, in the
    #: dry run's plan (``plan_*``) and in a deploy's result rows. A platform that reads before it
    #: writes says ``create`` and ``update`` everywhere; one that writes without reading plans an
    #: ``upsert`` (Elastic, Splunk), which a result row reads as ``create`` or ``update`` only where
    #: the platform tells (docs/cli/deploy.md). Override the keys that differ.
    actions: Mapping[str, str] = {
        "plan_create": "create",
        "plan_update": "update",
        "create": "create",
        "update": "update",
    }

    # -- rules the repository holds --------------------------------------------------------

    @abc.abstractmethod
    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        """The rule number *index* of the run *prefix*, at *revision*.

        Deterministic in its arguments except for the uuid, which is drawn once per ``index`` by
        :meth:`new_uuid` (the lifecycle reuses the spec's uuid when it asks for the next
        revision: it calls :meth:`updated`). The name starts with *prefix*; the query is valid
        for the platform's offline ``queries`` check; ``severity`` is a value of the rule model's
        ``response.alert_severity``.
        """

    def updated(self, rule: RuleSpec) -> RuleSpec:
        """*rule* after an update: same uuid and name, the next revision's query and severity."""
        prefix = rule.name.rsplit(" ", 1)[0]
        change = self.make_rule(prefix, rule.index, rule.revision + 1)
        return dataclasses.replace(
            change, uuid=rule.uuid, name=rule.name, status=rule.status, extra=rule.extra
        )

    @abc.abstractmethod
    def render_rule(self, rule: RuleSpec) -> str:
        """The rule file's YAML (``rule::1.0``) for *rule*, its platform block at its status."""

    # -- the tenant, read and changed without opentide -------------------------------------

    @abc.abstractmethod
    def read(self, rule: RuleSpec) -> Observed:
        """The rule as the tenant holds it, found by name (and prefix), through the vendor's API.

        The lookup is by what the vendor lets you search on (the rule's name), not by an id
        ``opentide`` recorded: a rule ``opentide`` created twice must show. When several rules
        carry the name, the result is the first and ``raw`` lists all of them (and
        :meth:`count` reports them).
        """

    @abc.abstractmethod
    def count(self, prefix: str) -> int:
        """How many rules on the tenant have a name starting with *prefix* (duplicates counted)."""

    @abc.abstractmethod
    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        """Change the deployed *rule* on the tenant directly, as a console user would.

        ``mode="edit"`` alters its query (or another member the deploy writes) so that
        :meth:`read` shows a different query and ``opentide drift`` reports the rule ``drifted``.
        ``mode="delete"`` (:data:`TAMPER_DELETE`) removes it.
        """

    @abc.abstractmethod
    def cleanup(self, prefix: str) -> None:
        """Delete everything the run made: every rule named with *prefix* and what the target added.

        Always called, in a ``finally``, even when attaching or a step failed half way. It must be
        idempotent and tolerate what is not there.
        """

    def request_log(self) -> list[Any] | None:
        """What the tenant received lately, for a failed step's report; ``None`` if not kept."""
        return None

    # -- what the generic error-path steps change --------------------------------------------

    @property
    def credential_env(self) -> tuple[str, ...]:
        """The variables of :attr:`env` that carry a credential (default: all of them).

        The ``wrong_credentials`` step sets each to a value the tenant does not know and runs
        ``opentide`` with them. A target that keeps something else in ``env`` overrides this.
        """
        return tuple(self.env)

    def unreachable_toml(self, port: int) -> str:
        """:attr:`platform_toml` with the tenant pointed at ``127.0.0.1:<port>``, a closed port.

        The default rewrites the host and port of every ``http(s)://`` URL of the toml and any
        ``port = ...`` line; a target whose setup names its address another way overrides it.
        """
        return closed_port_toml(self.platform_toml, port)

    def proxied_toml(self, host: str) -> str:
        """:attr:`platform_toml` with the tenant's URLs under the name *host* (ports kept), which
        resolves only where the proxy is: the ``proxy`` step's tenant. Override it for a setup
        that names its address another way."""
        return renamed_host_toml(self.platform_toml, host)

    # -- the target's own steps -------------------------------------------------------------

    def extra_steps(self) -> list[ExtraStep]:
        """Steps only this target has (platform-specific extras)."""
        return []

    def notes(self) -> dict[str, Any]:
        """Facts for the report: the product's version, its URL, the container image."""
        return {}

    def normalise_query(self, query: str | None) -> str | None:
        """*query* as the tenant would hold it when it was sent as written (default: trimmed)."""
        return None if query is None else query.strip()

    # -- helpers -----------------------------------------------------------------------------

    @staticmethod
    def new_uuid(prefix: str, index: int) -> str:
        """A fresh version 4 uuid (never derived from *prefix*, so two runs never share rules)."""
        return str(uuid_module.uuid4())

    def has(self, capability: str) -> bool:
        """Whether the session has *capability*: claimed, or default-on and not in :attr:`lacks`."""
        if capability in DEFAULT_CAPABILITIES:
            return capability not in self.lacks
        return capability in self.capabilities


class Target(abc.ABC):
    """A registered kind of tenant: how to reach one and when it cannot be.

    One module of ``targets/`` defines a ``TARGETS`` list of instances. ``name`` is what
    ``run.py --target`` takes (``elastic-9.5``, ``graylog-7.2``).
    """

    #: ``--target`` name: lower case, ``-`` separated.
    name: str
    #: One line for ``--list``.
    description: str = ""
    #: Groups this target belongs to (``containers`` and the product: ``elastic``). ``run.py
    #: --target <group>`` runs every member.
    groups: tuple[str, ...] = ()
    #: Steps that fail today for a reason that is a known product defect: ``{step name: "why, and
    #: the issue's URL"}``. A listed step that fails is reported ``known_failure`` and does not fail
    #: the run; a listed step that *passes* is reported ``fixed_known_failure`` and fails the run,
    #: so that the entry is removed when the defect is fixed (like the oracles' stale exceptions).
    #: A skipped step is left alone. Names must be steps of the lifecycle or of the target's extras.
    known_failures: Mapping[str, str] = {}

    def job_entry(self) -> dict[str, str] | None:
        """The workflow matrix's row for a target that needs a job of its own, else ``None``.

        A container target's is ``{target, product, version, start_env}``, which the job's
        ``start.sh`` takes.
        """
        return None

    def prerequisites(self) -> str | None:
        """Why this target cannot run here, or ``None`` when it can.

        Checked before :meth:`attach`: Docker missing, a binary absent, a secret unset. A
        target that cannot run is reported ``skipped`` with this text and fails the run only when
        ``OPENTIDE_E2E_REQUIRED=1``.
        """
        return None

    @abc.abstractmethod
    def attach(self, context: AttachContext) -> contextlib.AbstractContextManager[Session]:
        """Bring the tenant up (or attach to one), yield its :class:`Session`, tear it down on exit.

        Must clean up what it started when the body raises, and must not leave a process behind
        (use ``context.stack``, which unwinds in reverse order).
        """


@dataclasses.dataclass
class AttachContext:
    """What :meth:`Target.attach` is given."""

    #: A directory the target may write into (logs, a CA, container data); removed after the run.
    workdir: Path
    #: The ``--rules`` count (a target may size a tenant by it).
    rules: int
    log: Callable[[str], None] = lambda message: print(message, file=sys.stderr)
    #: Unwound when the session ends, after :meth:`Session.cleanup` (``enter_context`` processes,
    #: ``callback`` hooks).
    stack: contextlib.ExitStack = dataclasses.field(default_factory=contextlib.ExitStack)


_URL = re.compile(r"(https?://)(\[[0-9a-fA-F:]+\]|[^/:\"'\s]+)(:\d+)?")
#: A setup's ``url = "host"`` with no scheme (Splunk's: the port is a key of its own).
_BARE_URL = re.compile(r"^(\s*url\s*=\s*[\"'])([^\"'/:\s]+)([\"'])", re.MULTILINE)
_PORT_LINE = re.compile(r"^(\s*port\s*=\s*)([\"']?)\d+([\"']?)\s*$", re.MULTILINE)


def closed_port_toml(toml: str, port: int) -> str:
    """*toml* with every ``http(s)://host[:port]`` and every ``port = N`` line aimed at
    ``127.0.0.1:<port>``: a tenant nothing listens on (the caller picked a closed *port*).

    A setup with a ``port`` line of its own (Splunk's) keeps its URLs host only: the port is joined
    to them by the connector.
    """
    suffix = "" if _PORT_LINE.search(toml) else f":{port}"
    changed = _URL.sub(lambda m: f"{m.group(1)}127.0.0.1{suffix}", toml)
    changed = _BARE_URL.sub(lambda m: f"{m.group(1)}127.0.0.1{m.group(3)}", changed)
    return _PORT_LINE.sub(lambda m: f"{m.group(1)}{m.group(2)}{port}{m.group(3)}", changed)


def renamed_host_toml(toml: str, host: str) -> str:
    """*toml* with the host of every ``http(s)://host[:port]`` URL replaced by *host* (ports kept):
    the tenant under a name only a proxy resolves."""
    changed = _URL.sub(lambda m: f"{m.group(1)}{host}{m.group(3) or ''}", toml)
    return _BARE_URL.sub(lambda m: f"{m.group(1)}{host}{m.group(3)}", changed)


def http_call(
    url: str,
    method: str = "GET",
    body: Any = None,
    headers: Mapping[str, str] | None = None,
    form: Mapping[str, str] | None = None,
    timeout: float = 30,
) -> tuple[int, Any]:
    """One HTTP request with ``urllib``, straight to *url* (no proxy); status and parsed JSON.

    The independent reads of a target use this (or a vendor's own client) so that they share no
    code with ``opentide``. An HTTP error status is returned, not raised.
    """
    import urllib.error
    import urllib.parse
    import urllib.request

    data: bytes | None = None
    request_headers = dict(headers or {})
    if form is not None:
        data = urllib.parse.urlencode(form).encode()
        request_headers.setdefault("Content-Type", "application/x-www-form-urlencoded")
    elif body is not None:
        data = json.dumps(body).encode()
        request_headers.setdefault("Content-Type", "application/json")
    request = urllib.request.Request(url, data=data, method=method, headers=request_headers)
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    try:
        with opener.open(request, timeout=timeout) as answer:
            status, raw = answer.status, answer.read()
    except urllib.error.HTTPError as error:
        status, raw = error.code, error.read()
    try:
        return status, (json.loads(raw) if raw.strip() else None)
    except ValueError:
        return status, raw.decode("utf-8", "replace")


# --------------------------------------------------------------------------------------------
# The workspace and the runner
# --------------------------------------------------------------------------------------------

_CI_VARIABLES = (
    "CI",
    "GITHUB_ACTIONS",
    "GITLAB_CI",
    "TF_BUILD",
    "BUILDKITE",
    "JENKINS_URL",
    "CIRCLECI",
    "OPENTIDE_ALLOW_BULK",
    "OPENTIDE_PROXY",
    "HTTPS_PROXY",
    "HTTP_PROXY",
    "ALL_PROXY",
    "https_proxy",
    "http_proxy",
    "all_proxy",
    "OPENTIDE_DEBUG",
    "OPENTIDE_PROGRESS",
)


def git(root: Path, *args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
    """``git`` in *root*, with an identity and no global configuration."""
    env = {
        **os.environ,
        "GIT_CONFIG_GLOBAL": os.devnull,
        "GIT_CONFIG_SYSTEM": os.devnull,
        "GIT_AUTHOR_NAME": "e2e",
        "GIT_AUTHOR_EMAIL": "e2e@example.invalid",
        "GIT_COMMITTER_NAME": "e2e",
        "GIT_COMMITTER_EMAIL": "e2e@example.invalid",
    }
    return subprocess.run(
        ["git", *args], cwd=root, env=env, text=True, capture_output=True, check=check
    )


class Workspace:
    """A temporary opentide repository, a git checkout, laid out as ``opentide setup`` leaves one.

    ``.opentide/configurations/platforms/<platform>.toml`` (from the session), the rules in
    ``objects/rules/``, the deployment state under ``.opentide/states/deployment/`` (written by
    ``deploy``, committed by :meth:`commit` as the production job's write-back would). ``deploy``
    without ``--all`` deploys the rule files the *last commit* changed, so the lifecycle commits
    every change before it deploys.
    """

    def __init__(self, root: Path, platform: str) -> None:
        self.root = root
        self.platform = platform
        root.mkdir(parents=True, exist_ok=True)
        git(root, "init", "-q", "-b", "main")
        (root / "objects" / "rules").mkdir(parents=True, exist_ok=True)
        (root / ".opentide" / "configurations" / "platforms").mkdir(parents=True, exist_ok=True)
        self.write(".gitignore", ".opentide/cache/\n")

    def write(self, relative: str, text: str) -> Path:
        """Write *text* (UTF-8, LF) at *relative*."""
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")
        return path

    def rule_path(self, rule: RuleSpec) -> Path:
        """Where the rule's file is."""
        return self.root / "objects" / "rules" / f"{rule.uuid}.yaml"

    def write_rule(self, rule: RuleSpec, text: str) -> None:
        """Write *rule*'s file."""
        self.write(f"objects/rules/{rule.uuid}.yaml", text)

    def remove_rule(self, rule: RuleSpec) -> None:
        """Delete *rule*'s file (the repository no longer holds the rule)."""
        self.rule_path(rule).unlink()

    def commit(self, message: str) -> str:
        """Stage everything and commit (an empty commit is allowed); the commit's id."""
        git(self.root, "add", "-A")
        git(self.root, "commit", "-q", "--allow-empty", "-m", message)
        return git(self.root, "rev-parse", "HEAD").stdout.strip()

    @property
    def state_dir(self) -> Path:
        """``.opentide/states/deployment``: the shards of the vendor ids."""
        return self.root / ".opentide" / "states" / "deployment"

    def shard_files(self) -> list[Path]:
        """The shard files now in the working tree, sorted."""
        return sorted(self.state_dir.glob("*.json")) if self.state_dir.is_dir() else []

    def drop_state(self) -> int:
        """Delete every shard (as a checkout that lost them): how many there were."""
        files = self.shard_files()
        for path in files:
            path.unlink()
        return len(files)

    def shard(self, uuid: str) -> dict[str, Any] | None:
        """The deployment state of the rule *uuid* (``deployment.state::1.0``), or ``None``."""
        path = self.root / ".opentide" / "states" / "deployment" / f"{uuid}.json"
        if not path.is_file():
            return None
        return json.loads(path.read_text(encoding="utf-8"))

    def bound_id(self, uuid: str, tenant: str) -> str | None:
        """The vendor id the shard of *uuid* records for the platform's *tenant*, as text."""
        shard = self.shard(uuid)
        if shard is None:
            return None
        binding = shard.get("platforms", {}).get(self.platform, {}).get(tenant)
        if isinstance(binding, dict):
            binding = binding.get("id")
        return None if binding is None else str(binding)


@dataclasses.dataclass
class Command:
    """One run of the binary, as recorded in the report."""

    argv: list[str]
    exit_code: int | None
    stdout: str
    stderr: str
    seconds: float
    #: The parsed ``--json`` document, ``None`` when stdout is not one JSON document.
    json: Any = None
    timed_out: bool = False

    def get(self, *path: str | int, default: Any = None) -> Any:
        """``self.json`` at *path* (keys and indexes), *default* where it is not there."""
        node = self.json
        for step in path:
            try:
                node = node[step]
            except (KeyError, IndexError, TypeError):
                return default
        return node

    def report(self, limit: int = 6000) -> dict[str, Any]:
        """The command as the report holds it: argv, exit, and stdout/stderr cut to *limit*."""

        def cut(text: str) -> str:
            return (
                text
                if len(text) <= limit
                else text[:limit] + f"... [{len(text) - limit} more bytes]"
            )

        return {
            "argv": self.argv,
            "exit_code": self.exit_code,
            "seconds": round(self.seconds, 3),
            "timed_out": self.timed_out,
            "stdout": cut(self.stdout),
            "stderr": cut(self.stderr),
        }


class Opentide:
    """Runs the ``opentide`` binary in a workspace: always ``--json``, never in CI mode.

    The binary is ``OPENTIDE_BIN``. Every run gets a private ``HOME``, a scrubbed environment (no
    CI variable, no proxy of the machine's) and the session's ``env``; stdin is closed.
    """

    def __init__(
        self,
        binary: str,
        workspace: Workspace,
        env: Mapping[str, str],
        home: Path,
        timeout: float = 900,
    ) -> None:
        self.binary = binary
        self.workspace = workspace
        self.timeout = timeout
        home.mkdir(parents=True, exist_ok=True)
        base = {k: v for k, v in os.environ.items() if k not in _CI_VARIABLES}
        self.env = {
            **base,
            "HOME": str(home),
            "XDG_CONFIG_HOME": str(home / ".config"),
            "XDG_CACHE_HOME": str(home / ".cache"),
            "NO_COLOR": "1",
            "TERM": "dumb",
            "LC_ALL": "C.UTF-8",
            "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_CONFIG_SYSTEM": os.devnull,
            "GIT_AUTHOR_NAME": "e2e",
            "GIT_AUTHOR_EMAIL": "e2e@example.invalid",
            "GIT_COMMITTER_NAME": "e2e",
            "GIT_COMMITTER_EMAIL": "e2e@example.invalid",
            **env,
        }
        #: Every command run, in order (the lifecycle slices it per step).
        self.history: list[Command] = []
        self._lock = threading.Lock()

    def environment(self, overlay: Mapping[str, str | None] | None = None) -> dict[str, str]:
        """The environment of a run: the session's plus *overlay* (a ``None`` value unsets)."""
        merged = dict(self.env)
        for name, value in (overlay or {}).items():
            if value is None:
                merged.pop(name, None)
            else:
                merged[name] = value
        return merged

    def run(
        self,
        *args: str,
        timeout: float | None = None,
        cwd: Path | None = None,
        env: Mapping[str, str | None] | None = None,
    ) -> Command:
        """``opentide --json <args>`` in the workspace (or *cwd*), recorded in :attr:`history`.

        *env* is added to the session's environment for this run alone. Safe to call from several
        threads at once (the concurrency steps): each call is its own process.
        """
        argv = [self.binary, "--json", *args]
        started = time.monotonic()
        timed_out = False
        try:
            done = subprocess.run(
                argv,
                cwd=cwd or self.workspace.root,
                env=self.environment(env),
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=timeout or self.timeout,
                check=False,
            )
            code, out, err = done.returncode, done.stdout, done.stderr
        except subprocess.TimeoutExpired as expired:
            timed_out = True
            code = None
            out = (
                (expired.stdout or b"").decode("utf-8", "replace")
                if isinstance(expired.stdout, bytes)
                else (expired.stdout or "")
            )
            err = (
                (expired.stderr or b"").decode("utf-8", "replace")
                if isinstance(expired.stderr, bytes)
                else (expired.stderr or "")
            )
        seconds = time.monotonic() - started
        parsed: Any = None
        if out.strip():
            with contextlib.suppress(ValueError):
                parsed = json.loads(out)
        command = Command(argv, code, out, err, seconds, parsed, timed_out)
        with self._lock:
            self.history.append(command)
        return command

    def spawn(
        self,
        *args: str,
        cwd: Path | None = None,
        env: Mapping[str, str | None] | None = None,
    ) -> subprocess.Popen[bytes]:
        """``opentide <args>`` as a child with stdin and stdout piped (the MCP server).

        Not recorded in :attr:`history`; the caller owns the process and stops it.
        """
        return subprocess.Popen(
            [self.binary, *args],
            cwd=cwd or self.workspace.root,
            env=self.environment(env),
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
