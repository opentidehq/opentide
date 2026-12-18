"""A scratch opentide workspace for the Splunk steps, and the rules and settings they share.

The lifecycle's own workspace holds the main rules (deployed, tampered, disabled, deleted, pruned in
turn). An extra step that needs another platform file (two tenants, a bad token, a CA bundle), or
that must see only its own rules (``drift`` has no rule filter), works in a :class:`Sandbox`
instead: its own git repository, its own ``splunk.toml``, its own binary environment. Every command
it runs is also appended to the lifecycle's history, so the step's report shows it, and every check
goes through the lifecycle's ``expect``.

Rules are written as block-style YAML by a small writer of this module (stdlib only): JSON, which
is YAML too, would do for deploy but the offline query check does not read a query out of it.
"""

from __future__ import annotations

import contextlib
import json
import re
import shutil
import subprocess
import tempfile
import time
import uuid as uuid_module
from collections.abc import Iterator, Mapping, Sequence
from pathlib import Path
from typing import Any

import harness
from vendor import splunk

#: Rule severity (``response.alert_severity``) to Splunk's ``alert.severity``.
SEVERITY_NUMBER = {"Informational": 2, "Low": 3, "Medium": 4, "High": 5, "Critical": 6}

TOKEN_VARIABLE = "E2E_SPLUNK_TOKEN"


def tenant_block(
    exports: Mapping[str, str],
    name: str = "lab",
    *,
    app: str | None = None,
    strategies: Sequence[str] | None = ("PREVIEW", "RELEASE"),
    token: str | None = f"${TOKEN_VARIABLE}",
    ssl: str = "false",
    port: str | None = None,
    url: str | None = None,
    extra: Mapping[str, str] | None = None,
    manual: bool = False,
) -> str:
    """One ``[[tenants]]`` table of ``platforms/splunk.toml`` for the container.

    *extra* is raw TOML (``key -> value text``) added under ``[tenants.setup]``. A *token* of
    ``None`` leaves the key out (a tenant with no credential).
    """
    lines = ["[[tenants]]", f'name = "{name}"']
    if strategies is not None:
        lines.append("strategies = [" + ", ".join(f'"{s}"' for s in strategies) + "]")
    if manual:
        lines.append("manual = true")
    lines += [
        "[tenants.setup]",
        f"ssl = {ssl}",
        f'url = "{url or exports["E2E_SPLUNK_URL"]}"',
        f'port = "{port or exports["E2E_SPLUNK_PORT"]}"',
        f'app = "{app or exports.get("E2E_SPLUNK_APP", "search")}"',
    ]
    if token is not None:
        lines.append(f'token = "{token}"')
    for key, value in (extra or {}).items():
        lines.append(f"{key} = {value}")
    return "\n".join(lines) + "\n"


def platform_toml(*tenants: str, macros: str = "") -> str:
    """``platforms/splunk.toml``: the platform enabled, then *tenants* and the ``[[macros]]``."""
    return (
        '[platform]\nenabled = true\nname = "Splunk Enterprise"\n\n'
        + macros
        + "\n"
        + "\n".join(tenants)
    )


def _scalar(value: Any) -> str:
    if value is None:
        return "null"
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int | float):
        return str(value)
    return json.dumps(str(value))


def _yaml(value: Any, indent: int = 0) -> list[str]:
    """*value* as block-style YAML lines (a multi-line string as a literal block scalar, so that
    the query checks see the query's own lines, as they do in a hand-written rule)."""
    pad = " " * indent
    lines: list[str] = []
    if isinstance(value, dict):
        for key, item in value.items():
            if isinstance(item, dict | list) and item:
                lines.append(f"{pad}{key}:")
                lines += _yaml(item, indent + 2)
            elif isinstance(item, str) and "\n" in item:
                lines.append(f"{pad}{key}: |-")
                lines += [f"{pad}  {row}" if row else "" for row in item.split("\n")]
            else:
                text = "[]" if item == [] else "{}" if item == {} else _scalar(item)
                lines.append(f"{pad}{key}: {text}")
    elif isinstance(value, list):
        for item in value:
            if isinstance(item, dict | list):
                inner = _yaml(item, indent + 2)
                lines.append(f"{pad}- {inner[0].lstrip()}")
                lines += inner[1:]
            else:
                lines.append(f"{pad}- {_scalar(item)}")
    return lines


class Rule:
    """One rule file of a sandbox: its uuid, its name and the document written."""

    def __init__(self, uuid: str, name: str, document: dict[str, Any]) -> None:
        self.uuid = uuid
        self.name = name
        self.document = document

    @property
    def block(self) -> dict[str, Any]:
        """The ``configurations.splunk`` block."""
        return self.document["configurations"]["splunk"]

    @property
    def path(self) -> str:
        """The rule file, relative to the workspace root."""
        return f"objects/rules/{self.uuid}.yaml"

    def text(self) -> str:
        """The file's YAML text."""
        return "\n".join(_yaml(self.document)) + "\n"


def make_rule(
    name: str,
    block: Mapping[str, Any],
    *,
    status: str = "PRODUCTION",
    severity: str = "High",
    description: str = "Splunk platform end-to-end rule.",
    uuid: str | None = None,
    techniques: Sequence[str] = (),
) -> Rule:
    """A rule named *name* whose Splunk block is *block* (``status`` and ``query`` included or
    added)."""
    uid = uuid or str(uuid_module.uuid4())
    document: dict[str, Any] = {
        "name": name,
        "metadata": {
            "uuid": uid,
            "schema": "rule::1.1",
            "version": 1,
            "created": "2026-01-01",
            "modified": "2026-01-02",
            "tlp": "clear",
        },
        "description": description,
        "response": {"alert_severity": severity},
        "configurations": {"splunk": {"status": status, **block}},
    }
    if techniques:
        document["techniques"] = list(techniques)
    return Rule(uid, name, document)


class Sandbox:
    """A scratch workspace with its own ``splunk.toml`` and environment, reported through the
    lifecycle *lc* that opened it."""

    def __init__(
        self,
        lc: Any,
        toml: str,
        *,
        env: Mapping[str, str] | None = None,
        drop_env: Sequence[str] = (),
    ) -> None:
        self.lc = lc
        self.dir = Path(tempfile.mkdtemp(prefix="e2e-splunk-"))
        self.workspace = harness.Workspace(self.dir / "ws", "splunk")
        self.toml_path = ".opentide/configurations/platforms/splunk.toml"
        self.workspace.write(self.toml_path, toml)
        merged = {**lc.session.env, **(env or {})}
        for name in drop_env:
            merged.pop(name, None)
        self.opentide = harness.Opentide(
            lc.opentide.binary, self.workspace, merged, self.dir / "home"
        )
        self.drop_env = tuple(drop_env)
        self.rules: dict[str, Rule] = {}
        #: Every rule the sandbox ever wrote, removed ones too: what its close deletes.
        self.written: dict[str, str] = {}

    # -- files ------------------------------------------------------------------------------

    def add(self, rule: Rule) -> Rule:
        """Write *rule*'s file and track it."""
        self.workspace.write(rule.path, rule.text())
        self.rules[rule.uuid] = rule
        self.written[rule.uuid] = rule.name
        return rule

    def remove(self, rule: Rule) -> None:
        """Delete *rule*'s file."""
        (self.workspace.root / rule.path).unlink()
        self.rules.pop(rule.uuid, None)

    def commit(self, message: str = "e2e") -> None:
        """Commit everything (deploy without ``--all`` reads the last commit's files)."""
        self.workspace.commit(message)

    def set_toml(self, toml: str) -> None:
        """Replace ``splunk.toml``."""
        self.workspace.write(self.toml_path, toml)

    def set_env(self, **variables: str | None) -> None:
        """Set (or, with ``None``, unset) variables of the binary's environment."""
        for key, value in variables.items():
            if value is None:
                self.opentide.env.pop(key, None)
            else:
                self.opentide.env[key] = value

    # -- commands ---------------------------------------------------------------------------

    def run(self, *args: str, timeout: float | None = None) -> harness.Command:
        """``opentide --json <args>`` in the sandbox, recorded in the lifecycle's history."""
        command = self.opentide.run(*args, timeout=timeout)
        self.lc.opentide.history.append(command)
        label = " ".join(args[:2])
        self.lc.expect(not command.timed_out, f"`{label}` timed out")
        self.lc.expect(
            command.json is not None or command.timed_out,
            f"`{label}` printed no JSON document on stdout (--json purity)",
            exit_code=command.exit_code,
        )
        return command

    def raw(self, *args: str, stdin: str | None = None, timeout: float = 300) -> harness.Command:
        """``opentide <args>`` exactly as given (no ``--json`` added; the caller's text goes to
        stdin), recorded in the lifecycle's history. A harness hook would be
        ``Opentide.run(..., stdin=..., json=False)``."""
        argv = [self.opentide.binary, *args]
        started = time.monotonic()
        done = subprocess.run(
            argv,
            cwd=self.workspace.root,
            env=self.opentide.env,
            input=stdin if stdin is not None else "",
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
            check=False,
        )
        parsed: Any = None
        if "--json" in args and done.stdout.strip():
            try:
                parsed = json.loads(done.stdout)
            except ValueError:
                parsed = None
        command = harness.Command(
            argv,
            done.returncode,
            done.stdout,
            done.stderr,
            time.monotonic() - started,
            parsed,
            False,
        )
        self.lc.opentide.history.append(command)
        return command

    def deploy(
        self, *args: str, strategy: str = "RELEASE", timeout: float | None = None
    ) -> harness.Command:
        """``deploy --strategy S --platform splunk``."""
        return self.run(
            "deploy", "--strategy", strategy, "--platform", "splunk", *args, timeout=timeout
        )

    def drift(self, *args: str, timeout: float | None = None) -> harness.Command:
        """``drift --platform splunk``."""
        return self.run("drift", "--platform", "splunk", *args, timeout=timeout)

    def fix(self, *args: str, yes: bool = True, timeout: float | None = None) -> harness.Command:
        """``drift fix --to tenant [--yes]``."""
        extra = ["--yes"] if yes else []
        return self.run(
            "drift", "fix", "--platform", "splunk", "--to", "tenant", *extra, *args, timeout=timeout
        )

    def close(self) -> None:
        """Remove the scratch directory."""
        shutil.rmtree(self.dir, ignore_errors=True)


@contextlib.contextmanager
def sandbox(lc: Any, toml: str, **kwargs: Any) -> Iterator[Sandbox]:
    """A :class:`Sandbox`, removed afterwards with the saved searches of every rule it wrote (the
    session's cleanup still sweeps the run's prefix)."""
    box = Sandbox(lc, toml, **kwargs)
    try:
        yield box
    finally:
        try:
            forget(lc.session.exports, box.written)
        finally:
            box.close()


def forget(exports: Mapping[str, str], written: Mapping[str, str]) -> None:
    """Delete, in every app, each saved search of *written* (uuid to name), so that the steps
    that count the run's saved searches see only theirs."""
    if not written:
        return
    names = set(written.values())
    for held in splunk.list_rules(exports, "", every_app=True):
        name = held.get("name") or ""
        # Enterprise Security names a correlation search `<name> - Rule`
        if held.get("rule_id") in written or name in names or name.removesuffix(" - Rule") in names:
            splunk.delete_rule(exports, held)


# -- reading what a deploy plans and what the tenant holds -----------------------------------


def planned_settings(command: harness.Command, uuid: str, tenant: str = "lab") -> dict[str, Any]:
    """The settings a dry run's payload sends for the rule *uuid* to *tenant*: the bodies of
    its requests after the create, merged (the last wins), ``search`` included."""
    for payload in command.get("payloads", "splunk", default=[]) or []:
        if payload.get("uuid") != uuid:
            continue
        requests = (payload.get("bodies") or {}).get(tenant) or payload.get("api_request") or []
        merged: dict[str, Any] = {}
        for request in requests[1:]:
            merged.update(request.get("body") or {})
        return merged
    return {}


_FLAGS = {"true": "1", "false": "0", "t": "1", "f": "0", "yes": "1", "no": "0"}


def _collapse(text: str) -> str:
    return " ".join(text.split())


def same_setting(key: str, planned: Any, held: Any) -> bool:
    """Whether the tenant's value *held* is the planned *planned* for the setting *key*, as the
    drift contract reads it: Splunk answers booleans as 1 and 0, a number as text, an action list
    sorted, a search with its white space as sent."""
    sent = "" if planned is None else str(planned)
    if isinstance(held, bool):
        held = "1" if held else "0"
    got = "" if held is None else str(held)
    if key == "actions":
        return {a.strip() for a in sent.split(",") if a.strip()} == {
            a.strip() for a in got.split(",") if a.strip()
        }
    if key in ("search", "description"):
        return _collapse(sent) == _collapse(got)
    if key == "alert.suppress.fields":
        return sent.replace(" ", "") == got.replace(" ", "")
    if sent.lower() in _FLAGS and got in ("0", "1"):
        return _FLAGS[sent.lower()] == got
    return sent.strip() == got.strip()


def settings_differences(planned: Mapping[str, Any], content: Mapping[str, Any]) -> list[str]:
    """Every setting of *planned* the saved search's *content* does not hold as sent."""
    return [
        f"{key}: sent {value!r}, held {content.get(key)!r}"
        for key, value in planned.items()
        if not same_setting(key, value, content.get(key))
    ]


def held(exports: Mapping[str, str], rule: Rule, app: str | None = None) -> dict[str, Any] | None:
    """The saved search of *rule* (found by its name) as splunkd holds it, or None."""
    name = rule.name
    return splunk.saved(exports, name, app)


def finding(command: harness.Command, uuid: str, tenant: str | None = None) -> dict[str, Any]:
    """The drift finding of the rule *uuid* (on *tenant* when given), or an empty dict."""
    for item in command.get("findings", default=[]) or []:
        if item.get("uuid") == uuid and (tenant is None or item.get("tenant") == tenant):
            return dict(item)
    return {}


def difference_paths(item: Mapping[str, Any]) -> set[str]:
    """The paths of a finding's differences, with the escaping of ``.`` removed."""
    return {re.sub(r"\\(.)", r"\1", str(d.get("path", ""))) for d in item.get("differences") or []}
