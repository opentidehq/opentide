"""The Graylog steps of the platform end-to-end tier, part four: the diagnostics.

Each documented ``graylog_*`` code (``docs/cli/diagnostics.md``) that a person can meet is made
to happen against the real tenant or the real offline check, and the step asserts the code, its
severity (an error fails ``validate``, a warning does not) and, for a deploy, that nothing was
half written. Every case is a ``Space`` of its own.
"""

from __future__ import annotations

import json
from collections.abc import Callable
from typing import Any

from harness import ExtraStep
from vendor import graylog

from targets import _graylog_lib as lib
from targets import _graylog_tls as tls
from targets._graylog_space import Rule, dump, space, toml_for
from targets._graylog_steps import server_version, warned

#: code, severity, rule fields (the block, and a ``status`` or ``name`` when it differs), what
#: the tenant's default streams are (``None``: none).
Case = tuple[str, str, dict[str, Any]]

CASES: list[Case] = [
    ("graylog_aggregation", "error", {"aggregation": {"condition": "count() >= 3 or avg() > 1"}}),
    ("graylog_event_field", "error", {"event_fields": {"family": "two words"}}),
    ("graylog_event_key", "error", {"event_fields": {"host": "source"}, "event_key": ["user"]}),
    ("graylog_event_limit", "error", {"event_limit": 5000}),
    (
        "graylog_field_name",
        "error",
        {"aggregation": {"group_by": ["src ip"], "condition": "count() > 1"}},
    ),
    ("graylog_list_shape", "error", {"streams": ["sysmon", "sysmon"]}),
    ("graylog_priority", "error", {"priority": "Urgent"}),
    ("graylog_query_blank", "error", {"query": ""}),
    ("graylog_schedule", "error", {"schedule": {"cron": "0 */5 * * * ?", "every": "5m"}}),
    ("graylog_open_range", "error", {"query": "EventID:[1 TO *]"}),
    ("graylog_leading_wildcard", "error", {"query": "image_lc:*mshta.exe"}),
    ("graylog_regex_unsupported", "error", {"query": "command_line:/(?i).*mimikatz.*/"}),
    ("graylog_overlapping_window", "warning", {"schedule": {"every": "5m", "window": "15m"}}),
]

#: What ``opentide lint`` reports of a query (style, never a failure): code, the rule's query.
LINT_CASES: list[tuple[str, str]] = [
    ("graylog_analyzed_field", "message:/.*powershell -enc.*/"),
    ("graylog_double_backslash", r"image_lc:/.*\\\\mshta\.exe/"),
    ("graylog_regex_operator", "url_lc:/.*#section.*/"),
]


def codes(command: Any) -> dict[str, str]:
    """The codes ``validate`` reported (errors and warnings) and their severities."""
    report = command.get("report", default={}) or {}
    found: dict[str, str] = {}
    for key in ("issues", "warnings"):
        for item in report.get(key) or []:
            found[str(item.get("code"))] = str(item.get("severity"))
    return found


def diagnostics(run: Any) -> None:
    """``opentide validate`` reports each offline code: an error fails it (exit 1) and a warning
    does not (exit 0); a block with no streams on a tenant with none is ``graylog_all_streams``;
    two enabled blocks with one title are ``graylog_title_duplicate``."""
    for code, severity, fields in CASES:
        block = {"query": "EventID:1", **fields}
        status = "STAGING" if code == "graylog_query_blank" else "PRODUCTION"
        with space(run, code[8:]) as sp:
            sp.put(sp.rule("r", block, status=status))
            command = sp.cmd("validate")
            seen = codes(command)
            run.expect(
                code in seen,
                f"{code}: reported",
                seen=dump(seen),
                message=command.get("message"),
            )
            expected_exit = 1 if severity == "error" else 0
            others = {c for c, level in seen.items() if level == "error" and c != code}
            if severity == "warning" and not others:
                run.expect(
                    command.exit_code == expected_exit,
                    f"{code}: a warning, validate exits 0",
                    exit_code=command.exit_code,
                )
            if severity == "error":
                run.expect(
                    command.exit_code == 1,
                    f"{code}: an error, validate exits 1",
                    exit_code=command.exit_code,
                )
                run.expect(seen.get(code) == "error", f"{code}: severity error", seen=dump(seen))
    for code, query in LINT_CASES:
        with space(run, f"lint {code[8:]}") as sp:
            sp.put(sp.rule("r", {"query": query}))
            command = sp.cmd("lint")
            found = {
                f.get("code"): f.get("severity")
                for f in command.get("findings", default=[]) or []
                if f.get("check") == "queries"
            }
            run.expect(
                found.get(code) == "warning",
                f"lint reports {code} as a warning",
                found=dump(found),
            )
            validate = sp.cmd("validate")
            run.expect(
                validate.exit_code == 0 and code not in codes(validate),
                f"{code} is style: validate passes",
                exit_code=validate.exit_code,
            )
    # no stream anywhere
    bare = toml_for(run.session, [{"name": "lab", "streams": None}])
    with space(run, "all streams", bare) as sp:
        sp.put(sp.rule("r", {"query": "EventID:1"}))
        seen = codes(sp.cmd("validate"))
        run.expect(
            seen.get("graylog_all_streams") == "warning",
            "graylog_all_streams on a tenant with no default stream",
            seen=dump(seen),
        )
    with space(run, "some streams") as sp:
        sp.put(sp.rule("r", {"query": "EventID:1"}))
        run.expect(
            "graylog_all_streams" not in codes(sp.cmd("validate")),
            "no graylog_all_streams when the tenant has a default stream",
        )
    # two enabled blocks, one title
    with space(run, "title") as sp:
        title = f"{sp.title_prefix} duplicate"
        sp.put(
            sp.rule("a", {"query": "EventID:1", "name": title}),
            sp.rule("b", {"query": "EventID:2", "name": title}),
        )
        seen = codes(sp.cmd("validate"))
        run.expect(
            seen.get("graylog_title_duplicate") == "warning",
            "graylog_title_duplicate",
            seen=dump(seen),
        )


def regex_quote(run: Any) -> None:
    """``graylog_regex_quote`` (a warning, ``docs/cli/diagnostics.md``): the documented example
    query ``command_line_lc:/.*"c:".*/`` (a paired quoted literal in a regex, which Lucene reads
    as the text between the quotes) is reported as that warning by ``opentide lint`` and passes
    ``validate``. An unpaired quote, ``command_line_lc:/.*"c:.*/``, is the error ``lucene_regexp``:
    Graylog answers ``expected '"'`` to it, so ``validate`` is right to refuse it (#4022)."""
    with space(run, "regex quote") as sp:
        sp.put(sp.rule("r", {"query": 'command_line_lc:/.*"c:".*/'}))
        lint = sp.cmd("lint")
        found = {f.get("code") for f in lint.get("findings", default=[]) or []}
        validate = sp.cmd("validate")
        run.expect(
            "graylog_regex_quote" in found, "lint reports graylog_regex_quote", found=dump(found)
        )
        run.expect(
            validate.exit_code == 0,
            "and validate passes (a warning)",
            exit_code=validate.exit_code,
            codes=dump(codes(validate)),
        )
    with space(run, "regex unpaired quote") as sp:
        sp.put(sp.rule("r", {"query": 'command_line_lc:/.*"c:.*/'}))
        validate = sp.cmd("validate")
        seen = codes(validate)
        run.expect(
            validate.exit_code == 1 and seen.get("lucene_regexp") == "error",
            "an unpaired quote is the error lucene_regexp",
            exit_code=validate.exit_code,
            codes=dump(seen),
        )


def ghost_notification(run: Any) -> None:
    """A notification id Graylog does not know is refused before anything is sent that writes:
    ``graylog_definition_invalid`` (``docs/cli/diagnostics.md``) names the field, and nothing is
    written. Graylog itself saves such a definition (#4019), so deploy asks first."""
    ex = run.session.exports
    ghost = "0123456789abcdef01234567"
    tenant = {
        "name": "lab",
        "notification_ids": {"soc-slack": ex["E2E_GRAYLOG_NOTIFICATION_ID"], "ghost-pager": ghost},
    }
    with space(run, "ghost", toml_for(run.session, [tenant])) as sp:
        rule = sp.rule("n", {"query": "EventID:1", "notifications": ["ghost-pager"]})
        sp.put(rule)
        command = sp.deploy()
        run.expect(
            command.exit_code == 1 and warned(command, "graylog_definition_invalid"),
            "a notification Graylog does not know: graylog_definition_invalid",
            exit_code=command.exit_code,
            stderr=command.stderr[:300],
        )
        run.expect("notifications" in command.stderr + command.stdout, "it names the field")
        run.expect(sp.titled() == 0 and sp.bound(rule) is None, "nothing is written")


def vulnerable_version(run: Any) -> None:
    """``graylog_version_vulnerable`` (once per deploy run) on a Graylog below 6.3.12, 7.0.16 and
    7.1.12, and not above."""
    version = server_version(run)
    with space(run, "version") as sp:
        sp.put(sp.rule("v", {"query": "EventID:1"}))
        command = sp.deploy()
        run.expect(command.exit_code == 0, "deploy goes on", message=command.get("message"))
        seen = (command.stderr + command.stdout).count("graylog_version_vulnerable")
        vulnerable = lib.vulnerable(version)
        run.expect(
            (seen > 0) == vulnerable,
            f"graylog_version_vulnerable is {'' if vulnerable else 'not '}reported on {version}",
            seen=seen,
        )


def foreign_definition(run: Any) -> tuple[Any, dict[str, Any]] | None:
    """A definition outside the scope ``DEFAULT`` (Graylog's own) to bind a rule to, or None."""
    ex = run.session.exports
    for item in graylog.read_pages(ex, 100)[0]:
        if item["scope"] not in (None, "DEFAULT") and item["vendor_id"]:
            return ex, item
    return None


def immutable(run: Any, action: str) -> None:
    """A rule bound (by its deployment state) to a definition of another scope: an update and a
    delete are ``graylog_definition_immutable``, the binding stays and Graylog keeps its own."""
    found = foreign_definition(run)
    if found is None:
        run.note(immutable="Graylog holds no definition outside the default scope here")
        return
    ex, target = found
    with space(run, f"immutable {action}") as sp:
        rule = sp.rule("i", {"query": "EventID:1"})
        sp.put(rule)
        run.expect(sp.deploy().exit_code == 0, "the rule deploys")
        shard = sp.workspace.shard(rule.uuid) or {}
        shard["platforms"]["graylog"]["lab"] = target["vendor_id"]
        sp.workspace.write(
            f".opentide/states/deployment/{rule.uuid}.json", json.dumps(shard, indent=2) + "\n"
        )
        sp.commit("e2e: bind the rule to a definition of another scope")
        own = graylog.get_rule(ex, "title", title=rule.title)
        if own is not None:
            graylog.delete_rule(ex, own["vendor_id"])
        change = (
            Rule(rule.uuid, rule.title, {"query": "EventID:2"})
            if action == "update"
            else Rule(rule.uuid, rule.title, {"query": "EventID:1"}, status="REMOVED")
        )
        sp.put(change, message=f"e2e: {action}")
        command = sp.deploy()
        run.expect(
            command.exit_code == 1 and warned(command, "graylog_definition_immutable"),
            f"a {action} of a definition of another scope: graylog_definition_immutable",
            exit_code=command.exit_code,
            stderr=command.stderr[:300],
        )
        run.expect(sp.bound(change) == target["vendor_id"], "the binding stays")
        after = graylog.get_rule(ex, target["vendor_id"])
        run.expect(
            after is not None
            and all(
                after["raw"].get(k) == target["raw"].get(k) for k in ("title", "config", "priority")
            ),
            "and Graylog's own is unchanged",
        )


def create_unconfirmed(run: Any) -> None:
    """A create whose answer is lost (a proxy that executes ``POST /api/events/definitions`` and
    drops the connection): deploy says ``graylog_create_unconfirmed`` and does not retry, so there
    is exactly one definition and the shard binds nothing; the next deploy finds it by its marker
    and adopts it, creating none. Recording an id by hand works too: put it under
    ``platforms.graylog.<tenant>`` and commit, after which deploy updates it."""
    version = server_version(run)
    ex = run.session.exports

    def lose(method: str, path: str) -> bool:
        return method == "POST" and path.startswith("/api/events/definitions")

    proxy = tls.tls_proxy(ex["E2E_GRAYLOG_URL"], None, None, drop=lose)
    with proxy as url, space(run, "lost reply", toml_for(run.session, ssl=False, url=url)) as sp:
        rule = sp.rule("c", {"query": "EventID:1"})
        sp.put(rule)
        command = sp.deploy()
        run.expect(
            command.exit_code == 1 and warned(command, "graylog_create_unconfirmed"),
            "a create without an answer: graylog_create_unconfirmed",
            exit_code=command.exit_code,
            stderr=command.stderr[:300],
        )
        run.expect(sp.titled() == 1, "the definition was created, once", seen=sp.titled())
        run.expect(sp.bound(rule) is None, "nothing is bound")
        held = sp.by_title(rule)
        if lib.takes_tags(version) and held is not None:
            run.expect(
                f"opentide.{rule.uuid}" in held["raw"].get("tags", []),
                "on 7.2 it carries the tag the message tells a person to search",
            )
        again = sp.deploy("--all")
        run.expect(again.exit_code == 0, "the next deploy exits 0", message=again.get("message"))
        run.expect(sp.titled() == 1, "and creates no second definition", seen=sp.titled())
        run.expect(sp.row(again, rule).get("adopted") is True, "it adopts the one it finds")
        if held is not None:
            run.expect(
                sp.bound(rule) == held["vendor_id"], "and binds its id", bound=sp.bound(rule)
            )
            for item in graylog.list_rules(ex, sp.own_prefix):
                graylog.delete_rule(ex, item["vendor_id"])
    with space(run, "recovered") as sp:
        rule = sp.rule("c", {"query": "EventID:1"})
        sp.put(rule)
        first = sp.deploy()
        run.expect(first.exit_code == 0, "deploy works through the real address")
        held = sp.by_title(rule)
        if held is not None:
            sp.workspace.write(
                f".opentide/states/deployment/{rule.uuid}.json",
                json.dumps(
                    {
                        "object_uuid": rule.uuid,
                        "platforms": {"graylog": {"lab": held["vendor_id"]}},
                        "schema": "deployment.state::1.0",
                    }
                )
                + "\n",
            )
            sp.commit("e2e: the recorded id")
            edited = Rule(rule.uuid, rule.title, {"query": "EventID:2"})
            sp.put(edited, message="e2e: edit")
            command = sp.deploy()
            row = sp.row(command, edited)
            run.expect(
                row.get("action") == "update" and sp.titled() == 1,
                "with the id recorded, deploy updates the definition",
                row=dump(row),
            )


def extra_steps() -> list[Any]:
    """The extra steps of this module, in the order they run."""
    table: list[tuple[str, Callable[[Any], None]]] = [
        ("graylog_diagnostics", diagnostics),
        ("graylog_regex_quote", regex_quote),
        ("graylog_ghost_notification", ghost_notification),
        ("graylog_version_vulnerable", vulnerable_version),
        ("graylog_immutable_update", lambda run: immutable(run, "update")),
        ("graylog_immutable_delete", lambda run: immutable(run, "delete")),
        ("graylog_create_unconfirmed", create_unconfirmed),
    ]
    return [ExtraStep(name, body) for name, body in table]
