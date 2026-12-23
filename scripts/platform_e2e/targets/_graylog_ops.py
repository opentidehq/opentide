"""The Graylog steps of the platform end-to-end tier, part two: what a person runs after a deploy.

A definition lost on the tenant, two tenants on one Graylog, ``validate query --live``, ``query``,
``backtest`` (with the counts the seed data implies), the credentials (a reader, a scoped user, a
revoked token, the setup's keys), the documented permissions, and the paging of Graylog's list API.
Every step runs in a ``Space`` (``_graylog_space``): a repository, a platform file and deployment
state of its own, so nothing here reaches the lifecycle's rules or the steps before and after.

The seed data (``containers/graylog/seed_data.py``) puts the same ten messages on each of the three
previous UTC days, on the ``sysmon`` stream, three of them (``EventID:3``) also on ``network``; the
``quiet`` stream has none. A run that crosses UTC midnight between the seed and these steps moves
the days by one, and a count here fails: start the run again.
"""

from __future__ import annotations

import uuid as uuid_module
from collections.abc import Callable
from datetime import UTC, datetime
from typing import Any

from harness import ExtraStep
from vendor import graylog

from targets import _graylog_lib as lib
from targets._graylog_space import Rule, Space, dump, space, toml_for
from targets._graylog_steps import (
    MSHTA,
    POWERSHELL,
    deploy_and_compare,
    expect_in_sync,
    seed_data,
    server_version,
    warned,
)

MIDNIGHT = {"hour": 0, "minute": 0, "second": 0, "microsecond": 0}


def utc_midnight(days_ago: int = 0) -> datetime:
    """00:00 UTC of the day *days_ago* days before today."""
    today = datetime.now(UTC).replace(**MIDNIGHT)
    return datetime.fromtimestamp(today.timestamp() - days_ago * 86400, UTC)


def iso(moment: datetime) -> str:
    """The form ``query --from`` takes."""
    return moment.strftime("%Y-%m-%dT%H:%M:%SZ")


def finding(command: Any, rule: Rule) -> dict[str, Any]:
    """The drift finding of *rule*."""
    for found in command.get("findings", default=[]) or []:
        if found.get("uuid") == rule.uuid:
            return dict(found)
    return {}


def definitions(sp: Space) -> int:
    """How many definitions of the space's titles Graylog holds."""
    return sp.titled()


# ------------------------------------------------------------------------------------------
# a definition lost on the tenant
# ------------------------------------------------------------------------------------------


def lost_definition(run: Any) -> None:
    """A definition deleted by hand in Graylog's console: drift says ``missing``; ``drift fix``
    and a plain deploy of a changed rule create it again (``graylog_definition_recreated``) and bind
    the new id; disabling it warns ``external_id_missing`` and creates nothing; deleting it
    is not a failure and forgets the binding."""
    version = server_version(run)
    ex = run.session.exports
    with space(run, "lost") as sp:
        a = sp.rule("a", {"query": "EventID:1"})
        b = sp.rule("b", {"query": "EventID:2"})
        found = deploy_and_compare(run, sp, [a, b], version, what="two rules")
        first = sp.bound(a)
        graylog.delete_rule(ex, found[a.uuid]["vendor_id"])
        run.expect(sp.by_title(a) is None, "the definition is gone from Graylog")
        run.expect(sp.bound(a) == first, "deployment state still holds the old id")
        drift = sp.drift()
        run.expect(drift.exit_code == 1, "drift exits 1", exit_code=drift.exit_code)
        run.expect(
            finding(drift, a).get("state") == "missing",
            "drift calls it missing",
            finding=dump(finding(drift, a)),
        )
        run.expect(
            finding(drift, b).get("state") != "missing", "the other rule is not called missing"
        )
        # drift fix recreates it
        fixed = sp.fix()
        run.expect(fixed.exit_code == 0, "drift fix exits 0", message=fixed.get("message"))
        recreated = sp.by_title(a)
        run.expect(recreated is not None, "drift fix created the definition again")
        if recreated is not None:
            run.expect(
                sp.bound(a) == recreated["vendor_id"] and sp.bound(a) != first,
                "and bound the new id",
                old=first,
                new=sp.bound(a),
            )
        expect_in_sync(run, sp, version, [a, b], "after drift fix")
        # a plain deploy of a changed rule creates it again too
        graylog.delete_rule(ex, sp.bound(a) or "")
        edited = sp.rule("a", {"query": "EventID:1 AND source:WS-01"})
        edited.uuid, edited.title = a.uuid, a.title
        sp.put(edited, message="e2e: edit a lost rule")
        command = sp.deploy()
        run.expect(command.exit_code == 0, "deploy exits 0", message=command.get("message"))
        run.expect(
            warned(command, "graylog_definition_recreated"),
            "it says graylog_definition_recreated",
        )
        again = sp.by_title(edited)
        run.expect(again is not None, "the definition is back")
        if again is not None:
            run.expect(
                again["raw"].get("config", {}).get("query") == "EventID:1 AND source:WS-01",
                "with the edited query",
            )
            run.expect(sp.bound(edited) == again["vendor_id"], "bound to the new id")
        expect_in_sync(run, sp, version, [edited, b], "after the redeploy")
        # disabling a lost definition creates nothing
        graylog.delete_rule(ex, sp.bound(edited) or "")
        before = definitions(sp)
        off = edited.with_status("DISABLED")
        sp.put(off, message="e2e: disable a lost rule")
        command = sp.deploy()
        run.expect(command.exit_code == 0, "disabling a lost definition exits 0")
        run.expect(warned(command, "external_id_missing"), "it says external_id_missing")
        run.expect(definitions(sp) == before, "and creates nothing")
        run.expect(sp.bound(off) is None, "the binding is forgotten", bound=sp.bound(off))
        # deleting a lost definition
        sp.put(a.with_status("PRODUCTION"), message="e2e: back")
        gone = sp.deploy("--uuid", a.uuid)
        run.expect(gone.exit_code == 0, "deploying it again exits 0", message=gone.get("message"))
        graylog.delete_rule(ex, sp.bound(a) or "")
        removal = a.with_status("REMOVED")
        sp.put(removal, message="e2e: remove a lost rule")
        command = sp.deploy()
        row = sp.row(command, removal)
        run.expect(
            command.exit_code == 0 and row.get("status") != "failed",
            "deleting a lost definition is no failure",
            row=dump(row),
        )
        run.expect(sp.by_title(a) is None, "and nothing is created")
        run.expect(sp.bound(a) is None, "the binding is forgotten")


# ------------------------------------------------------------------------------------------
# two tenants on one Graylog
# ------------------------------------------------------------------------------------------


def two_tenants(run: Any) -> None:
    """Two tenants in one platform file, ``preview`` (strategies PREVIEW, the first user's token,
    default stream ``network``) and ``release`` (strategies RELEASE, the second user's token,
    default stream ``sysmon``). A PREVIEW run deploys a staging rule to ``preview`` only, a RELEASE
    run a production rule to ``release`` only; each tenant's definition carries its own default
    stream; deployment state keeps one id per tenant; drift and ``--tenant`` see each; ``--tenant``
    of a tenant that does not take the strategy deploys nothing."""
    version = server_version(run)
    ex = run.session.exports
    tenants = [
        {"name": "preview", "strategies": ["PREVIEW"], "streams": ["network"]},
        {
            "name": "release",
            "strategies": ["RELEASE"],
            "streams": ["sysmon"],
            "token_variable": "GRAYLOG_TOKEN_B",
        },
    ]
    env = {"GRAYLOG_TOKEN_B": ex["E2E_GRAYLOG_TOKEN_B"]}
    with space(run, "two", toml_for(run.session, tenants), env) as sp:
        staging = sp.rule("staging", {"query": "EventID:3"}, status="STAGING")
        prod = sp.rule("prod", {"query": "EventID:1"})
        sp.put(staging, prod)
        # the plan of each strategy
        dry = sp.deploy("--dry-run", "--all", strategy="PREVIEW")
        run.expect(dry.exit_code == 0, "the PREVIEW dry run exits 0", message=dry.get("message"))
        run.expect(sp.entity(dry, staging, "preview") is not None, "PREVIEW plans the staging rule")
        run.expect(
            all(
                e.get("uuid") != prod.uuid for e in dry.get("payloads", "graylog", default=[]) or []
            ),
            "and not the production rule",
        )
        planned = [
            tenant
            for entry in dry.get("payloads", "graylog", default=[]) or []
            if entry.get("uuid") == staging.uuid
            for tenant in (entry.get("bodies") or {})
        ]
        run.expect(planned == ["preview"], "only for the preview tenant", planned=planned)
        # PREVIEW
        command = sp.deploy("--all", strategy="PREVIEW")
        run.expect(command.exit_code == 0, "PREVIEW deploy exits 0", message=command.get("message"))
        held = sp.by_title(staging)
        run.expect(held is not None, "the staging rule is on Graylog")
        run.expect(sp.by_title(prod) is None, "the production rule is not")
        run.expect(sp.bound(staging, "preview") is not None, "bound on preview")
        run.expect(sp.bound(staging, "release") is None, "not on release")
        if held is not None:
            streams = held["raw"].get("config", {}).get("streams")
            run.expect(
                streams == [ex["E2E_GRAYLOG_STREAM2_ID"]],
                "preview's default stream (network) applies",
                streams=streams,
            )
        # RELEASE
        command = sp.deploy("--all")
        run.expect(command.exit_code == 0, "RELEASE deploy exits 0", message=command.get("message"))
        held_prod = sp.by_title(prod)
        run.expect(held_prod is not None, "the production rule is on Graylog")
        run.expect(sp.bound(prod, "release") is not None, "bound on release")
        run.expect(sp.bound(prod, "preview") is None, "not on preview")
        if held_prod is not None:
            streams = held_prod["raw"].get("config", {}).get("streams")
            run.expect(
                streams == [ex["E2E_GRAYLOG_STREAM_ID"]],
                "release's default stream (sysmon) applies",
                streams=streams,
            )
        run.expect(sp.titled() == 2, "one definition for each rule, none twice", count=sp.titled())
        # drift per tenant
        for tenant, rule in (("preview", staging), ("release", prod)):
            drift = sp.drift("--tenant", tenant)
            problems = [
                d.get("path")
                for f in drift.get("findings", default=[]) or []
                if f.get("uuid") == rule.uuid
                for d in f.get("differences") or []
                if lib.takes_tags(version) or d.get("path") not in ("tags", "tactics_techniques")
            ]
            run.expect(not problems, f"drift of {tenant} is in sync", problems=dump(problems))
        # a tamper on one tenant's definition is seen on that tenant
        if held_prod is not None:
            graylog.tamper_path(ex, held_prod["vendor_id"], "priority", 1)
            drift = sp.drift("--tenant", "release")
            named = [
                d.get("path")
                for f in drift.get("findings", default=[]) or []
                if f.get("uuid") == prod.uuid
                for d in f.get("differences") or []
            ]
            run.expect("priority" in named, "drift of release names the priority", named=named)
            other = sp.drift("--tenant", "preview")
            run.expect(
                all(
                    f.get("uuid") != prod.uuid or f.get("state") == "not_deployed"
                    for f in other.get("findings", default=[]) or []
                ),
                "drift of preview does not see it",
            )
            fixed = sp.fix("--tenant", "release")
            run.expect(fixed.exit_code == 0, "drift fix of release exits 0")
            run.expect(
                (sp.by_title(prod) or {}).get("raw", {}).get("priority") != 1,
                "the priority is back",
            )
        # a tenant that does not take the strategy
        before = sp.titled()
        command = sp.deploy("--all", "--tenant", "preview")
        run.expect(command.exit_code in (0, 2), "RELEASE to the preview tenant is not a crash")
        run.expect(sp.titled() == before, "and deploys nothing")
        run.expect(sp.bound(prod, "preview") is None, "the production rule is not bound there")


# ------------------------------------------------------------------------------------------
# validate query --live
# ------------------------------------------------------------------------------------------


def validate_live(run: Any) -> None:
    """``validate query --live`` sends each rule's query to Graylog's search validator: good Lucene
    passes; a syntax error, a leading wildcard and an open range are rejected (exit 1, ``rejected``,
    event ``query_rejected``, Graylog's own text); an unknown field and a value of the wrong type
    are warnings (exit 0) that name the line and column; ``--strict`` and a query file with
    ``--live`` are usage errors; deploy refuses an invalid query with ``graylog_query_invalid``
    and saves nothing; a disablement is not validated. Each case is a repository of its own, since
    ``validate`` reads every rule file."""
    live = ("validate", "query", "--live", "--platform", "graylog")
    accepted: list[tuple[str, str]] = [("good", MSHTA), ("wildcard", "source:WS*")]
    for key, query in accepted:
        with space(run, f"ok {key}") as sp:
            sp.put(sp.rule(key, {"query": query}))
            command = sp.cmd(*live)
            run.expect(
                command.exit_code == 0 and command.get("queries_validated") == 1,
                f"{key}: accepted",
                exit_code=command.exit_code,
                message=command.get("message"),
            )
            run.expect(not (command.get("rejected", default=[]) or []), f"{key}: none rejected")
    rejected: list[tuple[str, str, str]] = [
        ("syntax", "EventID:1 AND (source:WS-01", "incomplete query"),
        ("leading wildcard", "source:*01", "not allowed as first character"),
        ("open range", "EventID:[1 TO *]", ""),
    ]
    for key, query, text in rejected:
        with space(run, f"no {key}") as sp:
            rule = sp.rule(key, {"query": query})
            sp.put(rule)
            command = sp.cmd(*live)
            run.expect(
                command.exit_code == 1,
                f"{key}: rejected, exit 1",
                exit_code=command.exit_code,
                message=command.get("message"),
            )
            found = command.get("rejected", default=[]) or []
            run.expect(
                len(found) == 1 and found[0].get("rule") == rule.uuid,
                f"{key}: rejected[] names the rule",
                rejected=dump(found),
            )
            if found:
                run.expect(
                    found[0].get("file") == f"objects/rules/{rule.uuid}.yaml"
                    and isinstance(found[0].get("line"), int),
                    f"{key}: with its file and line",
                    entry=dump(found[0]),
                )
            run.expect(warned(command, "query_rejected"), f"{key}: event query_rejected")
            if text:
                run.expect(text in dump(found), f"{key}: Graylog's own message", found=dump(found))
            # the same through deploy: refused, nothing saved
            deploy = sp.deploy()
            run.expect(
                deploy.exit_code == 1, f"{key}: deploy refuses it", exit_code=deploy.exit_code
            )
            run.expect(sp.titled() == 0, f"{key}: nothing is saved")
            run.expect(sp.bound(rule) is None, f"{key}: nothing is bound")
    warnings: list[tuple[str, str, str]] = [
        ("an unknown field", "nonesuchfield:1", "graylog_unknown_field"),
        ("a value of the wrong type", "EventID:notanumber", "graylog_value_type"),
    ]
    for key, query, code in warnings:
        with space(run, f"warn {code}") as sp:
            rule = sp.rule("w", {"query": query})
            sp.put(rule)
            command = sp.cmd(*live)
            run.expect(
                command.exit_code == 0,
                f"{key} is a warning, exit 0",
                exit_code=command.exit_code,
                message=command.get("message"),
            )
            run.expect(warned(command, code), f"{key}: {code}")
            run.expect(
                "(line 1, column" in command.stderr + command.stdout,
                f"{key}: the warning gives its line and column",
            )
            deploy = sp.deploy()
            run.expect(
                deploy.exit_code == 0 and sp.by_title(rule) is not None,
                f"{key}: deploy goes on",
                exit_code=deploy.exit_code,
            )
    with space(run, "usage") as sp:
        sp.put(sp.rule("u", {"query": "EventID:1"}))
        strict = sp.cmd(*live, "--strict")
        run.expect(
            strict.exit_code == 2,
            "--strict with --live is a usage error",
            exit_code=strict.exit_code,
        )
        usage = sp.cmd(*live, "--file", "x.lucene")
        run.expect(usage.exit_code == 2, "a query file with --live is a usage error")
        offline = sp.cmd("validate", "query", "--platform", "graylog")
        run.expect(offline.exit_code == 0, "offline needs no tenant", exit_code=offline.exit_code)
    # with allow_leading_wildcard = true the offline check lets a leading wildcard by, and the
    # server, which has not been told, still refuses it
    allowed = toml_for(run.session).replace(
        "allow_leading_wildcard = false", "allow_leading_wildcard = true"
    )
    with space(run, "allowed", allowed) as sp:
        sp.put(sp.rule("lead", {"query": "source:*01"}))
        offline = sp.cmd("validate", "query", "--platform", "graylog")
        run.expect(
            offline.exit_code == 0,
            "allow_leading_wildcard = true: the offline check passes",
            exit_code=offline.exit_code,
        )
        command = sp.cmd(*live)
        run.expect(
            command.exit_code == 1 and warned(command, "not allowed as first character"),
            "the server's own setting still decides: refused live",
            exit_code=command.exit_code,
        )
    # a disablement is not validated
    with space(run, "disable") as sp:
        good = sp.rule("good", {"query": "EventID:1"})
        sp.put(good)
        run.expect(sp.deploy().exit_code == 0, "a good rule deploys")
        broken = Rule(good.uuid, good.title, {"query": "EventID:1 AND ("}, status="DISABLED")
        sp.put(broken, message="e2e: disable with a broken query")
        command = sp.deploy()
        run.expect(
            command.exit_code == 0, "a disablement is not validated", message=command.get("message")
        )
        run.expect((sp.by_title(good) or {}).get("enabled") is False, "and unschedules it")


# ------------------------------------------------------------------------------------------
# query
# ------------------------------------------------------------------------------------------


def query_result(command: Any) -> dict[str, Any]:
    """The first tenant's result of a ``query`` document."""
    results = command.get("results", default=[]) or []
    return dict(results[0]) if results else {}


def query_options(run: Any) -> None:
    """``opentide query`` against the seed data: the window (``--from``/``--to``, ``--since``), a
    stream alias (``--index``, repeatable), ``--limit`` and ``truncated``, ``--rule`` and
    ``--file`` (the rule's own query and streams), a bad query and an unknown alias fail."""
    data = seed_data()
    per_day = data.PER_DAY
    start, end = iso(utc_midnight(1)), iso(utc_midnight(0))
    window = ("--from", start, "--to", end)
    with space(run, "query") as sp:
        sp.put()

        def ask(*args: str) -> tuple[Any, dict[str, Any]]:
            command = sp.cmd("query", "--platform", "graylog", *args)
            return command, query_result(command)

        command, result = ask("EventID:*", *window, "--index", "sysmon")
        run.expect(
            command.exit_code == 0 and result.get("row_count") == per_day["sysmon"],
            f"yesterday's sysmon stream holds {per_day['sysmon']} messages",
            row_count=result.get("row_count"),
            message=command.get("message"),
        )
        run.expect(result.get("truncated") is False, "not truncated")
        command, result = ask("EventID:3", *window, "--index", "network")
        run.expect(
            result.get("row_count") == per_day["network"],
            f"yesterday's network stream holds {per_day['network']}",
            row_count=result.get("row_count"),
        )
        command, result = ask("*", *window, "--index", "quiet")
        run.expect(
            command.exit_code == 0 and result.get("row_count") == 0,
            "the quiet stream holds none",
            row_count=result.get("row_count"),
        )
        command, result = ask("EventID:*", *window, "--index", "sysmon", "--index", "network")
        run.expect(
            result.get("row_count") == per_day["sysmon"],
            "two streams: a message on both is returned once",
            row_count=result.get("row_count"),
        )
        command, result = ask("EventID:*", *window)
        run.expect(
            result.get("row_count") == per_day["sysmon"],
            "the tenant's default stream (sysmon) applies without --index",
            row_count=result.get("row_count"),
        )
        for query, key, count in (
            ("EventID:1", "event_id_1", per_day["event_id_1"]),
            (MSHTA, "mshta", per_day["mshta"]),
            ("source:WS-03", "ws_03", per_day["ws_03"]),
            (POWERSHELL + " AND source:WS-03", "powershell_ws03", per_day["powershell_ws03"]),
        ):
            command, result = ask(query, *window)
            run.expect(
                result.get("row_count") == count,
                f"{key}: {count} rows",
                row_count=result.get("row_count"),
                query=query,
            )
        # the window
        two_days = ("--from", iso(utc_midnight(2)), "--to", end)
        command, result = ask("EventID:*", *two_days)
        run.expect(
            result.get("row_count") == 2 * per_day["sysmon"],
            "two days hold twice as many",
            row_count=result.get("row_count"),
        )
        command, result = ask("EventID:*", "--since", "10d", "--limit", "500")
        everything = len(data.DAYS) * per_day["sysmon"] + 1 + len(data.MESSAGES)
        run.expect(
            result.get("row_count") == everything,
            f"ten days hold every message ({everything})",
            row_count=result.get("row_count"),
        )
        command, result = ask("EventID:*", "--from", "now-2d", "--to", "now-1d")
        run.expect(command.exit_code == 0, "a relative window is accepted")
        # the limit
        command, result = ask("EventID:*", *window, "--limit", "3")
        run.expect(
            result.get("row_count") == 3 and result.get("truncated") is True,
            "--limit 3 returns three rows and says truncated",
            row_count=result.get("row_count"),
            truncated=result.get("truncated"),
        )
        run.expect(len(result.get("rows") or []) == 3, "and holds three rows")
        # failures
        command, result = ask("EventID:1 AND (", *window)
        run.expect(command.exit_code == 1, "a broken query exits 1", exit_code=command.exit_code)
        command, result = ask("EventID:*", *window, "--index", "nonesuch")
        run.expect(
            command.exit_code == 1 and "graylog_alias_unknown" in dump(command.json),
            "an unknown stream alias fails with graylog_alias_unknown",
            exit_code=command.exit_code,
        )
        # a rule's own query
        rule = sp.rule("net", {"query": "EventID:3", "streams": ["network"]})
        sp.put(rule)
        command, result = ask("--rule", rule.uuid, *window)
        run.expect(
            command.exit_code == 0 and result.get("row_count") == per_day["network"],
            "--rule runs the rule's query on the rule's streams",
            row_count=result.get("row_count"),
            message=command.get("message"),
        )
        run.expect(sp.titled() == 0, "a query saves nothing on the tenant")
        command, result = ask("--file", f"objects/rules/{rule.uuid}.yaml", *window)
        run.expect(
            result.get("row_count") == per_day["network"],
            "--file runs the query of the rule in a file",
            row_count=result.get("row_count"),
        )
        sp.workspace.write("q.lucene", "EventID:3\n")
        command, result = ask("--query-file", "q.lucene", *window, "--index", "network")
        run.expect(
            result.get("row_count") == per_day["network"],
            "--query-file reads the query from a file",
            row_count=result.get("row_count"),
        )


# ------------------------------------------------------------------------------------------
# backtest
# ------------------------------------------------------------------------------------------


def backtest_counts(run: Any) -> None:
    """``opentide backtest`` replays a rule over whole previous UTC days against Graylog's
    messages. The seed data says what each rule alerts: a filter raises one event per message per
    hop (a window longer than the interval counts a message in each hop it falls in), an
    aggregation ``count() > N`` one per group, a stream with no messages is ``no_data``, ``alert:
    false`` is skipped (``not_counted``), ``event_limit`` caps the events of a run."""
    cases: list[tuple[str, dict[str, Any], int, list[int], str]] = [
        # key, block, window days, daily alerts, status
        ("mshta", {"query": MSHTA, "streams": ["sysmon"]}, 3, [2, 2, 2], "within"),
        (
            "hop",
            {
                "query": MSHTA,
                "streams": ["sysmon"],
                "schedule": {"every": "5m", "window": "15m"},
            },
            3,
            [6, 6, 6],
            "over",
        ),
        (
            "group",
            {
                "query": "EventID:1",
                "streams": ["sysmon"],
                "schedule": {"every": "15m"},
                "aggregation": {"group_by": "source", "condition": "count() > 2"},
            },
            3,
            [1, 1, 1],
            "within",
        ),
        (
            "total",
            {
                "query": "EventID:1",
                "streams": ["sysmon"],
                "schedule": {"every": "1h"},
                "aggregation": {"condition": "count() > 0"},
            },
            3,
            [3, 3, 3],
            "within",
        ),
        (
            "cap",
            {"query": "EventID:1", "streams": ["sysmon"], "event_limit": 1},
            3,
            [4, 4, 4],
            "within",
        ),
        ("network", {"query": "EventID:3", "streams": ["network"]}, 3, [3, 3, 3], "within"),
        ("quiet", {"query": "EventID:*", "streams": ["quiet"]}, 3, [0, 0, 0], "no_data"),
        (
            "cron",
            {
                "query": MSHTA,
                "streams": ["sysmon"],
                "schedule": {"cron": "0 */10 * * * ?", "window": "10m"},
            },
            3,
            [2, 2, 2],
            "within",
        ),
    ]
    with space(run, "back") as sp:
        rules = {key: sp.rule(key, block) for key, block, *_ in cases}
        skipped = sp.rule("alert off", {"query": MSHTA, "streams": ["sysmon"], "alert": False})
        sp.put(*rules.values(), skipped)
        for key, _block, days, daily, status in cases:
            rule = rules[key]
            command = sp.cmd(
                "backtest", "--uuid", rule.uuid, "--platform", "graylog",
                "--window", f"{days}d", "--no-base",
            )  # fmt: skip
            result = (command.get("results", default=[]) or [{}])[0]
            run.expect(
                result.get("daily") == daily,
                f"{key}: alerts per day {daily}",
                daily=result.get("daily"),
                status=result.get("status"),
                reason=result.get("reason"),
                message=command.get("message"),
            )
            run.expect(
                result.get("status") == status,
                f"{key}: status {status}",
                status=result.get("status"),
                notes=result.get("notes"),
            )
            run.expect(
                result.get("fidelity") == "replayed",
                f"{key}: replayed",
                fidelity=result.get("fidelity"),
            )
            if status != "no_data":
                run.expect(
                    result.get("alerts") == sum(daily),
                    f"{key}: {sum(daily)} alerts in all",
                    alerts=result.get("alerts"),
                )
        command = sp.cmd(
            "backtest", "--uuid", skipped.uuid, "--platform", "graylog",
            "--window", "3d", "--no-base",
        )  # fmt: skip
        result = (command.get("results", default=[]) or [{}])[0]
        run.expect(
            result.get("status") == "skipped" and result.get("reason") == "not_counted",
            "alert: false is skipped, not_counted",
            result=dump(result),
        )
        run.expect(sp.titled() == 0, "a backtest saves nothing on the tenant")


# ------------------------------------------------------------------------------------------
# credentials
# ------------------------------------------------------------------------------------------


def auth(run: Any) -> None:
    """The credentials: the token is sent as Basic ``<token>:token``; a reader's token is refused
    by every command that needs more with nothing written (a deploy ends at the lookup by marker,
    ``graylog_rule_lookup_failed``, HTTP 403: the reader may read no definition, #4472); a
    revoked token is ``graylog_tenant_unauthorized`` (HTTP 401); a token written into the file
    instead of a ``$NAME`` fails the config; ``username`` and ``password`` are not setup keys."""
    ex = run.session.exports
    reader = {"GRAYLOG_TOKEN": ex["E2E_GRAYLOG_TOKEN_READER"]}
    with space(run, "reader", env=reader) as sp:
        rule = sp.rule("r", {"query": "EventID:1"})
        sp.put(rule)
        command = sp.deploy()
        run.expect(command.exit_code == 1, "a reader's deploy exits 1", exit_code=command.exit_code)
        run.expect(
            warned(command, "graylog_rule_lookup_failed"),
            "graylog_rule_lookup_failed",
            stderr=command.stderr[:300],
        )
        run.expect("403" in command.stderr + command.stdout, "and the message names HTTP 403")
        run.expect(sp.titled() == 0, "nothing is written")
        run.expect(sp.bound(rule) is None, "no state is written")
        validate = sp.cmd("validate", "query", "--live", "--platform", "graylog")
        run.expect(validate.exit_code == 1, "validate --live fails for a reader")
        asked = sp.cmd("query", "--platform", "graylog", "EventID:1", "--since", "1h")
        run.expect(asked.exit_code == 1, "query fails for a reader", exit_code=asked.exit_code)
        run.expect(
            "refused" in dump(asked.json).lower() or "403" in dump(asked.json),
            "and says Graylog refused it",
            message=asked.get("message"),
        )
        drift = sp.drift()
        run.expect(
            finding(drift, rule).get("state") in (None, "not_deployed"),
            "drift sees nothing deployed",
            finding=dump(finding(drift, rule)),
        )
    # a token that Graylog does not know
    username = "opentide-b"
    made = None
    try:
        made = graylog.create_token(ex, username, f"e2e revoked {uuid_module.uuid4().hex[:6]}")
    except Exception as error:
        run.note(token_not_revoked=str(error))
    if made is not None:
        token_id, token = made
        graylog.delete_token(ex, username, token_id)
        with space(run, "revoked", env={"GRAYLOG_TOKEN": token}) as sp:
            rule = sp.rule("r", {"query": "EventID:1"})
            sp.put(rule)
            command = sp.deploy()
            run.expect(command.exit_code == 1, "a revoked token fails", exit_code=command.exit_code)
            run.expect(
                warned(command, "graylog_tenant_unauthorized")
                and "401" in command.stderr + command.stdout,
                "graylog_tenant_unauthorized, HTTP 401",
                stderr=command.stderr[:300],
            )
            run.expect(sp.titled() == 0, "nothing is written")
    # the setup's keys: `validate`'s configuration check
    base = toml_for(run.session)
    literal = base.replace('token = "$GRAYLOG_TOKEN"', 'token = "not-a-placeholder"')
    with space(run, "literal", literal) as sp:
        sp.put(sp.rule("r", {"query": "EventID:1"}))
        command = sp.cmd("validate")
        issues = command.get("report", "issues", default=[]) or []
        run.expect(
            command.exit_code == 1 and any("setup.token" in str(i.get("message")) for i in issues),
            "a token written into the file instead of a $NAME fails validate",
            exit_code=command.exit_code,
            issues=dump([i.get("message") for i in issues]),
        )
        deploy = sp.deploy("--all")
        run.expect(
            deploy.exit_code == 1 and warned(deploy, "graylog_tenant_unauthorized"),
            "and deploy uses it as the token: HTTP 401, graylog_tenant_unauthorized",
            exit_code=deploy.exit_code,
        )
        run.expect(sp.titled() == 0, "nothing is written")
    keys = base.replace(
        "allow_leading_wildcard = false",
        'allow_leading_wildcard = false\nusername = "admin"\npassword = "admin"',
    )
    with space(run, "keys", keys) as sp:
        sp.put(sp.rule("r", {"query": "EventID:1"}))
        command = sp.cmd("validate")
        issues = command.get("report", "issues", default=[]) or []
        unknown = sorted(
            str(i.get("field_path", [""])[-1]) for i in issues if i.get("code") == "unknown_key"
        )
        run.expect(
            command.exit_code == 1 and unknown == ["password", "username"],
            "username and password are not setup keys (unknown_key): only the token",
            exit_code=command.exit_code,
            unknown=unknown,
        )


def permissions_documented(run: Any) -> None:
    """The documented least privilege (``graylog_forbidden`` in ``docs/cli/diagnostics.md``: create,
    read, edit and delete on event definitions and read on streams) is enough to deploy: deploy
    reads the server's version from ``GET /api/``, which needs no permission, not from
    ``GET /api/system`` (``system:read``, #4018)."""
    ex = run.session.exports
    scoped = {"GRAYLOG_TOKEN": ex["E2E_GRAYLOG_TOKEN_SCOPED"]}
    role = "e2e-event-definitions"
    original = graylog.role_permissions(ex, role)
    try:
        graylog.set_role_permissions(ex, role, [p for p in original if p != "system:read"])
        with space(run, "documented", env=scoped) as sp:
            rule = sp.rule("r", {"query": "EventID:1"})
            sp.put(rule)
            command = sp.deploy()
            run.expect(
                command.exit_code == 0,
                "the documented permissions are enough to deploy",
                exit_code=command.exit_code,
                stderr=command.stderr[:400],
            )
            run.expect(sp.by_title(rule) is not None, "the definition is written")
    finally:
        graylog.set_role_permissions(ex, role, original)


def permissions_unreadable(run: Any) -> None:
    """Graylog lists only the definitions a token may read, with HTTP 200, so neither an empty
    listing nor a short one says that a rule is not on the tenant (#4472). For a token that reads
    none, and for one that reads only another definition, ``doctor --live`` fails and a deploy
    whose state is lost is ``graylog_rule_lookup_failed`` with no second definition; with
    ``eventdefinitions:read`` the same deploy adopts the one there."""
    ex = run.session.exports
    scoped = {"GRAYLOG_TOKEN": ex["E2E_GRAYLOG_TOKEN_SCOPED"]}
    role = "e2e-event-definitions"
    read = "eventdefinitions:read"
    original = graylog.role_permissions(ex, role)
    with space(run, "unreadable") as made, space(run, "unreadable-lost", env=scoped) as lost:
        rule = made.rule("r", {"query": "EventID:1"})
        other = made.rule("other", {"query": "EventID:3"})
        made.put(rule, other)
        run.expect(made.deploy().exit_code == 0, "an administrator's deploy creates two rules")
        held = made.bound(rule)
        run.expect(held is not None, "the rule is bound")
        lost.put(rule)
        without = [p for p in original if p != read]
        try:
            for what, held_permissions in (
                ("no definition", without),
                ("another definition only", [*without, f"{read}:{made.bound(other)}"]),
            ):
                graylog.set_role_permissions(ex, role, held_permissions)
                doctor = lost.cmd("doctor", "--live")
                reached = [
                    check
                    for check in doctor.get("checks", default=[]) or []
                    if check.get("code") == "connectivity"
                ]
                run.expect(
                    doctor.exit_code == 1
                    and [check.get("status") for check in reached] == ["fail"]
                    and read in str(reached[0].get("message")),
                    f"reads {what}: doctor --live fails and names {read}",
                    exit_code=doctor.exit_code,
                    connectivity=dump(reached),
                )
                command = lost.deploy("--all")
                run.expect(
                    command.exit_code == 1 and warned(command, "graylog_rule_lookup_failed"),
                    f"reads {what}: the deploy is graylog_rule_lookup_failed",
                    exit_code=command.exit_code,
                    stderr=command.stderr[:400],
                )
                run.expect(made.titled() == 2, "no second definition", seen=made.titled())
                run.expect(lost.bound(rule) is None, "no state is written")
            graylog.set_role_permissions(ex, role, original)
            run.expect(lost.cmd("doctor", "--live").exit_code == 0, f"with {read} doctor passes")
            command = lost.deploy("--all")
            run.expect(
                command.exit_code == 0 and lost.bound(rule) == held,
                f"with {read} the deploy adopts the definition",
                exit_code=command.exit_code,
                stderr=command.stderr[:400],
            )
            run.expect(made.titled() == 2, "and creates none", seen=made.titled())
        finally:
            graylog.set_role_permissions(ex, role, original)


def permissions(run: Any) -> None:
    """A user with the documented set and ``system:read`` (which nothing needs) deploys, reads
    drift, validates and queries on the stream it may read, and is ``graylog_forbidden`` on
    another, writing nothing."""
    version = server_version(run)
    ex = run.session.exports
    scoped = {"GRAYLOG_TOKEN": ex["E2E_GRAYLOG_TOKEN_SCOPED"]}
    role = "e2e-event-definitions"
    original = graylog.role_permissions(ex, role)
    try:
        graylog.set_role_permissions(ex, role, sorted({*original, "system:read"}))
        with space(run, "scoped", env=scoped) as sp:
            ok = sp.rule("ok", {"query": "EventID:1"})
            other = sp.rule("other", {"query": "EventID:3", "streams": ["network"]})
            sp.put(ok)
            command = sp.deploy()
            run.expect(
                command.exit_code == 0,
                "the documented permissions and system:read deploy",
                stderr=command.stderr[:400],
            )
            run.expect(sp.by_title(ok) is not None, "the definition is written")
            expect_in_sync(run, sp, version, [ok], "scoped drift")
            validate = sp.cmd("validate", "query", "--live", "--platform", "graylog")
            run.expect(validate.exit_code == 0, "the scoped user validates live")
            asked = sp.cmd("query", "--platform", "graylog", "EventID:*", "--since", "10d")
            run.expect(asked.exit_code == 0, "and queries the stream it may read")
            sp.put(other)
            before = sp.titled()
            command = sp.deploy()
            run.expect(command.exit_code == 1, "a rule on a stream it may not read fails")
            run.expect(warned(command, "graylog_forbidden"), "graylog_forbidden")
            run.expect(sp.titled() == before, "and writes nothing")
    finally:
        graylog.set_role_permissions(ex, role, original)


# ------------------------------------------------------------------------------------------
# paging
# ------------------------------------------------------------------------------------------


def pagination(run: Any) -> None:
    """More definitions than one page of Graylog's list API: opentide deploys, reads them back
    for drift, and a tamper on the last one is found among them. The harness reads Graylog back
    with a page of 7 and with the default, and both give every definition."""
    version = server_version(run)
    ex = run.session.exports
    total = 24
    with space(run, "pages") as sp:
        rules = [
            sp.rule(f"{n:03d}", {"query": f"EventID:1 AND source:WS-{n:03d}"}) for n in range(total)
        ]
        sp.put(*rules)
        command = sp.deploy()
        run.expect(command.exit_code == 0, f"{total} rules deploy", message=command.get("message"))
        for per_page in (7, 100):
            items, pages = graylog.read_pages(ex, per_page)
            mine = [i for i in items if str(i.get("name", "")).startswith(sp.own_prefix)]
            run.expect(
                len(mine) == total,
                f"a page of {per_page}: all {total} definitions, {pages} pages",
                seen=len(mine),
            )
            if per_page == 7:
                run.expect(pages >= 4, "more than one page", pages=pages)
        run.expect(sp.titled() == total, "by title: all of them", seen=sp.titled())
        ids = {sp.bound(rule) for rule in rules}
        run.expect(len(ids) == total and None not in ids, "each rule is bound to an id of its own")
        expect_in_sync(run, sp, version, rules, "all of them")
        last = rules[-1]
        held = sp.by_title(last)
        if held is not None:
            graylog.tamper_path(ex, held["vendor_id"], "priority", 1)
            drift = sp.drift()
            named = [d.get("path") for d in finding(drift, last).get("differences") or []]
            run.expect("priority" in named, "a tamper on the last one is found", named=named)
        sp.workspace.write("x", "x")
        gone = [r.with_status("REMOVED") for r in rules]
        sp.put(*gone, message="e2e: delete all")
        command = sp.deploy("--allow-bulk")
        run.expect(command.exit_code == 0, "they are deleted again", message=command.get("message"))
        run.expect(sp.titled() == 0, "none is left", seen=sp.titled())


def drift_fresh_rule(run: Any) -> None:
    """A freshly deployed rule is in sync, whatever the server's version, with every member the
    block can carry: tags, ATT&CK techniques, an event summary and the Informational priority.
    Below 7.2 drift reports ``tags`` (https://github.com/opentidehq/opentide/issues/3994), the
    ATT&CK ids in the description and in an ``attack_techniques`` event field, below 7.1 the event
    summary template and the priority, because it compares the newest shape with what the older
    server holds (#3994)."""
    version = server_version(run)
    with space(run, "fresh") as sp:
        rule = sp.rule(
            "all",
            {"query": MSHTA, "summary": "mshta on ${source.source}", "priority": "Informational"},
            techniques=["T1218.005"],
        )
        deploy_and_compare(run, sp, [rule], version, what="a rule of every member")
        # the newest shape: nothing is left out for a version
        command = sp.drift()
        named = [
            str(d.get("path"))
            for f in finding_list(command, rule)
            for d in f.get("differences", [])
        ]
        run.expect(not named, "drift of a fresh rule names nothing", named=named, version=version)


def finding_list(command: Any, rule: Rule) -> list[dict[str, Any]]:
    """The drift findings of *rule*."""
    return [f for f in command.get("findings", default=[]) or [] if f.get("uuid") == rule.uuid]


def extra_steps() -> list[Any]:
    """The extra steps of this module, in the order they run."""
    table: list[tuple[str, Callable[[Any], None]]] = [
        ("graylog_lost_definition", lost_definition),
        ("graylog_two_tenants", two_tenants),
        ("graylog_validate_live", validate_live),
        ("graylog_query_options", query_options),
        ("graylog_backtest_counts", backtest_counts),
        ("graylog_auth", auth),
        ("graylog_permissions_documented", permissions_documented),
        ("graylog_permissions_unreadable", permissions_unreadable),
        ("graylog_permissions", permissions),
        ("graylog_pagination", pagination),
        ("graylog_drift_fresh_rule", drift_fresh_rule),
    ]
    return [ExtraStep(name, body) for name, body in table]
