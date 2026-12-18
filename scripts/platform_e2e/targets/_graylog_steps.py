"""The Graylog steps of the platform end-to-end tier, part one: what a deploy writes.

Every step here runs in a ``Space`` of its own (``_graylog_space``) against the tenant of the
container: it writes rules, shows the dry run, deploys, reads each definition back through
Graylog's own API and compares it field by field with the dry run's plan (adapted to the server's
version, ``_graylog_lib.adapt``) and with the values the specification says, runs drift, and for
the steps that tamper changes one member behind opentide's back, checks that drift names exactly
that member and that ``drift fix`` puts it back.

Drift on Graylog 6.3 reports every fresh rule drifted because the server returns no ``tags``
(https://github.com/opentidehq/opentide/issues/3994). So that the steps still prove what they
prove on 6.3, ``drift_problems`` leaves that one member out below 7.2; the step
``graylog_drift_in_sync`` is the one that holds the defect (a known failure of 6.3).
"""

from __future__ import annotations

import importlib.util
import re
from collections.abc import Callable, Mapping
from datetime import UTC, datetime
from typing import Any

from harness import REPO_ROOT, ExtraStep
from vendor import graylog

from targets import _graylog_lib as lib
from targets._graylog_space import Rule, Space, dump, space, toml_for

#: The member Graylog 6.3 and 7.0 and 7.1 never return, whose absence drift reports.
PATHS_BEFORE_7_2 = frozenset({"tags", "tactics_techniques"})

#: What Graylog adds to a series (``whole_number``, ``strategy``) and drift reports as a difference
#: of a fresh rule (TODO-ISSUE); only ``graylog_drift_series_defaults`` holds it against drift.
STREAM_ORDER = re.compile(r"^config\.(streams|stream_categories)\[\d+\]$")

SERIES_DEFAULTS = re.compile(r"^config\.series\[\d+\]\.(whole_number|strategy)$")

#: Both: what drift reports of a fresh rule and the steps that are not about it leave out.
KNOWN_DRIFT = re.compile(f"{STREAM_ORDER.pattern}|{SERIES_DEFAULTS.pattern}")

MSHTA = r"EventID:1 AND image_lc:/.*\\mshta\.exe/"
POWERSHELL = r"EventID:1 AND image_lc:/.*\\powershell\.exe/"


def seed_data() -> Any:
    """``containers/graylog/seed_data.py``, loaded by path (it is a sibling of the start script)."""
    path = REPO_ROOT / "scripts" / "platform_e2e" / "containers" / "graylog" / "seed_data.py"
    spec = importlib.util.spec_from_file_location("graylog_seed_data", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def midnight() -> float:
    """Today's 00:00 UTC as a unix time."""
    return datetime.now(UTC).replace(hour=0, minute=0, second=0, microsecond=0).timestamp()


def server_version(run: Any) -> lib.Version:
    """The version of the Graylog under test, from its own API."""
    return lib.parse_version(graylog.version(run.session.exports))


def drift_path(path: str) -> str:
    """A dotted member path as drift names it: ``config.series.1.type`` is
    ``config.series[1].type``."""
    return re.sub(r"\.(\d+)", r"[\1]", path)


def version_noise(version: lib.Version, rule: Rule) -> frozenset[str]:
    """What drift reports of a fresh *rule* on a server of this version, because it compares the
    newest shape with what an older server holds (TODO-ISSUE, with #3994, which is ``tags``):
    below 7.2 the ATT&CK ids in the description and an ``attack_techniques`` event field; below
    7.1 the event summary template and Informational, which is sent as Low."""
    paths: set[str] = set()
    if not lib.takes_tags(version):
        paths |= PATHS_BEFORE_7_2
        if rule.techniques:
            paths |= {"description", "field_spec.attack_techniques"}
    if not lib.takes_summary(version):
        if "summary" in rule.block:
            paths.add("event_summary_template")
        priority = rule.block.get("priority") or rule.severity
        if priority == "Informational":
            paths.add("priority")
    return frozenset(paths)


def drift_problems(
    sp: Space,
    version: lib.Version,
    rules: list[Rule],
    *,
    tenant: str | None = None,
    leave_out: re.Pattern[str] | None = None,
    known: bool = True,
) -> dict[str, list[str]]:
    """The members drift reports for *rules* (uuid to paths), leaving out the ones a server of
    this version cannot give back (``PATHS_BEFORE_7_2`` below 7.2: issue #3994)."""
    args = ("--tenant", tenant) if tenant else ()
    command = sp.drift(*args)
    wanted = {rule.uuid for rule in rules}
    by_uuid = {rule.uuid: rule for rule in rules}
    problems: dict[str, list[str]] = {}
    for finding in command.get("findings", default=[]) or []:
        if finding.get("uuid") not in wanted:
            continue
        paths = [str(d.get("path")) for d in finding.get("differences") or []]
        noise = version_noise(version, by_uuid[finding["uuid"]])
        paths = [p for p in paths if p not in noise]
        if leave_out is not None:
            paths = [p for p in paths if not leave_out.match(p)]
        if known:
            paths = [p for p in paths if not KNOWN_DRIFT.match(p)]
        if paths or finding.get("state") != "drifted":
            problems[finding["uuid"]] = paths or [f"state {finding.get('state')}"]
    return problems


def deploy_and_compare(
    run: Any, sp: Space, rules: list[Rule], version: lib.Version, *, what: str
) -> dict[str, dict[str, Any]]:
    """Write *rules*, show the dry run, deploy, and read each definition back: the dry run
    sends nothing, every rule is created, the id deployment state records is the one Graylog gives
    the title, and the definition equals the plan (adapted to the version) member by member.
    Returns the definitions Graylog holds, by uuid."""
    before = sp.titled()
    sp.put(*rules, message=f"e2e: {what}")
    dry = sp.deploy("--dry-run")
    run.expect(dry.exit_code == 0, f"{what}: the dry run exits 0", exit_code=dry.exit_code)
    run.expect(sp.titled() == before, f"{what}: the dry run created nothing")
    plans = {rule.uuid: sp.entity(dry, rule) for rule in rules}
    for rule in rules:
        run.expect(plans[rule.uuid] is not None, f"{what}: {rule.title}: the dry run has a body")
    command = sp.deploy()
    run.expect(
        command.exit_code == 0,
        f"{what}: deploy exits 0",
        exit_code=command.exit_code,
        message=command.get("message"),
    )
    found: dict[str, dict[str, Any]] = {}
    for rule in rules:
        row = sp.row(command, rule)
        run.expect(
            row.get("status") == "deployed" and row.get("action") == "create",
            f"{what}: {rule.title}: created",
            row=dump(row),
        )
        held = sp.by_title(rule)
        if not run.expect(held is not None, f"{what}: {rule.title}: Graylog holds it"):
            continue
        assert held is not None
        found[rule.uuid] = held
        run.expect(
            sp.bound(rule) == held["vendor_id"],
            f"{what}: {rule.title}: deployment state records Graylog's id",
            recorded=sp.bound(rule),
            held=held["vendor_id"],
        )
        run.expect(held["enabled"], f"{what}: {rule.title}: scheduled")
        plan = plans[rule.uuid]
        if plan is not None:
            for difference in lib.diff(lib.adapt(plan, version), held["raw"]):
                run.expect(False, f"{what}: {rule.title}: held differs from the plan: {difference}")
    return found


def expect_in_sync(
    run: Any,
    sp: Space,
    version: lib.Version,
    rules: list[Rule],
    what: str,
    *,
    leave_out: re.Pattern[str] | None = None,
    known: bool = True,
) -> None:
    """Drift names nothing for *rules* (but what ``drift_problems`` leaves out)."""
    problems = drift_problems(sp, version, rules, leave_out=leave_out, known=known)
    run.expect(not problems, f"{what}: drift is in sync", problems=dump(problems))


def under(path: str, wanted: str) -> bool:
    """Whether the drift path *path* is *wanted* or a member of it (``config.streams[0]``)."""
    return path == wanted or path.startswith((wanted + ".", wanted + "["))


def tamper_and_fix(
    run: Any,
    sp: Space,
    version: lib.Version,
    rule: Rule,
    path: str,
    value: Any,
    *,
    names: str | None = None,
    what: str,
    action: Callable[[], Any] | None = None,
) -> None:
    """Change one member of the definition behind opentide's back; drift must name that member
    and nothing else of the rule; ``drift fix`` must put the definition back as it was."""
    ex = run.session.exports
    held = sp.by_title(rule)
    if not run.expect(held is not None, f"{what}: the definition is there to change"):
        return
    assert held is not None
    before = held["raw"]
    try:
        change = action() if action else graylog.tamper_path(ex, held["vendor_id"], path, value)
    except Exception as error:
        run.expect(False, f"{what}: the tamper of {path} was refused: {error}")
        return
    wanted = drift_path(names or path)
    command = sp.drift()
    noise = version_noise(version, rule)
    named = [p for p in lib_paths(command, rule) if p not in noise or under(p, wanted)]
    run.expect(command.exit_code == 1, f"{what}: drift exits 1", exit_code=command.exit_code)
    run.expect(
        any(under(p, wanted) for p in named),
        f"{what}: drift names {wanted}",
        named=named,
        change=dump(change),
    )
    run.expect(
        all(under(p, wanted) for p in named),
        f"{what}: drift names nothing else",
        named=named,
    )
    fix = sp.fix()
    mine = [f for f in fix.get("fixes", default=[]) or [] if f.get("uuid") == rule.uuid]
    run.expect(
        fix.exit_code == 0 and len(mine) == 1 and mine[0].get("result") == "applied",
        f"{what}: drift fix puts it back",
        exit_code=fix.exit_code,
        fix=dump(mine),
    )
    after = sp.by_title(rule)
    if run.expect(after is not None, f"{what}: the definition is still there after the fix"):
        assert after is not None
        run.expect(
            after["vendor_id"] == held["vendor_id"],
            f"{what}: the fix updates the definition, it does not replace it",
        )
        for difference in lib.diff(_comparable(before), after["raw"]):
            run.expect(False, f"{what}: after the fix: {difference}")
    expect_in_sync(run, sp, version, [rule], f"{what}: after the fix")


def _comparable(raw: Mapping[str, Any]) -> dict[str, Any]:
    """A held definition as a *sent* one: what Graylog added of its own left out."""
    return {k: v for k, v in raw.items() if k not in lib.SERVER_KEYS}


def lib_paths(command: Any, rule: Rule) -> list[str]:
    """The paths of the differences of *rule* in a drift document."""
    return lib.paths_named(command.get("findings", default=[]) or [], rule.uuid)


# ------------------------------------------------------------------------------------------
# the steps
# ------------------------------------------------------------------------------------------


def seed(run: Any) -> None:
    """Graylog holds the messages ``seed_data.py`` says: per previous day, per stream, per query.
    Every count the query and backtest steps assert is derived from them, so this is the one
    place a change of the data is caught."""
    data = seed_data()
    ex = run.session.exports
    streams = {
        "sysmon": ex["E2E_GRAYLOG_STREAM_ID"],
        "network": ex["E2E_GRAYLOG_STREAM2_ID"],
        "quiet": ex["E2E_GRAYLOG_STREAM_QUIET_ID"],
    }
    today = midnight()
    expected = data.PER_DAY
    for day in data.DAYS:
        start, end = today - day * 86400, today - (day - 1) * 86400
        checks = [
            ("sysmon", "EventID:*", expected["sysmon"]),
            ("network", "EventID:*", expected["network"]),
            ("quiet", "*", 0),
            ("sysmon", "EventID:1", expected["event_id_1"]),
            ("sysmon", MSHTA, expected["mshta"]),
            ("sysmon", "source:WS-03", expected["ws_03"]),
            ("sysmon", POWERSHELL + " AND source:WS-03", expected["powershell_ws03"]),
        ]
        for stream, query, count in checks:
            seen = graylog.count_messages(ex, query, [streams[stream]], start, end)
            run.expect(
                seen == count,
                f"day -{day}: {count} messages of {query!r} in {stream}",
                seen=seen,
            )
    start = today - data.NOISE_DAY * 86400
    run.expect(
        graylog.count_messages(ex, "EventID:*", [streams["sysmon"]], start, start + 86400) == 1,
        f"day -{data.NOISE_DAY} holds one noise message",
    )
    run.expect(
        graylog.count_messages(ex, "EventID:*", [streams["sysmon"]], today, today + 86400)
        == len(data.MESSAGES),
        "today holds the recent messages",
    )


def filter_fields(run: Any) -> None:
    """A Filter definition that sets every field of the block that applies to one, the three of
    them it can set twice (a second stream, a second notification, a title of its own)."""
    version = server_version(run)
    with space(run, "filter") as sp:
        title = f"{sp.title_prefix} filter all fields"
        description = "Line one\n   of  the description,\n\n and a   third."
        rule = sp.rule(
            "all",
            {
                "name": title,
                "query": MSHTA + " AND NOT User:bob",
                "priority": "Critical",
                "alert": True,
                "tags": ["Office", "Initial Access!"],
                "streams": ["sysmon", "network"],
                "schedule": {"every": "10m", "window": "30m"},
                "event_limit": 25,
                "event_fields": {
                    "host": "source",
                    "acct": "${source.User}@${source.Domain}",
                    "const": {"template": "LOLBin"},
                    "owner": {"lookup": {"table": "asset-owners", "key_field": "source"}},
                },
                "event_key": ["host", "acct"],
                "notifications": ["soc-slack", "pager"],
                "grace_period": "45m",
                "backlog": 7,
                "summary": "mshta on ${source.source}",
                "remediation": "Isolate the host.",
            },
            description=description,
            techniques=["T1218.005"],
            severity="Low",
        )
        found = deploy_and_compare(run, sp, [rule], version, what="filter")
        held = found.get(rule.uuid)
        if held is None:
            return
        raw = held["raw"]
        config = raw.get("config", {})
        ex = run.session.exports
        run.expect(raw.get("title") == title, "the title is the block's name")
        run.expect(
            raw.get("description")
            == "Line one of the description, and a third."
            + ("" if lib.takes_tags(version) else "\n\nATT&CK: T1218.005, TA0005"),
            "the description's white space is collapsed (ATT&CK ids follow below 7.2)",
            description=raw.get("description"),
        )
        run.expect(raw.get("priority") == 4, "the block's priority (Critical) beats the severity")
        run.expect(raw.get("alert") is True, "alert")
        run.expect(config.get("type") == "aggregation-v1", "a filter is an aggregation-v1 too")
        run.expect(config.get("query") == rule.block["query"], "the query verbatim")
        run.expect(
            sorted(config.get("streams") or [])
            == sorted([ex["E2E_GRAYLOG_STREAM_ID"], ex["E2E_GRAYLOG_STREAM2_ID"]]),
            "both streams",
            streams=config.get("streams"),
        )
        run.expect(config.get("search_within_ms") == 1_800_000, "window 30m")
        run.expect(config.get("execute_every_ms") == 600_000, "every 10m")
        run.expect(config.get("use_cron_scheduling") is False, "no cron")
        run.expect(config.get("event_limit") == 25, "event_limit")
        run.expect(not config.get("series") and not config.get("group_by"), "no aggregation")
        run.expect(
            raw.get("notifications", [{}])[0].get("notification_id")
            == ex["E2E_GRAYLOG_NOTIFICATION_ID"]
            and raw.get("notifications", [{}, {}])[1].get("notification_id")
            == ex["E2E_GRAYLOG_NOTIFICATION2_ID"],
            "both notifications, in the block's order",
        )
        run.expect(
            raw.get("notification_settings", {}).get("grace_period_ms") == 2_700_000
            and raw.get("notification_settings", {}).get("backlog_size") == 7,
            "grace period 45m and backlog 7",
        )
        run.expect(raw.get("key_spec") == ["host", "acct"], "the event key")
        spec = raw.get("field_spec", {})
        run.expect(
            set(spec) >= {"host", "acct", "const", "owner"}, "the event fields", fields=list(spec)
        )
        templates = {
            name: (field.get("providers") or [{}])[0].get("template")
            for name, field in spec.items()
        }
        run.expect(templates.get("host") == "${source.source}", "a bare field is ${source.field}")
        run.expect(
            templates.get("acct") == "${source.User}@${source.Domain}", "a template as written"
        )
        run.expect(templates.get("const") == "LOLBin", "a constant template as written")
        owner = (spec.get("owner", {}).get("providers") or [{}])[0]
        run.expect(
            owner.get("type") == "lookup-v1"
            and owner.get("table_name") == "asset-owners"
            and owner.get("key_field") == "source",
            "a lookup provider",
            owner=owner,
        )
        run.expect(raw.get("remediation_steps") == "Isolate the host.", "remediation")
        if lib.takes_summary(version):
            run.expect(raw.get("event_summary_template") == rule.block["summary"], "summary")
        else:
            run.expect("event_summary_template" not in raw, "no summary template before 7.1")
        if lib.takes_tags(version):
            tags = set(raw.get("tags") or [])
            wanted = {
                "opentide",
                f"opentide.{rule.uuid}",
                "office",
                "initial-access-",
                "managed-by-opentide",
            }
            run.expect(
                tags == wanted,
                "tags: the block's, opentide's, the rule's, the tenant's",
                tags=sorted(tags),
            )
            run.expect(
                {"T1218.005", "TA0005"} <= set(raw.get("tactics_techniques") or []),
                "ATT&CK technique and its tactic",
                ids=raw.get("tactics_techniques"),
            )
        else:
            run.expect("tags" not in raw or not raw["tags"], "no tags before 7.2")
        expect_in_sync(run, sp, version, [rule], "filter")


def warned(command: Any, code: str) -> bool:
    """Whether a run said *code* (a deploy puts its warnings in the document and on stderr)."""
    return code in command.stderr or code in command.stdout


FUNCTIONS = (
    "avg",
    "card",
    "count",
    "latest",
    "max",
    "min",
    "percentage",
    "percentile",
    "stddev",
    "sum",
    "sumofsquares",
    "variance",
)


def aggregation_functions(run: Any) -> None:
    """Every aggregation function of the grammar, every comparison operator, ``AND``, ``OR``,
    ``NOT`` and parentheses, a decimal and a negative threshold, a group by two fields and none:
    the series Graylog holds are the ones the condition calls (one per distinct call, in the order
    of first appearance), and the condition tree is the grammar's."""
    version = server_version(run)
    condition_all = (
        "count() > 1 OR count(User) >= 2 OR (avg(bytes) < 3.5 AND NOT sum(bytes) <= 100) "
        "OR card(User) == 2 OR latest(EventID) > 0 OR max(EventID) >= 1 OR min(delta) > -3 "
        "OR percentage(User) > 50 OR percentile(bytes, 95) > 10 OR stddev(bytes) > 1 "
        "OR sumofsquares(bytes) > 2 OR variance(bytes) > 3 OR count() > 1"
    )
    with space(run, "agg") as sp:
        everything = sp.rule(
            "functions",
            {
                "query": "EventID:1",
                "aggregation": {"group_by": ["source", "User"], "condition": condition_all},
                "schedule": {"every": "5m", "window": "15m"},
            },
        )
        nested = sp.rule(
            "nested",
            {
                "query": "EventID:1",
                "aggregation": {
                    "group_by": "source",
                    "condition": "NOT (count() < 5 AND NOT (avg(bytes) <= 1.5)) OR "
                    "((card(User) >= 1) AND (max(bytes) > 0 OR min(bytes) == 0))",
                },
            },
        )
        ungrouped = sp.rule(
            "ungrouped", {"query": "EventID:1", "aggregation": {"condition": "count() > 10"}}
        )
        rules = [everything, nested, ungrouped]
        found = deploy_and_compare(run, sp, rules, version, what="aggregation")
        held = found.get(everything.uuid)
        if held is not None:
            config = held["raw"]["config"]
            series = config.get("series") or []
            ids = [item.get("id") for item in series]
            run.expect(
                ids
                == [
                    "count-",
                    "count-User",
                    "avg-bytes",
                    "sum-bytes",
                    "card-User",
                    "latest-EventID",
                    "max-EventID",
                    "min-delta",
                    "percentage-User",
                    "percentile-bytes-95",
                    "stddev-bytes",
                    "sumofsquares-bytes",
                    "variance-bytes",
                ],
                "one series per distinct call, in the order of first appearance",
                ids=ids,
            )
            run.expect(
                {item.get("type") for item in series} == set(FUNCTIONS),
                "all twelve functions are series",
                types=sorted({item.get("type") for item in series}),
            )
            percentile = next((i for i in series if i.get("type") == "percentile"), {})
            run.expect(
                percentile.get("percentile") == 95 and percentile.get("field") == "bytes",
                "a percentile carries its percentile and field",
                series=percentile,
            )
            run.expect(config.get("group_by") == ["source", "User"], "grouped by two fields")
            expression = config.get("conditions", {}).get("expression", {})
            run.expect(expression.get("expr") == "||", "OR is ||", expr=expression.get("expr"))
            run.expect(config.get("event_limit") in (0, None), "an aggregation has no event limit")
        held = found.get(nested.uuid)
        if held is not None:
            expression = held["raw"]["config"]["conditions"]["expression"]
            run.expect(expression.get("expr") == "||", "NOT (...) OR (...): the top is ||")
            run.expect(
                expression.get("left", {}).get("expr") == "!",
                "NOT is !",
                left=dump(expression.get("left")),
            )
        held = found.get(ungrouped.uuid)
        if held is not None:
            run.expect(not held["raw"]["config"].get("group_by"), "no group by")
        expect_in_sync(run, sp, version, rules, "aggregation", leave_out=SERIES_DEFAULTS)


def drift_series_defaults(run: Any) -> None:
    """A fresh aggregation rule whose condition calls ``avg`` or ``percentage`` is in sync. Graylog
    writes ``whole_number: false`` on an ``avg`` series and ``strategy: COUNT`` on a
    ``percentage`` one, which the specification (drift read-back, "Defaults Graylog writes") does
    not list: drift reports both as differences."""
    version = server_version(run)
    with space(run, "series") as sp:
        rule = sp.rule(
            "avg",
            {
                "query": "EventID:1",
                "aggregation": {"condition": "avg(bytes) > 1 OR percentage(User) > 5"},
            },
        )
        deploy_and_compare(run, sp, [rule], version, what="series defaults")
        expect_in_sync(run, sp, version, [rule], "avg and percentage series", known=False)


def priority_mapping(run: Any) -> None:
    """The rule's severity, or the block's own ``priority``, is Graylog's priority number: 0
    Informational (1 before 7.1, with ``graylog_priority_collapsed``), 1 Low, 2 Medium, 3 High,
    4 Critical; a rule with neither is Medium. Drift agrees with every one of them."""
    version = server_version(run)
    informational = lib.informational(version)
    with space(run, "prio") as sp:
        wanted: dict[str, int] = {}
        rules: list[Rule] = []
        for severity, number in (
            ("Informational", informational),
            ("Low", 1),
            ("Medium", 2),
            ("High", 3),
            ("Critical", 4),
        ):
            rule = sp.rule(f"sev {severity}", {"query": "EventID:1"}, severity=severity)
            wanted[rule.uuid] = number
            rules.append(rule)
        for priority, severity, number in (
            ("Informational", "Critical", informational),
            ("Low", "Critical", 1),
            ("Critical", "Low", 4),
        ):
            rule = sp.rule(
                f"block {priority}", {"query": "EventID:1", "priority": priority}, severity=severity
            )
            wanted[rule.uuid] = number
            rules.append(rule)
        none = sp.rule("no severity", {"query": "EventID:1"}, severity=None)
        wanted[none.uuid] = 2
        rules.append(none)
        sp.put(*rules)
        dry = sp.deploy("--dry-run")
        run.expect(dry.exit_code == 0, "the dry run exits 0")
        command = sp.deploy()
        run.expect(command.exit_code == 0, "deploy exits 0", message=command.get("message"))
        for rule in rules:
            held = sp.by_title(rule)
            if run.expect(held is not None, f"{rule.title} is held"):
                assert held is not None
                run.expect(
                    held["priority"] == wanted[rule.uuid],
                    f"{rule.title}: priority {wanted[rule.uuid]}",
                    held=held["priority"],
                )
        run.expect(
            warned(command, "graylog_priority_collapsed") == (informational == 1),
            "Informational below 7.1 is sent as Low and says graylog_priority_collapsed",
            version=version,
        )
        expect_in_sync(run, sp, version, rules, "priorities")
        unlisted = sp.rule("bad", {"query": "EventID:1", "priority": "Urgent"})
        sp.put(unlisted, message="e2e: a priority that is not one")
        refused = sp.cmd("validate")
        run.expect(
            refused.exit_code == 1 and "graylog_priority" in refused.stdout,
            "an unknown priority fails validate as graylog_priority",
            exit_code=refused.exit_code,
        )
        run.expect(
            sp.by_title(unlisted) is None, "and nothing was deployed for it: validate only reads"
        )


def schedule(run: Any) -> None:
    """``schedule``: the default, ``every`` alone, ``every`` with a window shorter and longer than
    it, ``cron`` with and without a zone, seconds and days; switching a definition from
    ``every`` to ``cron`` and back through an update leaves what the new block says."""
    version = server_version(run)
    cases: dict[str, tuple[dict[str, Any], dict[str, Any]]] = {
        "default": ({}, {"search_within_ms": 300_000, "execute_every_ms": 300_000, "cron": False}),
        "every": (
            {"schedule": {"every": "1h"}},
            {"search_within_ms": 3_600_000, "execute_every_ms": 3_600_000, "cron": False},
        ),
        "overlap": (
            {"schedule": {"every": "5m", "window": "1h"}},
            {"search_within_ms": 3_600_000, "execute_every_ms": 300_000, "cron": False},
        ),
        "gap": (
            {"schedule": {"every": "10m", "window": "5m"}},
            {"search_within_ms": 300_000, "execute_every_ms": 600_000, "cron": False},
        ),
        "units": (
            {"schedule": {"every": "90s", "window": "2d"}},
            {"search_within_ms": 172_800_000, "execute_every_ms": 90_000, "cron": False},
        ),
        "cron": (
            {"schedule": {"cron": "0 */15 * * * ?", "window": "15m"}},
            {
                "search_within_ms": 900_000,
                "execute_every_ms": 900_000,
                "cron": True,
                "cron_expression": "0 */15 * * * ?",
                "cron_timezone": "UTC",
            },
        ),
        "cron_zone": (
            {
                "schedule": {
                    "cron": "0 30 8 ? * MON-FRI",
                    "window": "1h",
                    "timezone": "Europe/Paris",
                }
            },
            {
                "search_within_ms": 3_600_000,
                "execute_every_ms": 3_600_000,
                "cron": True,
                "cron_expression": "0 30 8 ? * MON-FRI",
                "cron_timezone": "Europe/Paris",
            },
        ),
    }
    with space(run, "sched") as sp:
        made: dict[str, Rule] = {}
        for key, (extra, _) in cases.items():
            made[key] = sp.rule(key, {"query": "EventID:1", **extra})
        found = deploy_and_compare(run, sp, list(made.values()), version, what="schedule")
        for key, (_, config) in cases.items():
            held = found.get(made[key].uuid)
            if held is None:
                continue
            seen = held["raw"]["config"]
            for name in ("search_within_ms", "execute_every_ms"):
                run.expect(seen.get(name) == config[name], f"{key}: {name}", seen=seen.get(name))
            run.expect(seen.get("use_cron_scheduling") is config["cron"], f"{key}: cron or not")
            for name in ("cron_expression", "cron_timezone"):
                if name in config:
                    run.expect(
                        seen.get(name) == config[name], f"{key}: {name}", seen=seen.get(name)
                    )
        run.expect(
            warned(sp.cmd("validate"), "graylog_overlapping_window"),
            "a window longer than the interval of a filter is advised (graylog_overlapping_window)",
        )
        expect_in_sync(run, sp, version, list(made.values()), "schedule")
        # every -> cron -> every, by update
        moving = made["every"]
        as_cron = Rule(
            moving.uuid,
            moving.title,
            {"query": "EventID:1", "schedule": {"cron": "0 0 * * * ?", "window": "30m"}},
        )
        sp.put(as_cron, message="e2e: to cron")
        command = sp.deploy()
        run.expect(sp.row(command, as_cron).get("action") == "update", "the move to cron updates")
        seen = (sp.held(as_cron) or {}).get("raw", {}).get("config", {})
        run.expect(
            seen.get("use_cron_scheduling") is True
            and seen.get("cron_expression") == "0 0 * * * ?",
            "now on cron",
        )
        run.expect(seen.get("execute_every_ms") == 1_800_000, "its interval is the window's")
        expect_in_sync(run, sp, version, [as_cron], "on cron")
        sp.put(moving, message="e2e: back to every")
        back = sp.deploy()
        run.expect(sp.row(back, moving).get("action") == "update", "the move back updates")
        seen = (sp.held(moving) or {}).get("raw", {}).get("config", {})
        run.expect(
            seen.get("use_cron_scheduling") is False and not seen.get("cron_expression"),
            "back on an interval, the cron expression is gone",
            seen=dump(seen),
        )
        run.expect(seen.get("execute_every_ms") == 3_600_000, "every 1h again")
        expect_in_sync(run, sp, version, [moving], "back on every")
        for path, value in (
            ("config.execute_every_ms", 61_000),
            ("config.search_within_ms", 61_000),
            ("config.cron_expression", "0 0 1 * * ?"),
            ("config.cron_timezone", "Asia/Tokyo"),
        ):
            tamper_and_fix(
                run,
                sp,
                version,
                made["cron"] if "cron_" in path else made["every"],
                path,
                value,
                what=f"schedule tamper {path}",
            )


def streams(run: Any) -> None:
    """Streams: by alias, several, the tenant's default when the block names none, none at all
    (every stream the token can read, advised as ``graylog_all_streams``), a stream category, an
    alias the tenant lacks (``graylog_alias_unknown``: refused before any request, nothing
    written, no state), a raw stream id in place of an alias (the same refusal), and a stream id
    Graylog does not know, which Graylog itself accepts."""
    version = server_version(run)
    ex = run.session.exports
    sysmon, network, quiet = (
        ex["E2E_GRAYLOG_STREAM_ID"],
        ex["E2E_GRAYLOG_STREAM2_ID"],
        ex["E2E_GRAYLOG_STREAM_QUIET_ID"],
    )
    ghost = "0123456789abcdef01234567"
    toml = toml_for(
        run.session,
        [
            {
                "name": "lab",
                "stream_ids": {
                    "sysmon": sysmon,
                    "network": network,
                    "quiet": quiet,
                    "ghost": ghost,
                },
            }
        ],
    )
    with space(run, "streams", toml) as sp:
        wanted: dict[str, list[str]] = {}
        rules: list[Rule] = []
        for key, block, ids in (
            ("alias", {"streams": ["sysmon"]}, [sysmon]),
            ("string", {"streams": "network"}, [network]),
            ("several", {"streams": ["network", "sysmon", "quiet"]}, [network, sysmon, quiet]),
            ("tenant default", {}, [sysmon]),
            ("categories", {"stream_categories": ["windows", "linux"]}, [sysmon]),
            ("ghost id", {"streams": ["ghost"]}, [ghost]),
        ):
            rule = sp.rule(key, {"query": "EventID:1", **block})
            wanted[rule.uuid] = ids
            rules.append(rule)
        found = deploy_and_compare(run, sp, rules, version, what="streams")
        for rule in rules:
            held = found.get(rule.uuid)
            if held is not None:
                run.expect(
                    sorted(held["raw"]["config"]["streams"]) == sorted(wanted[rule.uuid]),
                    f"{rule.title}: streams (Graylog keeps them as a set)",
                    seen=held["raw"]["config"]["streams"],
                )
        categories = found.get(rules[4].uuid)
        if categories is not None:
            run.expect(
                sorted(categories["raw"]["config"].get("stream_categories") or [])
                == ["linux", "windows"],
                "stream categories as written",
            )
        run.note(
            ghost_stream_accepted=found.get(rules[5].uuid) is not None,
            ghost_stream_remark="Graylog creates a definition for a stream id it does not know",
        )
        expect_in_sync(run, sp, version, rules, "streams", leave_out=STREAM_ORDER)
        # a tenant with no default stream and a block with none
        wide_toml = toml_for(run.session, [{"name": "lab", "streams": []}])
    with space(run, "wide", wide_toml) as wide:
        rule = wide.rule("none", {"query": "EventID:1"})
        found = deploy_and_compare(run, wide, [rule], version, what="no stream")
        validated = wide.cmd("validate")
        run.expect(
            warned(validated, "graylog_all_streams"),
            "no stream anywhere is advised: graylog_all_streams",
        )
        held = found.get(rule.uuid)
        if held is not None:
            run.expect(held["raw"]["config"]["streams"] == [], "no stream: every stream")
        expect_in_sync(run, wide, version, [rule], "no stream")
    with space(run, "refused", toml) as sp:
        unknown = sp.rule("unknown alias", {"query": "EventID:1", "streams": ["nowhere"]})
        raw_id = sp.rule("raw id", {"query": "EventID:1", "streams": [sysmon]})
        sp.put(unknown, raw_id)
        for rule, label in ((unknown, "an alias the tenant lacks"), (raw_id, "a raw stream id")):
            dry = sp.deploy("--dry-run", "--all")
            run.expect(dry.exit_code != 0, f"{label}: the dry run refuses it too")
            command = sp.deploy("--all")
            row = sp.row(command, rule)
            run.expect(
                command.exit_code == 1, f"{label}: deploy exits 1", exit_code=command.exit_code
            )
            run.expect(
                row.get("status") == "failed" and warned(command, "graylog_alias_unknown"),
                f"{label}: graylog_alias_unknown",
                row=dump(row),
            )
            run.expect(sp.by_title(rule) is None, f"{label}: nothing was written to Graylog")
            run.expect(sp.bound(rule) is None, f"{label}: no id was recorded")
            sp.remove(rule)
            sp.commit("e2e: drop it")


def drift_stream_order(run: Any) -> None:
    """A fresh rule that names several streams, or categories, is in sync. Graylog keeps both as
    sets and answers them sorted; a rule that lists them in another order reads as drifted."""
    version = server_version(run)
    ex = run.session.exports
    with space(run, "order") as sp:
        rule = sp.rule(
            "unsorted",
            {
                "query": "EventID:1",
                "streams": ["network", "sysmon"],
                "stream_categories": ["windows", "linux"],
            },
        )
        found = deploy_and_compare(run, sp, [rule], version, what="stream order")
        held = found.get(rule.uuid)
        if held is not None:
            run.note(streams_held=held["raw"]["config"]["streams"])
        run.expect(
            ex["E2E_GRAYLOG_STREAM2_ID"] > ex["E2E_GRAYLOG_STREAM_ID"],
            "the network stream sorts after sysmon: the block's order is not the sorted one",
        )
        expect_in_sync(
            run, sp, version, [rule], "streams and categories in the block's order", known=False
        )


def notifications(run: Any) -> None:
    """Notifications: none, one by alias, two in the block's order, an alias the tenant lacks
    (``graylog_alias_unknown``, nothing written), and one removed from the file on an update (the
    definition no longer notifies it)."""
    version = server_version(run)
    ex = run.session.exports
    slack, pager = ex["E2E_GRAYLOG_NOTIFICATION_ID"], ex["E2E_GRAYLOG_NOTIFICATION2_ID"]
    with space(run, "notify") as sp:
        none = sp.rule("none", {"query": "EventID:1"})
        one = sp.rule("one", {"query": "EventID:1", "notifications": "soc-slack"})
        two = sp.rule("two", {"query": "EventID:1", "notifications": ["pager", "soc-slack"]})
        found = deploy_and_compare(run, sp, [none, one, two], version, what="notifications")
        for rule, ids in ((none, []), (one, [slack]), (two, [pager, slack])):
            held = found.get(rule.uuid)
            if held is not None:
                seen = [n.get("notification_id") for n in held["raw"].get("notifications") or []]
                run.expect(seen == ids, f"{rule.title}: notifications", seen=seen)
        expect_in_sync(run, sp, version, [none, one, two], "notifications")
        fewer = Rule(two.uuid, two.title, {"query": "EventID:1", "notifications": ["pager"]})
        sp.put(fewer, message="e2e: one notification fewer")
        command = sp.deploy()
        run.expect(sp.row(command, fewer).get("action") == "update", "dropping one updates")
        seen = [
            n.get("notification_id")
            for n in (sp.held(fewer) or {}).get("raw", {}).get("notifications", [])
        ]
        run.expect(seen == [pager], "the other is still notified", seen=seen)
        dropped = Rule(two.uuid, two.title, {"query": "EventID:1"})
        sp.put(dropped, message="e2e: none")
        sp.deploy()
        run.expect(
            not (sp.held(dropped) or {}).get("raw", {}).get("notifications"),
            "dropping them all leaves none",
        )
        expect_in_sync(run, sp, version, [dropped], "no notification")
        missing = sp.rule("missing", {"query": "EventID:1", "notifications": ["nobody"]})
        sp.put(missing)
        refused = sp.deploy()
        row = sp.row(refused, missing)
        run.expect(
            refused.exit_code == 1 and warned(refused, "graylog_alias_unknown"),
            "an alias the tenant lacks: graylog_alias_unknown",
            row=dump(row),
        )
        run.expect(sp.by_title(missing) is None, "nothing was written for it")


def tags_and_attack(run: Any) -> None:
    """Tags (lower-cased, anything outside ``[a-z0-9_.-]`` replaced, cut at 128 characters, the
    block's, ``opentide``, ``opentide.<uuid>``, the tenant's) and the ATT&CK ids (techniques, then
    their tactics) on 7.2; below 7.2 neither exists, the block's tags are left out with
    ``graylog_field_unsupported_version`` and the ids go into the description and an
    ``attack_techniques`` event field, unless the block has its own."""
    version = server_version(run)
    with space(run, "tags") as sp:
        tagged = sp.rule(
            "tagged",
            {"query": "EventID:1", "tags": ["Mixed Case", "a/b?c", "x" * 140, "dup", "DUP"]},
            techniques=["T1059.001", "T1566.001"],
        )
        plain = sp.rule("plain", {"query": "EventID:1"})
        own = sp.rule(
            "own field",
            {"query": "EventID:1", "event_fields": {"attack_techniques": {"template": "mine"}}},
            techniques=["T1218.005"],
        )
        found = deploy_and_compare(run, sp, [tagged, plain, own], version, what="tags")
        held = found.get(tagged.uuid)
        if held is not None:
            raw = held["raw"]
            if lib.takes_tags(version):
                tags = list(raw.get("tags") or [])
                run.expect(
                    {
                        "opentide",
                        f"opentide.{tagged.uuid}",
                        "mixed-case",
                        "a-b-c",
                        "x" * 128,
                        "dup",
                        "managed-by-opentide",
                    }
                    == set(tags),
                    "tags are normalised, cut at 128 and unique",
                    tags=[t[:20] + ("..." if len(t) > 20 else "") for t in tags],
                )
                run.expect(
                    set(raw.get("tactics_techniques") or [])
                    == {"T1059.001", "T1566.001", "TA0001", "TA0002"},
                    "the techniques, then their tactics (initial access, execution)",
                    ids=raw.get("tactics_techniques"),
                )
            else:
                run.expect(not raw.get("tags"), "no tags below 7.2")
                run.expect(
                    raw.get("description", "").endswith(
                        "ATT&CK: T1059.001, T1566.001, TA0001, TA0002"
                    ),
                    "the ATT&CK ids close the description below 7.2",
                    description=raw.get("description"),
                )
                template = (
                    (
                        raw.get("field_spec", {}).get("attack_techniques", {}).get("providers")
                        or [{}]
                    )[0]
                ).get("template")
                run.expect(
                    template == "T1059.001,T1566.001,TA0001,TA0002",
                    "and an attack_techniques event field",
                    template=template,
                )
        held = found.get(own.uuid)
        if held is not None and not lib.takes_tags(version):
            template = (
                (
                    held["raw"].get("field_spec", {}).get("attack_techniques", {}).get("providers")
                    or [{}]
                )[0]
            ).get("template")
            run.expect(template == "mine", "a block's own attack_techniques field is kept")
        held = found.get(plain.uuid)
        if held is not None and lib.takes_tags(version):
            run.expect(
                set(held["raw"].get("tags") or [])
                == {"opentide", f"opentide.{plain.uuid}", "managed-by-opentide"},
                "a rule with no tags of its own: opentide's, its uuid's and the tenant's",
            )
            run.expect(not held["raw"].get("tactics_techniques"), "and no ATT&CK ids")
        if not lib.takes_tags(version):
            command = sp.cmd(
                "deploy", "--strategy", "RELEASE", "--platform", "graylog", "--all", "--dry-run"
            )
            run.expect(command.exit_code == 0, "the dry run exits 0")
        expect_in_sync(run, sp, version, [tagged, plain, own], "tags")


def _rich_filter(sp: Space) -> Rule:
    """A filter that sets what a console user can edit."""
    return sp.rule(
        "rich filter",
        {
            "query": MSHTA,
            "priority": "High",
            "tags": ["office"],
            "streams": ["sysmon"],
            "schedule": {"every": "5m", "window": "15m"},
            "event_limit": 30,
            "event_fields": {"host": "source"},
            "event_key": "host",
            "notifications": ["soc-slack"],
            "grace_period": "10m",
            "backlog": 3,
            "summary": "mshta on ${source.source}",
            "remediation": "Isolate the host.",
        },
        description="A rule every member of which is edited in turn.",
        techniques=["T1218.005"],
    )


def tamper_filter(run: Any) -> None:
    """One member of a deployed filter at a time is changed on Graylog, as a console user would:
    drift names that member and no other, ``drift fix`` writes the definition back (the same
    definition, the same id) and drift is in sync again. Query, title, description, priority,
    alert, schedule, window, event limit, streams, notifications, event fields and key, grace
    period, backlog, summary, remediation, tags, ATT&CK ids and the schedule (enabled or not)."""
    version = server_version(run)
    ex = run.session.exports
    with space(run, "tamperf") as sp:
        rule = _rich_filter(sp)
        deploy_and_compare(run, sp, [rule], version, what="rich filter")
        expect_in_sync(run, sp, version, [rule], "rich filter")
        changes: list[tuple[str, Any]] = [
            ("config.query", "EventID:2"),
            ("title", f"{sp.title_prefix} renamed in the console"),
            ("description", "edited in the console"),
            ("priority", 1),
            ("alert", False),
            ("config.search_within_ms", 61_000),
            ("config.execute_every_ms", 61_000),
            ("config.event_limit", 7),
            ("config.streams", [ex["E2E_GRAYLOG_STREAM2_ID"]]),
            ("config.stream_categories", ["windows"]),
            ("notifications", [{"notification_id": ex["E2E_GRAYLOG_NOTIFICATION2_ID"]}]),
            ("notifications", []),
            ("field_spec.host.providers.0.template", "${source.other}"),
            ("field_spec.extra", {"data_type": "string", "providers": []}),
            ("key_spec", []),
            ("notification_settings.grace_period_ms", 1000),
            ("notification_settings.backlog_size", 99),
            ("remediation_steps", "Do nothing."),
        ]
        if lib.takes_summary(version):
            changes.append(("event_summary_template", "edited"))
        if lib.takes_tags(version):
            changes += [("tags", ["opentide", "someone-elses"]), ("tactics_techniques", ["T1059"])]
        for path, value in changes:
            tamper_and_fix(run, sp, version, rule, path, value, what=f"filter: {path}")
        held = sp.by_title(rule)
        tamper_and_fix(
            run,
            sp,
            version,
            rule,
            "state",
            None,
            what="filter: the schedule is switched off",
            action=lambda: graylog.tamper(ex, "x", "enabled", title=rule.title),
        )
        run.expect(held is not None and held["enabled"], "the definition was scheduled before")
        run.expect((sp.by_title(rule) or {}).get("enabled") is True, "and is scheduled again")


def tamper_aggregation(run: Any) -> None:
    """The same for an aggregation: group by, a series' type and field, a threshold of the
    condition, an operator, the grouping, and the members of a filter an aggregation does not set
    (an event limit, an event field's ``exclude_empty_fields``, which Graylog writes as true)."""
    version = server_version(run)
    ex = run.session.exports
    with space(run, "tampera") as sp:
        rule = sp.rule(
            "aggregation",
            {
                "query": POWERSHELL,
                "streams": ["sysmon"],
                "schedule": {"every": "15m"},
                "aggregation": {
                    "group_by": ["source", "User"],
                    "condition": "count() >= 3 OR card(parent_image_lc) >= 2",
                },
                "event_fields": {"host": "source", "acct": "${source.User}@${source.Domain}"},
                "event_key": ["host"],
                "notifications": ["soc-slack", "pager"],
                "grace_period": "30m",
            },
        )
        deploy_and_compare(run, sp, [rule], version, what="rich aggregation")
        expect_in_sync(run, sp, version, [rule], "rich aggregation")
        for path, value in (
            ("config.group_by", ["host"]),
            ("config.group_by.1", "Domain"),
            ("config.series.1.type", "max"),
            ("config.series.1.field", "other_field"),
            ("config.series.0.id", "count-renamed"),
            ("config.conditions.expression.left.right.value", 99),
            ("config.conditions.expression.left.expr", ">"),
            ("config.conditions.expression.expr", "&&"),
            ("config.event_limit", 5),
            ("field_spec.host.providers.0.exclude_empty_fields", False),
            ("field_spec.acct.providers.0.template", "${source.other}"),
            ("key_spec", ["acct"]),
            ("notifications.1.notification_id", ex["E2E_GRAYLOG_NOTIFICATION_ID"]),
            ("notification_settings.grace_period_ms", 5),
        ):
            if path.endswith("exclude_empty_fields") and version < (7, 0, 0):
                run.note(skipped_exclude_empty_fields="Graylog 6.3 does not map the property")
                continue
            tamper_and_fix(run, sp, version, rule, path, value, what=f"aggregation: {path}")


def update_paths(run: Any) -> None:
    """The file changes, deploy updates the same definition (the id it recorded, no second
    definition), and Graylog holds the new plan: a query, a priority, a move from a filter to an
    aggregation and back, streams, notifications, event fields, tags, summary and remediation
    added; then all of them removed, which leaves none of them on the definition. A redeploy that
    changes nothing says what it did."""
    version = server_version(run)
    with space(run, "update") as sp:
        minimal = sp.rule("one", {"query": "EventID:1"}, description="Version one.")
        found = deploy_and_compare(run, sp, [minimal], version, what="create")
        first = found.get(minimal.uuid)
        if first is None:
            return
        again = sp.deploy("--all")
        row = sp.row(again, minimal)
        run.note(
            redeploy_unchanged_action=row.get("action"), redeploy_unchanged_status=row.get("status")
        )
        run.expect(again.exit_code == 0, "a redeploy of nothing exits 0")
        run.expect(sp.titled() == 1, "and creates no second definition")
        run.expect(
            (sp.by_title(minimal) or {}).get("vendor_id") == first["vendor_id"],
            "the id is the same",
        )
        steps = [
            ("query", {"query": MSHTA}),
            (
                "priority and window",
                {"query": MSHTA, "priority": "Low", "schedule": {"every": "1m"}},
            ),
            (
                "an aggregation",
                {
                    "query": MSHTA,
                    "aggregation": {"group_by": "source", "condition": "count() > 2"},
                    "schedule": {"every": "15m"},
                },
            ),
            (
                "everything",
                {
                    "query": POWERSHELL,
                    "priority": "Critical",
                    "tags": ["updated"],
                    "streams": ["network"],
                    "notifications": ["soc-slack", "pager"],
                    "event_fields": {"host": "source"},
                    "event_key": "host",
                    "grace_period": "5m",
                    "backlog": 2,
                    "summary": "hello ${source.source}",
                    "remediation": "Do the thing.",
                    "event_limit": 10,
                },
            ),
            ("back to a filter, nothing else", {"query": "EventID:1"}),
        ]
        current = minimal
        for label, block in steps:
            current = Rule(
                minimal.uuid,
                minimal.title,
                block,
                description=f"Version {label}.",
                techniques=["T1059.001"] if label == "everything" else None,
            )
            sp.put(current, message=f"e2e: {label}")
            dry = sp.deploy("--dry-run")
            plan = sp.entity(dry, current)
            command = sp.deploy()
            row = sp.row(command, current)
            run.expect(
                row.get("action") == "update" and row.get("status") == "deployed",
                f"{label}: updated",
                row=dump(row),
            )
            held = sp.by_title(current)
            if run.expect(held is not None, f"{label}: held"):
                assert held is not None
                run.expect(held["vendor_id"] == first["vendor_id"], f"{label}: the same definition")
                if plan is not None:
                    for difference in lib.diff(lib.adapt(plan, version), held["raw"]):
                        run.expect(False, f"{label}: held differs from the plan: {difference}")
            run.expect(sp.titled() == 1, f"{label}: still one definition")
            expect_in_sync(run, sp, version, [current], label)
        held = (sp.by_title(current) or {}).get("raw", {})
        for member in (
            "notifications",
            "key_spec",
            "field_spec",
            "remediation_steps",
            "event_summary_template",
        ):
            run.expect(
                not held.get(member),
                f"removed from the file, removed from Graylog: {member}",
                held=held.get(member),
            )
        run.expect(
            held.get("config", {}).get("group_by") in ([], None)
            and not held.get("config", {}).get("series"),
            "no aggregation left",
        )
        run.expect(
            held.get("notification_settings", {}).get("backlog_size") == 0, "backlog back to 0"
        )


def lifecycle_details(run: Any) -> None:
    """Deployment state and the statuses: the shard records Graylog's id under
    ``platforms.graylog.<tenant>``; a disabled rule stays on Graylog, unscheduled, and drift
    agrees; deploying it enabled schedules it again; a deleted rule is gone and its binding is
    forgotten; deleting or disabling what was never deployed is a warning and no request; a file
    removed from the repository is retired by ``--prune``, and only by it."""
    version = server_version(run)
    ex = run.session.exports
    with space(run, "life") as sp:
        a = sp.rule("a", {"query": "EventID:1"})
        b = sp.rule("b", {"query": "EventID:2"})
        found = deploy_and_compare(run, sp, [a, b], version, what="two rules")
        shard = sp.workspace.shard(a.uuid) or {}
        held = found.get(a.uuid, {})
        run.expect(
            shard.get("schema") == "deployment.state::1.0"
            and shard.get("object_uuid") == a.uuid
            and shard.get("platforms", {}).get("graylog", {}).get("lab") == held.get("vendor_id"),
            "the shard binds the uuid to Graylog's id under platforms.graylog.lab",
            shard=dump(shard),
        )
        run.expect(
            bool(re.fullmatch(r"[0-9a-f]{24}", str(sp.bound(a)))), "a 24 digit lower case id"
        )
        # disable
        off = a.with_status("DISABLED")
        sp.put(off, message="e2e: disable")
        dry = sp.deploy("--dry-run")
        planned = next(
            (c for c in dry.get("changes", default=[]) or [] if c.get("uuid") == a.uuid), {}
        )
        run.expect(planned.get("action") == "disable", "the plan disables it", plan=dump(planned))
        command = sp.deploy()
        row = sp.row(command, off)
        run.expect(
            row.get("action") == "disable" and row.get("status") == "deployed",
            "disabled",
            row=dump(row),
        )
        now = sp.by_title(a)
        run.expect(
            now is not None
            and now["enabled"] is False
            and now["vendor_id"] == held.get("vendor_id"),
            "Graylog holds it, unscheduled, with the same id",
        )
        if now is not None:
            for difference in lib.diff(lib.adapt(sp.entity(dry, a) or {}, version), now["raw"]):
                run.expect(False, f"a disabled definition keeps its content: {difference}")
        expect_in_sync(run, sp, version, [off], "disabled")
        run.expect(
            (sp.by_title(b) or {}).get("enabled") is True, "the other rule is still scheduled"
        )
        # enable again
        sp.put(a, message="e2e: enable")
        command = sp.deploy()
        row = sp.row(command, a)
        run.expect(row.get("action") == "update", "enabling updates", row=dump(row))
        run.expect((sp.by_title(a) or {}).get("enabled") is True, "scheduled again")
        expect_in_sync(run, sp, version, [a], "enabled again")
        # delete
        gone = a.with_status("REMOVED")
        sp.put(gone, message="e2e: delete")
        command = sp.deploy()
        row = sp.row(command, gone)
        run.expect(
            row.get("action") == "delete" and row.get("status") == "deployed",
            "deleted",
            row=dump(row),
        )
        run.expect(sp.by_title(a) is None, "gone from Graylog")
        run.expect(sp.bound(a) is None, "and the binding is forgotten")
        # the same file again: nothing bound
        sp.put(gone.with_status("REMOVED"), message="e2e: delete again")
        command = sp.deploy("--all")
        row = sp.row(command, gone)
        run.expect(
            command.exit_code == 0 and row.get("status") != "failed",
            "deleting what is not there is no failure",
            row=dump(row),
        )
        # never deployed
        never = sp.rule("never", {"query": "EventID:1"}, status="DISABLED")
        never_gone = sp.rule("never gone", {"query": "EventID:1"}, status="REMOVED")
        sp.put(never, never_gone)
        before = sp.titled()
        command = sp.deploy()
        run.expect(command.exit_code == 0, "disabling or deleting what was never deployed passes")
        run.expect(sp.titled() == before, "and creates nothing")
        run.expect(
            warned(command, "external_id_missing"),
            "it warns external_id_missing",
        )
        # prune
        sp.remove(b)
        sp.commit("e2e: remove b's file")
        plain = sp.deploy("--all")
        run.expect(plain.exit_code == 0, "a deploy without --prune exits 0")
        run.expect(sp.by_title(b) is not None, "without --prune the definition stays")
        dry = sp.deploy("--all", "--prune", "--dry-run")
        planned = next(
            (c for c in dry.get("changes", default=[]) or [] if c.get("uuid") == b.uuid), {}
        )
        run.expect(
            planned.get("action") == "delete" and planned.get("retired") is True,
            "the plan retires it",
            change=dump(planned),
        )
        pruned = sp.deploy("--all", "--prune")
        run.expect(pruned.exit_code == 0, "deploy --prune exits 0", message=pruned.get("message"))
        run.expect(sp.by_title(b) is None, "retired on Graylog")
        run.expect(sp.bound(b) is None, "and its binding is forgotten")
        run.expect(ex["E2E_GRAYLOG_URL"] != "", "the tenant is the container's")


def extra_steps() -> list[Any]:
    """The target's extra steps, in the order they run."""
    table: list[tuple[str, Callable[[Any], None]]] = [
        ("graylog_seed_data", seed),
        ("graylog_filter_fields", filter_fields),
        ("graylog_aggregation_functions", aggregation_functions),
        ("graylog_drift_series_defaults", drift_series_defaults),
        ("graylog_priority_mapping", priority_mapping),
        ("graylog_schedule", schedule),
        ("graylog_streams", streams),
        ("graylog_drift_stream_order", drift_stream_order),
        ("graylog_notifications", notifications),
        ("graylog_tags_and_attack", tags_and_attack),
        ("graylog_tamper_filter", tamper_filter),
        ("graylog_tamper_aggregation", tamper_aggregation),
        ("graylog_update_paths", update_paths),
        ("graylog_lifecycle_details", lifecycle_details),
    ]
    return [ExtraStep(name, body) for name, body in table]
