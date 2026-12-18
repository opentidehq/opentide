"""The Splunk steps that send searches: ``validate query --live``, ``query`` and ``backtest``.

``backtest`` asserts exact alert counts. They follow from the seed (``containers/splunk/seed.py``):
each of the last three whole UTC days holds the same six events at 10:02 to 10:08, so a rule's
alerts a day are a function of its schedule alone. Each case is computed twice, and both must
agree with opentide: by a small model of the schedule over the seed's table (:data:`EVENTS`), and by
a search of Splunk itself over the indexed events (the runs are the buckets of ``bin``). The seed's
"recent" events (a few minutes before the container started) and the day of the container's start
are never part of a window: the days are read from the index (``seed_days``), never from a clock.
"""

from __future__ import annotations

import datetime
from collections.abc import Callable, Sequence
from typing import Any

from vendor import splunk

from targets import _splunk_sandbox as sb
from targets._splunk_steps import _env, _next, _quiet, seed_days, toml

#: The seed's events of one backfilled day: (process, user, minutes after 10:00). The census in
#: :func:`step_backtest_counts` holds this table to the index.
EVENTS = [
    ("powershell.exe", "alice", 2),
    ("powershell.exe", "bob", 3),
    ("powershell.exe", "alice", 6),
    ("cmd.exe", "carol", 4),
    ("cmd.exe", "alice", 8),
    ("notepad.exe", "dave", 5),
]
OFFSET = 600  # 10:00, in minutes after midnight

FIVE = {"schedule": {"cron": "*/5 * * * *"}, "timerange": {"lookback": "5m"}}
HOURLY = {"schedule": {"cron": "0 * * * *"}, "timerange": {"lookback": "1h"}}


def consecutive(days: Sequence[str]) -> list[str]:
    """The longest run of consecutive dates in *days*, oldest first (at most three)."""
    dates = sorted(datetime.date.fromisoformat(d) for d in days)
    best: list[datetime.date] = []
    run: list[datetime.date] = []
    for date in dates:
        run = [*run, date] if run and (date - run[-1]).days == 1 else [date]
        if len(run) > len(best):
            best = run
    return [d.isoformat() for d in best[-3:]]


def alerts_a_day(
    step: int, lookback: int, rows: Callable[[list[tuple[str, str]]], int], threshold: int = 0
) -> int:
    """The alerts one seed day raises for a rule run every *step* minutes over the last
    *lookback* minutes: a run alerts when *rows* (of the events it reads) exceeds *threshold*
    (and is at least one)."""
    total = 0
    for run in range(0, 24 * 60, step):
        window = [
            (process, user)
            for process, user, minute in EVENTS
            if run - lookback <= OFFSET + minute < run
        ]
        if rows(window) > max(threshold, 0):
            total += 1
    return total


def _count(process: str) -> Callable[[list[tuple[str, str]]], int]:
    return lambda events: sum(1 for p, _ in events if p == process)


def _users_twice(events: list[tuple[str, str]]) -> int:
    users = [user for _, user in events]
    return len({u for u in users if users.count(u) >= 2})


def _epoch(day: str) -> int:
    return int(datetime.datetime.fromisoformat(day).replace(tzinfo=datetime.UTC).timestamp())


def truth(env: dict[str, str], where: str, span: str, first: str, last: str, over: int = 0) -> int:
    """The alerts Splunk's own data gives for the seed days *first* to *last* (inclusive): the
    ``span`` buckets of the events matching *where* (one run reads one bucket) holding more than
    *over* events."""
    rows = splunk.search(
        env,
        f"index={env.get('E2E_SPLUNK_INDEX', 'e2e')} EventCode=4688 {where} | bin _time span={span}"
        f" | stats count by _time | where count > {max(over, 0)} | stats count as buckets",
        str(_epoch(first)),
        str(_epoch(_next(last))),
    )
    return int(rows[0]["buckets"]) if rows else 0


# --------------------------------------------------------------------------------------------
# validate query --live
# --------------------------------------------------------------------------------------------

#: name -> (query, the text Splunk's refusal carries; None when the query is good)
LIVE_QUERIES: dict[str, tuple[str, str | None]] = {
    "plain": ("index=e2e EventCode=4688 NewProcessName=powershell.exe", None),
    "stats": ("index=e2e EventCode=4688 | stats count by NewProcessName", None),
    "eval chain": (
        "index=e2e | eval x=if(EventCode=4688,1,0) | where x=1 | timechart span=1h count",
        None,
    ),
    "tstats": ("| tstats count where index=e2e by host", None),
    "subsearch": (
        "index=e2e [ search index=e2e NewProcessName=cmd.exe | fields SubjectUserName ]",
        None,
    ),
    "multi-line": ("index=e2e EventCode=4688\n| stats count by host\n| sort - count", None),
    "dangling by": ("index=e2e | stats count by | where (", "'by'"),
    "unknown command": ("index=e2e | frobnicate foo", "frobnicate"),
    "unbalanced quote": ('index=e2e CommandLine="abc | stats count', "Unbalanced quotes"),
    "unknown function": ("index=e2e | eval x=nosuchfn(EventCode)", "nosuchfn"),
    "unbalanced bracket": ("index=e2e [ search index=e2e | head 1", "Mismatched"),
}


def step_live_validate(lc: Any) -> None:
    """`validate query --live` asks the tenant's own parser: each good search is accepted, each
    bad one (bad syntax, unknown command, unknown function, unbalanced quote or bracket) is
    rejected with Splunk's own words, per rule, exit 1 `query_rejected`; nothing is saved."""
    with sb.sandbox(lc, toml(lc)) as box:
        rules = {
            name: box.add(sb.make_rule(f"{lc.prefix} live {name}", {"query": query}))
            for name, (query, _) in LIVE_QUERIES.items()
        }
        box.commit()
        ran = box.run("validate", "query", "--live", "--platform", "splunk")
        lc.expect(
            ran.exit_code == 1 and ran.get("failure", "code") == "query_rejected",
            "live validate: one rejected query fails the command (exit 1, query_rejected)",
            exit_code=ran.exit_code,
            failure=ran.get("failure"),
        )
        lc.expect(
            ran.get("queries_validated") == len(rules)
            and ran.get("queries_per_tenant", "lab") == len(rules),
            "live validate: every query was sent to the tenant",
            validated=ran.get("queries_validated"),
        )
        refused = {r.get("rule"): r for r in ran.get("rejected", default=[]) or []}
        for name, (_, words) in LIVE_QUERIES.items():
            uuid = rules[name].uuid
            if words is None:
                lc.expect(uuid not in refused, f"live validate: `{name}` is accepted")
                continue
            item = refused.get(uuid)
            lc.expect(item is not None, f"live validate: `{name}` is rejected")
            if item:
                text = " ".join(item.get("errors") or [])
                lc.expect(
                    words.lower() in text.lower() and "Splunk refused the query on lab" in text,
                    f"live validate: the rejection of `{name}` carries Splunk's words",
                    errors=text[:200],
                )
                lc.expect(
                    item.get("tenant") == "lab" and item.get("file") == rules[name].path,
                    f"live validate: the rejection of `{name}` names the file and the tenant",
                    file=item.get("file"),
                )
        good = [n for n, (_, w) in LIVE_QUERIES.items() if w is None]
        one = box.run(
            "validate", "query", "--live", "--platform", "splunk", "--file", rules[good[0]].path
        )
        lc.expect(
            one.exit_code == 0 and one.get("queries_validated") == 1,
            "live validate: `--file` of a good rule passes on its own",
            exit_code=one.exit_code,
        )
        lc.expect(
            not splunk.list_rules(_env(lc), lc.prefix + " live"),
            "live validate: nothing was written to the tenant",
        )
        # the same two checks offline, which need no tenant: syntax Splunk's parser refuses is
        # only caught live when the offline engine accepts it
        offline = box.run("validate", "query", "--platform", "splunk")
        lc.note(
            offline_exit=offline.exit_code,
            offline_rejected=len(offline.get("rejected", default=[]) or []),
        )


# --------------------------------------------------------------------------------------------
# query
# --------------------------------------------------------------------------------------------


def _rows(command: Any, tenant: int = 0) -> list[dict[str, Any]]:
    return list(command.get("results", tenant, "rows", default=[]) or [])


def step_query_ranges(lc: Any) -> None:
    """`opentide query` over time ranges and its other inputs, each count held to a search made
    by splunkd on its own: `--from/--to` (inclusive start, exclusive end, an offset in the date),
    `--since`, `--limit` (`truncated`), `--columns`, `--format`, `--query-file`, stdin, `--file`,
    `--rule`, `--tenant all` over two tenants, a refused search and an unknown tenant."""
    env = _env(lc)
    days = seed_days(lc)
    if not lc.expect(bool(days), "query: the index holds a whole seed day"):
        return
    day = days[0]
    base = "index=e2e EventCode=4688"
    tenant_b = sb.tenant_block(env, "lab2", app=env.get("E2E_SPLUNK_APP_B"))
    tenants = (
        sb.tenant_block(
            env, "lab", extra={"actions_enabled": '["email"]', "default_actions": "[]"}
        ),
        tenant_b,
    )
    with sb.sandbox(lc, toml(lc, *tenants)) as box:
        rule = box.add(
            sb.make_rule(
                f"{lc.prefix} query rule",
                {"query": f"{base} NewProcessName=cmd.exe | table _time SubjectUserName"},
            )
        )
        box.commit()

        def query(*args: str, tenant: str = "lab") -> Any:
            return box.run("query", "--platform", "splunk", "--tenant", tenant, *args)

        window = ("--from", f"{day}T10:00:00Z", "--to", f"{day}T11:00:00Z")
        ran = query(*window, base)
        lc.expect(
            ran.exit_code == 0 and ran.get("results", 0, "row_count") == 6,
            "query: the seed day's hour holds the six events",
            rows=ran.get("results", 0, "row_count"),
        )
        lc.expect(
            ran.get("window", "from", default="").startswith(f"{day}T10:00:00")
            and ran.get("window", "to", default="").startswith(f"{day}T11:00:00"),
            "query: the window printed is the one asked",
            window=ran.get("window"),
        )
        lc.expect(
            ran.get("results", 0, "sent", default="").startswith("search "),
            "query: the search sent is the query as written",
            sent=ran.get("results", 0, "sent"),
        )
        # Splunk's own count of the same hour
        truth_rows = splunk.search(env, base, str(_epoch(day) + 36000), str(_epoch(day) + 39600))
        lc.expect(
            len(truth_rows) == 6, "query: splunkd counts the same six events", got=len(truth_rows)
        )
        times = sorted(r["_time"] for r in _rows(ran))
        lc.expect(
            times[0].startswith(f"{day}T10:02") and times[-1].startswith(f"{day}T10:08"),
            "query: the rows span 10:02 to 10:08",
            first=times[0],
            last=times[-1],
        )

        # boundaries: the start is inclusive, the end exclusive (events at 10:02, 10:03, 10:04...)
        for end, want in (
            ("10:02:00", 0),
            ("10:02:01", 1),
            ("10:04:00", 2),
            ("10:04:01", 3),
            ("10:09:00", 6),
        ):
            got = query("--from", f"{day}T10:00:00Z", "--to", f"{day}T{end}Z", base)
            lc.expect(
                got.get("results", 0, "row_count") == want,
                f"query: [10:00:00, {end}) holds {want} events",
                rows=got.get("results", 0, "row_count"),
            )
        start = query("--from", f"{day}T10:04:00Z", "--to", f"{day}T10:05:00Z", base)
        lc.expect(
            start.get("results", 0, "row_count") == 1,
            "query: an event at the window's start is in it",
            rows=start.get("results", 0, "row_count"),
        )
        # an offset in the date: 12:00+02:00 is 10:00 UTC
        shifted = query("--from", f"{day}T12:00:00+02:00", "--to", f"{day}T13:00:00+02:00", base)
        lc.expect(
            shifted.get("results", 0, "row_count") == 6,
            "query: an offset in the date is honoured",
            rows=shifted.get("results", 0, "row_count"),
        )
        # --limit
        limited = query(*window, "--limit", "2", base)
        lc.expect(
            limited.get("results", 0, "row_count") == 2
            and limited.get("results", 0, "truncated") is True,
            "query: --limit 2 returns two rows and says truncated",
            rows=limited.get("results", 0, "row_count"),
            truncated=limited.get("results", 0, "truncated"),
        )
        exact = query(*window, "--limit", "6", base)
        lc.expect(
            exact.get("results", 0, "row_count") == 6
            and exact.get("results", 0, "truncated") is False,
            "query: --limit equal to the rows is not truncated",
        )
        # --columns and the formats
        columns = query(*window, "--columns", "host,NewProcessName", base)
        names = [c["name"] for c in columns.get("results", 0, "columns", default=[]) or []]
        lc.expect(
            names == ["host", "NewProcessName"] or set(names) == {"host", "NewProcessName"},
            "query: --columns narrows the columns",
            columns=names,
        )
        csv = box.raw(
            "query",
            "--platform",
            "splunk",
            "--tenant",
            "lab",
            *window,
            "--format",
            "csv",
            "--columns",
            "NewProcessName",
            base,
        )
        lc.expect(
            csv.exit_code == 0 and len([r for r in csv.stdout.splitlines() if r.strip()]) == 7,
            "query: --format csv prints a header and six rows",
            lines=len(csv.stdout.splitlines()),
        )
        jsonl = box.raw(
            "query",
            "--platform",
            "splunk",
            "--tenant",
            "lab",
            *window,
            "--format",
            "jsonl",
            "--columns",
            "NewProcessName",
            base,
        )
        lc.expect(
            jsonl.exit_code == 0
            and len([r for r in jsonl.stdout.splitlines() if r.strip().startswith("{")]) == 6,
            "query: --format jsonl prints six objects",
            lines=len(jsonl.stdout.splitlines()),
        )
        # inputs: --query-file, stdin, --file, --rule
        box.workspace.write("q.spl", base + " | stats count\n")
        from_file = query(*window, "--query-file", "q.spl")
        lc.expect(
            _rows(from_file) == [{"count": "6"}],
            "query: --query-file runs the file's search",
            rows=_rows(from_file),
        )
        stdin = box.raw(
            "--json",
            "query",
            "--platform",
            "splunk",
            "--tenant",
            "lab",
            *window,
            "-",
            stdin=base + " | stats count",
        )
        lc.expect(
            stdin.json is not None
            and stdin.json.get("results", [{}])[0].get("rows") == [{"count": "6"}],
            "query: '-' reads the search from stdin",
        )
        by_file = query(*window, "--file", rule.path)
        lc.expect(
            by_file.get("results", 0, "row_count") == 2,
            "query: --file runs the rule's query (cmd.exe: two events)",
            rows=by_file.get("results", 0, "row_count"),
            exit_code=by_file.exit_code,
        )
        by_rule = query(*window, "--rule", rule.uuid)
        lc.expect(
            by_rule.get("results", 0, "row_count") == 2
            and {r["SubjectUserName"] for r in _rows(by_rule)} == {"carol", "alice"},
            "query: --rule runs the query it deploys",
            rows=_rows(by_rule),
        )
        # --since: the window ends now; compare with splunkd over the same instants
        since = query("--since", "15m", base + " | stats count")
        window_from = since.get("window", "from", default="")
        window_to = since.get("window", "to", default="")
        got = int((_rows(since) or [{"count": "-1"}])[0]["count"])
        if window_from and window_to:
            start = int(datetime.datetime.fromisoformat(window_from).timestamp())
            end = int(datetime.datetime.fromisoformat(window_to).timestamp())
            expected = splunk.search(env, base + " | stats count", str(start), str(end))
            lc.expect(
                str(got) == str(expected[0]["count"] if expected else 0),
                "query: --since 15m counts what splunkd counts over the same window",
                got=got,
                expected=expected,
            )
        lc.expect(
            0
            < (
                datetime.datetime.fromisoformat(window_to)
                - datetime.datetime.fromisoformat(window_from)
            ).total_seconds()
            <= 15 * 60 + 5,
            "query: --since 15m is a fifteen-minute window",
            window=since.get("window"),
        )
        # two tenants
        both = box.run(
            "query", "--platform", "splunk", "--tenant", "all", *window, base + " | stats count"
        )
        counts = {
            r["tenant"]: (r.get("rows") or [{}])[0].get("count")
            for r in both.get("results", default=[]) or []
        }
        lc.expect(
            both.exit_code == 0 and counts == {"lab": "6", "lab2": "6"},
            "query: --tenant all runs on both tenants",
            counts=counts,
        )
        # failures: a refused search, an unknown tenant, a window turned round
        bad = query(*window, "index=e2e | frobnicate")
        lc.expect(
            bad.exit_code == 1
            and bad.get("results", 0, "status") == "failed"
            and "frobnicate"
            in str(bad.get("results", 0, "detail", default="")) + str(bad.get("message")),
            "query: a search Splunk refuses fails the tenant (exit 1) and names the command",
            exit_code=bad.exit_code,
            detail=str(bad.get("results", 0, "detail"))[:200],
        )
        unknown = query(*window, base, tenant="nowhere")
        lc.expect(
            unknown.exit_code != 0,
            "query: an unknown tenant is refused",
            exit_code=unknown.exit_code,
            message=_quiet(unknown),
        )
        turned = query("--from", f"{day}T11:00:00Z", "--to", f"{day}T10:00:00Z", base)
        lc.expect(
            turned.exit_code != 0,
            "query: a window that ends before it starts is refused",
            exit_code=turned.exit_code,
            message=_quiet(turned),
        )
        lc.expect(
            not splunk.list_rules(env, lc.prefix + " query"),
            "query: nothing was saved on the tenant",
        )


# --------------------------------------------------------------------------------------------
# backtest
# --------------------------------------------------------------------------------------------


def step_backtest_counts(lc: Any) -> None:
    """`opentide backtest` asserts the exact alerts the seed implies, each case computed by a
    model of the schedule and by splunkd's own buckets: cron every five minutes and hourly, a
    trigger threshold, an aggregating search (one query a run), no hits, a three-day window, both
    tenants, `--plan`, and a budget that is breached (exit 1, `backtest_over_budget`) or held."""
    env = _env(lc)
    days = consecutive(seed_days(lc))
    if not lc.expect(bool(days), "backtest: the index holds whole seed days"):
        return
    first, last = days[0], days[-1]
    count = len(days)
    census = splunk.search(
        env,
        'index=e2e EventCode=4688 | eval d=strftime(_time,"%F") | eval m=strftime(_time,"%H:%M")'
        f' | search d>="{first}" d<="{last}" | stats count by NewProcessName SubjectUserName m',
        str(_epoch(first)),
        str(_epoch(_next(last))),
    )
    expected_census = {(p, u, f"10:{m:02d}"): count for p, u, m in EVENTS}
    got_census = {
        (r["NewProcessName"], r["SubjectUserName"], r["m"]): int(r["count"]) for r in census
    }
    lc.expect(
        got_census == expected_census,
        "backtest: the seed's events are the table's (census)",
        got=sorted(got_census.items())[:8],
    )
    cases: list[dict[str, Any]] = [
        {
            "name": "powershell 5m",
            "where": "NewProcessName=powershell.exe",
            "sched": FIVE,
            "step": 5,
            "look": 5,
            "rows": _count("powershell.exe"),
            "span": "5m",
            "plan": "folded",
        },
        {
            "name": "cmd 5m",
            "where": "NewProcessName=cmd.exe",
            "sched": FIVE,
            "step": 5,
            "look": 5,
            "rows": _count("cmd.exe"),
            "span": "5m",
            "plan": "folded",
        },
        {
            "name": "all hourly",
            "where": "",
            "sched": HOURLY,
            "step": 60,
            "look": 60,
            "rows": lambda events: len(events),
            "span": "1h",
            "plan": "folded",
        },
        {
            "name": "powershell 5m over 1",
            "where": "NewProcessName=powershell.exe",
            "sched": FIVE,
            "step": 5,
            "look": 5,
            "rows": _count("powershell.exe"),
            "span": "5m",
            "over": 1,
            "trigger": {
                "condition": "number of events",
                "comparator": "greater than",
                "threshold": 1,
            },
            "plan": "folded",
        },
        {
            "name": "no hit",
            "where": "NewProcessName=nothing.exe",
            "sched": FIVE,
            "step": 5,
            "look": 5,
            "rows": _count("nothing.exe"),
            "span": "5m",
            "plan": "folded",
        },
    ]
    with sb.sandbox(lc, toml(lc)) as box:
        made: dict[str, sb.Rule] = {}
        for case in cases:
            block: dict[str, Any] = {
                "query": f"index=e2e EventCode=4688 {case['where']}".strip(),
                "scheduling": case["sched"],
            }
            if case.get("trigger"):
                block["trigger"] = case["trigger"]
            made[case["name"]] = box.add(sb.make_rule(f"{lc.prefix} bt {case['name']}", block))
        stats = box.add(
            sb.make_rule(
                f"{lc.prefix} bt stats",
                {
                    "query": (
                        "index=e2e EventCode=4688 | stats count by SubjectUserName | where count>=2"
                    ),
                    "scheduling": HOURLY,
                },
            )
        )
        box.commit()
        window = ("--from", first, "--to", _next(last))
        for case in cases:
            rule = made[case["name"]]
            per_day = alerts_a_day(case["step"], case["look"], case["rows"], case.get("over", 0))
            expected = per_day * count
            bucket = truth(env, case["where"], case["span"], first, last, case.get("over", 0))
            lc.expect(
                bucket == expected,
                f"backtest {case['name']}: the model and splunkd's buckets agree",
                model=expected,
                buckets=bucket,
            )
            ran = box.run(
                "backtest", "--uuid", rule.uuid, "--platform", "splunk", *window, "--no-base"
            )
            result = ran.get("results", 0, default={}) or {}
            lc.expect(
                result.get("alerts") == expected and result.get("daily") == [per_day] * count,
                f"backtest {case['name']}: {per_day} alerts a day, {expected} in {count} days",
                alerts=result.get("alerts"),
                daily=result.get("daily"),
                status=result.get("status"),
            )
            lc.expect(
                result.get("plan") == case["plan"] and result.get("fidelity") == "replayed",
                f"backtest {case['name']}: replayed, plan {case['plan']}",
                plan=result.get("plan"),
                fidelity=result.get("fidelity"),
            )
            lc.expect(
                result.get("source_events") == len(EVENTS) * count or case["name"] == "no hit",
                f"backtest {case['name']}: the source holds the days' events",
                source_events=result.get("source_events"),
            )
            lc.expect(
                result.get("status") in ({"no_data"} if expected == 0 else {"within", "over"})
                or (expected == 0 and result.get("status") == "within"),
                f"backtest {case['name']}: a status that fits {expected} alerts",
                status=result.get("status"),
                exit_code=ran.exit_code,
            )
            lc.expect(
                ran.exit_code == 0,
                f"backtest {case['name']}: exit 0 under the bundled budget",
                exit_code=ran.exit_code,
                message=_quiet(ran),
            )
        # an aggregating search runs per scheduled run (one query each)
        per_day = alerts_a_day(60, 60, _users_twice)
        ran = box.run(
            "backtest", "--uuid", stats.uuid, "--platform", "splunk", *window, "--no-base"
        )
        result = ran.get("results", 0, default={}) or {}
        lc.expect(
            result.get("alerts") == per_day * count and result.get("plan") == "per_run",
            "backtest stats: a run-by-run plan counts the aggregated rows",
            alerts=result.get("alerts"),
            plan=result.get("plan"),
            want=per_day * count,
        )
        lc.expect(
            (result.get("queries_sent") or 0) > count * 20,
            "backtest stats: one query a run was sent",
            queries_sent=result.get("queries_sent"),
        )
        # a single day, and a window with no seed
        one = box.run(
            "backtest",
            "--uuid",
            made["powershell 5m"].uuid,
            "--platform",
            "splunk",
            "--from",
            last,
            "--to",
            _next(last),
            "--no-base",
        )
        lc.expect(
            one.get("results", 0, "alerts") == alerts_a_day(5, 5, _count("powershell.exe")),
            "backtest: a one-day window counts that day only",
            alerts=one.get("results", 0, "alerts"),
        )
        early = (datetime.date.fromisoformat(first) - datetime.timedelta(days=20)).isoformat()
        empty = box.run(
            "backtest",
            "--uuid",
            made["powershell 5m"].uuid,
            "--platform",
            "splunk",
            "--from",
            early,
            "--to",
            _next(early),
            "--no-base",
        )
        lc.expect(
            empty.get("results", 0, "alerts") == 0
            and empty.get("results", 0, "status") in ("no_data", "within", "incomplete"),
            "backtest: a day before the seed has no alert",
            status=empty.get("results", 0, "status"),
            alerts=empty.get("results", 0, "alerts"),
        )
        # --plan: no network (a dead URL still plans) and the schedule it extracts
        planned = box.run(
            "backtest", "--uuid", made["cmd 5m"].uuid, "--platform", "splunk", "--plan"
        )
        entry = (planned.get("entries", default=[]) or [{}])[0]
        lc.expect(
            planned.exit_code == 0
            and entry.get("disposition") == "measure"
            and entry.get("schedule", {}).get("cron") == "*/5 * * * *"
            and entry.get("schedule", {}).get("lookback") == "5m",
            "backtest --plan: the cron and the lookback of the block",
            schedule=entry.get("schedule"),
        )
        # a budget: strictly above the limit is over, exit 1; at the limit is within
        budget = '[budget]\nbreach = "error"\ndaily_mean = {mean}\ndaily_peak = {peak}\n'
        box.workspace.write(".opentide/configurations/backtest.toml", budget.format(mean=1, peak=1))
        box.commit("budget 1")
        over = box.run(
            "backtest",
            "--uuid",
            made["powershell 5m"].uuid,
            "--platform",
            "splunk",
            *window,
            "--no-base",
        )
        lc.expect(
            over.exit_code == 1
            and over.get("failure", "code") == "backtest_over_budget"
            and over.get("results", 0, "status") == "over"
            and over.get("results", 0, "breaches") == ["daily_mean", "daily_peak"],
            "backtest: two a day against a budget of one is over (exit 1)",
            status=over.get("results", 0, "status"),
            breaches=over.get("results", 0, "breaches"),
        )
        box.workspace.write(".opentide/configurations/backtest.toml", budget.format(mean=2, peak=2))
        box.commit("budget 2")
        held = box.run(
            "backtest",
            "--uuid",
            made["powershell 5m"].uuid,
            "--platform",
            "splunk",
            *window,
            "--no-base",
        )
        lc.expect(
            held.exit_code == 0 and held.get("results", 0, "status") == "within",
            "backtest: two a day against a budget of two is within (strictly greater is over)",
            status=held.get("results", 0, "status"),
        )
