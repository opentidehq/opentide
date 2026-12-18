"""The Elastic target's own steps (``ExtraStep``): what ``opentide`` does with Elastic Security
that the shared lifecycle does not reach. ``elastic_container.py`` registers them in this order;
each leaves the rules it made deployed for the steps after it and ``elastic_cases_removed`` deletes
them. Every step reads the tenant through ``vendor/elastic.py`` (Kibana's and Elasticsearch's own
API as the superuser), never through ``opentide``.

Shared state between the steps is a :class:`State` on the lifecycle (``state(run)``).
"""

from __future__ import annotations

import contextlib
import dataclasses
import datetime
import json
import tempfile
import time
from collections.abc import Iterator, Mapping
from pathlib import Path
from typing import Any

from harness import Command, Opentide, Workspace, git
from vendor import _http, elastic

from targets import _elastic_cases as cases

# --------------------------------------------------------------------------------------------
# State and helpers
# --------------------------------------------------------------------------------------------


@dataclasses.dataclass
class Placed:
    """A case as the run holds it: the rule's uuid and name, its status and version."""

    case: cases.Case
    uuid: str
    name: str
    status: str = "PRODUCTION"
    version: int = 1

    def render(self) -> str:
        return self.case.render(self.name, self.uuid, self.status, self.version)


@dataclasses.dataclass
class State:
    """What the steps share."""

    placed: dict[str, Placed] = dataclasses.field(default_factory=dict)
    exception_list: dict[str, str] | None = None
    connector_id: str | None = None
    data_view_id: str | None = None
    #: The seeded days (UTC dates), oldest first, read from Elasticsearch.
    days: list[str] = dataclasses.field(default_factory=list)
    #: What the dry run planned for each rule, by uuid.
    plans: dict[str, dict[str, Any]] = dataclasses.field(default_factory=dict)


def state(run: Any) -> State:
    if not hasattr(run, "elastic_state"):
        run.elastic_state = State()
    return run.elastic_state  # type: ignore[no-any-return]


def env_of(run: Any) -> Mapping[str, str]:
    return run.session.exports  # type: ignore[no-any-return]


def licence(run: Any) -> str:
    return str(env_of(run).get("E2E_ELASTIC_LICENCE", "basic"))


def place(run: Any, case: cases.Case, status: str = "PRODUCTION") -> Placed:
    """Track *case* as a rule of this run (a fresh uuid, a name under the run's prefix)."""
    placed = Placed(case, run.session.new_uuid(run.prefix, 0), f"{run.prefix} {case.key}", status)
    state(run).placed[case.key] = placed
    return placed


def write(run: Any, *placed: Placed) -> None:
    for item in placed:
        run.workspace.write_rule(_Rule(item.uuid), item.render())


@dataclasses.dataclass(frozen=True)
class _Rule:
    """The one attribute ``Workspace.write_rule`` reads."""

    uuid: str


def planned_payloads(command: Command) -> dict[str, dict[str, Any]]:
    """A dry run's Kibana body of each rule, by uuid (the first tenant's)."""
    rows = (command.get("payloads", "elastic", default=[]) or []) if command.json else []
    return {row["uuid"]: row["api_request"]["payload"] for row in rows if row.get("api_request")}


def deploy_cases(run: Any, *placed: Placed, message: str) -> tuple[Command, Command]:
    """Write and commit *placed*, show the dry run, deploy for real: ``(dry run, deploy)``."""
    write(run, *placed)
    run.workspace.commit(message)
    dry = run.deploy("--dry-run")
    real = run.deploy()
    return dry, real


def execution(run: Any, uuid: str, space: str | None = None) -> dict[str, Any]:
    """Kibana's last execution of the rule: ``{status, message}`` (empty before it ran)."""
    held = elastic.get_rule(env_of(run), uuid, space)
    summary = ((held or {}).get("raw", {}).get("execution_summary") or {}).get("last_execution")
    return summary or {}


def wait_executed(run: Any, uuids: list[str], seconds: float = 150.0) -> dict[str, dict[str, Any]]:
    """Wait until each rule ran once (Kibana's task manager picks a new rule up within a minute)."""
    deadline = time.monotonic() + seconds
    seen: dict[str, dict[str, Any]] = {}
    pending = list(uuids)
    while pending and time.monotonic() < deadline:
        for uuid in list(pending):
            last = execution(run, uuid)
            if last.get("status") not in (None, "going to run", "running"):
                seen[uuid] = last
                pending.remove(uuid)
        if pending:
            time.sleep(3)
    for uuid in pending:
        seen[uuid] = execution(run, uuid) or {"status": "never ran"}
    return seen


# --------------------------------------------------------------------------------------------
# Sandboxes: another workspace, another tenant file, another environment
# --------------------------------------------------------------------------------------------


class Sandbox:
    """A second workspace with its own platform file and environment, for what the lifecycle's
    one tenant cannot show (two spaces, TLS settings, a weaker key). Its commands are appended to
    the step's own record, so the report shows them."""

    def __init__(
        self,
        run: Any,
        toml: str,
        env: Mapping[str, str],
        *,
        drop: tuple[str, ...] = (),
    ) -> None:
        self.run = run
        self.tmp = tempfile.TemporaryDirectory(prefix="e2e-elastic-sandbox-")
        root = Path(self.tmp.name)
        self.workspace = Workspace(root / "workspace", "elastic")
        self.workspace.write(".opentide/configurations/platforms/elastic.toml", toml)
        self.opentide = Opentide(
            run.opentide.binary, self.workspace, {**run.session.env, **env}, root / "home"
        )
        for name in drop:
            self.opentide.env.pop(name, None)
        self.opentide.history = run.opentide.history
        self.workspace.commit("sandbox")

    def close(self) -> None:
        self.tmp.cleanup()

    def cmd(self, *args: str) -> Command:
        """``opentide --json <args>``, checked to print one JSON document."""
        command = self.opentide.run(*args)
        self.run.expect(
            command.json is not None or command.timed_out,
            f"`{' '.join(args[:2])}` printed no JSON document (--json purity)",
            exit_code=command.exit_code,
            stdout=command.stdout[:200],
            stderr=command.stderr[:300],
        )
        return command

    def deploy(self, *args: str, strategy: str = "RELEASE") -> Command:
        return self.cmd("deploy", "--strategy", strategy, "--platform", "elastic", *args)

    def drift(self, *args: str) -> Command:
        return self.cmd("drift", "--platform", "elastic", *args)

    def write_rule(self, placed: Placed) -> None:
        self.workspace.write_rule(_Rule(placed.uuid), placed.render())

    def remove_rule(self, placed: Placed) -> None:
        self.workspace.remove_rule(_Rule(placed.uuid))

    def commit(self, message: str) -> None:
        self.workspace.commit(message)


@contextlib.contextmanager
def sandbox(
    run: Any, toml: str, env: Mapping[str, str] | None = None, drop: tuple[str, ...] = ()
) -> Iterator[Sandbox]:
    box = Sandbox(run, toml, env or {}, drop=drop)
    try:
        yield box
    finally:
        box.close()


def tenant_toml(
    exports: Mapping[str, str],
    *,
    name: str = "lab",
    space: str | None = None,
    strategies: tuple[str, ...] = ("PREVIEW", "RELEASE"),
    ssl: str | None = None,
    kibana: str | None = None,
    elasticsearch: str | None = None,
    key_variable: str = "E2E_ELASTIC_API_KEY",
    extra: str = "",
) -> str:
    """A platform file with one tenant."""
    ssl_value = ssl if ssl is not None else exports.get("E2E_ELASTIC_SSL", "false")
    listed = ", ".join(f'"{s}"' for s in strategies)
    return (
        '[platform]\nenabled = true\nname = "Elastic Security"\n\n'
        f'[[tenants]]\nname = "{name}"\nstrategies = [{listed}]\n'
        f"[tenants.setup]\nssl = {ssl_value}\n"
        f'url = "{kibana or exports["E2E_ELASTIC_KIBANA_URL"]}"\n'
        f'elasticsearch_url = "{elasticsearch or exports["E2E_ELASTIC_ES_URL"]}"\n'
        f'api_key = "${key_variable}"\n'
        f'space = "{space or exports.get("E2E_ELASTIC_SPACE", "e2e")}"\n'
        'index = ["logs-*"]\n' + extra
    )


# --------------------------------------------------------------------------------------------
# Fixtures in the space: an exception list, a connector, a data view
# --------------------------------------------------------------------------------------------


def make_fixtures(run: Any) -> None:
    """The things a rule refers to by id: the space's exception list, connector and data view."""
    env, st = env_of(run), state(run)
    _, listed = elastic.kibana(
        env,
        "POST",
        "/api/exception_lists",
        {
            "list_id": f"{run.prefix}-exceptions",
            "name": f"{run.prefix} exceptions",
            "description": "e2e",
            "type": "detection",
            "namespace_type": "single",
        },
    )
    st.exception_list = {"id": listed["id"], "list_id": listed["list_id"]}
    _, connector = elastic.kibana(
        env,
        "POST",
        "/api/actions/connector",
        {"name": f"{run.prefix} log", "connector_type_id": ".server-log", "config": {}},
    )
    st.connector_id = connector["id"]
    _, view = elastic.kibana(
        env,
        "POST",
        "/api/data_views/data_view",
        {
            "data_view": {
                "title": cases.FIXED,
                "name": f"{run.prefix} view",
                "timeFieldName": "@timestamp",
            }
        },
    )
    st.data_view_id = view["data_view"]["id"]
    st.days = seeded_days(env)


def seeded_days(env: Mapping[str, str]) -> list[str]:
    """The UTC dates of the fixed events, oldest first."""
    _, body = elastic.es(
        env,
        "POST",
        f"/{cases.FIXED}/_search",
        {
            "size": 0,
            "query": {"term": {"event.dataset": "e2e.fixed"}},
            "aggs": {
                "days": {"date_histogram": {"field": "@timestamp", "calendar_interval": "day"}}
            },
        },
    )
    return [
        str(bucket["key_as_string"])[:10]
        for bucket in body["aggregations"]["days"]["buckets"]
        if bucket["doc_count"]
    ]


# --------------------------------------------------------------------------------------------
# Step: every rule type, deployed, read back, in sync
# --------------------------------------------------------------------------------------------


def all_cases(run: Any) -> list[cases.Case]:
    """The cases this tenant's licence runs."""
    st = state(run)
    sink = cases.kitchen_sink(
        exception_list=st.exception_list,
        connector_id=st.connector_id,
        suppression=True,
    )
    chosen = [*cases.CASES, sink, cases.BUILDING_BLOCK, cases.TENANT_INDEX]
    if st.data_view_id:
        chosen.append(cases.data_view_case(st.data_view_id))
    return chosen


def rule_types(run: Any) -> None:
    """Each rule type and language is planned, created as its type, held by Kibana as planned,
    in sync, and runs (Kibana executes it without an error)."""
    make_fixtures(run)
    chosen = all_cases(run)
    placed = [place(run, case) for case in chosen]
    dry, real = deploy_cases(run, *placed, message="e2e: one rule of every type")
    run.expect(dry.exit_code == 0, "the dry run exits 0", exit_code=dry.exit_code)
    plans = planned_payloads(dry)
    state(run).plans.update(plans)
    run.expect(
        set(plans) >= {p.uuid for p in placed},
        "the dry run plans every rule",
        missing=sorted({p.uuid for p in placed} - set(plans)),
    )
    run.expect(
        real.exit_code == 0,
        "deploy exits 0",
        exit_code=real.exit_code,
        message=real.get("message"),
    )
    rows = run.results_by_uuid(real)
    for item in placed:
        row = rows.get(item.uuid, {})
        run.expect(
            row.get("status") == "deployed" and row.get("action") == "create",
            f"{item.case.key}: created",
            row=row,
        )
        held = elastic.get_rule(env_of(run), item.uuid)
        if not run.expect(held is not None, f"{item.case.key}: Kibana holds the rule"):
            continue
        assert held is not None
        run.expect(
            held["type"] == item.case.kind,
            f"{item.case.key}: Kibana holds it as {item.case.kind}",
            held=held["type"],
        )
        plan = plans.get(item.uuid)
        if plan is None:
            continue
        mismatch = cases.differences(plan, held["raw"])
        run.expect(
            not mismatch, f"{item.case.key}: Kibana holds what the dry run planned", diff=mismatch
        )
        extra = cases.unplanned(plan, held["raw"])
        run.expect(
            not extra, f"{item.case.key}: Kibana holds nothing the plan left out", extra=extra
        )
    run.expect_in_sync(run.drift(), "after one rule of every type")
    again = run.deploy()
    run.expect(
        all(
            r.get("action") == "unchanged"
            for u, r in run.results_by_uuid(again).items()
            if u in {p.uuid for p in placed}
        ),
        "a redeploy of every type reports unchanged",
        actions={u: r.get("action") for u, r in run.results_by_uuid(again).items()},
    )
    runnable = [p.uuid for p in placed if p.case.licence is None or licence(run) != "basic"]
    outcomes = wait_executed(run, runnable)
    run.note(executions={placed_by(run, u): o.get("status") for u, o in outcomes.items()})
    for uuid, last in outcomes.items():
        key = placed_by(run, uuid)
        if key == cases.MACHINE_LEARNING.key:
            continue
        run.expect(
            last.get("status") in ("succeeded", "partial failure"),
            f"{key}: Kibana ran the rule",
            execution=last,
        )


def placed_by(run: Any, uuid: str) -> str:
    for key, item in state(run).placed.items():
        if item.uuid == uuid:
            return key
    return uuid


def make_ml_job(run: Any) -> None:
    """An anomaly detection job (closed) for the machine learning rule to name."""
    elastic.es(
        env_of(run),
        "PUT",
        f"/_ml/anomaly_detectors/{cases.ML_JOB}",
        {
            "description": "e2e",
            "analysis_config": {
                "bucket_span": "15m",
                "detectors": [{"function": "count", "partition_field_name": "host.name"}],
            },
            "data_description": {"time_field": "@timestamp"},
        },
        ok=(400,),
    )


def indicator_default_path(run: Any) -> None:
    """An indicator match rule that leaves ``indicator_path`` out is in sync after its deploy.

    Kibana answers ``threat_indicator_path: threat.indicator`` (its default) for such a rule.
    """
    item = place(run, cases.THREAT_DEFAULT_PATH)
    dry, real = deploy_cases(run, item, message="e2e: an indicator match without indicator_path")
    run.expect(real.exit_code == 0, "deploy exits 0", exit_code=real.exit_code)
    held = elastic.get_rule(env_of(run), item.uuid)
    run.require(held is not None, "Kibana holds the rule")
    assert held is not None
    plan = planned_payloads(dry)[item.uuid]
    run.expect(not cases.differences(plan, held["raw"]), "Kibana holds what was planned")
    run.note(kibana_indicator_path=held["raw"].get("threat_indicator_path"))
    try:
        run.expect_in_sync(run.drift(), "after an indicator match without indicator_path")
        again = run.deploy()
        row = run.results_by_uuid(again).get(item.uuid, {})
        run.expect(row.get("action") == "unchanged", "a redeploy changes nothing", row=row)
    finally:
        # Leave the workspace as it was, so the shared drift steps after this one see no stray rule.
        elastic.delete_rule(env_of(run), item.uuid)
        run.workspace.remove_rule(_Rule(item.uuid))
        run.workspace.commit("e2e: forget the indicator match without indicator_path")
        state(run).placed.pop(item.case.key, None)


# --------------------------------------------------------------------------------------------
# Step: a tamper per significant field, caught by drift naming the field, restored by drift fix
# --------------------------------------------------------------------------------------------


def _append_query(held: Mapping[str, Any]) -> str:
    return f'({held["query"]}) or process.name: "e2e-tampered.exe"'


def _other_threat(held: Mapping[str, Any]) -> list[dict[str, Any]]:
    return [
        {
            "framework": "MITRE ATT&CK",
            "tactic": {
                "id": "TA0001",
                "name": "Initial Access",
                "reference": "https://attack.mitre.org/tactics/TA0001/",
            },
            "technique": [],
        }
    ]


#: (label, the Kibana field the tamper writes, the new value from what Kibana holds, the member
#: of the compiled rule drift must name when that is not the field itself).
TAMPERS: tuple[tuple[str, str, Any, str | None], ...] = (
    ("severity", "severity", lambda held: "low", None),
    ("risk score", "risk_score", lambda held: 3, None),
    ("name", "name", lambda held: held["name"] + " (tampered)", None),
    ("description", "description", lambda held: "tampered description", None),
    ("query", "query", _append_query, None),
    ("interval", "interval", lambda held: "1h", None),
    ("look-back", "from", lambda held: "now-3h", None),
    ("max alerts", "max_signals", lambda held: 7, None),
    ("index", "index", lambda held: ["logs-*"], None),
    ("tags", "tags", lambda held: [*held["tags"], "tampered"], None),
    ("false positives", "false_positives", lambda held: ["tampered"], None),
    ("investigation guide", "note", lambda held: "tampered note", None),
    ("setup guide", "setup", lambda held: "tampered setup", None),
    ("references", "references", lambda held: ["https://example.invalid/tampered"], None),
    ("author", "author", lambda held: ["tampered"], None),
    ("MITRE threat", "threat", _other_threat, None),
    ("filters", "filters", lambda held: [], None),
    ("severity override", "severity_mapping", lambda held: [], None),
    ("risk override", "risk_score_mapping", lambda held: [], None),
    ("rule name override", "rule_name_override", lambda held: "host.name", None),
    ("timestamp override", "timestamp_override", lambda held: "@timestamp", None),
    (
        "highlighted fields",
        "investigation_fields",
        lambda held: {"field_names": ["tampered"]},
        None,
    ),
    ("required fields", "required_fields", lambda held: [], None),
    ("integrations", "related_integrations", lambda held: [], None),
    (
        "suppression",
        "alert_suppression",
        lambda held: {"group_by": ["user.name"], "missing_fields_strategy": "suppress"},
        None,
    ),
    ("building block", "building_block_type", lambda held: "default", None),
    ("query language", "language", lambda held: "lucene", None),
    ("rule actions", "actions", lambda held: [], None),
    ("exception lists", "exceptions_list", lambda held: [], None),
    ("timeline", "timeline_title", lambda held: "tampered timeline", None),
    ("enabled", "enabled", lambda held: not held["enabled"], None),
)


def drifted_paths(command: Command, uuid: str) -> list[str]:
    """The paths drift names for the rule *uuid* (empty when it names none)."""
    for finding in command.get("findings", default=[]) or []:
        if finding.get("uuid") == uuid:
            return [str(d.get("path")) for d in finding.get("differences") or []]
    return []


def tamper_fields(run: Any) -> None:
    """Each significant field of a rule that sets them all, changed in Kibana behind opentide's
    back: ``drift`` exits 1 and names that field (and no other rule), ``drift fix --to tenant``
    puts it back, and the rule is in sync and equal to the plan again."""
    st = state(run)
    item = st.placed[cases.KITCHEN_SINK_KEY]
    env = env_of(run)
    plan = st.plans[item.uuid]
    named: dict[str, list[str]] = {}
    for label, field, make, expected in TAMPERS:
        held = elastic.get_rule(env, item.uuid)
        run.require(held is not None, f"{label}: the rule is on the tenant")
        assert held is not None
        raw = held["raw"]
        try:
            new = make(raw)
        except KeyError:
            new = None
        try:
            changes = {field: new}
            if field == "timeline_title":
                # Kibana takes a timeline's title only together with its id.
                changes["timeline_id"] = "e2e-tampered-timeline"
            elastic.patch_rule(env, item.uuid, changes)
        except _http.VendorError as error:
            run.expect(
                False, f"{label}: Kibana refused the tamper of {field}", error=str(error)[:300]
            )
            continue
        after = elastic.get_rule(env, item.uuid)
        changed = after is not None and after["raw"].get(field) != raw.get(field)
        if not run.expect(changed, f"{label}: the tamper changed {field} in Kibana"):
            continue
        command = run.drift()
        run.expect(command.exit_code == 1, f"{label}: drift exits 1", exit_code=command.exit_code)
        findings = {f.get("uuid") for f in command.get("findings", default=[]) or []}
        run.expect(findings == {item.uuid}, f"{label}: drift names this rule only", found=findings)
        paths = drifted_paths(command, item.uuid)
        named[label] = paths
        want = expected or field
        run.expect(
            any(path == want or path.startswith((f"{want}.", f"{want}[")) for path in paths),
            f"{label}: drift names {want}",
            paths=paths,
        )
        fix = run.run("drift", "fix", "--platform", "elastic", "--to", "tenant", "--yes")
        run.expect(fix.exit_code == 0, f"{label}: drift fix exits 0", exit_code=fix.exit_code)
        fixed = [f for f in fix.get("fixes", default=[]) or [] if f.get("uuid") == item.uuid]
        run.expect(
            len(fixed) == 1 and fixed[0].get("result") == "applied",
            f"{label}: the fix was applied",
            fixes=fixed,
        )
        back = elastic.get_rule(env, item.uuid)
        mismatch = cases.differences(plan, back["raw"]) if back else ["gone"]
        run.expect(not mismatch, f"{label}: Kibana holds the planned rule again", diff=mismatch)
        run.expect_in_sync(run.drift(), f"after the fix of {label}")
    run.note(drift_paths=named)


# --------------------------------------------------------------------------------------------
# Step: backtest counts exactly the alerts the seed data implies
# --------------------------------------------------------------------------------------------


def day_after(day: str) -> str:
    return (datetime.date.fromisoformat(day) + datetime.timedelta(days=1)).isoformat()


def alert_counts(run: Any) -> None:
    """``opentide backtest`` of each rule over the three seeded days counts, per day, the alerts
    the data of ``containers/elastic/seed.py`` implies (Kibana replays the rule itself)."""
    st = state(run)
    days = st.days
    run.require(len(days) == 3, "the fixed events cover three days", days=days)
    counted = [p for p in st.placed.values() if p.case.per_day is not None and not p.case.licence]

    def replay(items: list[Placed]) -> dict[str, Any]:
        args = [
            "backtest",
            "--platform",
            "elastic",
            "--no-base",
            "--from",
            days[0],
            "--to",
            day_after(days[-1]),
        ]
        for item in items:
            args += ["--uuid", item.uuid]
        command = run.run(*args)
        run.expect(
            command.exit_code in (0, 1), "backtest exits 0 or 1", exit_code=command.exit_code
        )
        return {r["rule"]["uuid"]: r for r in command.get("results", default=[]) or []}

    def wanted(item: Placed) -> list[int | None]:
        first = item.case.first_day if item.case.first_day is not None else item.case.per_day
        return [first] + [item.case.per_day] * (len(days) - 1)

    results = replay(counted)
    # A replay is Kibana's preview of each rule over a window: one that disagrees with the seed
    # is run once more before it counts as a failure (the retry is in the report).
    again = [item for item in counted if results.get(item.uuid, {}).get("daily") != wanted(item)]
    retried: list[str] = []
    if again:
        retried = [item.case.key for item in again]
        results.update(replay(again))
    run.note(retried=retried)
    seen = {}
    for item in counted:
        result = results.get(item.uuid, {})
        want = wanted(item)
        seen[item.case.key] = result.get("daily")
        run.expect(
            result.get("status") not in (None, "unreachable", "unsupported"),
            f"{item.case.key}: the replay ran",
            status=result.get("status"),
            reason=result.get("reason"),
        )
        run.expect(
            result.get("fidelity") == "native",
            f"{item.case.key}: Kibana's own replay",
            fidelity=result.get("fidelity"),
        )
        run.expect(
            result.get("daily") == want,
            f"{item.case.key}: the alerts of each day are {want}",
            daily=result.get("daily"),
        )
        run.expect(
            result.get("alerts") == sum(want),
            f"{item.case.key}: {sum(want)} alerts in all",
            alerts=result.get("alerts"),
        )
    run.note(
        daily=seen,
        windows={
            item.case.key: [
                (results.get(item.uuid, {}).get("window") or {}).get("from"),
                results.get(item.uuid, {}).get("notes"),
            ]
            for item in counted
        },
    )


# --------------------------------------------------------------------------------------------
# Steps: query in every language, `query --rule`, live and offline validation
# --------------------------------------------------------------------------------------------


def window(run: Any) -> list[str]:
    """``--from``/``--to`` over the three seeded days."""
    days = state(run).days
    return ["--from", f"{days[0]}T00:00:00Z", "--to", f"{day_after(days[-1])}T00:00:00Z"]


#: (label, the language flag, the query, the rows it returns over the three seeded days).
AD_HOC: tuple[tuple[str, str | None, str, int], ...] = (
    (
        "ES|QL",
        None,
        'FROM e2e-fixed | WHERE process.name == "powershell.exe" | KEEP @timestamp, host.name',
        9,
    ),
    ("ES|QL, no match", None, 'FROM e2e-fixed | WHERE process.name == "nothing.exe"', 0),
    ("EQL", "eql", 'process where process.name == "cmd.exe"', 6),
    (
        "EQL sequence",
        "eql",
        'sequence by host.name with maxspan=5m [process where process.name == "powershell.exe"]'
        ' [network where destination.ip == "10.0.0.5"]',
        12,
    ),
    ("Lucene", "lucene", 'process.name:"powershell.exe" AND NOT user.name:bob', 6),
    ("Kibana KQL", "kuery", 'process.name: "powershell.exe"', 9),
)

#: The rows of ``query --rule`` for each case over the three seeded days: the rule's event query.
RULE_ROWS = {
    "kql": 9,
    "lucene": 6,
    "eql": 6,
    "eql_sequence": 12,
    "esql": 9,
    "esql_stats": 2,
    "threshold": 9,
    "threshold_cardinality": 18,
    "new_terms": 18,
    "threat_match": 12,
    "kitchen_sink": 9,
    "data_view": 6,
    "building_block": 3,
}


def query_languages(run: Any) -> None:
    """``opentide query`` in every language the platform runs, with the rows the seed implies, and
    its failures: a query Elastic refuses is a failed tenant (exit 1), a limit truncates."""
    base = ["query", "--platform", "elastic", "--tenant", "lab", *window(run)]
    for label, language, text, rows in AD_HOC:
        extra = ["--language", language, "--index", cases.FIXED] if language else []
        command = run.run(*base, *extra, text)
        result = (command.get("results", default=[{}]) or [{}])[0]
        run.expect(command.exit_code == 0, f"{label}: exit 0", exit_code=command.exit_code)
        run.expect(result.get("status") == "ok", f"{label}: the tenant answered", result=result)
        run.expect(
            result.get("row_count") == rows,
            f"{label}: {rows} rows",
            row_count=result.get("row_count"),
        )
        run.expect(
            result.get("language") == (language or "esql"),
            f"{label}: run as {language or 'esql'}",
            language=result.get("language"),
        )
    esql = AD_HOC[0][2]
    cut = run.run(*base, "--limit", "4", esql)
    result = (cut.get("results", default=[{}]) or [{}])[0]
    run.expect(
        result.get("row_count") == 4 and result.get("truncated") is True,
        "--limit 4 keeps four rows and says more matched",
        row_count=result.get("row_count"),
        truncated=result.get("truncated"),
    )
    for label, language, text, fragment in (
        (
            "ES|QL unknown column",
            None,
            "FROM e2e-fixed | WHERE no_such_column == 1",
            "Unknown column",
        ),
        ("ES|QL syntax", None, "FROM e2e-fixed | WHER x", "WHER"),
        ("EQL syntax", "eql", "process where (", "no viable alternative"),
        ("Lucene unknown index", "lucene", "a:b", "no such index"),
    ):
        extra = ["--language", language, "--index", cases.FIXED] if language else []
        if label == "Lucene unknown index":
            extra = ["--language", "lucene", "--index", "e2e-no-such-index"]
        command = run.run(*base, *extra, text)
        result = (command.get("results", default=[{}]) or [{}])[0]
        run.expect(command.exit_code == 1, f"{label}: exit 1", exit_code=command.exit_code)
        run.expect(
            result.get("status") == "failed",
            f"{label}: the tenant failed it",
            status=result.get("status"),
        )
        run.expect(
            fragment in json.dumps(result),
            f"{label}: names Elastic's reason ({fragment})",
            result=result,
        )
    # The rule's own query, in the rule's language and index.
    seen = {}
    for item in state(run).placed.values():
        rows = RULE_ROWS.get(item.case.key)
        if rows is None:
            continue
        command = run.run(
            *base[:1], "--platform", "elastic", "--tenant", "lab", *window(run), "--rule", item.uuid
        )
        result = (command.get("results", default=[{}]) or [{}])[0]
        seen[item.case.key] = result.get("row_count")
        run.expect(
            command.exit_code == 0,
            f"{item.case.key}: query --rule exits 0",
            exit_code=command.exit_code,
        )
        run.expect(
            result.get("row_count") == rows,
            f"{item.case.key}: query --rule returns {rows} rows",
            row_count=result.get("row_count"),
            warnings=result.get("warnings"),
        )
    run.note(rule_rows=seen)


def validate_live(run: Any, key: str, **block: Any) -> Command:
    """``validate query --live`` of a rule made from case *key* with *block* changed, written to a
    file for the call and removed after it."""
    base = next(c for c in cases.CASES if c.key == key)
    changed = dataclasses.replace(base, block={**base.block, **block})
    item = Placed(changed, run.session.new_uuid(run.prefix, 0), f"{run.prefix} probe {key}")
    run.workspace.write_rule(_Rule(item.uuid), item.render())
    try:
        return run.run(
            "validate",
            "query",
            "--live",
            "--platform",
            "elastic",
            "--file",
            f"objects/rules/{item.uuid}.yaml",
        )
    finally:
        run.workspace.remove_rule(_Rule(item.uuid))


def live_validation(run: Any) -> None:
    """``validate query --live`` accepts a good query of each language and refuses what Elastic
    refuses: bad syntax in KQL, EQL and ES|QL, an unknown ES|QL column, an unknown EQL field and
    an unknown aggregation field; an unknown index or a field KQL cannot check is a warning."""
    before = run.session.count(run.prefix)
    for case in cases.CASES:
        command = validate_live(run, case.key)
        run.expect(
            command.exit_code == 0,
            f"{case.key}: a good query passes",
            exit_code=command.exit_code,
            message=command.get("message"),
        )
        run.expect(command.get("ok") is True, f"{case.key}: ok")
    for label, key, block in (
        ("KQL syntax", "kql", {"query": 'process.name: ("powershell.exe" and'}),
        ("EQL syntax", "eql", {"query": "process where ("}),
        ("EQL unknown field", "eql", {"query": "process where no.such_field == 1"}),
        ("ES|QL syntax", "esql", {"query": "FROM e2e-fixed | WHER x"}),
        (
            "ES|QL unknown column",
            "esql",
            {"query": "FROM e2e-fixed METADATA _id | WHERE no_such == 1"},
        ),
        ("threshold unknown field", "threshold", {"threshold": {"field": ["no.such"], "value": 2}}),
    ):
        command = validate_live(run, key, **block)
        run.expect(command.exit_code == 1, f"{label}: exit 1", exit_code=command.exit_code)
        run.expect(command.get("ok") is False, f"{label}: not ok")
        run.expect(
            command.get("failure", "code") == "query_rejected",
            f"{label}: the failure is query_rejected",
            failure=command.get("failure"),
        )
        run.expect(bool(command.get("rejected")), f"{label}: the rejected query is listed")
    for label, key, block in (
        ("unknown index", "kql", {"index": ["e2e-no-such-index-*"]}),
        ("KQL unknown field", "kql", {"query": 'no.such_field: "x"'}),
    ):
        command = validate_live(run, key, **block)
        run.expect(
            command.exit_code == 0 and command.get("ok") is True,
            f"{label}: only a warning (Elastic cannot say)",
            exit_code=command.exit_code,
        )
    run.expect(run.session.count(run.prefix) == before, "the checks wrote no rule to the tenant")


def live_bad_lucene(run: Any) -> None:
    """``validate query --live`` refuses a Lucene query Elasticsearch cannot parse.

    Kibana's preview answers no error for ``process.name:(``, so the check passes a query that
    every search of it fails.
    """
    command = validate_live(run, "lucene", query="process.name:(")
    run.expect(command.exit_code == 1, "a Lucene syntax error: exit 1", exit_code=command.exit_code)
    run.expect(command.get("ok") is False, "a Lucene syntax error: not ok")


def offline_queries(run: Any) -> None:
    """``validate`` (no tenant) refuses a query its engine cannot parse, in every language;
    ``validate query`` without ``--live`` checks them offline."""
    for label, key, block in (
        ("KQL", "kql", {"query": 'process.name: ("powershell.exe" and'}),
        ("Lucene", "lucene", {"query": "process.name:("}),
        ("EQL", "eql", {"query": "process where ("}),
        ("ES|QL", "esql", {"query": "FROM e2e-fixed | WHER x"}),
    ):
        base = next(c for c in cases.CASES if c.key == key)
        for text, passes in ((None, True), (block["query"], False)):
            changed = dataclasses.replace(
                base, block={**base.block, **({"query": text} if text else {})}
            )
            item = Placed(
                changed, run.session.new_uuid(run.prefix, 0), f"{run.prefix} offline {key}"
            )
            run.workspace.write_rule(_Rule(item.uuid), item.render())
            try:
                command = run.run(
                    "validate", "--check", "queries", "--file", f"objects/rules/{item.uuid}.yaml"
                )
            finally:
                run.workspace.remove_rule(_Rule(item.uuid))
            run.expect(
                (command.exit_code == 0) is passes,
                f"{label}: {'a good query passes' if passes else 'a syntax error fails'} offline",
                exit_code=command.exit_code,
            )
    command = run.run("validate", "query", "--platform", "elastic")
    run.expect(
        command.exit_code == 0, "validate query (offline) passes", exit_code=command.exit_code
    )
    run.expect(
        command.get("mode") == "offline", "and says it ran offline", mode=command.get("mode")
    )


# --------------------------------------------------------------------------------------------
# Step: two tenants on one instance, two spaces, two strategies
# --------------------------------------------------------------------------------------------

DEPLOYMENT_TOML = "".join(
    f'[[statuses]]\nname = "{name}"\ndescription = "e2e"\nstrategy = "{strategy}"\n\n'
    for name, strategy in (
        ("DEVELOPMENT", "PREVIEW"),
        ("PRODUCTION", "RELEASE"),
        ("CANARY", "UNIVERSAL"),
        ("DISABLED", "DISABLEMENT"),
        ("REMOVED", "DELETION"),
    )
)


def two_tenant_toml(env: Mapping[str, str]) -> str:
    """A platform file with a tenant per space: ``preview`` takes PREVIEW runs, ``release``
    RELEASE runs."""
    first = tenant_toml(
        env, name="preview", space=env["E2E_ELASTIC_SPACE_PREVIEW"], strategies=("PREVIEW",)
    )
    second = tenant_toml(
        env, name="release", space=env["E2E_ELASTIC_SPACE"], strategies=("RELEASE",)
    )
    return first + "\n" + second[second.index("[[tenants]]") :]


def holds(run: Any, item: Placed, space: str) -> dict[str, Any] | None:
    return elastic.get_rule(env_of(run), item.uuid, space)


def two_tenants(run: Any) -> None:
    """Two tenants (two Kibana spaces) with different strategies: a PREVIEW run reaches only the
    preview space and a RELEASE run only the release space; a UNIVERSAL rule both; a disable or a
    delete is a RELEASE run's and leaves the preview copy."""
    env = env_of(run)
    preview, release = env["E2E_ELASTIC_SPACE_PREVIEW"], env["E2E_ELASTIC_SPACE"]
    base = cases.CASES[0]
    mine = {
        key: Placed(
            dataclasses.replace(base, key=key),
            run.session.new_uuid(run.prefix, 0),
            f"{run.prefix} {key}",
            status,
        )
        for key, status in (
            ("only_preview", "DEVELOPMENT"),
            ("only_release", "PRODUCTION"),
            ("both", "CANARY"),
        )
    }
    with sandbox(run, two_tenant_toml(env)) as box:
        box.workspace.write(".opentide/configurations/deployment.toml", DEPLOYMENT_TOML)
        for item in mine.values():
            box.write_rule(item)
        box.commit("two tenants: three rules")
        pv, rl, bo = mine["only_preview"], mine["only_release"], mine["both"]

        def reach(command: Command) -> dict[str, set[str]]:
            """The tenants each planned rule goes to, by rule key."""
            by_uuid: dict[str, set[str]] = {}
            for row in command.get("changes", default=[]) or []:
                by_uuid.setdefault(row["uuid"], set()).add(row["tenant"])
            return {key: by_uuid.get(item.uuid, set()) for key, item in mine.items()}

        dry = box.deploy("--all", "--dry-run", strategy="PREVIEW")
        run.expect(dry.exit_code == 0, "PREVIEW dry run exits 0", exit_code=dry.exit_code)
        run.expect(
            reach(dry) == {"only_preview": {"preview"}, "only_release": set(), "both": {"preview"}},
            "a PREVIEW run plans the PREVIEW and UNIVERSAL rules, for the preview tenant only",
            reach=reach(dry),
        )
        run.expect(
            {s.get("uuid") for s in dry.get("skipped", default=[]) or []} >= {rl.uuid},
            "the RELEASE rule is listed as skipped by status",
            skipped=dry.get("skipped"),
        )
        done = box.deploy("--all", strategy="PREVIEW")
        run.expect(done.exit_code == 0, "PREVIEW deploy exits 0", exit_code=done.exit_code)
        run.expect(
            [holds(run, i, preview) is not None for i in (pv, rl, bo)] == [True, False, True],
            "after a PREVIEW run the preview space holds the PREVIEW and UNIVERSAL rules",
        )
        run.expect(
            [holds(run, i, release) is not None for i in (pv, rl, bo)] == [False, False, False],
            "after a PREVIEW run the release space holds none",
        )
        dry = box.deploy("--all", "--dry-run", strategy="RELEASE")
        run.expect(
            reach(dry) == {"only_preview": set(), "only_release": {"release"}, "both": {"release"}},
            "a RELEASE run plans the RELEASE and UNIVERSAL rules, for the release tenant only",
            reach=reach(dry),
        )
        done = box.deploy("--all", strategy="RELEASE")
        run.expect(done.exit_code == 0, "RELEASE deploy exits 0", exit_code=done.exit_code)
        run.expect(
            [holds(run, i, release) is not None for i in (pv, rl, bo)] == [False, True, True],
            "after a RELEASE run the release space holds the RELEASE and UNIVERSAL rules",
        )
        run.expect(
            [holds(run, i, preview) is not None for i in (pv, rl, bo)] == [True, False, True],
            "and the preview space is as it was",
        )
        drift = box.drift()
        run.expect(
            drift.exit_code == 0,
            "drift of both tenants exits 0",
            exit_code=drift.exit_code,
            findings=drift.get("findings"),
        )
        run.expect(
            sorted(drift.get("platforms", 0, "tenants", default=[])) == ["preview", "release"],
            "drift reads both tenants",
            platforms=drift.get("platforms"),
        )
        # A tamper in one space is drift of that tenant only.
        elastic.patch_rule(env, bo.uuid, {"severity": "low"}, preview)
        found = box.drift()
        run.expect(
            sorted(
                (f.get("tenant"), f.get("uuid")) for f in found.get("findings", default=[]) or []
            )
            == [("preview", bo.uuid)],
            "a tamper in the preview space is drift of the preview tenant only",
            findings=found.get("findings"),
        )
        box.cmd("drift", "fix", "--platform", "elastic", "--to", "tenant", "--yes")
        run.expect_in_sync(box.drift(), "two tenants, after the fix")
        # Retire: a disable and a delete are a RELEASE run's.
        for item, status in ((pv, "DISABLED"), (rl, "DISABLED"), (bo, "REMOVED")):
            item.status = status
            box.write_rule(item)
        box.commit("two tenants: retire")
        quiet = box.deploy(strategy="PREVIEW")
        run.expect(
            quiet.exit_code == 0,
            "a PREVIEW run over retired rules exits 0",
            exit_code=quiet.exit_code,
        )
        run.expect(
            [(holds(run, i, preview) or {}).get("enabled") for i in (pv, bo)] == [True, True]
            and [(holds(run, i, release) or {}).get("enabled") for i in (rl, bo)] == [True, True],
            "a PREVIEW run disables and deletes nothing",
        )
        retire = box.deploy(strategy="RELEASE")
        run.note(retire_rows=retire.get("results"))
        run.expect(
            retire.exit_code == 0,
            "the RELEASE run that retires exits 0",
            exit_code=retire.exit_code,
            message=retire.get("message"),
        )
        run.expect(
            (holds(run, rl, release) or {}).get("enabled") is False,
            "the RELEASE rule is disabled in the release space",
        )
        run.expect(
            holds(run, bo, release) is None, "the UNIVERSAL rule is deleted from the release space"
        )
        run.expect(
            [(holds(run, i, preview) or {}).get("enabled") for i in (pv, bo)] == [True, True],
            "the preview copies stay: enabled, both there",
        )
        stray = holds(run, pv, release)
        run.note(disable_of_a_preview_only_rule_creates_a_disabled_copy=stray is not None)
        run.expect(
            stray is None or stray.get("enabled") is False,
            "a disable of a PREVIEW-only rule never leaves an enabled copy in the release space",
            held=stray and stray.get("enabled"),
        )
        promotion(run, box, preview, release)
    for space in (preview, release):
        for item in mine.values():
            elastic.delete_rule(env, item.uuid, space)


def promotion(run: Any, box: Sandbox, preview: str, release: str) -> None:
    """On a push to the default branch a RELEASE run promotes a PREVIEW rule to the promotion
    target before it deploys; anywhere else it does not."""
    env = env_of(run)
    base = cases.CASES[0]
    item = Placed(
        dataclasses.replace(base, key="promoted"),
        run.session.new_uuid(run.prefix, 0),
        f"{run.prefix} promoted",
        "DEVELOPMENT",
    )
    box.write_rule(item)
    box.commit("promotion: a rule in DEVELOPMENT")
    plain = box.deploy(strategy="RELEASE")
    run.expect(plain.exit_code == 0, "a RELEASE run outside CI exits 0", exit_code=plain.exit_code)
    run.expect(holds(run, item, release) is None, "outside CI a DEVELOPMENT rule is not promoted")
    head = git(box.workspace.root, "rev-parse", "HEAD").stdout.strip()
    before = git(box.workspace.root, "rev-parse", "HEAD~1").stdout.strip()
    event = box.workspace.write(
        "../event.json",
        json.dumps({"before": before, "after": head, "repository": {"default_branch": "main"}}),
    )
    ci = {
        "GITHUB_ACTIONS": "true",
        "GITHUB_EVENT_NAME": "push",
        "GITHUB_EVENT_PATH": str(event),
        "GITHUB_REF": "refs/heads/main",
        "GITHUB_SHA": head,
        # the checkout is the sandbox, not the runner's own (a shallow clone of opentide)
        "GITHUB_WORKSPACE": str(box.workspace.root),
        "OPENTIDE_DEFAULT_BRANCH": "main",
    }
    saved = dict(box.opentide.env)
    box.opentide.env.update(ci)
    try:
        promoted = box.deploy(strategy="RELEASE")
    finally:
        box.opentide.env.clear()
        box.opentide.env.update(saved)
    run.note(promotion=promoted.get("results"), promotion_message=promoted.get("message"))
    run.expect(
        promoted.exit_code == 0,
        "a RELEASE run on the default branch exits 0",
        exit_code=promoted.exit_code,
        message=promoted.get("message"),
    )
    held = holds(run, item, release)
    run.expect(
        held is not None and held.get("enabled") is True,
        "on the default branch a DEVELOPMENT rule is promoted and deployed enabled",
    )
    run.expect(holds(run, item, preview) is None, "and not to the preview space")
    elastic.delete_rule(env, item.uuid, release)


# --------------------------------------------------------------------------------------------
# Step: rules made by hand in Kibana, extracted, validated, deployed
# --------------------------------------------------------------------------------------------

_MITRE = [
    {
        "framework": "MITRE ATT&CK",
        "tactic": {
            "id": "TA0002",
            "name": "Execution",
            "reference": "https://attack.mitre.org/tactics/TA0002/",
        },
        "technique": [
            {
                "id": "T1059",
                "name": "Command and Scripting Interpreter",
                "reference": "https://attack.mitre.org/techniques/T1059/",
                "subtechnique": [
                    {
                        "id": "T1059.001",
                        "name": "PowerShell",
                        "reference": "https://attack.mitre.org/techniques/T1059/001/",
                    }
                ],
            }
        ],
    }
]


def by_hand(prefix: str) -> list[dict[str, Any]]:
    """The rules an analyst creates in Kibana's UI, as the API takes them: one of each type."""

    def common(key: str, uuid: str) -> dict[str, Any]:
        return {
            "rule_id": uuid,
            "name": f"{prefix} extract {key}",
            "description": f"made by hand: {key}",
            "severity": "high",
            "risk_score": 73,
            "interval": "5m",
            "from": "now-6m",
            "enabled": True,
            "tags": ["analyst", "hand-made"],
            "threat": _MITRE,
            "false_positives": ["admins"],
            "references": ["https://example.invalid/a"],
            "author": ["analyst"],
            "note": "Check the host.",
            "max_signals": 50,
        }

    import uuid as uuid_module

    def make(key: str, **fields: Any) -> dict[str, Any]:
        return {**common(key, str(uuid_module.uuid4())), **fields}

    index = [cases.FIXED]
    return [
        make(
            "kql",
            type="query",
            language="kuery",
            query='process.name: "powershell.exe"',
            index=index,
        ),
        make(
            "lucene", type="query", language="lucene", query='process.name:"cmd.exe"', index=index
        ),
        make(
            "eql",
            type="eql",
            language="eql",
            query='process where process.name == "cmd.exe"',
            index=index,
        ),
        make(
            "esql",
            type="esql",
            language="esql",
            query='FROM e2e-fixed METADATA _id, _version, _index | WHERE process.name == "cmd.exe"',
        ),
        make(
            "threshold",
            type="threshold",
            language="kuery",
            query='process.name: "powershell.exe"',
            index=index,
            threshold={"field": ["host.name"], "value": 2},
        ),
        make(
            "new_terms",
            type="new_terms",
            language="kuery",
            query="event.category: process",
            index=index,
            new_terms_fields=["user.name"],
            history_window_start="now-7d",
        ),
        make(
            "threat_match",
            type="threat_match",
            language="kuery",
            query="event.category: network",
            index=index,
            threat_index=[cases.INDICATORS],
            threat_query='threat.indicator.type: "ipv4-addr"',
            threat_mapping=[
                {
                    "entries": [
                        {
                            "field": "destination.ip",
                            "type": "mapping",
                            "value": "threat.indicator.ip",
                        }
                    ]
                }
            ],
        ),
    ]


def _without_links(value: Any) -> Any:
    """*value* without the ``reference`` links of an ATT&CK ``threat`` (Kibana's UI writes
    ``.../T1059/``, opentide ``.../T1059``)."""
    if isinstance(value, dict):
        return {k: _without_links(v) for k, v in value.items() if k != "reference"}
    if isinstance(value, list):
        return [_without_links(v) for v in value]
    return value


def extract_round_trip(run: Any) -> None:
    """Rules created in Kibana by hand are extracted by ``generate extract elastic`` as rule files
    that validate; deploying them changes only what opentide adds (its marker tag), a second
    deploy is ``unchanged`` and drift is in sync."""
    env = env_of(run)
    space = env["E2E_ELASTIC_SPACE_PREVIEW"]
    bodies = by_hand(run.prefix)
    for body in bodies:
        elastic.kibana(env, "POST", "/api/detection_engine/rules", body, space=space)
    before = {b["rule_id"]: elastic.get_rule(env, b["rule_id"], space) for b in bodies}
    toml = tenant_toml(env, name="by-hand", space=space)
    try:
        with sandbox(run, toml) as box:
            command = box.cmd("generate", "extract", "elastic", "--space", space)
            run.expect(
                command.exit_code == 0,
                "extract exits 0",
                exit_code=command.exit_code,
                message=command.get("message"),
            )
            run.expect(
                command.get("extracted_count") == len(bodies) and command.get("skipped") == [],
                "every rule is extracted and none skipped",
                count=command.get("extracted_count"),
                skipped=command.get("skipped"),
            )
            imported = sorted((box.workspace.root / "Imported").glob("*.yaml"))
            run.expect(len(imported) == len(bodies), "one file per rule", files=len(imported))
            for path in imported:
                box.workspace.write(f"objects/rules/{path.name}", path.read_text(encoding="utf-8"))
            box.commit("extracted")
            valid = box.cmd("validate")
            run.expect(
                valid.exit_code == 0,
                "the extracted rules validate",
                exit_code=valid.exit_code,
                summary=valid.get("summary"),
            )
            first = box.deploy("--all")
            run.expect(
                first.exit_code == 0,
                "the first deploy exits 0",
                exit_code=first.exit_code,
                message=first.get("message"),
            )
            changed = {}
            for body in bodies:
                after = elastic.get_rule(env, body["rule_id"], space)
                old = (before[body["rule_id"]] or {})["raw"]
                new = (after or {})["raw"]
                moved = sorted(
                    key
                    for key in set(old) | set(new)
                    if key not in cases.KIBANA_OWN
                    and _without_links(old.get(key)) != _without_links(new.get(key))
                )
                changed[body["name"]] = moved
                run.expect(
                    set(moved) <= {"tags", "threat_language"},
                    f"{body['name']}: the deploy changes at most the tags (opentide's marker)",
                    changed=moved,
                )
                run.expect(
                    "opentide" in (new.get("tags") or []),
                    f"{body['name']}: the marker tag is on it",
                )
            run.note(first_deploy_changed=changed)
            second = box.deploy("--all")
            actions = {r.get("action") for r in second.get("results", default=[]) or []}
            run.expect(
                actions == {"unchanged"},
                "a second deploy leaves every rule unchanged",
                actions=sorted(actions),
            )
            run.expect_in_sync(box.drift(), "after the extracted rules are deployed")
    finally:
        elastic.delete_all(env, run.prefix, space)


# --------------------------------------------------------------------------------------------
# Step: keys with too few privileges
# --------------------------------------------------------------------------------------------

READ_INDICES = [{"names": ["logs-*", "e2e-*"], "privileges": ["read", "view_index_metadata"]}]


def weak_keys(run: Any) -> None:
    """A key that may not write rules fails the deploy with the status the tenant answered,
    and nothing is half written; the read-only commands say what they can and cannot do."""
    env = env_of(run)
    space = env["E2E_ELASTIC_SPACE"]
    kinds = {
        "no_kibana": dict(kibana=None, indices=READ_INDICES),
        "kibana_read": dict(kibana=["read"], indices=READ_INDICES),
        "no_indices": dict(kibana=["all"], indices=[]),
    }
    keys = {f"{run.prefix[:10]}_{kind}": kind for kind in kinds}
    base = cases.CASES[0]
    out = {}
    try:
        for name, kind in keys.items():
            key = elastic.make_key(env, name, space=space, **kinds[kind])
            item = Placed(
                dataclasses.replace(base, key=kind),
                run.session.new_uuid(run.prefix, 0),
                f"{run.prefix} weak {kind}",
            )
            with sandbox(
                run,
                tenant_toml(env, key_variable="E2E_ELASTIC_WEAK_KEY"),
                {"E2E_ELASTIC_WEAK_KEY": key},
            ) as box:
                box.write_rule(item)
                box.commit("a rule")
                deploy = box.deploy("--all")
                row = (deploy.get("results", default=[{}]) or [{}])[0]
                out[kind] = {
                    "exit": deploy.exit_code,
                    "failure": deploy.get("failure"),
                    "message": deploy.get("message"),
                    "row": row,
                    "failures": deploy.get("failures"),
                }
                created = holds(run, item, space)
                if kind == "no_indices":
                    # Kibana does not check index privileges when a rule is created: the rule is
                    # written and only its executions (and the ES pre-flight of `query`) fail.
                    run.expect(deploy.exit_code == 0, f"{kind}: deploy writes the rule")
                    run.expect(created is not None, f"{kind}: the rule exists")
                else:
                    run.expect(
                        deploy.exit_code == 1,
                        f"{kind}: deploy exits 1",
                        exit_code=deploy.exit_code,
                    )
                    run.expect(created is None, f"{kind}: nothing is created")
                    text = str((deploy.get("failure") or {}).get("message", ""))
                    run.expect(
                        "HTTP 403" in text and "auth error" in text,
                        f"{kind}: the failure carries the tenant's status",
                        message=text,
                    )
                    run.expect(
                        (row or {}).get("status") == "not_attempted",
                        f"{kind}: the rule is reported not attempted",
                    )
                live = box.cmd("validate", "query", "--live", "--platform", "elastic")
                out[kind]["live"] = [live.exit_code, live.get("failure"), live.get("message")]
                drift = box.drift()
                out[kind]["drift"] = [drift.exit_code, drift.get("summary"), drift.get("message")]
                ask = box.cmd(
                    "query", "--platform", "elastic", "--tenant", "lab", "FROM e2e-fixed | LIMIT 1"
                )
                out[kind]["query"] = [ask.exit_code, ask.get("message")]
                if created is not None:
                    elastic.delete_rule(env, item.uuid, space)
    finally:
        for name in keys:
            elastic.drop_key(env, name)
    run.note(weak=out)
