"""The SDK's backtest (#3664): ``opentide.backtest.plan`` and ``Connection.backtest``.

``plan`` runs the Rust core offline. ``Connection.backtest`` runs against a
SentinelOne stand-in on loopback that answers a PowerQuery with timed rows (the
cassette stand-in's rows have no time), and, for cancellation, one that never
answers. Nothing reaches a real host.
"""

from __future__ import annotations

import asyncio
import json
import re
import threading
import time
from collections.abc import Coroutine, Iterator
from contextlib import contextmanager
from datetime import UTC, date, datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, TypeVar

import pytest

from opentide import Connection, OpentideError, TenantConfig
from opentide.backtest import BacktestPlan, BacktestResult, plan

_T = TypeVar("_T")

RULE = """name: Example
metadata:
  uuid: 11111111-1111-4111-8111-111111111111
  schema: rule::1.1
configurations:
  sentinel_one:
    status: RELEASE
    name: Example
    severity: HIGH
    condition:
      type: Single Event
      single_event:
        query: event.type = "Process Creation"
"""
RULE_DOC = {
    "name": "Example",
    "metadata": {"uuid": "11111111-1111-4111-8111-111111111111", "schema": "rule::1.1"},
    "configurations": {
        "sentinel_one": {
            "status": "RELEASE",
            "name": "Example",
            "severity": "HIGH",
            "condition": {
                "type": "Single Event",
                "single_event": {"query": 'event.type = "Process Creation"'},
            },
        }
    },
}
SENTINEL_RULE = """name: Example
metadata:
  uuid: 11111111-1111-4111-8111-111111111111
  schema: rule::1.1
configurations:
  sentinel:
    status: RELEASE
    name: Example
    query: SecurityEvent | where EventID == 4688
    severity: Medium
    scheduling:
      frequency: 1h
      lookback: 1h
    grouping:
      event: AlertPerResult
    trigger:
      operator: GreaterThan
      threshold: 0
"""
NOW = "2026-12-14T05:00:00Z"


def run(work: Coroutine[Any, Any, _T]) -> _T:
    return asyncio.run(work)


def millis(day: int, hour: int) -> int:
    return int(datetime(2026, 12, day, hour, tzinfo=UTC).timestamp() * 1000)


class Console(BaseHTTPRequestHandler):
    """A SentinelOne console that answers every PowerQuery with `rows`, or
    never, when `stall` is set; it records each request."""

    rows: list[list[Any]] = []
    stall = threading.Event()
    asked: list[str] = []
    #: The `Authorization` header of each request, in order.
    tokens: list[str] = []
    #: The body of each request, in order.
    bodies: list[str] = []
    dropped = threading.Event()

    protocol_version = "HTTP/1.1"

    def log_message(self, format: str, *args: Any) -> None:
        return

    def _answer(self) -> None:
        type(self).asked.append(f"{self.command} {self.path.split('?')[0]}")
        type(self).tokens.append(self.headers.get("Authorization", ""))
        length = int(self.headers.get("Content-Length") or 0)
        body = self.rfile.read(length).decode("utf-8", "replace") if length else ""
        type(self).bodies.append(body)
        if type(self).stall.is_set():
            try:
                while not self.wfile.closed:
                    time.sleep(0.05)
                    self.connection.settimeout(0.05)
                    try:
                        if self.connection.recv(1, 2) == b"":  # MSG_PEEK
                            break
                    except TimeoutError:
                        continue
            except OSError:
                pass
            type(self).dropped.set()
            return
        body = json.dumps(
            {
                "data": {
                    "status": "FINISHED",
                    "progress": 100,
                    "queryId": "q-1",
                    "columns": [{"name": "event.time"}, {"name": "endpoint.name"}],
                    "data": type(self).rows,
                }
            }
        ).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    do_GET = _answer
    do_POST = _answer


@contextmanager
def console(rows: list[list[Any]], *, stall: bool = False) -> Iterator[str]:
    Console.rows = rows
    Console.asked = []
    Console.tokens = []
    Console.bodies = []
    Console.dropped = threading.Event()
    Console.stall = threading.Event()
    if stall:
        Console.stall.set()
    server = ThreadingHTTPServer(("127.0.0.1", 0), Console)
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        yield f"http://127.0.0.1:{server.server_address[1]}"
    finally:
        Console.stall.clear()
        server.shutdown()
        server.server_close()


def connect(url: str) -> Connection:
    tenant = TenantConfig(
        "sentinel_one", "soc", {"url": url, "api_token": "$S1_API_TOKEN", "account_id": "42"}
    )
    return Connection.open(tenant, environment={"S1_API_TOKEN": "token"})


THREE_DAYS = [
    [millis(11, 10), "ws-1"],
    [millis(12, 10), "ws-2"],
    [millis(12, 11), "ws-3"],
]


# --------------------------------------------------------------------------
# The offline plan
# --------------------------------------------------------------------------


def test_the_plan_of_a_streaming_rule_is_an_estimate_of_one_search() -> None:
    planned = plan(RULE, "sentinel_one", window="14d", now=NOW)
    assert isinstance(planned, BacktestPlan)
    assert (planned.plan, planned.fidelity) == ("estimate", "estimated")
    assert (planned.window.start, planned.window.end, planned.window.days) == (
        "2026-11-30T00:00:00Z",
        "2026-12-14T00:00:00Z",
        14,
    )
    assert (planned.runs, planned.queries, planned.sampled) == (0, 1, False)
    assert "streaming" in planned.notes
    assert planned.document["queries"][0]["kind"] == "rows"
    assert planned.document["queries"][0]["text"] == 'event.type = "Process Creation"'


def test_the_plan_of_a_row_wise_hourly_rule_is_folded_with_a_self_check() -> None:
    planned = plan(SENTINEL_RULE, "sentinel", window="7d", now=NOW)
    assert (planned.plan, planned.fidelity) == ("folded", "replayed")
    # 7 days of hourly runs; two chunks of the fold, three runs re-sent to
    # check it, and the count of the rule's source.
    assert planned.runs == 7 * 24
    kinds = [(query["kind"], query["run"]) for query in planned.document["queries"]]
    assert [kind for kind, _ in kinds].count("rows") == 5
    assert [run for kind, run in kinds if kind == "rows" and run is not None] == [
        [0, 0],
        [0, 1],
        [0, 2],
    ]
    assert kinds[-1] == ("source", None)
    assert planned.queries == 6
    assert planned.sampled is False
    assert planned.document["self_check"] == 3
    assert planned.document["fallback"] is True
    assert planned.document["language"] == "kql"


def test_an_aggregating_rule_past_the_cost_bound_is_sampled_and_estimated() -> None:
    aggregating = SENTINEL_RULE.replace(
        "SecurityEvent | where EventID == 4688",
        "SecurityEvent | summarize n = count() by Account | where n > 5",
    )
    exact = plan(aggregating, "sentinel", window="7d", max_queries_per_rule=500, now=NOW)
    assert (exact.plan, exact.fidelity, exact.sampled) == ("per_run", "replayed", False)
    sampled = plan(aggregating, "sentinel", window="7d", max_queries_per_rule=50, now=NOW)
    assert (sampled.plan, sampled.fidelity, sampled.sampled) == ("per_run", "estimated", True)
    assert "sampled" in sampled.notes
    assert sampled.runs == 7 * 24
    # 50 runs, and the count of the rule's source.
    assert sampled.queries <= 51


def test_a_rule_is_yaml_text_a_file_or_a_mapping(tmp_path: Path) -> None:
    from_text = plan(RULE, "sentinel_one", now=NOW).document
    file = tmp_path / "rule.yaml"
    file.write_text(RULE, encoding="utf-8")
    assert plan(file, "sentinel_one", now=NOW).document == from_text
    assert plan(RULE_DOC, "sentinel_one", now=NOW).document == from_text


def test_a_str_that_names_a_file_is_refused_with_the_way_to_pass_it(tmp_path: Path) -> None:
    """A ``str`` is YAML text, a ``Path`` a file: a path given as text used to fail as a
    rule "with no block" (#3632); it says what to do instead."""
    path = tmp_path / "rule.yaml"
    path.write_text(RULE, encoding="utf-8")
    with pytest.raises(OpentideError) as caught:
        plan(str(path), "sentinel_one", window="3d")
    assert caught.value.code == "usage_invalid_value"
    assert "pathlib.Path(" in str(caught.value)
    # The same file as a Path, and the same text, are rules.
    from_text = plan(RULE, "sentinel_one", now=NOW).document
    assert plan(path, "sentinel_one", now=NOW).document == from_text


def test_a_window_is_days_text_days_or_two_dates() -> None:
    seven_text = plan(RULE, "sentinel_one", window="7d", now=NOW)
    seven_int = plan(RULE, "sentinel_one", window=7, now=NOW)
    assert seven_text.window == seven_int.window
    assert seven_text.window.days == 7
    between = plan(RULE, "sentinel_one", from_date=date(2026, 12, 1), to_date="2026-12-04", now=NOW)
    assert (between.window.start, between.window.end, between.window.days) == (
        "2026-12-01T00:00:00Z",
        "2026-12-04T00:00:00Z",
        3,
    )


@pytest.mark.parametrize(
    "options",
    [
        {"window": "0d"},
        {"window": "91d"},
        {"window": "7"},
        {"window": "7d", "from_date": "2026-12-01", "to_date": "2026-12-04"},
        {"from_date": "2026-12-01"},
        {"to_date": "2026-12-04"},
        {"from_date": "2026-12-04", "to_date": "2026-12-01"},
        {"from_date": "not a day", "to_date": "2026-12-04"},
        {"now": "yesterday"},
    ],
    ids=str,
)
def test_a_window_the_command_would_refuse_is_a_usage_error(options: dict[str, Any]) -> None:
    with pytest.raises(OpentideError) as raised:
        plan(RULE, "sentinel_one", **options)
    assert raised.value.code == "usage_invalid_value"


def test_a_boolean_is_not_a_number_of_days() -> None:
    with pytest.raises(TypeError, match="boolean"):
        plan(RULE, "sentinel_one", window=True)


def test_a_platform_without_a_backtest_is_a_typed_error_not_a_plan() -> None:
    for platform in ("sysdig", "bitdefender", "harfanglab"):
        with pytest.raises(OpentideError) as raised:
            plan(RULE, platform, now=NOW)
        assert raised.value.code == "operation_unsupported", platform


def test_a_platform_that_is_not_built_in_and_a_rule_with_no_block_are_usage_errors() -> None:
    with pytest.raises(OpentideError) as raised:
        plan(RULE, "nowhere", now=NOW)
    assert raised.value.code == "usage_invalid_value"
    with pytest.raises(OpentideError) as raised:
        plan(RULE, "splunk", now=NOW)
    assert raised.value.code == "usage_invalid_value"
    assert "no block" in str(raised.value).lower() or "splunk" in str(raised.value).lower()


def test_text_that_is_not_a_rule_is_a_usage_error() -> None:
    with pytest.raises(OpentideError) as raised:
        plan("a: [", "sentinel_one")
    assert raised.value.code == "usage_invalid_value"


def test_the_same_rule_and_clock_plan_alike() -> None:
    first = plan(RULE, "sentinel_one", now=NOW)
    assert plan(RULE, "sentinel_one", now=NOW) == first


# --------------------------------------------------------------------------
# Connection.backtest
# --------------------------------------------------------------------------


def test_a_backtest_counts_what_the_tenant_returns_and_grades_it() -> None:
    with console(THREE_DAYS) as url:
        result = run(connect(url).backtest(RULE, window="3d", now=NOW))
        asked = list(Console.asked)
    assert isinstance(result, BacktestResult)
    assert (result.status, result.level) == ("within", "off")
    assert (result.platform, result.tenant) == ("sentinel_one", "soc")
    assert result.jobs == []  # no job may remain, and the document never names one
    assert (result.plan, result.fidelity) == ("estimate", "estimated")
    assert result.alerts == 3
    assert result.daily == [1, 2, 0]
    assert result.daily_peak is not None
    assert (result.daily_peak.date, result.daily_peak.alerts) == ("2026-12-12", 2)
    assert result.daily_mean == 1.0
    assert result.window.days == 3
    assert result.lower_bound == []
    assert "streaming" in result.notes
    assert result.is_lower_bound is False
    assert result.queries_sent == len(asked) >= 1
    # Counts only: no row of the tenant is in the document.
    text = json.dumps(result.document)
    assert "ws-1" not in text
    assert "ws-2" not in text


def test_the_document_is_the_commands_and_the_fields_agree_with_it() -> None:
    with console(THREE_DAYS) as url:
        result = run(connect(url).backtest(json.dumps(RULE_DOC), window=3, now=NOW))
    document = result.document
    assert document["status"] == result.status
    assert document["alerts"] == result.alerts
    assert document["daily"] == result.daily
    assert document["rule"] == {
        "uuid": "11111111-1111-4111-8111-111111111111",
        "name": "Example",
        "path": "",
    }
    assert document["budget"]["daily_mean"] == 5.0
    assert document["budget"]["daily_peak"] == 25


def test_a_budget_decides_the_status_one_key_at_a_time() -> None:
    with console(THREE_DAYS) as url:
        connection = connect(url)
        mean = run(
            connection.backtest(
                RULE, window="3d", now=NOW, budget_daily_mean=0.5, budget_daily_peak=100
            )
        )
        peak = run(
            connection.backtest(
                RULE, window="3d", now=NOW, budget_daily_mean=100.0, budget_daily_peak=1
            )
        )
        both = run(
            connection.backtest(
                RULE, window="3d", now=NOW, budget_daily_mean=100.0, budget_daily_peak=100
            )
        )
    assert (mean.status, mean.breaches) == ("over", ["daily_mean"])
    assert (peak.status, peak.breaches) == ("over", ["daily_peak"])
    assert (both.status, both.breaches) == ("within", [])
    assert mean.level == "warning"


def test_half_a_budget_is_a_usage_error() -> None:
    with console(THREE_DAYS) as url:
        with pytest.raises(OpentideError) as raised:
            run(connect(url).backtest(RULE, now=NOW, budget_daily_mean=1.0))
        assert raised.value.code == "usage_invalid_value"
        with pytest.raises(OpentideError) as raised:
            run(connect(url).backtest(RULE, now=NOW, budget_daily_peak=1))
        assert raised.value.code == "usage_invalid_value"
        assert Console.asked == [], "nothing is sent for a refused option"


def test_a_timeout_that_passes_is_an_incomplete_result_not_an_error() -> None:
    # A tenant that never answers: the deadline, not a race with a fast
    # answer, ends the run.
    with console(THREE_DAYS, stall=True) as url:
        result = run(connect(url).backtest(RULE, window="3d", now=NOW, timeout=0.3))
    assert result.status == "incomplete"
    assert result.lower_bound == ["timed_out"]
    assert result.is_lower_bound is True
    assert result.alerts == 0


def test_a_platform_without_a_backtest_is_operation_unsupported_before_anything_is_sent() -> None:
    tenant = TenantConfig(
        "sysdig", "lab", {"url": "http://127.0.0.1:9", "api_token": "$SYSDIG_SECURE_API_TOKEN"}
    )
    connection = Connection.open(tenant, environment={"SYSDIG_SECURE_API_TOKEN": "t"})
    with pytest.raises(OpentideError) as raised:
        run(connection.backtest(RULE.replace("sentinel_one", "sysdig"), now=NOW))
    assert raised.value.code == "operation_unsupported"


def test_a_rule_with_no_block_for_the_connections_platform_is_a_usage_error() -> None:
    with console(THREE_DAYS) as url, pytest.raises(OpentideError) as raised:
        run(connect(url).backtest(RULE.replace("sentinel_one", "splunk"), now=NOW))
    assert raised.value.code == "usage_invalid_value"
    assert Console.asked == []


def test_a_tenant_that_refuses_the_credential_is_authentication_failed() -> None:
    class Refusing(Console):
        def _answer(self) -> None:
            body = b"{}"
            self.send_response(401)
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        do_GET = _answer
        do_POST = _answer

    server = ThreadingHTTPServer(("127.0.0.1", 0), Refusing)
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        connection = connect(f"http://127.0.0.1:{server.server_address[1]}")
        with pytest.raises(OpentideError) as raised:
            run(connection.backtest(RULE, window="3d", now=NOW))
    finally:
        server.shutdown()
        server.server_close()
    assert raised.value.code == "authentication_failed"


# --------------------------------------------------------------------------
# Cancellation
# --------------------------------------------------------------------------


def test_cancelling_the_task_stops_the_backtest_and_the_tenant_sees_it() -> None:
    with console(THREE_DAYS, stall=True) as url:
        connection = connect(url)

        async def main() -> float:
            task = asyncio.ensure_future(connection.backtest(RULE, window="3d", now=NOW))
            for _ in range(100):
                if Console.asked:
                    break
                await asyncio.sleep(0.05)
            assert Console.asked, "the search was sent"
            started = time.monotonic()
            task.cancel()
            with pytest.raises(asyncio.CancelledError):
                await task
            return time.monotonic() - started

        assert run(main()) < 1.0
        assert Console.dropped.wait(5), "the tenant saw the connection close"
        assert len(Console.asked) == 1, "nothing more is sent after the stop"


def test_a_cancelled_connection_is_interrupted() -> None:
    with console(THREE_DAYS, stall=True) as url:
        connection = connect(url)
        canceller = connection.canceller()

        async def main() -> None:
            task = asyncio.ensure_future(connection.backtest(RULE, window="3d", now=NOW))
            await asyncio.sleep(0.3)
            canceller.cancel()
            await task

        with pytest.raises(OpentideError) as raised:
            run(main())
        assert raised.value.code == "interrupted"


# --------------------------------------------------------------------------
# [tenants.backtest]: a read-only credential for backtests only
# --------------------------------------------------------------------------

PLATFORM_TOML = (
    "[platform]\nenabled = true\n\n"
    '[[tenants]]\nname = "soc"\n[tenants.setup]\n'
    'url = "{url}"\napi_token = "$S1_WRITE"\naccount_id = "42"\n'
    "{table}"
)
RO_TABLE = '[tenants.backtest]\napi_token = "$S1_READ"\n'
ENV = {"S1_WRITE": "write-token", "S1_READ": "read-token"}


def workspace_tenant(url: str, table: str) -> TenantConfig:
    from opentide import Workspace

    workspace = Workspace.from_files(
        "/ws",
        {
            ".opentide/configurations/platforms/sentinel_one.toml": PLATFORM_TOML.format(
                url=url, table=table
            )
        },
    )
    return workspace.tenants("sentinel_one")[0]


def test_a_workspace_tenant_backtests_with_its_read_only_credential() -> None:
    with console(THREE_DAYS) as url:
        tenant = workspace_tenant(url, RO_TABLE)
        assert tenant.backtest_keys == ["api_token"]
        connection = Connection.open(tenant, environment=ENV)
        run(connection.backtest(RULE, window="3d", now=NOW))
        backtest_tokens = list(Console.tokens)
        Console.tokens.clear()
        run(connection.query("x"))
        query_tokens = list(Console.tokens)
    assert backtest_tokens
    assert all(token.endswith("read-token") for token in backtest_tokens), backtest_tokens
    assert query_tokens
    assert all(token.endswith("write-token") for token in query_tokens), query_tokens


def test_a_workspace_tenant_without_the_table_and_a_raw_tenant_backtest_with_the_setups() -> None:
    with console(THREE_DAYS) as url:
        run(
            Connection.open(workspace_tenant(url, ""), environment=ENV).backtest(
                RULE, window="3d", now=NOW
            )
        )
        from_workspace = list(Console.tokens)
        Console.tokens.clear()
        raw = TenantConfig(
            "sentinel_one",
            "soc",
            {"url": url, "api_token": "$S1_WRITE", "account_id": "42"},
        )
        assert raw.backtest_keys == []
        run(Connection.open(raw, environment=ENV).backtest(RULE, window="3d", now=NOW))
        from_raw = list(Console.tokens)
    assert from_workspace
    assert all(token.endswith("write-token") for token in from_workspace)
    assert from_raw
    assert all(token.endswith("write-token") for token in from_raw)


def test_a_tenant_built_in_code_can_carry_a_table() -> None:
    with console(THREE_DAYS) as url:
        tenant = TenantConfig(
            "sentinel_one",
            "soc",
            {"url": url, "api_token": "$S1_WRITE", "account_id": "42"},
            backtest={"api_token": "$S1_READ"},
        )
        assert tenant.backtest_keys == ["api_token"]
        run(Connection.open(tenant, environment=ENV).backtest(RULE, window="3d", now=NOW))
        tokens = list(Console.tokens)
    assert tokens
    assert all(token.endswith("read-token") for token in tokens)


def test_an_unset_variable_of_the_table_is_named_and_nothing_is_sent() -> None:
    with console(THREE_DAYS) as url:
        connection = Connection.open(
            workspace_tenant(url, RO_TABLE), environment={"S1_WRITE": "write-token"}
        )
        with pytest.raises(OpentideError) as raised:
            run(connection.backtest(RULE, window="3d", now=NOW))
        assert Console.asked == []
    assert raised.value.code == "credential_unset"
    assert "S1_READ" in str(raised.value)
    assert "read-token" not in repr(connection) and "write-token" not in repr(connection)


def test_a_connection_opens_with_only_the_read_only_variable_set_and_a_backtest_works() -> None:
    with console(THREE_DAYS) as url:
        connection = Connection.open(
            workspace_tenant(url, RO_TABLE), environment={"S1_READ": "read-token"}
        )
        result = run(connection.backtest(RULE, window="3d", now=NOW))
        tokens = list(Console.tokens)
        assert result.alerts == 3
        assert tokens
        assert all(token.endswith("read-token") for token in tokens), tokens
        # The setup's credential is what a query needs: it says so, naming it,
        # and sends nothing.
        Console.asked.clear()
        for call in (lambda: connection.query("x"), lambda: connection.validate_query("x")):
            with pytest.raises(OpentideError) as raised:
                run(call())
            assert raised.value.code == "credential_unset"
            assert "S1_WRITE" in str(raised.value)
        assert Console.asked == []


def test_without_either_variable_the_open_still_names_the_setups() -> None:
    with console(THREE_DAYS) as url:
        tenant = workspace_tenant(url, RO_TABLE)
        connection = Connection.open(tenant, environment={"S1_READ": "read-token"})
        assert connection.tenant == "soc"
        # A tenant with no table fails at the open, as it always did.
        with pytest.raises(OpentideError) as raised:
            Connection.open(workspace_tenant(url, ""), environment={"S1_READ": "read-token"})
        assert raised.value.code == "credential_unset"
        assert "S1_WRITE" in str(raised.value)
        # And a table whose own variable is unset fails the backtest, naming it.
        bare = Connection.open(tenant, environment={"S1_WRITE": "write-token"})
        with pytest.raises(OpentideError) as raised:
            run(bare.backtest(RULE, window="3d", now=NOW))
        assert "S1_READ" in str(raised.value)


MODIFIER = (
    "\n[[modifiers]]\nname = 'Cap'\n[modifiers.conditions]\ndefault = true\n"
    "[modifiers.suffix]\ncondition.single_event.query = ' | limit 5'\n"
)


def test_the_workspaces_modifiers_change_the_query_a_backtest_counts() -> None:
    with console(THREE_DAYS) as url:
        plain = Connection.open(workspace_tenant(url, ""), environment=ENV)
        run(plain.backtest(RULE, window="3d", now=NOW))
        before = " ".join(Console.bodies)
        Console.bodies.clear()
        modified = Connection.open(workspace_tenant(url, MODIFIER), environment=ENV)
        run(modified.backtest(RULE, window="3d", now=NOW))
        after = " ".join(Console.bodies)
    assert "limit 5" not in before
    assert "limit 5" in after
    assert 'event.type = \\"Process Creation\\" | limit 5' in after


def test_a_negative_or_zero_bound_is_a_usage_error_with_the_sdks_words() -> None:
    for options in (
        {"max_queries_per_rule": 0},
        {"max_queries_per_rule": -1},
        {"phases": 0},
        {"phases": -2},
    ):
        with pytest.raises(OpentideError) as raised:
            plan(RULE, "sentinel_one", now=NOW, **options)
        assert raised.value.code == "usage_invalid_value", options
        assert "--from" not in str(raised.value) and "--to" not in str(raised.value)


def test_a_budget_the_command_would_refuse_is_a_usage_error_and_nothing_is_sent() -> None:
    with console(THREE_DAYS) as url:
        connection = connect(url)
        for budget in (
            {"budget_daily_mean": float("nan"), "budget_daily_peak": 1},
            {"budget_daily_mean": float("inf"), "budget_daily_peak": 1},
            {"budget_daily_mean": -1.0, "budget_daily_peak": 1},
            {"budget_daily_mean": 1.0, "budget_daily_peak": -1},
        ):
            with pytest.raises(OpentideError) as raised:
                run(connection.backtest(RULE, window="3d", now=NOW, **budget))
            assert raised.value.code == "usage_invalid_value", budget
        with pytest.raises(OpentideError) as raised:
            run(connection.backtest(RULE, window="3d", now=NOW, max_queries_per_rule=0))
        assert raised.value.code == "usage_invalid_value"
        assert Console.asked == []


def test_a_number_past_the_machines_width_is_a_usage_error_never_an_overflow_error() -> None:
    for options in (
        {"max_queries_per_rule": 2**70},
        {"max_queries_per_rule": 2**33},
        {"phases": 2**64},
        {"phases": 2**2000},
    ):
        with pytest.raises(OpentideError) as raised:
            plan(RULE, "sentinel_one", now=NOW, **options)
        assert raised.value.code == "usage_invalid_value", options
        # A positive count is not "from 0 up": the message names its range.
        assert "from 1 to 4294967295" in str(raised.value), options
    with console(THREE_DAYS) as url:
        connection = connect(url)
        for options in (
            {"budget_daily_mean": 1.0, "budget_daily_peak": 2**70},
            {"budget_daily_mean": 2**2000, "budget_daily_peak": 1},
            {"timeout": 2**2000},
            {"max_queries_per_rule": 2**70},
        ):
            with pytest.raises(OpentideError) as raised:
                run(connection.backtest(RULE, window="3d", now=NOW, **options))
            assert raised.value.code == "usage_invalid_value", options
        assert Console.asked == []


def test_each_half_of_a_budget_pair_names_the_one_that_is_missing() -> None:
    with console(THREE_DAYS) as url:
        connection = connect(url)
        with pytest.raises(OpentideError) as raised:
            run(connection.backtest(RULE, now=NOW, budget_daily_mean=1.0))
        assert "budget_daily_mean: needs budget_daily_peak" in str(raised.value)
        with pytest.raises(OpentideError) as raised:
            run(connection.backtest(RULE, now=NOW, budget_daily_peak=1))
        assert "budget_daily_peak: needs budget_daily_mean" in str(raised.value)


def test_a_window_between_two_days_that_is_too_long_says_it_without_the_commands_flags() -> None:
    with pytest.raises(OpentideError) as raised:
        plan(RULE, "sentinel_one", from_date="2026-01-01", to_date="2026-04-02", now=NOW)
    assert str(raised.value).endswith("the window spans 91 days; the longest is 90")
    assert "--from" not in str(raised.value)


def test_dates_work_alone_on_a_connection_because_the_window_defaults_to_none() -> None:
    with console(THREE_DAYS) as url:
        result = run(
            connect(url).backtest(RULE, from_date="2026-12-11", to_date="2026-12-14", now=NOW)
        )
    assert result.window.days == 3


def test_a_rule_from_a_file_names_its_path_in_the_document(tmp_path: Path) -> None:
    file = tmp_path / "rule.yaml"
    file.write_text(RULE, encoding="utf-8")
    with console(THREE_DAYS) as url:
        from_file = run(connect(url).backtest(file, window="3d", now=NOW))
        from_text = run(connect(url).backtest(RULE, window="3d", now=NOW))
    assert from_file.document["rule"]["path"] == str(file)
    assert from_text.document["rule"]["path"] == ""


class _LeftAJob:
    """A native connection whose backtest failed and left a job on the tenant."""

    async def backtest(self, *_args: object, **_kwargs: object) -> str:
        from opentide._native.sdk import SdkError

        raise SdkError(
            "tenant_unreachable",
            "datadog: tenant prod is unreachable",
            None,
            None,
            None,
            [],
            None,
            [],
            ["opentide backtest: Rule [run-1] (job j-1)"],
        )


def test_a_failed_backtest_that_left_a_job_names_it_on_the_error() -> None:
    """Backtest 1.4: the job's name is on the error, never in a report."""
    connection = Connection(_LeftAJob())  # ty: ignore[invalid-argument-type]  # a stand-in for the native connection
    with pytest.raises(OpentideError) as raised:
        run(connection.backtest(RULE))
    error = raised.value
    assert error.code == "tenant_unreachable"
    assert error.jobs == ["opentide backtest: Rule [run-1] (job j-1)"]
    assert error.job_may_remain is True
    assert "run-1" not in str(error)
    plain = OpentideError("tenant_unreachable", "down")
    assert (plain.jobs, plain.job_may_remain) == ([], False)


# --------------------------------------------------------------------------
# A Datadog historical job under native_jobs (backtest 1.4)
# --------------------------------------------------------------------------

DATADOG_RULE = """name: Datadog jobs
metadata:
  uuid: 00000000-0000-4000-8051-000000000001
  schema: rule::1.0
configurations:
  datadog:
    schema: platform::datadog::1.0
    status: PRODUCTION
    queries:
      - query: source:cloudtrail @evt.name:ConsoleLogin @evt.outcome:Failure
    cases:
      - condition: a > 5
        notify: [soc]
"""
#: The rule as a deploy sends it to Datadog: what a historical job is made from.
DATADOG_COMPILED = json.dumps(
    {
        "name": "Datadog jobs",
        "queries": [{"name": "a", "query": "source:cloudtrail", "aggregation": "count"}],
        "cases": [{"name": "", "status": "high", "condition": "a > 5", "notifications": ["@soc"]}],
    }
)
JOBS = "/api/v2/siem-historical-detections/jobs"


class DatadogRefusingToDelete(BaseHTTPRequestHandler):
    """A Datadog tenant whose job fails the rule and cannot be cancelled or
    deleted: it records each request."""

    seen: list[str] = []
    protocol_version = "HTTP/1.1"

    def log_message(self, format: str, *args: Any) -> None:
        return

    def _answer(self) -> None:
        path = self.path.split("?")[0]
        type(self).seen.append(f"{self.command} {path}")
        length = int(self.headers.get("Content-Length") or 0)
        if length:
            self.rfile.read(length)
        status, body = 404, {}
        if self.command == "GET" and path == "/api/v1/logs/config/indexes":
            status, body = 200, {"indexes": [{"name": "main", "num_retention_days": 15}]}
        elif self.command == "POST" and path == JOBS:
            status, body = 201, {"data": {"id": "job-1", "type": "historicalDetectionsJob"}}
        elif self.command == "GET" and path == f"{JOBS}/job-1":
            status = 200
            body = {
                "data": {
                    "id": "job-1",
                    "type": "historicalDetectionsJob",
                    "attributes": {
                        "jobName": "x",
                        "jobStatus": "failed",
                        "failure": {"reason": "rule_configuration", "hint": "vendor-words"},
                    },
                }
            }
        elif self.command == "PATCH" and path == f"{JOBS}/job-1/cancel":
            status = 409
        elif self.command == "DELETE" and path == f"{JOBS}/job-1":
            status = 403
        payload = json.dumps(body).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    do_GET = do_POST = do_PATCH = do_DELETE = _answer


def test_a_datadog_tenant_with_native_jobs_runs_its_job_and_a_failed_one_names_itself() -> None:
    """`native_jobs = true` reaches the backtester through the Python SDK too
    (the connection tells it what the table allows): the job is created, and a
    job that cannot be deleted is on the error, never in its message."""
    from opentide import Workspace

    DatadogRefusingToDelete.seen = []
    server = ThreadingHTTPServer(("127.0.0.1", 0), DatadogRefusingToDelete)
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        url = f"http://127.0.0.1:{server.server_address[1]}"
        workspace = Workspace.from_files(
            "/ws",
            {
                ".opentide/configurations/platforms/datadog.toml": (
                    "[platform]\nenabled = true\n\n"
                    '[[tenants]]\nname = "prod"\n[tenants.setup]\n'
                    f'api_url = "{url}"\napi_key = "$DD_API"\napp_key = "$DD_APP"\n'
                    "[tenants.backtest]\nnative_jobs = true\n"
                )
            },
        )
        connection = Connection.open(
            workspace.tenants("datadog")[0],
            environment={"DD_API": "api-3665-secret", "DD_APP": "app-3665-secret"},
        )
        with pytest.raises(OpentideError) as raised:
            run(connection.backtest(DATADOG_RULE, compiled=DATADOG_COMPILED, window="3d", now=NOW))
    finally:
        server.shutdown()
        server.server_close()
    error = raised.value
    assert error.code == "tenant_refused"
    assert error.job_may_remain is True
    assert len(error.jobs) == 1
    job = r"opentide backtest: Datadog jobs \[[0-9a-f]+\] \(job job-1\)"
    assert re.fullmatch(job, error.jobs[0])
    seen = DatadogRefusingToDelete.seen
    assert seen.count(f"POST {JOBS}") == 1
    assert seen.count(f"PATCH {JOBS}/job-1/cancel") == 1
    assert seen.count(f"DELETE {JOBS}/job-1") == 1
    assert "job-1" not in str(error)
    assert "Datadog jobs [" not in str(error)
    assert "vendor-words" not in str(error)
    assert "secret" not in str(error)


# ---------------------------------------------------------------------------
# An aborted backtest cleans up before the cancellation lands (#3783)

ABORT_RULE = (
    "name: Impossible logins\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n"
    "  schema: rule::1.1\nconfigurations:\n  datadog:\n    schema: platform::datadog::1.0\n"
    "    status: PRODUCTION\n    queries:\n      - query: 'source:okta'\n"
    "        group_by: ['@usr.name']\n    detection:\n      window: 5m\n    cases:\n"
    "      - condition: 'a > 5'\n        status: high\n"
)

ABORT_COMPILED = json.dumps(
    {
        "name": "Impossible logins",
        "type": "log_detection",
        "isEnabled": True,
        "message": "alert",
        "tags": [],
        "queries": [
            {
                "query": "source:okta",
                "name": "a",
                "aggregation": "count",
                "groupByFields": ["@usr.name"],
            }
        ],
        "cases": [{"name": "c", "status": "high", "condition": "a > 5", "notifications": []}],
        "options": {"evaluationWindow": 300, "keepAlive": 3600},
        "groupSignalsBy": ["@usr.name"],
    }
)

FIXTURES = (
    Path(__file__).parents[2] / "crates/opentide-connectors/tests/fixtures/backtest/datadog_jobs"
)


def _fixture(name: str) -> bytes:
    return json.dumps(json.loads((FIXTURES / f"{name}.json").read_text())["body"]).encode()


class DatadogJobs(BaseHTTPRequestHandler):
    """A Datadog tenant whose historical job runs until it is cancelled: it
    records each request, and the poll of the job is slow."""

    asked: list[str] = []
    polled = threading.Event()
    #: How long the job's cancel and delete take.
    cleanup_delay = 0.0
    protocol_version = "HTTP/1.1"

    def log_message(self, format: str, *args: Any) -> None:
        return

    def _answer(self, status: int, body: bytes = b"") -> None:
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _handle(self) -> None:
        path = self.path.split("?")[0]
        type(self).asked.append(f"{self.command} {path}")
        if path.endswith("/cancel") or (path.endswith("/jobs/job-1") and self.command == "DELETE"):
            time.sleep(type(self).cleanup_delay)
        length = int(self.headers.get("Content-Length") or 0)
        if length:
            self.rfile.read(length)
        if path.endswith("/logs/config/indexes"):
            self._answer(200, _fixture("indexes"))
        elif path.endswith("/jobs") and self.command == "POST":
            self._answer(201, _fixture("job_created"))
        elif path.endswith("/cancel"):
            self._answer(204)
        elif path.endswith("/jobs/job-1") and self.command == "GET":
            type(self).polled.set()
            time.sleep(8)
            self._answer(200, _fixture("job_running"))
        elif path.endswith("/jobs/job-1") and self.command == "DELETE":
            self._answer(204)
        else:
            self._answer(404)

    do_GET = do_POST = do_PATCH = do_DELETE = _handle


@contextmanager
def datadog_jobs(cleanup_delay: float = 0.0) -> Iterator[str]:
    DatadogJobs.cleanup_delay = cleanup_delay
    DatadogJobs.asked = []
    DatadogJobs.polled = threading.Event()
    server = ThreadingHTTPServer(("127.0.0.1", 0), DatadogJobs)
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        yield f"http://127.0.0.1:{server.server_address[1]}"
    finally:
        server.shutdown()
        server.server_close()


def test_cancelling_a_backtest_deletes_the_datadog_job_before_the_cancellation_lands() -> None:
    with datadog_jobs() as url:
        tenant = TenantConfig(
            "datadog",
            "datadog-eu",
            {
                "ssl": "true",
                "site": "datadoghq.eu",
                "api_key": "$DD_API_KEY",
                "app_key": "$DD_APP_KEY",
                "api_url": f"{url}/",
            },
            native_jobs=True,
        )
        connection = Connection.open(tenant, environment={"DD_API_KEY": "api", "DD_APP_KEY": "app"})

        async def go() -> list[str]:
            task = asyncio.ensure_future(
                connection.backtest(ABORT_RULE, window="3d", now=NOW, compiled=ABORT_COMPILED)
            )
            loop = asyncio.get_running_loop()
            assert await loop.run_in_executor(None, DatadogJobs.polled.wait, 20)
            task.cancel()
            with pytest.raises(asyncio.CancelledError):
                await task
            # What the tenant had been sent by the time the cancellation landed.
            return list(DatadogJobs.asked)

        asked = run(go())
    assert any(line.startswith("PATCH ") and line.endswith("/cancel") for line in asked), asked
    assert any(line.startswith("DELETE ") and line.endswith("/jobs/job-1") for line in asked), asked


def test_a_second_cancellation_names_the_job_the_cleanup_was_deleting(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    """A second cancel drops the call mid-cleanup: the job may remain, and is
    named on standard error, since nothing else will. The call is one whose
    cleanup is slow (the cancel it is given is fired, and it goes on): the
    Datadog stand-in's pace of four requests a minute, shared by the process,
    would make a second real job wait out the minute."""
    import opentide._native.sdk as native
    from opentide.sdk import _until_cleaned_up

    monkeypatch.setattr(
        native, "backtest_pending_jobs", lambda: ["opentide backtest: Rule [run-1] (job job-1)"]
    )
    cancelled = threading.Event()

    class Cancel:
        def cancel(self) -> None:
            cancelled.set()

    async def slow_cleanup(*_args: object, **_kwargs: object) -> str:
        await asyncio.sleep(30)  # the cleanup: it does not end on its own here
        return "{}"

    async def go() -> None:
        task = asyncio.ensure_future(_until_cleaned_up(Cancel(), slow_cleanup))
        await asyncio.sleep(0.1)
        task.cancel()
        await asyncio.sleep(0.2)  # the first cancel fired the call's cancel
        assert cancelled.is_set()
        task.cancel()
        with pytest.raises(asyncio.CancelledError):
            await task

    run(go())
    err = capsys.readouterr().err
    assert "Datadog historical job may remain" in err, err
    assert "Rule [run-1] (job job-1)" in err, err


def test_a_first_cancellation_alone_names_nothing(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    import opentide._native.sdk as native
    from opentide.sdk import _until_cleaned_up

    monkeypatch.setattr(native, "backtest_pending_jobs", lambda: ["a job"])

    class Cancel:
        def cancel(self) -> None:
            pass

    async def cleaned_up(*_args: object, **_kwargs: object) -> str:
        await asyncio.sleep(0.3)  # the cleanup ends on its own
        return "{}"

    async def go() -> None:
        task = asyncio.ensure_future(_until_cleaned_up(Cancel(), cleaned_up))
        await asyncio.sleep(0.1)
        task.cancel()
        with pytest.raises(asyncio.CancelledError):
            await task

    run(go())
    assert capsys.readouterr().err == ""


def test_a_cleanup_that_leaves_the_job_behind_raises_its_error_not_the_cancellation() -> None:
    from opentide.sdk import _until_cleaned_up

    left = OpentideError("backtest_job_left", "not deleted", jobs=["job-1"])

    with pytest.raises(OpentideError) as raised:
        run(_cancelled_while(_until_cleaned_up, left))
    assert raised.value.jobs == ["job-1"]


@pytest.mark.parametrize(
    "failure",
    [OpentideError("tenant_unreachable", "no answer"), ValueError("not an SDK error")],
    ids=["an SDK error that leaves no job", "any other error"],
)
def test_a_cleanup_that_fails_otherwise_still_ends_as_cancelled(failure: Exception) -> None:
    from opentide.sdk import _until_cleaned_up

    with pytest.raises(asyncio.CancelledError):
        run(_cancelled_while(_until_cleaned_up, failure))


async def _cancelled_while(until_cleaned_up: Any, failure: Exception) -> None:
    """Awaits a call that raises *failure* once the cancel it is given is fired."""
    fired = asyncio.Event()

    class Cancel:
        def cancel(self) -> None:
            fired.set()

    started = asyncio.Event()

    async def call(*_args: object, **_kwargs: object) -> str:
        started.set()
        await fired.wait()
        raise failure

    task = asyncio.ensure_future(until_cleaned_up(Cancel(), call))
    await started.wait()
    task.cancel()
    await task
