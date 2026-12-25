"""The SDK's tenant operations (UC-5.2b, #837): ``Workspace.tenants`` and ``Connection``.

``Connection.query``, ``validate_query`` and ``deploy`` are the facade's ``async``
operations under asyncio (pyo3-async-runtimes). They run against the SentinelOne
stand-in of ``tests/cassettes/`` on loopback, each connection given an environment
of its own so that no proxy of the process applies; nothing reaches a real host.
"""

from __future__ import annotations

import asyncio
import json
import subprocess
import sys
import time
from collections.abc import Coroutine, Iterator
from datetime import UTC, datetime, timedelta
from typing import Any, TypeVar

import pytest
from tests.stand_in_support import S1_TOKEN, SYSDIG_TOKEN, sentinel_one, sysdig

import opentide
from opentide import (
    Capabilities,
    Connection,
    DeployEvent,
    DeployOutcome,
    DeployWarning,
    LiveCheck,
    OpentideError,
    QueryResult,
    TenantConfig,
    Workspace,
)
from opentide.sdk import capabilities, platforms

_T = TypeVar("_T")

SPLUNK_TOML = (
    "[platform]\nenabled = true\n\n"
    '[[tenants]]\nname = "prod"\n[tenants.setup]\n'
    'url = "$SPLUNK_URL"\nport = 8089\ntoken = "$SPLUNK_TOKEN"\n\n'
    '[[tenants]]\nname = "lab"\n[tenants.setup]\nurl = "https://lab.example"\n'
)
ENVIRONMENT = {"S1_API_TOKEN": S1_TOKEN}


def run(work: Coroutine[Any, Any, _T]) -> _T:
    return asyncio.run(work)


def soc(url: str) -> TenantConfig:
    return TenantConfig(
        "sentinel_one", "soc", {"url": url, "api_token": "$S1_API_TOKEN", "account_id": "42"}
    )


@pytest.fixture(scope="module")
def s1_url() -> Iterator[str]:
    with sentinel_one() as url:
        yield url


@pytest.fixture
def connection(s1_url: str) -> Connection:
    return Connection.open(soc(s1_url), environment=ENVIRONMENT)


# --------------------------------------------------------------------------
# Tenants and connections
# --------------------------------------------------------------------------


def test_the_names_are_the_packages() -> None:
    assert opentide.Connection is Connection
    assert opentide.TenantConfig is TenantConfig
    assert {"Connection", "TenantConfig", "QueryResult", "LiveCheck", "DeployOutcome"} <= set(
        dir(opentide)
    )


def test_a_workspace_lists_its_tenants_in_file_order() -> None:
    ws = Workspace.from_files(
        "/ws", {".opentide/configurations/platforms/splunk.toml": SPLUNK_TOML}
    )
    tenants = ws.tenants("splunk")
    assert [tenant.name for tenant in tenants] == ["prod", "lab"]
    assert tenants[0].platform == "splunk"
    assert tenants[0].setup_keys == ["port", "token", "url"]
    assert repr(tenants[0]) == "TenantConfig('splunk', 'prod')"
    assert ws.tenants("elastic") == []


def test_the_platforms_and_what_each_can_do() -> None:
    assert len(platforms()) == 15
    assert capabilities("sysdig") == Capabilities(deploy=True, live_validation=False, query=False)
    assert capabilities("bitdefender") == Capabilities(
        deploy=True, live_validation=False, query=False
    )
    assert capabilities("graylog") == Capabilities(deploy=True, live_validation=True, query=True)
    assert capabilities("exabeam") == Capabilities(deploy=True, live_validation=True, query=True)
    assert capabilities("datadog") == Capabilities(deploy=True, live_validation=True, query=True)
    # Rapid7 SIEM has no connector yet.
    assert capabilities("rapid7") == Capabilities(deploy=False, live_validation=False, query=False)
    assert capabilities("nowhere") is None


def test_a_connection_names_its_tenant_and_never_its_secret(connection: Connection) -> None:
    assert (connection.platform, connection.tenant) == ("sentinel_one", "soc")
    assert connection.capabilities == Capabilities(deploy=True, live_validation=True, query=True)
    assert repr(connection) == "Connection('sentinel_one', 'soc')"
    assert S1_TOKEN not in repr(connection)


@pytest.mark.parametrize(
    ("tenant", "code"),
    [
        (TenantConfig("nowhere", "x", {"url": "https://x"}), "operation_unsupported"),
        (
            TenantConfig("harfanglab", "lab", {"url": "https://hl", "api_token": "$UNSET_TOKEN"}),
            "credential_unset",
        ),
        (TenantConfig("splunk", "prod", {"ssl": "maybe"}), "tenant_setup_invalid"),
    ],
)
def test_opening_refuses_what_cannot_connect(tenant: TenantConfig, code: str) -> None:
    with pytest.raises(OpentideError) as raised:
        Connection.open(tenant, environment={})
    assert raised.value.code == code
    assert raised.value.detail is None


def test_an_unset_credential_is_named(s1_url: str) -> None:
    with pytest.raises(OpentideError, match="S1_API_TOKEN") as raised:
        Connection.open(soc(s1_url), environment={})
    assert raised.value.code == "credential_unset"


@pytest.mark.parametrize("timeout", [-1.0, float("nan")])
def test_a_timeout_is_a_number_of_seconds(s1_url: str, timeout: float) -> None:
    with pytest.raises(OpentideError) as raised:
        Connection.open(soc(s1_url), environment=ENVIRONMENT, timeout=timeout)
    assert raised.value.code == "usage_invalid_value"


# --------------------------------------------------------------------------
# The async operations
# --------------------------------------------------------------------------


def test_a_query_returns_its_rows(connection: Connection) -> None:
    result = run(connection.query("event.type = 'Process Creation'"))
    assert isinstance(result, QueryResult)
    assert [column["name"] for column in result.columns] == ["src.process.name", "endpoint.name"]
    # The SentinelOne connector names no column types.
    assert [column["type"] for column in result.columns] == [None, None]
    assert result.rows == [
        {"src.process.name": "cmd.exe", "endpoint.name": "ws-1"},
        {"src.process.name": "powershell.exe", "endpoint.name": "ws-2"},
    ]
    assert result.truncated is False
    assert result.partial is False
    assert result.warnings == ["Add a filter on event.type to speed up the query"]


def test_a_query_stops_at_its_limit(connection: Connection) -> None:
    end = datetime(2026, 11, 12, 10, 0)  # noqa: DTZ001 -- a naive datetime is taken as UTC
    result = run(connection.query("x", limit=1, start=end - timedelta(hours=1), end=end))
    assert len(result.rows) == 1
    assert result.truncated is True


def test_a_refused_query_raises_its_code_and_the_vendors_words(connection: Connection) -> None:
    with pytest.raises(OpentideError) as raised:
        run(connection.query("x | syntax"))
    assert raised.value.code == "tenant_refused"
    assert raised.value.detail is not None
    assert "Syntax error at 3" in raised.value.detail


def test_a_window_that_ends_before_it_starts_is_refused(connection: Connection) -> None:
    end = datetime(2026, 11, 12, 10, 0, tzinfo=UTC)
    with pytest.raises(OpentideError) as raised:
        run(connection.query("x", start=end + timedelta(seconds=1), end=end))
    assert raised.value.code == "usage_invalid_value"


def test_a_window_takes_rfc_3339_strings(connection: Connection) -> None:
    # As the Node SDK takes them; a string was an AttributeError (smoke D14).
    # The engine reads them, as the Node SDK's: a fraction of a second too.
    result = run(connection.query("x", start="2026-11-12T09:00:00.5Z", end="2026-11-12T10:00:00Z"))
    assert result.rows
    # Only an end: the 24 hours before it.
    assert run(connection.query("x", end="2026-11-12T10:00:00Z")).rows
    run(connection.validate_query("x", end="2026-11-12T10:00:00+00:00"))


@pytest.mark.parametrize(
    ("start", "end"),
    [("yesterday", None), ("2026-11-12T09:00:00", None), (None, "2026-13-40T00:00:00Z"), (5, None)],
)
def test_a_window_that_does_not_read_is_refused(
    connection: Connection, start: object, end: object
) -> None:
    with pytest.raises(OpentideError) as raised:
        run(connection.query("x", start=start, end=end))  # ty: ignore[invalid-argument-type]  # a wrong type on purpose
    assert raised.value.code == "usage_invalid_value"


@pytest.mark.parametrize("limit", [0, -1, 5001])
def test_a_limit_the_command_line_refuses_is_refused(connection: Connection, limit: int) -> None:
    # opentide query --limit takes 1 to 5000 (smoke D13); nothing is sent.
    for operation in (connection.query, connection.validate_query):
        with pytest.raises(OpentideError) as raised:
            run(operation("x", limit=limit))
        assert raised.value.code == "usage_invalid_value"
        assert "between 1 and 5000" in raised.value.message


def test_tenants_of_a_platform_that_is_none_is_refused() -> None:
    ws = Workspace.from_files(
        "/ws", {".opentide/configurations/platforms/splunk.toml": SPLUNK_TOML}
    )
    with pytest.raises(OpentideError) as raised:
        ws.tenants("splunck")
    assert raised.value.code == "usage_invalid_choice"
    assert ws.tenants("elastic") == []


def test_a_live_check_accepts_and_refuses(connection: Connection) -> None:
    check = run(connection.validate_query("event.type = 'Process Creation'"))
    assert isinstance(check, LiveCheck)
    assert check.errors == []
    assert check.result is not None
    assert check.result.rows[0]["endpoint.name"] == "ws-1"
    with pytest.raises(OpentideError) as raised:
        run(connection.validate_query("x | syntax"))
    assert raised.value.code == "tenant_refused"


def test_a_platform_that_cannot_check_live_says_so() -> None:
    lab = TenantConfig("sysdig", "lab", {"url": "http://127.0.0.1:9", "api_token": "t"})
    connection = Connection.open(lab, environment={})
    assert connection.capabilities.live_validation is False
    with pytest.raises(OpentideError) as raised:
        run(connection.validate_query("process.name:cmd.exe"))
    assert raised.value.code == "operation_unsupported"


def test_a_deploy_creates_the_rule(connection: Connection) -> None:
    body = json.dumps({"data": {"name": "Example", "queryType": "events"}}).encode()
    outcome = run(connection.deploy("11111111-1111-4111-8111-111111111111", "create", body))
    assert isinstance(outcome, DeployOutcome)
    assert outcome.operation == "create"
    assert outcome.remote_id is not None
    assert outcome.remote_id.startswith("19000000000000000")
    assert outcome.warnings == []


def test_a_failed_deploy_raises_with_its_scope_and_fields(connection: Connection) -> None:
    """#1142: a rule the tenant cannot take raises, never returns an outcome; the
    error says the rule failed (its tenant's other rules can deploy) and where."""
    body = json.dumps({"data": {"name": "Example", "queryType": "events"}}).encode()
    with pytest.raises(OpentideError) as raised:
        run(connection.deploy("1999999999999999999", "update", body))  # a rule the tenant lacks
    assert raised.value.code == "sentinel_one_rule_not_found"
    assert raised.value.scope == "rule"
    assert raised.value.status == 404
    assert raised.value.fields["platform"] == "sentinel_one"
    assert raised.value.fields["tenant"] == "soc"
    assert "SentinelOne has no such rule (HTTP 404)" in raised.value.message
    assert raised.value.partial is None
    assert raised.value.more_failures == []


def test_an_unreachable_tenant_fails_the_tenant() -> None:
    connection = Connection.open(soc("https://127.0.0.1:9"), environment=ENVIRONMENT)
    with pytest.raises(OpentideError) as raised:
        run(connection.deploy("1", "delete"))  # nothing listens there
    assert raised.value.code == "tenant_unreachable"
    assert raised.value.scope == "tenant"
    assert raised.value.status is None
    assert list(raised.value.fields) == ["platform", "tenant", "address"]
    assert raised.value.fields["address"] == "https://127.0.0.1:9"


def test_an_error_other_than_a_deploy_has_no_scope(connection: Connection) -> None:
    with pytest.raises(OpentideError) as raised:
        run(connection.deploy("x", "upsert", b"{}"))  # the refusal under test
    assert (raised.value.scope, raised.value.status, raised.value.fields) == (None, None, {})
    assert raised.value.partial is None
    assert raised.value.more_failures == []


class _WarningDeployer:
    """A native connection whose deploy raised a warning (#1142)."""

    async def deploy(self, *_args: object, **_kwargs: object) -> str:
        return json.dumps(
            {
                "remote_id": "43",
                "operation": "update",
                "warnings": [{"code": "sysdig_rule_recreated", "message": "creating it again"}],
            }
        )


class _EventDeployer:
    """A native connection whose deploy said what it did, and a warning it did not raise."""

    async def deploy(self, *_args: object, **_kwargs: object) -> str:
        return json.dumps(
            {
                "remote_id": None,
                "operation": "delete",
                "warnings": [{"code": "splunk_alert_deleted", "message": "Rule", "raised": False}],
                "events": [
                    {"name": "sysdig_rule_created", "fields": [["uuid", "u1"], ["rule_id", "43"]]}
                ],
            }
        )


def test_a_deploy_returns_its_events_and_the_warnings_it_did_not_raise() -> None:
    connection = Connection(_EventDeployer())  # ty: ignore[invalid-argument-type]  # a stand-in for the native connection
    outcome = run(connection.deploy("42", "delete"))
    assert outcome.warnings == [DeployWarning("splunk_alert_deleted", "Rule", raised=False)]
    assert outcome.events == [DeployEvent("sysdig_rule_created", {"uuid": "u1", "rule_id": "43"})]
    assert list(outcome.events[0].fields) == ["uuid", "rule_id"]


class _PartlyDoneDeployer:
    """A native connection whose deploy created the rule, then failed it."""

    async def deploy(self, *_args: object, **_kwargs: object) -> str:
        from opentide._native.sdk import SdkError

        partial = {
            "remote_id": "43",
            "operation": "create",
            "warnings": [],
            "events": [{"name": "sysdig_rule_created", "fields": [["rule_id", "43"]]}],
        }
        raise SdkError(
            "sysdig_request_failed",
            "update policy: HTTP 409",
            None,
            "rule",
            409,
            [("platform", "sysdig"), ("tenant", "soc")],
            json.dumps(partial),
            [("sysdig_policy_missing", "policy p is missing", None, [("detail", "p")])],
            [],
        )


def test_a_failed_deploy_keeps_what_it_did_before_failing() -> None:
    """A rule created, then refused its policies: the error carries the new id to record."""
    connection = Connection(_PartlyDoneDeployer())  # ty: ignore[invalid-argument-type]  # a stand-in for the native connection
    with pytest.raises(OpentideError) as raised:
        run(connection.deploy("", "create", b"{}"))
    assert (raised.value.code, raised.value.scope, raised.value.status) == (
        "sysdig_request_failed",
        "rule",
        409,
    )
    assert raised.value.partial == DeployOutcome(
        remote_id="43",
        operation="create",
        warnings=[],
        events=[DeployEvent("sysdig_rule_created", {"rule_id": "43"})],
    )
    [further] = raised.value.more_failures
    assert (further.code, further.message, further.detail, further.scope) == (
        "sysdig_policy_missing",
        "policy p is missing",
        "p",
        "rule",
    )


def test_a_deploy_returns_the_warnings_it_raised() -> None:
    connection = Connection(_WarningDeployer())  # ty: ignore[invalid-argument-type]  # a stand-in for the native connection
    outcome = run(connection.deploy("42", "update", b"{}"))
    assert outcome == DeployOutcome(
        remote_id="43",
        operation="update",
        warnings=[DeployWarning(code="sysdig_rule_recreated", message="creating it again")],
    )


@pytest.mark.parametrize("policies", [[101], ["101"], []])
def test_a_deploy_takes_the_rules_policies(
    connection: Connection, policies: list[int | str]
) -> None:
    """``policies`` is Sysdig's: another platform's deploy takes it and sends it nowhere."""
    body = json.dumps({"data": {"name": "Example", "queryType": "events"}}).encode()
    outcome = run(
        connection.deploy("22222222-2222-4222-8222-222222222222", "create", body, policies=policies)
    )
    assert isinstance(outcome, DeployOutcome)
    assert outcome.operation == "create"
    assert outcome.remote_id is not None


def test_a_policy_is_an_integer_or_text_and_never_a_boolean(connection: Connection) -> None:
    """sysdig-1.1: a plan entry's ``policies`` are integers; a boolean is refused."""
    body = json.dumps({"data": {"name": "Example", "queryType": "events"}}).encode()
    with pytest.raises(TypeError, match="not a boolean"):
        run(connection.deploy("1", "create", body, policies=[True]))  # ty: ignore[invalid-argument-type]  # the refusal under test
    with pytest.raises(TypeError, match="an integer or decimal text"):
        run(connection.deploy("1", "create", body, policies=[1.5]))  # ty: ignore[invalid-argument-type]  # the refusal under test


def test_an_error_says_its_code_once() -> None:
    """A connector message that leads with its code is not prefixed again."""
    led = OpentideError(
        "sysdig_policy_id", "sysdig_policy_id: policy '0' is not a Sysdig policy id"
    )
    assert str(led) == "sysdig_policy_id: policy '0' is not a Sysdig policy id"
    plain = OpentideError("tenant_refused", "HTTP 401")
    assert str(plain) == "tenant_refused: HTTP 401"


def test_a_policy_id_outside_i64_is_out_of_range(connection: Connection) -> None:
    """An integer past a signed 64-bit id is out of range, not a type error."""
    body = json.dumps({"data": {"name": "Example", "queryType": "events"}}).encode()
    with pytest.raises(OverflowError, match="out of range"):
        run(connection.deploy("1", "create", body, policies=[2**63]))


SYSDIG_RULE = json.dumps(
    {
        "name": "opentide SDK rule",
        "description": "Synthetic rule for the SDK's Sysdig deploy.",
        "tags": [],
        "details": {
            "ruleType": "FALCO",
            "append": False,
            "source": "syscall",
            "condition": {"condition": "proc.name = opentide-sdk-never", "components": []},
            "output": "never %proc.name",
            "priority": "NOTICE",
        },
    }
).encode()


def test_a_sysdig_deploy_joins_a_policy_by_id_or_is_refused() -> None:
    """sysdig-1.1 through the SDK: a plan's integer id joins policy 7; a rule
    that would join no policy (none named, and a tenant built in code names
    none) is ``sysdig_policy_required``, and a non-id ``sysdig_policy_id``,
    each before any write."""
    with sysdig() as url:
        tenant = TenantConfig(
            "sysdig", "lab", {"url": url, "api_token": "$SYSDIG_SECURE_API_TOKEN"}
        )
        lab = Connection.open(tenant, environment={"SYSDIG_SECURE_API_TOKEN": SYSDIG_TOKEN})
        created = run(lab.deploy("", "create", SYSDIG_RULE, policies=[7]))
        assert created.operation == "create"
        assert created.remote_id is not None
        for policies, code in (
            (None, "sysdig_policy_required"),
            ([], "sysdig_policy_required"),
            ([0], "sysdig_policy_id"),
            (["opentide managed detections"], "sysdig_policy_id"),
        ):
            with pytest.raises(OpentideError) as raised:
                run(lab.deploy("", "create", SYSDIG_RULE, policies=policies))
            assert raised.value.code == code, (policies, raised.value)
            assert str(raised.value).count(f"{code}:") == 1, str(raised.value)


def test_a_delete_takes_no_body(connection: Connection) -> None:
    """#1142: a delete reaches the tenant without a body; the other operations need one."""
    outcome = run(connection.deploy("1900000000000000001", "delete"))
    assert outcome.operation == "delete"
    assert outcome.remote_id is None
    for operation in ("create", "update", "disable"):
        with pytest.raises(OpentideError) as raised:
            run(connection.deploy("x", operation))  # the refusal under test
        assert raised.value.code == "usage_invalid_value"
        assert f"body: a {operation} needs the compiled rule" in str(raised.value)


def test_a_deploy_takes_only_the_four_operations(connection: Connection) -> None:
    with pytest.raises(OpentideError) as raised:
        run(connection.deploy("x", "upsert", b"{}"))  # the refusal under test
    assert raised.value.code == "usage_invalid_choice"


def test_a_proxy_carries_every_request(s1_url: str) -> None:
    """The stand-in answers directly; a proxy that is not listening fails the query."""
    proxied = Connection.open(soc(s1_url), environment=ENVIRONMENT, proxy="http://127.0.0.1:9")
    with pytest.raises(OpentideError) as raised:
        run(proxied.query("x"))
    assert raised.value.code == "tenant_unreachable"


def test_the_native_classes_name_their_tenant_and_never_its_secret(s1_url: str) -> None:
    from opentide._native import sdk as native

    tenant = native.TenantConfig(
        "sentinel_one", "soc", [("url", s1_url), ("api_token", "native-secret")]
    )
    assert repr(tenant) == 'TenantConfig("sentinel_one", "soc")'
    connection = native.Connection.open(tenant, environment=[])
    assert repr(connection) == 'Connection("sentinel_one", "soc")'
    assert "native-secret" not in repr(connection)


def test_an_unreachable_tenant_is_reported() -> None:
    closed = Connection.open(soc("http://127.0.0.1:9"), environment=ENVIRONMENT)
    with pytest.raises(OpentideError) as raised:
        run(closed.query("x"))
    assert raised.value.code == "tenant_unreachable"
    assert S1_TOKEN not in str(raised.value)


# --------------------------------------------------------------------------
# The event loop, cancellation and the GIL
# --------------------------------------------------------------------------


def test_operations_run_while_the_loop_runs_other_tasks(connection: Connection) -> None:
    """A slow search (polled twice) leaves the event loop and the GIL free."""

    async def main() -> tuple[QueryResult, QueryResult, int]:
        ticks = 0

        async def tick() -> None:
            nonlocal ticks
            while True:
                ticks += 1
                await asyncio.sleep(0.01)

        ticker = asyncio.ensure_future(tick())
        slow, fast = await asyncio.gather(connection.query("slow"), connection.query("fast"))
        ticker.cancel()
        return slow, fast, ticks

    slow, fast, ticks = run(main())
    assert len(slow.rows) == len(fast.rows) == 2
    # The search takes at least one poll delay (0.5 s): the loop kept ticking.
    assert ticks >= 20


def test_a_thread_runs_python_while_an_operation_runs(connection: Connection) -> None:
    """The operation holds no GIL: a CPU-bound thread advances meanwhile."""
    import threading

    counted = 0
    stop = threading.Event()

    def count() -> None:
        nonlocal counted
        while not stop.is_set():
            counted += 1

    thread = threading.Thread(target=count)
    thread.start()
    try:
        before = counted
        run(connection.query("slow"))
        assert counted > before
    finally:
        stop.set()
        thread.join()


def test_cancelling_the_task_stops_the_operation(connection: Connection) -> None:
    async def main() -> float:
        task = asyncio.ensure_future(connection.query("slow"))
        await asyncio.sleep(0.1)
        started = time.monotonic()
        task.cancel()
        with pytest.raises(asyncio.CancelledError):
            await task
        return time.monotonic() - started

    assert run(main()) < 1.0


def test_a_cancelled_connection_is_interrupted(s1_url: str) -> None:
    connection = Connection.open(soc(s1_url), environment=ENVIRONMENT)
    canceller = connection.canceller()
    assert canceller.is_cancelled is False

    async def main() -> None:
        task = asyncio.ensure_future(connection.query("slow"))
        await asyncio.sleep(0.1)
        canceller.cancel()
        await task

    with pytest.raises(OpentideError) as raised:
        run(main())
    assert raised.value.code == "interrupted"
    assert canceller.is_cancelled is True
    # Every later operation is cancelled too.
    with pytest.raises(OpentideError, match="interrupted"):
        run(connection.query("x"))


def test_a_connection_serves_several_event_loops(connection: Connection) -> None:
    assert len(run(connection.query("x")).rows) == 2
    assert len(run(connection.query("x")).rows) == 2


def test_the_async_runtime_starts_on_the_first_operation_not_on_import() -> None:
    """No thread of the Rust runtime runs until an operation does."""
    script = (
        "import threading, opentide\n"
        "from opentide import Connection, TenantConfig\n"
        "t = TenantConfig('harfanglab', 'lab', {'url': 'http://127.0.0.1:9', 'api_token': 't'})\n"
        "c = Connection.open(t, environment={})\n"
        "import os\n"
        "names = os.listdir('/proc/self/task')\n"
        "print(len(names))\n"
    )
    if not sys.platform.startswith("linux"):
        pytest.skip("counts threads through /proc")
    done = subprocess.run(
        [sys.executable, "-c", script], capture_output=True, text=True, check=True, timeout=60
    )
    assert int(done.stdout.strip()) == 1, done.stdout
