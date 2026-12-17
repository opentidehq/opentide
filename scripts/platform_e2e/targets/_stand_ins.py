"""What the stand-in targets share: a recording proxy in front of a stand-in, and a session base.

Not a target (no ``TARGETS``): the registry imports it and finds nothing to register.

* :class:`Recorder` is a small reverse proxy the run sends ``opentide`` through (the tenant's URL
  setting, or the route proxy's upstream). It forwards every request to the stand-in untouched and
  keeps ``(method, path, status, body)``, so a stand-in needs no counter of its own: "the redeploy
  sent no write" and "read before write" are proved from what actually crossed the wire.
* :class:`StandInSession` is the base of the stand-in sessions: reads and tampers go to the stand-in
  directly (its ``/__stand-in/*`` out-of-band endpoints, never through ``opentide`` or the
  recorder),
  ``write_count`` and ``request_log`` come from the recorder.
* :func:`render_rule` writes the ``rule::1.0`` envelope every platform shares.
"""

from __future__ import annotations

import contextlib
import dataclasses
import http.client
import http.server
import json
import os
import re
import socketserver
import sys
import threading
import urllib.parse
from collections.abc import Callable, Iterator, Mapping, Sequence
from typing import Any

from harness import (
    COUNTS_WRITES,
    AttachContext,
    Observed,
    RuleSpec,
    Session,
    StandIn,
)

SEVERITIES = ["High", "Medium", "Low", "Critical"]

#: The environment every stand-in of the nightly runs with: the lifecycle's opt-in behaviours (a
#: held list, ids that never repeat, the backtest's own answers).
LIFECYCLE_ENV = {"STAND_IN_LIFECYCLE": "1"}


# --------------------------------------------------------------------------------------------
# The recording proxy
# --------------------------------------------------------------------------------------------


@dataclasses.dataclass
class Seen:
    """One request the recorder forwarded."""

    method: str
    path: str
    status: int
    body: str

    def brief(self) -> dict[str, Any]:
        """For a report."""
        return {
            "method": self.method,
            "path": self.path,
            "status": self.status,
            "body": self.body[:300],
        }


_HOP = {"connection", "keep-alive", "transfer-encoding", "proxy-connection", "upgrade", "te"}


class Recorder:
    """A forwarding proxy on a loopback port that records what it forwards."""

    def __init__(self, upstream: str) -> None:
        self.upstream = urllib.parse.urlsplit(upstream)
        self.seen: list[Seen] = []
        self._lock = threading.Lock()
        recorder = self

        class Handler(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.0"

            def log_message(self, format: str, *args: Any) -> None:
                return

            def _forward(self) -> None:
                length = int(self.headers.get("Content-Length") or 0)
                body = self.rfile.read(length) if length else None
                headers = {k: v for k, v in self.headers.items() if k.lower() not in _HOP}
                headers.pop("Host", None)
                connection = http.client.HTTPConnection(
                    recorder.upstream.hostname or "127.0.0.1", recorder.upstream.port, timeout=300
                )
                try:
                    connection.request(self.command, self.path, body=body, headers=headers)
                    answer = connection.getresponse()
                    data = answer.read()
                    status = answer.status
                    out_headers = [
                        (k, v)
                        for k, v in answer.getheaders()
                        if k.lower() not in _HOP and k.lower() != "content-length"
                    ]
                except OSError as error:
                    status, data, out_headers = 502, str(error).encode(), []
                finally:
                    connection.close()
                if os.environ.get("OPENTIDE_E2E_TRACE"):
                    print(
                        f"  [{self.command} {self.path[:150]} -> {status}]",
                        file=sys.stderr,
                        flush=True,
                    )
                with recorder._lock:
                    recorder.seen.append(
                        Seen(
                            self.command,
                            self.path,
                            status,
                            (body or b"").decode("utf-8", "replace"),
                        )
                    )
                self.send_response(status)
                for key, value in out_headers:
                    self.send_header(key, value)
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                if self.command != "HEAD":
                    self.wfile.write(data)

            do_GET = do_POST = do_PUT = do_PATCH = do_DELETE = do_HEAD = _forward

        class Server(socketserver.ThreadingMixIn, http.server.HTTPServer):
            daemon_threads = True

        self.server = Server(("127.0.0.1", 0), Handler)
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)

    @property
    def url(self) -> str:
        """The recorder's base URL."""
        return f"http://127.0.0.1:{self.server.server_address[1]}"

    @contextlib.contextmanager
    def running(self) -> Iterator[Recorder]:
        """Serve while the context is open."""
        self.thread.start()
        try:
            yield self
        finally:
            self.server.shutdown()
            self.server.server_close()

    def writes(self, is_write: Callable[[str, str], bool]) -> list[Seen]:
        """The recorded requests *is_write* calls writes."""
        with self._lock:
            return [s for s in self.seen if is_write(s.method, s.path)]

    def since(self, mark: int) -> list[Seen]:
        """The requests recorded after the first *mark* of them."""
        with self._lock:
            return list(self.seen[mark:])

    def mark(self) -> int:
        """A position in the log, for :meth:`since`."""
        with self._lock:
            return len(self.seen)


def default_is_write(method: str, path: str) -> bool:
    """A mutating verb: a ``POST`` is a write unless a session says its ``POST`` is a read."""
    return method in ("POST", "PUT", "PATCH", "DELETE")


@dataclasses.dataclass
class Tenant:
    """A stand-in with its recorder, as an attach hands them to a session.

    ``proxy_env`` is what ``opentide`` needs to reach it through the route proxy (empty when the
    tenant's URL setting points at the recorder).
    """

    stand_in: StandIn
    recorder: Recorder
    proxy_env: Mapping[str, str] = dataclasses.field(default_factory=dict)

    @property
    def url(self) -> str:
        """The URL ``opentide`` talks to (the recorder's)."""
        return self.recorder.url


@contextlib.contextmanager
def start_tenant(
    context: AttachContext,
    name: str,
    env: Mapping[str, str] | None = None,
    hosts: Sequence[str] = (),
) -> Iterator[Tenant]:
    """The stand-in ``tests/cassettes/<name>/tenant.py`` with a recorder in front of it.

    With *hosts* (a connector whose host is fixed, or a URL setting the schema forces to ``https://``)
    the route proxy sends each host to the recorder and ``Tenant.proxy_env`` has the variables
    ``opentide`` needs to go through it.
    """
    with (
        StandIn.start(name, {**LIFECYCLE_ENV, **(env or {})}) as stand_in,
        Recorder(stand_in.url).running() as recorder,
    ):
        context.log(f"stand-in {name}: {stand_in.url} (recorded at {recorder.url})")
        proxy_env: dict[str, str] = {}
        if hosts:
            proxy = context.route_proxy(dict.fromkeys(hosts, recorder.url))
            proxy_env = dict(proxy.env)
        yield Tenant(stand_in, recorder, proxy_env)


# --------------------------------------------------------------------------------------------
# The rule file
# --------------------------------------------------------------------------------------------


def yaml_quote(text: str) -> str:
    """*text* as a double quoted YAML scalar."""
    return json.dumps(text, ensure_ascii=False)


def render_rule(rule: RuleSpec, platform_block: str, *, tlp: str = "clear") -> str:
    """The ``rule::1.0`` envelope around *platform_block* (the text under ``configurations:``)."""
    return (
        f"name: {rule.name}\nmetadata:\n  uuid: {rule.uuid}\n  schema: rule::1.0\n"
        f"  version: {rule.revision + 1}\n"
        f'  created: "2026-01-01"\n  modified: "2026-01-02"\n  tlp: {tlp}\n'
        f"description: Platform lifecycle rule {rule.index}.\n"
        f"response:\n  alert_severity: {rule.severity}\n"
        f"configurations:\n{platform_block}"
    )


def indent(text: str, spaces: int) -> str:
    """*text* with every non empty line indented."""
    pad = " " * spaces
    return "".join(pad + line if line.strip() else line for line in text.splitlines(keepends=True))


# --------------------------------------------------------------------------------------------
# The session base
# --------------------------------------------------------------------------------------------


class StandInSession(Session):
    """A session over a stand-in tenant: out of band reads, tamper, the recorder's counts."""

    tenant = "lab"
    capabilities = frozenset({COUNTS_WRITES})
    #: ``is_write(method, path)`` for this platform's wire (a search ``POST`` is a read).
    read_posts: tuple[str, ...] = ()

    def __init__(self, tenant: Tenant) -> None:
        self.backend = tenant
        self.stand_in = tenant.stand_in
        self.recorder = tenant.recorder
        self._read_posts = [re.compile(p) for p in self.read_posts]

    # -- the stand-in's own endpoints -------------------------------------------------------

    def state(self) -> Any:
        """``GET /__stand-in/state``."""
        status, body = self.stand_in.http("GET", "/__stand-in/state")
        if status != 200:
            raise RuntimeError(f"/__stand-in/state answered {status}: {body}")
        return body

    def out_of_band(self, **body: Any) -> Any:
        """``POST /__stand-in/tamper`` (a console edit); the answer's body."""
        status, answer = self.stand_in.http("POST", "/__stand-in/tamper", body)
        if status != 200:
            raise RuntimeError(f"tamper {body} answered {status}: {answer}")
        return answer

    # -- counts -----------------------------------------------------------------------------

    def is_write(self, method: str, path: str) -> bool:
        """Whether a request is a write of this platform's wire."""
        if method == "POST" and any(p.search(path) for p in self._read_posts):
            return False
        return default_is_write(method, path)

    def write_count(self) -> int | None:
        return len(self.recorder.writes(self.is_write))

    def request_log(self) -> list[Any] | None:
        return [s.brief() for s in self.recorder.since(0)[-40:]]

    def notes(self) -> dict[str, Any]:
        return {"stand_in": self.stand_in.url, "recorder": self.recorder.url}

    # -- helpers ----------------------------------------------------------------------------

    def observed(self, held: Mapping[str, Any] | None, **fields: Any) -> Observed:
        """An :class:`Observed` for *held* (absent when ``None``)."""
        if held is None:
            return Observed(present=False)
        return Observed(present=True, raw=dict(held), **fields)


# --------------------------------------------------------------------------------------------
# A platform whose deploy says ``upsert`` where the lifecycle says create or update
# --------------------------------------------------------------------------------------------


@contextlib.contextmanager
def action_alias(
    context: AttachContext, alias: str, platform: str, held: Callable[[Any], set[str]]
) -> Iterator[None]:
    """For the run: *platform*'s action *alias* (Carbon Black's ``upsert``) is create or update.

    A Carbon Black deploy writes a rule's report with one call whether the report is new or not
    (it replaces by title), so a plan or a result says ``upsert`` and the tally counts ``upsert``.
    The shared steps ask for ``create`` and ``update``. For the run the document of every ``deploy``
    on *platform* is rewritten after it was printed: a row that says *alias* is an ``update`` when
    ``held(session)`` (the names of the rules the tenant holds, read before the command) has the
    row's name, else a ``create``; the tally is recounted. The platform's own wording is asserted
    by the target's own step (which runs the binary
    through ``Opentide.run``, not through this rewrite). A harness knob would replace this
    (README, "What a target cannot say").
    """
    import lifecycle

    original = lifecycle.Lifecycle.run

    def run(self: Any, *args: str, **kwargs: Any) -> Any:
        if self.session.platform != platform or args[:1] != ("deploy",):
            return original(self, *args, **kwargs)
        known = held(self.session)
        command = original(self, *args, **kwargs)
        if not isinstance(command.json, dict):
            return command
        rewritten = 0
        for key in ("changes", "results"):
            for row in command.json.get(key) or []:
                if isinstance(row, dict) and row.get("action") == alias:
                    row["action"] = "update" if row.get("name") in known else "create"
                    rewritten += 1
        summary = command.json.get("summary")
        if isinstance(summary, dict) and alias in summary:
            rows = command.json.get("results") or command.json.get("changes") or []
            for action in ("create", "update"):
                summary[action] = sum(1 for r in rows if r.get("action") == action)
            summary.pop(alias, None)
        return command

    lifecycle.Lifecycle.run = run  # ty: ignore[invalid-assignment]
    try:
        yield
    finally:
        lifecycle.Lifecycle.run = original  # ty: ignore[invalid-assignment]


# --------------------------------------------------------------------------------------------
# ``--prune`` on a platform that keeps no vendor id
# --------------------------------------------------------------------------------------------


def prune_from_diff(name: str, index: int) -> Callable[[Any], None]:
    """An extra step body: a rule whose file a commit deleted is retired by ``deploy --prune``.

    The shared ``prune`` step runs ``deploy --all --prune``, which finds an orphan only where a
    shard records an id. Sentinel, Defender, Splunk, Elastic, HarfangLab and Carbon Black keep none
    (docs/cli/deploy.md, "Deleted rule files"): only the run whose diff deleted the file can retire
    the rule, so this step deploys a rule, deletes its file in one commit and runs ``deploy
    --prune``
    without ``--all``. A platform the connector cannot retire (Carbon Black) has its own step.
    """

    def step(run: Any) -> None:
        session = run.session
        (rule,) = run.new_rules(1, index)
        run.write_rules([rule])
        run.workspace.commit(f"e2e: {name}: a rule to prune")
        created = run.deploy("--all")
        run.require(created.exit_code == 0, "the create exits 0", exit_code=created.exit_code)
        run.workspace.commit("e2e: deployment state")
        run.require(session.read(rule).present, "the rule is on the tenant")

        run.workspace.remove_rule(rule)
        run.workspace.commit(f"e2e: {name}: remove the rule's file")
        # An --all run holds no evidence of the rule: nothing is retired.
        stray = run.deploy("--all", "--prune")
        run.expect(stray.exit_code == 0, "--all --prune exits 0", exit_code=stray.exit_code)
        run.expect(session.read(rule).present, "an --all run cannot find the deleted file's rule")
        dry = run.deploy("--prune", "--dry-run")
        run.expect(dry.exit_code == 0, "--prune dry run exits 0", exit_code=dry.exit_code)
        row = run.changes_by_uuid(dry).get(rule.uuid, {})
        run.expect(
            row.get("action") == "delete" and row.get("retired") is True,
            "the plan retires the rule of the deleted file",
            row=str(row)[:300],
        )
        run.expect(session.read(rule).present, "the dry run deleted nothing")
        done = run.deploy("--prune")
        run.expect(
            done.exit_code == 0,
            "deploy --prune exits 0",
            exit_code=done.exit_code,
            message=done.get("message"),
        )
        result = run.results_by_uuid(done).get(rule.uuid, {})
        run.expect(
            result.get("action") == "delete" and result.get("status") == "deployed",
            "the rule is retired",
            row=str(result)[:300],
        )
        run.expect(not session.read(rule).present, "and gone from the tenant")
        run.workspace.commit("e2e: deployment state")

    return step


def adhoc_query_step(
    query: str, *, rows: bool = True, rule_refused: bool = True
) -> Callable[[Any], None]:
    """An extra step body for a platform whose ``query`` cannot run a rule.

    ``opentide query QUERY`` must reach the tenant and (with *rows*) return rows; ``query --rule``
    is
    a usage error (exit 2, ``usage_invalid_value`` on ``--rule``) where *rule_refused*: a YARA-L,
    Sigma or YARA rule runs in the vendor's engine and holds no search to run.
    """

    def step(run: Any) -> None:
        session = run.session
        adhoc = run.run("query", "--platform", session.platform, "--tenant", session.tenant, query)
        run.expect(
            adhoc.exit_code == 0,
            "query exits 0",
            exit_code=adhoc.exit_code,
            message=adhoc.get("message"),
        )
        result = (adhoc.get("results", default=[{}]) or [{}])[0]
        run.expect(
            result.get("status") == "ok", "the tenant answered the search", result=str(result)[:300]
        )
        if rows:
            run.expect((result.get("row_count") or 0) >= 1, "the search returned rows")
        if rule_refused:
            refused = run.run(
                "query",
                "--platform",
                session.platform,
                "--tenant",
                session.tenant,
                "--rule",
                run.rules[0].uuid,
            )
            run.expect(
                refused.exit_code == 2, "query --rule is a usage error", exit_code=refused.exit_code
            )
            run.expect(
                refused.get("failure", "argument") == "--rule",
                "it names --rule",
                failure=refused.get("failure"),
            )

    return step
