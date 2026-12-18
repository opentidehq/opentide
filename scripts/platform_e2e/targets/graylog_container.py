"""Graylog (with OpenSearch and MongoDB) in the real containers of ``containers/graylog``.

Two targets, the floor and the newest line: ``graylog-6.3`` and ``graylog-7.2``. The rules are
Filter & Aggregation event definitions on the stream ``sysmon`` that ``start.sh`` creates; the
tenant is read and changed through Graylog's REST API as the container's ``admin``
(``vendor/graylog.py``), never through the access token ``opentide`` deploys with.

Graylog gives each definition an id of its own, which ``opentide`` records in the deployment state;
it never looks a definition up by title. The lifecycle's reads go by title (the rule's name, which
is unique per run), and the state's id is checked against what Graylog holds.

``known_failures`` of a line are product defects found by this tier: the step, the cause and the
issue. A step listed there that starts to pass fails the run until the entry is removed.
"""

from __future__ import annotations

import contextlib
import dataclasses
import os
from collections.abc import Iterator
from typing import Any

from harness import (
    BACKTEST,
    DELETE,
    DISABLE,
    DRIFT,
    DRIFT_FIX,
    KEEPS_IDS,
    LIVE_VALIDATE,
    PRUNE,
    QUERY,
    RECREATES_LOST,
    TAMPER_DELETE,
    AttachContext,
    ExtraStep,
    Observed,
    RuleSpec,
    Session,
    Target,
)
from vendor import graylog

from targets import _containers, _graylog_diag, _graylog_env, _graylog_ops, _graylog_steps

PRODUCT = _containers.Product(
    directory="graylog",
    repository="graylog/graylog",
    version_variable="E2E_GRAYLOG_VERSION",
    required=(
        "E2E_GRAYLOG_URL",
        "E2E_GRAYLOG_TOKEN",
        "E2E_GRAYLOG_ADMIN_PASSWORD",
        "E2E_GRAYLOG_STREAM",
        "E2E_GRAYLOG_STREAM_ID",
        "E2E_GRAYLOG_NOTIFICATION",
        "E2E_GRAYLOG_NOTIFICATION_ID",
        "E2E_GRAYLOG_TOKEN_B",
        "E2E_GRAYLOG_TOKEN_READER",
        "E2E_GRAYLOG_TOKEN_SCOPED",
        "E2E_GRAYLOG_STREAM2_ID",
        "E2E_GRAYLOG_STREAM_QUIET_ID",
        "E2E_GRAYLOG_NOTIFICATION2_ID",
    ),
    port_variables=("E2E_GRAYLOG_PORT", "E2E_GRAYLOG_GELF_PORT"),
)

SEVERITIES = ["High", "Medium", "Low", "Critical"]


def _issue(number: int) -> str:
    """The tracking issue's URL, as a known failure's reason starts."""
    return f"https://github.com/opentidehq/opentide/issues/{number}: "


class GraylogSession(Session):
    """The default scope of one Graylog."""

    platform = "graylog"
    tenant = "lab"
    capabilities = frozenset(
        {
            LIVE_VALIDATE,
            QUERY,
            BACKTEST,
            DRIFT,
            DRIFT_FIX,
            DISABLE,
            DELETE,
            PRUNE,
            KEEPS_IDS,
            RECREATES_LOST,
            TAMPER_DELETE,
        }
    )
    query_for_test = "EventID:1 AND image_lc:/.*mshta\\.exe/"

    def __init__(self, exports: dict[str, str]) -> None:
        self.exports = exports
        self.env = {"GRAYLOG_TOKEN": exports["E2E_GRAYLOG_TOKEN"]}
        stream, notification = exports["E2E_GRAYLOG_STREAM"], exports["E2E_GRAYLOG_NOTIFICATION"]
        self.platform_toml = (
            '[platform]\nenabled = true\nname = "Graylog"\n\n'
            '[[tenants]]\nname = "lab"\nstrategies = ["PREVIEW", "RELEASE"]\n'
            f'[tenants.setup]\nssl = false\nurl = "{exports["E2E_GRAYLOG_URL"]}"\n'
            'token = "$GRAYLOG_TOKEN"\nallow_leading_wildcard = false\n'
            f'streams = ["{stream}"]\ntags = ["managed-by-opentide"]\n\n'
            f'[tenants.setup.stream_ids]\n{stream} = "{exports["E2E_GRAYLOG_STREAM_ID"]}"\n\n'
            f"[tenants.setup.notification_ids]\n{notification} = "
            f'"{exports["E2E_GRAYLOG_NOTIFICATION_ID"]}"\n'
        )

    # -- rules ------------------------------------------------------------------------------

    def make_rule(self, prefix: str, index: int, revision: int = 0) -> RuleSpec:
        return RuleSpec(
            uuid=self.new_uuid(prefix, index),
            name=f"{prefix} rule {index:04d}",
            query=f"EventID:1 AND user_lc:tool{index:04d}r{revision}",
            severity=SEVERITIES[revision % len(SEVERITIES)],
            index=index,
            revision=revision,
        )

    def render_rule(self, rule: RuleSpec) -> str:
        return (
            f"name: {rule.name}\nmetadata:\n  uuid: {rule.uuid}\n  schema: rule::1.1\n"
            f"  version: {rule.revision + 1}\n"
            '  created: "2026-01-01"\n  modified: "2026-01-02"\n  tlp: clear\n'
            f"description: Platform lifecycle rule {rule.index}.\n"
            f"response:\n  alert_severity: {rule.severity}\n"
            "configurations:\n  graylog:\n    enabled: true\n    schema: platform::graylog::1.0\n"
            f"    status: {rule.status}\n    name: {rule.name}\n"
            + (
                "    schedule: {every: 5m, window: 15m}\n"
                "    aggregation:\n      group_by: source\n      condition: count() >= 1\n"
                "    event_fields:\n      host: source\n"
                f"    event_key: host\n    grace_period: 30m\n    notifications: "
                f"{self.exports['E2E_GRAYLOG_NOTIFICATION']}\n"
                if rule.extra.get("aggregation")
                else '    schedule: {cron: "0 */10 * * * ?", window: 10m, timezone: UTC}\n'
                "    event_limit: 50\n"
            )
            + f"    query: '{rule.query}'\n"
        )

    # -- the tenant, through Graylog's API ----------------------------------------------------

    def read(self, rule: RuleSpec) -> Observed:
        found = graylog.get_rule(self.exports, "title", title=rule.name)
        if found is None:
            return Observed(present=False)
        return Observed(
            present=True,
            enabled=found["enabled"],
            query=found["query"],
            name=found["name"],
            vendor_id=found["vendor_id"],
            raw=found["raw"],
        )

    def count(self, prefix: str) -> int:
        return len(graylog.list_rules(self.exports, prefix))

    def tamper(self, rule: RuleSpec, mode: str = "edit") -> None:
        if mode == "delete":
            found = graylog.get_rule(self.exports, "title", title=rule.name)
            if found is not None:
                graylog.delete_rule(self.exports, found["vendor_id"])
        else:
            graylog.tamper(self.exports, "title", "query", title=rule.name)

    def cleanup(self, prefix: str) -> None:
        graylog.delete_all(self.exports, prefix)

    #: A query Graylog's own parser refuses (an unclosed parenthesis).
    bad_query = "EventID:1 AND (image_lc:"

    def extra_steps(self) -> list[ExtraStep]:
        steps = [
            ExtraStep("graylog_aggregation", aggregation),
            ExtraStep(
                "live_rejects_bad_query",
                _containers.live_rejects_bad_query,
                capability=LIVE_VALIDATE,
            ),
            *_graylog_steps.extra_steps(),
            *_graylog_ops.extra_steps(),
            *_graylog_diag.extra_steps(),
            *_graylog_env.extra_steps(),
        ]
        # `E2E_GRAYLOG_STEPS=a,b`: only these extra steps (a debugging aid for one step).
        only = os.environ.get("E2E_GRAYLOG_STEPS")
        if only:
            keep = set(only.split(","))
            steps = [step for step in steps if step.name in keep]
        return steps

    def notes(self) -> dict[str, Any]:
        return {
            "graylog_version": self.exports.get("E2E_GRAYLOG_VERSION"),
            "url": self.exports.get("E2E_GRAYLOG_URL"),
        }


def aggregation(run: Any) -> None:
    """A Filter & Aggregation rule (group by, a condition, a notification) is created as one, held
    as the repository has it (drift), then deleted."""
    session = run.session
    rule = dataclasses.replace(
        session.make_rule(run.prefix, 6000),
        query="EventID:1 AND image_lc:/.*powershell\\.exe/",
        extra={"aggregation": True},
    )
    run.write_rules([rule])
    run.workspace.commit("e2e: an aggregation rule")
    command = run.deploy()
    run.expect(command.exit_code == 0, "deploy exits 0", exit_code=command.exit_code)
    row = run.results_by_uuid(command).get(rule.uuid, {})
    run.expect(row.get("status") == "deployed", "the aggregation rule is deployed", row=row)
    held = graylog.get_rule(session.exports, "title", title=rule.name)
    run.expect(held is not None and held["enabled"], "Graylog holds it, scheduled")
    config = (held or {}).get("raw", {}).get("config", {})
    run.expect(
        config.get("group_by") == ["source"], "grouped by source", group_by=config.get("group_by")
    )
    run.expect(bool(config.get("series")), "with a series for the count condition")
    run.expect(
        bool((held or {}).get("raw", {}).get("notifications") or []),
        "and a notification",
    )
    run.expect_in_sync(run.drift(), "after the aggregation rule")
    gone = rule.with_status("REMOVED")
    run.write_rules([gone])
    run.workspace.commit("e2e: delete it")
    run.deploy()
    run.expect(not session.read(rule).present, "the aggregation rule is deleted")


class GraylogContainer(Target):
    """Graylog of one line (``6.3``, ``7.2``) in containers."""

    groups = ("containers", "graylog")

    def __init__(self, minor: str, known_failures: dict[str, str] | None = None) -> None:
        self.minor = minor
        self.name = f"graylog-{minor}"
        self.description = f"Graylog {minor}.x with OpenSearch and MongoDB in containers"
        self._known_failures = known_failures or {}

    @property
    def known_failures(self) -> dict[str, str]:  # type: ignore[override]
        """The known failures; with ``E2E_GRAYLOG_STEPS`` set only those of the steps kept."""
        only = os.environ.get("E2E_GRAYLOG_STEPS")
        if not only:
            return self._known_failures
        keep = set(only.split(","))
        return {
            name: why
            for name, why in self._known_failures.items()
            if not name.startswith("graylog_") or name in keep
        }

    def job_entry(self) -> dict[str, str]:
        return _containers.job_entry(self.name, PRODUCT, self.minor)

    def prerequisites(self) -> str | None:
        return _containers.prerequisites(PRODUCT, self.minor)

    @contextlib.contextmanager
    def attach(self, context: AttachContext) -> Iterator[GraylogSession]:
        with _containers.container(context, PRODUCT, self.minor) as exports:
            yield GraylogSession(exports)


_TAGS_6_3 = (
    "Graylog 6.3 returns no `tags` on an event definition, so `opentide drift` reports a freshly "
    "deployed rule drifted (difference `tags`: expected the opentide tags, observed null); "
    "https://github.com/opentidehq/opentide/issues/3994"
)

#: Defects of every Graylog line (each is a step of its own, which holds only that defect).
_COMMON = {
    "graylog_drift_series_defaults": _issue(4016)
    + "a freshly deployed aggregation whose condition calls `avg` or `percentage` is drifted: "
    "Graylog writes `whole_number: false` and `strategy: COUNT` on the series, which drift "
    "reports as `added` (the specification lists only `event_limit` and `exclude_empty_fields`)",
    "graylog_drift_stream_order": _issue(4017)
    + "a freshly deployed rule whose `streams` or `stream_categories` are not in the order "
    "Graylog answers (sorted) is drifted: the lists are sets in Graylog and drift compares them "
    "as ordered lists",
    "graylog_permissions_documented": _issue(4018)
    + "the permissions documented as the least privilege (eventdefinitions create, read, edit, "
    "delete and streams read) are not enough: deploy reads `GET /api/system` first, which needs "
    "`system:read`",
    "graylog_regex_quote": _issue(4022)
    + "the documented example of `graylog_regex_quote` (a warning of `opentide lint`) is an "
    "error of `opentide validate` (`lucene_regexp`) and `lint` does not report the warning",
    "graylog_ghost_notification": _issue(4019)
    + "a notification id Graylog does not know is accepted: the definition is created; "
    "`graylog_definition_invalid` (HTTP 400) is documented",
    "graylog_immutable_update": _issue(4021)
    + "updating a definition outside the default scope is Graylog's HTTP 500 \"Entity scope "
    'cannot be modified.", reported as `graylog_request_failed`, not '
    "`graylog_definition_immutable`",
    "concurrent_same": _issue(4023) + "two concurrent deploys of the same new rules both create "
    "them; the state keeps one set and the other is orphaned",
    "migrate_state": _issue(4024) + "`deploy migrate-state` drops a Graylog id as "
    "`external_id_unused`, and the next deploy creates a second rule",
}

_BACKTEST_6_3 = (
    _issue(4020) + "`opentide backtest` of a Graylog 6.3 is `unreachable` (`query_rejected`) for "
    'every rule: its count per day groups by `{"field": "timestamp", "timeunit": "1d"}` on '
    '`POST /api/search/aggregate`, and 6.3 answers HTTP 400 "Unable to map property timeunit. '
    'Known properties include: field, limit"'
)

TARGETS = [
    GraylogContainer(
        "6.3",
        known_failures={
            **_COMMON,
            "graylog_backtest_counts": _BACKTEST_6_3,
            "graylog_drift_fresh_rule": _TAGS_6_3
            + "; the same for the ATT&CK ids (`description`, `field_spec.attack_techniques`), the "
            "event summary template and the Informational priority, which an older server holds "
            "in another shape",
            **dict.fromkeys(
                (
                    "confirm_drift",
                    "update_drift",
                    "drift_detect",
                    "drift_fix",
                    "drift_missing",
                    "graylog_aggregation",
                    "disable_drift",
                    "delete_drift",
                ),
                _TAGS_6_3,
            ),
        },
    ),
    GraylogContainer("7.2", known_failures=dict(_COMMON)),
]
