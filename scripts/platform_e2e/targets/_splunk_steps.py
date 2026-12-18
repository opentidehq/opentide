"""The Splunk target's own steps: what opentide does with Splunk Enterprise beyond the lifecycle.

Each step works in a :class:`_splunk_sandbox.Sandbox` (its own workspace, platform file and
environment) and leaves only saved searches named with the run's prefix, which the session's
cleanup removes (in both apps), and the search macros named after the prefix, which a step removes
itself. The tenant is read and changed through splunkd's REST API (``vendor/splunk.py``), never
through opentide.

What opentide does *not* do with Splunk, found while writing these steps, is stated by the step that
checks it: it deploys no search macro (the ``[[macros]]`` of ``splunk.toml`` are offline), writes
no ACL or owner (it creates through ``/servicesNS/nobody/<app>/``), and takes a token only (no
user name and password).
"""

from __future__ import annotations

from typing import Any

from vendor import splunk

from targets import _splunk_sandbox as sb


def _env(lc: Any) -> dict[str, str]:
    """The REST environment of the tenant: admin credentials, the container's address."""
    return dict(lc.session.exports)


def _quiet(command: Any) -> str:
    """The failure message of a command, for a check's detail."""
    return str(command.get("message") or command.get("error") or "")[:300]


# --------------------------------------------------------------------------------------------
# Every field of the block
# --------------------------------------------------------------------------------------------

EMAIL = {
    "to": "soc@example.invalid",
    "cc": "lead@example.invalid",
    "bcc": "audit@example.invalid",
    "priority": "2",
    "subject": "e2e alert $name$",
    "message": "e2e message $name$",
    "content_type": "html",
    "send_csv": True,
    "send_pdf": False,
    "inline_results": True,
    "include": {
        "results_link": True,
        "search_string": True,
        "trigger_condition": False,
        "trigger_time": True,
    },
}


def full_block(query: str | None = None) -> dict[str, Any]:
    """A block that sets every field of the scheduling, trigger, throttling, email action and
    ``advanced`` tables (the saved search's settings that do not need Enterprise Security)."""
    return {
        "query": query
        or "index=e2e EventCode=4688\n| stats count by NewProcessName, SubjectUserName\n| where count > 0",
        "scheduling": {
            "type": "scheduled",
            "expires": "2h",
            "schedule": {"cron": "7,37 * * * *"},
            "timerange": {"earliest": "-90m@m", "latest": "-5m@m"},
        },
        "trigger": {
            "condition": "number of events",
            "comparator": "greater than",
            "threshold": 2,
            "severity": 4,
            "type": "once",
            "throttling": {
                "fields": ["host", "SubjectUserName"],
                "duration": "2h",
                "group_name": "e2e-group",
            },
        },
        "actions": {"email": EMAIL},
        "advanced": {
            "displayview": "flashtimeline",
            "alert.track": True,
            "request.ui_dispatch_app": "search",
        },
    }


#: The tenant setup of the steps that deploy an action: the email action is enabled.
ACTION_SETUP = {"actions_enabled": '["email"]', "default_actions": "[]"}


def toml(lc: Any, *tenants: str, macros: str = "") -> str:
    """A ``splunk.toml`` of the container's tenants (``lab``, with the email action enabled, when
    none is given)."""
    if not tenants:
        tenants = (sb.tenant_block(lc.session.exports, "lab", extra=ACTION_SETUP),)
    return sb.platform_toml(*tenants, macros=macros)


def check_held(
    lc: Any,
    box: sb.Sandbox,
    rule: sb.Rule,
    plan: Any,
    where: str,
    tenant: str = "lab",
    app: str | None = None,
) -> dict[str, Any] | None:
    """The tenant holds *rule* with every setting the dry run *plan* sent, name and marker
    included; returns the saved search's content."""
    exports = _env(lc)
    found = splunk.saved(exports, rule.name, app)
    if not lc.expect(found is not None, f"{where}: {rule.name} is on the tenant"):
        return None
    assert found is not None
    content = found["raw"]["content"]
    planned = sb.planned_settings(plan, rule.uuid, tenant)
    lc.expect(bool(planned), f"{where}: the dry run plans settings for {rule.name}")
    lc.expect(
        not (diffs := sb.settings_differences(planned, content)),
        f"{where}: {rule.name} holds every setting the plan sent",
        differences=diffs,
    )
    lc.expect(
        sb.same_setting("search", rule.block["query"].strip(), content.get("search")),
        f"{where}: {rule.name} searches the query as written",
        held=content.get("search"),
    )
    lc.expect(
        splunk.marked_uuid(content.get("description")) == rule.uuid,
        f"{where}: {rule.name}'s last description line is its opentide rule marker",
    )
    return content


def step_fields(lc: Any) -> None:
    """Every field of the Splunk block, deployed and read back setting by setting against the
    dry run's plan, then in sync, then unchanged on a second deploy."""
    env = _env(lc)
    with sb.sandbox(lc, toml(lc)) as box:
        rules = [
            # every field of the scheduling, trigger, throttling, email and advanced tables
            sb.make_rule(f"{lc.prefix} fields full", full_block(), severity="Critical"),
            # a frequency in a lookback, a rule-level custom time, Informational
            sb.make_rule(
                f"{lc.prefix} fields frequency",
                {
                    "query": "index=e2e EventCode=4688 NewProcessName=cmd.exe",
                    "scheduling": {
                        "schedule": {"frequency": "1h", "custom_time": "09h15"},
                        "timerange": {"lookback": "2h"},
                    },
                    "trigger": {
                        "condition": "number of hosts",
                        "comparator": "less than",
                        "threshold": 9,
                    },
                },
                severity="Informational",
            ),
            # a frequency drawn from the rule's uuid, Low
            sb.make_rule(
                f"{lc.prefix} fields drawn",
                {
                    "query": "index=e2e EventCode=4688",
                    "scheduling": {"schedule": {"frequency": "30m"}, "expires": "1d"},
                },
                severity="Low",
            ),
            # a real time search with a custom condition, Medium, the severity of the rule
            sb.make_rule(
                f"{lc.prefix} fields realtime",
                {
                    "query": "index=e2e EventCode=4688 NewProcessName=notepad.exe",
                    "scheduling": {"type": "Real Time"},
                    "trigger": {"custom_condition": "search count > 1", "type": "per-result"},
                },
                severity="Medium",
            ),
            # created disabled
            sb.make_rule(
                f"{lc.prefix} fields disabled",
                {
                    "query": "index=e2e EventCode=4688",
                    "scheduling": {"schedule": {"cron": "0 * * * *"}},
                },
                status="DISABLED",
            ),
        ]
        for rule in rules:
            box.add(rule)
        box.commit()
        plan = box.deploy("--all", "--keep-deprecated", "--dry-run")
        lc.expect(
            plan.exit_code == 0,
            "fields: the dry run exits 0",
            exit_code=plan.exit_code,
            message=_quiet(plan),
        )
        lc.expect(
            all(splunk.saved(env, r.name) is None for r in rules),
            "fields: a dry run sends nothing",
        )
        deployed = box.deploy("--all", "--keep-deprecated")
        lc.expect(
            deployed.exit_code == 0,
            "fields: deploy exits 0",
            exit_code=deployed.exit_code,
            message=_quiet(deployed),
        )
        rows = lc.results_by_uuid(deployed)
        for rule in rules:
            row = rows.get(rule.uuid, {})
            lc.expect(
                row.get("status") == "deployed" and not row.get("error"),
                f"fields: {rule.name} deployed",
                row=row,
            )
        for rule in rules[:4]:
            content = check_held(lc, box, rule, plan, "fields")
            if content is None:
                continue
            want = sb.SEVERITY_NUMBER[rule.document["response"]["alert_severity"]]
            want = rule.block.get("trigger", {}).get("severity", want)
            lc.expect(
                str(content.get("alert.severity")) == str(want),
                f"fields: {rule.name} holds alert.severity {want}",
                held=content.get("alert.severity"),
            )
            lc.expect(
                str(content.get("disabled")) in ("0", "False", "false", "None", ""),
                f"fields: {rule.name} is enabled",
            )
        full = splunk.saved(env, rules[0].name)
        if full:
            content = full["raw"]["content"]
            lc.expect(
                content.get("is_scheduled") in (True, "1", 1), "fields: the full rule is scheduled"
            )
            lc.expect(
                content.get("cron_schedule") == "7,37 * * * *",
                "fields: its cron",
                held=content.get("cron_schedule"),
            )
            lc.expect(
                content.get("dispatch.earliest_time") == "-90m@m"
                and content.get("dispatch.latest_time") == "-5m@m",
                "fields: its dispatch window",
            )
            lc.expect(
                "email" in str(content.get("actions")),
                "fields: its email action is on",
                held=content.get("actions"),
            )
            lc.expect(
                content.get("action.email.to") == "soc@example.invalid",
                "fields: its email recipient",
                held=content.get("action.email.to"),
            )
            lc.expect(
                content.get("alert.suppress") in (True, "1", 1)
                and content.get("alert.suppress.period") == "2h",
                "fields: its suppression",
            )
            lc.expect(
                content.get("displayview") == "flashtimeline", "fields: an advanced key is written"
            )
            acl = full["raw"]["acl"] or {}
            lc.note(acl={k: acl.get(k) for k in ("app", "owner", "sharing")})
            lc.expect(
                acl.get("app") == env.get("E2E_SPLUNK_APP", "search"),
                "fields: the saved search is in the tenant's app",
                acl=acl,
            )
        freq = splunk.saved(env, rules[1].name)
        if freq:
            content = freq["raw"]["content"]
            lc.expect(
                content.get("cron_schedule") == "15 * * * *"
                or " " in str(content.get("cron_schedule")),
                "fields: the frequency is a cron",
                held=content.get("cron_schedule"),
            )
            lc.note(
                frequency_cron=content.get("cron_schedule"),
                frequency_earliest=content.get("dispatch.earliest_time"),
            )
        rt = splunk.saved(env, rules[3].name)
        if rt:
            content = rt["raw"]["content"]
            lc.expect(
                content.get("dispatch.earliest_time") == "rt"
                and content.get("dispatch.latest_time") == "rt",
                "fields: a real time search is dispatched as rt",
            )
        off = splunk.saved(env, rules[4].name)
        lc.expect(
            bool(off) and off["enabled"] is False, "fields: a DISABLED rule is created disabled"
        )
        # every deployed field is in sync, and a second deploy writes nothing
        drift = box.drift()
        lc.expect(
            drift.exit_code == 0,
            "fields: drift exits 0",
            exit_code=drift.exit_code,
            findings=drift.get("findings"),
        )
        lc.expect(
            drift.get("summary", "in_sync") == len(rules),
            "fields: every rule is in sync",
            summary=drift.get("summary"),
        )
        again = box.deploy("--all", "--keep-deprecated")
        actions = {r["id"]: r.get("action") for r in again.get("results", default=[]) or []}
        lc.expect(
            all(a == "unchanged" for a in actions.values()) and len(actions) == len(rules),
            "fields: a second deploy writes nothing (every row unchanged)",
            actions=actions,
        )


# --------------------------------------------------------------------------------------------
# Drift: a tamper per significant setting, named by drift and restored by `drift fix`
# --------------------------------------------------------------------------------------------

#: setting -> the value an analyst types over it. Each is a setting the full block sends.
TAMPERS: dict[str, str] = {
    "search": "index=e2e | head 1",
    "cron_schedule": "1 2 * * *",
    "dispatch.earliest_time": "-7d",
    "dispatch.latest_time": "now",
    "alert.severity": "1",
    "alert_type": "always",
    "alert_comparator": "less than",
    "alert_threshold": "99",
    "alert.suppress": "0",
    "alert.suppress.period": "9h",
    "alert.suppress.fields": "host",
    "alert.suppress.group_name": "other",
    "alert.digest_mode": "0",
    "alert.expires": "9d",
    "is_scheduled": "0",
    "disabled": "1",
    "description": "edited in Splunk Web",
    "actions": "",
    "action.email.to": "someone@example.invalid",
    "action.email.subject": "edited",
    "displayview": "other_view",
    "alert.managedBy": "an analyst",
}

#: Settings a deploy never sends: an edit there is the tenant's, not drift.
UNMANAGED = {"dispatch.max_count": "777", "alert.track": None}


def step_tamper(lc: Any) -> None:
    """Edit each significant setting of a deployed saved search in Splunk: drift names it, `drift
    fix` without `--yes` writes nothing, with `--yes` puts it back; an edit of a setting opentide
    never sends is not drift; a rule removed from the repository that the tenant still holds is
    lingering and the fix deletes it; a deleted one is missing and the fix recreates it."""
    env = _env(lc)
    with sb.sandbox(lc, toml(lc)) as box:
        full = box.add(sb.make_rule(f"{lc.prefix} tamper full", full_block(), severity="High"))
        off = box.add(
            sb.make_rule(
                f"{lc.prefix} tamper off",
                {
                    "query": "index=e2e EventCode=4688",
                    "scheduling": {"schedule": {"cron": "0 * * * *"}},
                },
                status="DISABLED",
            )
        )
        gone = box.add(sb.make_rule(f"{lc.prefix} tamper removed", {"query": "index=e2e"}))
        box.commit()
        plan = box.deploy("--all", "--keep-deprecated", "--dry-run")
        box.deploy("--all", "--keep-deprecated")
        planned = sb.planned_settings(plan, full.uuid)

        def restored(what: str) -> None:
            content = (splunk.saved(env, full.name) or {"raw": {"content": {}}})["raw"]["content"]
            lc.expect(
                not (diffs := sb.settings_differences(planned, content)),
                f"tamper {what}: every setting is back as the plan sent it",
                differences=diffs,
            )

        lc.expect(box.drift().exit_code == 0, "tamper: in sync before the edits")
        for key, value in TAMPERS.items():
            splunk.set_saved(env, full.name, {key: value})
            drift = box.drift()
            item = sb.finding(drift, full.uuid)
            lc.expect(
                drift.exit_code == 1 and drift.get("failure", "code") == "drift_found",
                f"tamper {key}: drift exits 1 with drift_found",
                exit_code=drift.exit_code,
            )
            lc.expect(
                item.get("state") == "drifted",
                f"tamper {key}: the rule is drifted",
                state=item.get("state"),
            )
            lc.expect(
                key in sb.difference_paths(item),
                f"tamper {key}: drift names the setting",
                paths=sorted(sb.difference_paths(item)),
            )
            others = {f["uuid"] for f in drift.get("findings", default=[]) or []} - {full.uuid}
            lc.expect(not others, f"tamper {key}: no other rule is reported", others=sorted(others))
            if key.startswith("action."):
                values = [
                    str(d.get("observed")) + str(d.get("expected"))
                    for d in item.get("differences") or []
                    if sb.re.sub(r"\\(.)", r"\1", d["path"]) == key
                ]
                lc.expect(
                    all("example.invalid" not in v and "edited" not in v for v in values),
                    f"tamper {key}: an action setting is redacted in the report",
                    values=values,
                )
            dry = box.fix(yes=False)
            lc.expect(
                dry.exit_code == 0,
                f"tamper {key}: drift fix without --yes exits 0",
                exit_code=dry.exit_code,
            )
            held = (splunk.saved(env, full.name) or {"raw": {"content": {}}})["raw"]["content"]
            lc.expect(
                sb.same_setting(key, value, held.get(key)),
                f"tamper {key}: drift fix without --yes writes nothing",
            )
            fixed = box.fix()
            lc.expect(
                fixed.exit_code == 0,
                f"tamper {key}: drift fix --yes exits 0",
                exit_code=fixed.exit_code,
                message=_quiet(fixed),
            )
            restored(key)
            lc.expect(box.drift().exit_code == 0, f"tamper {key}: in sync after the fix")
        # a setting opentide never sends is the tenant's
        for key, value in UNMANAGED.items():
            if value is not None:
                splunk.set_saved(env, full.name, {key: value})
        lc.expect(
            box.drift().exit_code == 0,
            "tamper: an edit of a setting opentide never sends is not drift",
        )
        redeploy = box.deploy("--all", "--keep-deprecated")
        row = lc.results_by_uuid(redeploy).get(full.uuid, {})
        lc.expect(row.get("action") == "unchanged", "tamper: and a deploy leaves it alone", row=row)
        lc.expect(
            (splunk.saved(env, full.name) or {"raw": {"content": {}}})["raw"]["content"].get(
                "dispatch.max_count"
            )
            in ("777", 777),
            "tamper: the tenant's own setting survives the deploy",
        )
        # a disabled rule someone enabled
        splunk.set_saved(env, off.name, {"disabled": "0"})
        item = sb.finding(box.drift(), off.uuid)
        lc.expect(
            item.get("state") == "drifted" and "disabled" in sb.difference_paths(item),
            "tamper: a DISABLED rule enabled by hand is drifted at disabled",
            item=item,
        )
        box.fix()
        lc.expect(
            (splunk.saved(env, off.name) or {}).get("enabled") is False,
            "tamper: the fix disables it again",
        )
        # a deleted rule is missing, and the fix creates it again
        splunk.delete_saved(env, full.name)
        item = sb.finding(box.drift(), full.uuid)
        lc.expect(
            item.get("state") == "missing",
            "tamper: a rule deleted in Splunk is missing",
            state=item.get("state"),
        )
        fixed = box.fix()
        lc.expect(
            fixed.exit_code == 0, "tamper: the fix of a missing rule exits 0", message=_quiet(fixed)
        )
        restored("missing")
        # a REMOVED rule the tenant still holds lingers; the fix deletes it
        removed = gone.document["configurations"]["splunk"]
        removed["status"] = "REMOVED"
        box.add(gone)
        box.commit()
        item = sb.finding(box.drift(), gone.uuid)
        lc.expect(
            item.get("state") == "lingering",
            "tamper: a REMOVED rule still held is lingering",
            state=item.get("state"),
        )
        box.fix()
        lc.expect(
            splunk.saved(env, gone.name) is None, "tamper: the fix deletes the lingering rule"
        )
        lc.expect(box.drift().exit_code == 0, "tamper: in sync at the end")


# --------------------------------------------------------------------------------------------
# Renames and the description marker
# --------------------------------------------------------------------------------------------

#: The Splunk user whose token opentide deploys with (``containers/splunk/start.sh``).
TOKEN_USER = "opentide"
ANALYST = "e2e_analyst"


def _marked(env: dict[str, str], uuid: str, app: str | None = None) -> list[dict[str, Any]]:
    """Every saved search of *app* (any owner) whose last description line names *uuid*."""
    return [r for r in splunk.listing(env, app) if (r["rule_id"] or "").lower() == uuid.lower()]


def step_renames(lc: Any) -> None:
    """A renamed rule's old saved search is deleted by the deploy and reported under `removed`;
    only copies opentide owns are (nobody's, the token's user's), never another user's, another
    app's or one that merely mentions the uuid; ` - Rule` toggles the name the same way; a
    retirement under a new name leaves nothing; the marker is the last line, once."""
    env = _env(lc)
    other_app = env.get("E2E_SPLUNK_APP_B")
    with sb.sandbox(lc, toml(lc)) as box:
        rule = box.add(
            sb.make_rule(
                f"{lc.prefix} rename one",
                {"query": "index=e2e EventCode=4688"},
                description="A rule that is renamed.",
            )
        )
        box.commit()
        first = box.deploy("--all")
        lc.expect(first.exit_code == 0, "rename: first deploy exits 0", message=_quiet(first))
        content = (splunk.saved(env, rule.name) or {"raw": {"content": {}}})["raw"]["content"]
        lc.expect(
            (content.get("description") or "").count("opentide rule") == 1
            and splunk.marked_uuid(content.get("description")) == rule.uuid,
            "rename: the description ends with the marker, once",
            held=content.get("description"),
        )
        lc.expect(
            (content.get("description") or "").startswith("A rule that is renamed."),
            "rename: the rule's own description comes first",
        )
        owner = (splunk.saved(env, rule.name) or {"raw": {"acl": {}}})["raw"]["acl"] or {}
        lc.note(owner=owner.get("owner"), sharing=owner.get("sharing"), app=owner.get("app"))

        def rename(new: str, **block: Any) -> Any:
            rule.document["name"] = new
            rule.name = new
            rule.block.update(block)
            box.add(rule)
            box.commit()
            return box.deploy("--all", "--keep-deprecated")

        # one rename: the old name is deleted and reported
        old = rule.name
        second = rename(f"{lc.prefix} rename two")
        row = lc.results_by_uuid(second).get(rule.uuid, {})
        lc.expect(
            second.exit_code == 0 and row.get("status") == "deployed",
            "rename: deploy exits 0",
            row=row,
        )
        lc.expect(
            row.get("removed") == [old],
            "rename: the row reports the saved search it deleted",
            removed=row.get("removed"),
        )
        lc.expect(splunk.saved(env, old) is None, "rename: the old saved search is gone")
        lc.expect(splunk.saved(env, rule.name) is not None, "rename: the new one is there")
        lc.expect(
            len(_marked(env, rule.uuid)) == 1, "rename: exactly one saved search carries the marker"
        )
        lc.expect(box.drift().exit_code == 0, "rename: drift is in sync")
        # copies of other kinds: opentide owns the nobody's and the token user's; no one else's
        spl = "index=e2e EventCode=4688"
        mark = f"clone\n\nopentide rule {rule.uuid}"
        mine = f"{lc.prefix} clone token user"
        theirs = f"{lc.prefix} clone analyst"
        elsewhere = f"{lc.prefix} clone other app"
        mention = f"{lc.prefix} mention only"
        splunk.create_saved(env, mine, spl, {"description": mark}, owner=TOKEN_USER)
        splunk.create_saved(env, theirs, spl, {"description": mark}, owner=ANALYST)
        # Splunk Web makes a clone private; shared with the app, it is what a deploy can see.
        splunk.share(env, mine, TOKEN_USER)
        splunk.share(env, theirs, ANALYST)
        splunk.create_saved(
            env, mention, spl, {"description": f"see opentide rule {rule.uuid} in the wiki\nmore"}
        )
        if other_app:
            splunk.create_saved(env, elsewhere, spl, {"description": mark}, app=other_app)
            splunk.share(env, elsewhere, "nobody", app=other_app)
        before = rule.name
        third = rename(f"{lc.prefix} rename three")
        row = lc.results_by_uuid(third).get(rule.uuid, {})
        removed = set(row.get("removed") or [])
        lc.expect(
            before in removed and mine in removed,
            "rename: nobody's and the token user's copies are deleted",
            removed=sorted(removed),
        )
        lc.expect(
            theirs not in removed and mention not in removed and elsewhere not in removed,
            "rename: another user's, a mention's and another app's are not reported",
            removed=sorted(removed),
        )
        names = {r["name"] for r in _marked(env, rule.uuid)}
        lc.expect(theirs in names, "rename: an analyst's clone survives", names=sorted(names))
        lc.expect(
            splunk.saved(env, mention) is not None,
            "rename: a saved search that only mentions the uuid survives",
        )
        if other_app:
            lc.expect(
                splunk.saved(env, elsewhere, other_app) is not None,
                "rename: the copy in another app survives",
            )
        lc.expect(
            rule.name in names and before not in names and mine not in names,
            "rename: the rule's saved search is the one left of opentide's",
            names=sorted(names),
        )
        # ` - Rule` joins and leaves the name with `correlation_search`
        plain = rule.name
        toggled = rename(rule.name, correlation_search=True)
        row = lc.results_by_uuid(toggled).get(rule.uuid, {})
        lc.expect(
            row.get("removed") == [plain],
            "rename: a correlation search renames to ` - Rule`",
            row=row,
        )
        lc.expect(
            splunk.saved(env, f"{plain} - Rule") is not None and splunk.saved(env, plain) is None,
            "rename: only the ` - Rule` saved search is there",
        )
        lc.expect(box.drift().exit_code == 0, "rename: drift is in sync under ` - Rule`")
        back = rename(rule.name, correlation_search=False)
        row = lc.results_by_uuid(back).get(rule.uuid, {})
        lc.expect(row.get("removed") == [f"{plain} - Rule"], "rename: and back", row=row)
        # a rename and a retirement in one commit leave nothing of opentide's
        gone = rename(f"{lc.prefix} rename four", status="REMOVED")
        row = lc.results_by_uuid(gone).get(rule.uuid, {})
        lc.expect(
            gone.exit_code == 0 and row.get("action") == "delete",
            "rename: the retirement deletes",
            row=row,
        )
        left = {r["name"] for r in _marked(env, rule.uuid)}
        lc.expect(
            left == {theirs},
            "rename: nothing of opentide's is left but the analyst's clone",
            left=sorted(left),
        )
        # the rule file removed with --prune retires every copy too
        splunk.delete_saved(env, theirs)
        splunk.delete_saved(env, mention)
        if other_app:
            splunk.delete_saved(env, elsewhere, other_app)
