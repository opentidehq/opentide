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
        or "index=e2e EventCode=4688\n| stats count by NewProcessName, SubjectUserName"
        "\n| where count > 0",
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
    never sends is not drift; without its marker line it is a person's, and refused; a rule removed
    from the repository that the tenant still holds is lingering and the fix deletes it; a deleted
    one is missing and the fix recreates it."""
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

        marker = f"{splunk.MARKER.strip()} {full.uuid}"
        lc.expect(box.drift().exit_code == 0, "tamper: in sync before the edits")
        for key, typed in TAMPERS.items():
            # The last line of the description says whose rule it is: an edit keeps it.
            value = f"{typed}\n\n{marker}" if key == "description" else typed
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
        # without its last line the saved search is a person's: named, and left as it is
        splunk.set_saved(env, full.name, {"description": TAMPERS["description"]})
        item = sb.finding(box.drift(), full.uuid)
        lc.expect(
            item.get("state") == "missing",
            "tamper: a rule whose marker line was removed is missing",
            state=item.get("state"),
        )
        refused = lc.results_by_uuid(box.deploy("--all", "--keep-deprecated")).get(full.uuid, {})
        lc.expect(
            refused.get("status") == "failed"
            and "splunk_saved_search_name_taken" in str(refused.get("error")),
            "tamper: and a deploy refuses to write over it",
            row=refused,
        )
        held = (splunk.saved(env, full.name) or {"raw": {"content": {}}})["raw"]["content"]
        lc.expect(
            held.get("description") == TAMPERS["description"],
            "tamper: which leaves it as the person has it",
            held=held.get("description"),
        )
        splunk.set_saved(env, full.name, {"description": f"handed back\n\n{marker}"})
        lc.expect(box.fix().exit_code == 0, "tamper: the line put back hands it to the rule again")
        restored("marker line")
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


# --------------------------------------------------------------------------------------------
# Two tenants of one instance: strategies, apps, `tenants`, `manual`
# --------------------------------------------------------------------------------------------


def _tenants_of(command: Any, uuid: str) -> set[str]:
    """The tenants a deploy document has a result row for the rule *uuid* on."""
    return {
        r.get("tenant")
        for r in command.get("results", default=[]) or []
        if r.get("id") == uuid and r.get("status") == "deployed"
    }


def step_two_tenants(lc: Any) -> None:
    """One instance, two apps, two tenants with different strategies: a PREVIEW run reaches the
    PREVIEW tenant only and a RELEASE run the RELEASE tenant only; DISABLEMENT and DELETION come
    only with RELEASE, so the PREVIEW tenant keeps its copy; a block's `tenants` list and a
    `manual` tenant narrow the routing; drift reads each tenant in its own app."""
    exports = _env(lc)
    app_b = exports.get("E2E_SPLUNK_APP_B")
    app_a = exports.get("E2E_SPLUNK_APP", "search")
    if not app_b:
        lc.expect(False, "two tenants: the container has a second app (E2E_SPLUNK_APP_B)")
        return
    tenants = (
        sb.tenant_block(exports, "preview", app=app_b, strategies=("PREVIEW",)),
        sb.tenant_block(exports, "release", app=app_a, strategies=("RELEASE",)),
        sb.tenant_block(exports, "manual", app=app_b, manual=True),
    )
    with sb.sandbox(lc, sb.platform_toml(*tenants)) as box:
        box.workspace.write(
            ".opentide/configurations/deployment.toml",
            "".join(
                f'[[statuses]]\nname = "{name}"\ndescription = "{name}"\n'
                f'strategy = "{strategy}"\n\n'
                for name, strategy in (
                    ("DESIGN", "INERT"),
                    ("DEVELOPMENT", "PREVIEW"),
                    ("PRODUCTION", "RELEASE"),
                    ("BOTH", "UNIVERSAL"),
                    ("DISABLED", "DISABLEMENT"),
                    ("REMOVED", "DELETION"),
                )
            ),
        )
        q = {"query": "index=e2e EventCode=4688"}
        dev = box.add(sb.make_rule(f"{lc.prefix} two dev", q, status="DEVELOPMENT"))
        prod = box.add(sb.make_rule(f"{lc.prefix} two prod", q, status="PRODUCTION"))
        both = box.add(sb.make_rule(f"{lc.prefix} two both", q, status="BOTH"))
        only_release = box.add(
            sb.make_rule(
                f"{lc.prefix} two dev for release",
                {**q, "tenants": ["release"]},
                status="DEVELOPMENT",
            )
        )
        only_preview = box.add(
            sb.make_rule(
                f"{lc.prefix} two prod for preview",
                {**q, "tenants": ["preview"]},
                status="PRODUCTION",
            )
        )
        named = box.add(
            sb.make_rule(
                f"{lc.prefix} two manual", {**q, "tenants": ["manual"]}, status="PRODUCTION"
            )
        )
        box.commit()
        validate = box.run("validate")
        lc.expect(validate.exit_code == 0, "two tenants: validate passes", message=_quiet(validate))

        def where(rule: sb.Rule) -> set[str]:
            return {
                label
                for label, app in (("preview", app_b), ("release", app_a))
                if splunk.saved(exports, rule.name, app) is not None
            }

        preview = box.deploy("--all", strategy="PREVIEW")
        lc.expect(
            preview.exit_code == 0, "two tenants: a PREVIEW run exits 0", message=_quiet(preview)
        )
        lc.expect(
            _tenants_of(preview, dev.uuid) == {"preview"},
            "two tenants: a PREVIEW status goes to the PREVIEW tenant",
        )
        lc.expect(
            _tenants_of(preview, both.uuid) == {"preview"},
            "two tenants: a UNIVERSAL status goes to the PREVIEW tenant only in a PREVIEW run",
        )
        lc.expect(
            where(dev) == {"preview"} and where(both) == {"preview"},
            "two tenants: the tenant's own app holds them, the other's does not",
            dev=sorted(where(dev)),
            both=sorted(where(both)),
        )
        lc.expect(
            where(prod) == set() and where(named) == set() and where(only_preview) == set(),
            "two tenants: a PREVIEW run deploys no RELEASE status",
        )
        lc.expect(
            where(only_release) == set(),
            "two tenants: a block naming only the RELEASE tenant sends nothing in a PREVIEW run",
        )
        release = box.deploy("--all")
        lc.expect(
            release.exit_code == 0, "two tenants: a RELEASE run exits 0", message=_quiet(release)
        )
        lc.expect(
            _tenants_of(release, prod.uuid) == {"release"},
            "two tenants: PRODUCTION goes to the RELEASE tenant",
        )
        lc.expect(
            _tenants_of(release, both.uuid) == {"release"},
            "two tenants: UNIVERSAL goes to the RELEASE tenant",
        )
        lc.expect(
            where(prod) == {"release"} and where(both) == {"preview", "release"},
            "two tenants: each tenant holds what its strategy took",
            prod=sorted(where(prod)),
            both=sorted(where(both)),
        )
        lc.expect(
            where(dev) == {"preview"}, "two tenants: a RELEASE run does not deploy a PREVIEW status"
        )
        lc.expect(
            where(only_preview) == set(),
            "two tenants: a block naming only the PREVIEW tenant sends nothing in a RELEASE run",
        )
        lc.expect(
            where(only_release) == set(), "two tenants: a PREVIEW status stays out of RELEASE"
        )
        lc.expect(
            splunk.saved(exports, named.name, app_b) is not None,
            "two tenants: a manual tenant takes the rule that names it",
        )
        lc.expect(
            splunk.saved(exports, dev.name, app_b) is not None
            and splunk.saved(exports, prod.name, app_b) is None,
            "two tenants: a manual tenant takes no other rule",
        )
        # drift reads each tenant in its own app
        for tenant, uuids in (
            ("preview", {dev.uuid, both.uuid}),
            ("release", {prod.uuid, both.uuid}),
        ):
            drift = box.drift(
                "--tenant", tenant, "--strategy", "PREVIEW" if tenant == "preview" else "RELEASE"
            )
            lc.expect(
                drift.exit_code == 0 and drift.get("summary", "in_sync", default=0) >= len(uuids),
                f"two tenants: drift of {tenant} is in sync",
                summary=drift.get("summary"),
                findings=drift.get("findings"),
            )
        # a tamper on one tenant is that tenant's finding
        splunk.set_saved(exports, both.name, {"alert.severity": "1"}, app=app_b)
        drift = box.drift()
        found = [(f["tenant"], f["uuid"]) for f in drift.get("findings", default=[]) or []]
        lc.expect(
            found == [("preview", both.uuid)],
            "two tenants: drift names the tenant that drifted",
            found=found,
        )
        box.fix("--tenant", "preview", "--strategy", "PREVIEW")
        lc.expect(box.drift().exit_code == 0, "two tenants: the fix of one tenant puts it back")
        # DISABLEMENT and DELETION come with RELEASE only
        dev.block["status"] = "DISABLED"
        box.add(dev)
        box.commit()
        disabled_preview = box.deploy("--all", strategy="PREVIEW")
        lc.expect(
            dev.uuid not in lc.results_by_uuid(disabled_preview),
            "two tenants: a PREVIEW run does not act on a DISABLED rule",
        )
        lc.expect(
            (splunk.saved(exports, dev.name, app_b) or {}).get("enabled") is True,
            "two tenants: the PREVIEW tenant keeps its enabled copy",
        )
        released = box.deploy("--all", "--keep-deprecated")
        lc.expect(
            released.exit_code == 0,
            "two tenants: a RELEASE run with a DISABLED rule exits 0",
            message=_quiet(released),
        )
        lc.expect(
            _tenants_of(released, dev.uuid) == {"release"},
            "two tenants: the disablement reaches the RELEASE tenant only",
        )
        lc.expect(
            (splunk.saved(exports, dev.name, app_b) or {}).get("enabled") is True,
            "two tenants: the PREVIEW tenant still holds its enabled copy",
        )
        lc.expect(
            (splunk.saved(exports, dev.name, app_a) or {}).get("enabled") is False,
            "two tenants: the RELEASE tenant holds it disabled",
        )
        dev.block["status"] = "REMOVED"
        box.add(dev)
        box.commit()
        removed = box.deploy("--all", "--keep-deprecated")
        lc.expect(
            removed.exit_code == 0,
            "two tenants: a RELEASE run with a REMOVED rule exits 0",
            message=_quiet(removed),
        )
        lc.expect(
            splunk.saved(exports, dev.name, app_a) is None,
            "two tenants: the deletion removes the RELEASE tenant's copy",
        )
        lc.expect(
            splunk.saved(exports, dev.name, app_b) is not None,
            "two tenants: and leaves the PREVIEW tenant's copy (it never takes a RELEASE run)",
        )
        # the copy a PREVIEW-only tenant keeps is not read by a RELEASE drift
        drift = box.drift("--strategy", "RELEASE")
        lc.expect(
            all(f["tenant"] != "preview" for f in drift.get("findings", default=[]) or []),
            "two tenants: a RELEASE drift does not read the PREVIEW tenant",
        )
        splunk.delete_saved(exports, dev.name, app_b)


# --------------------------------------------------------------------------------------------
# Search macros (#3554): offline in the workspace; on the tenant, Splunk's own
# --------------------------------------------------------------------------------------------


def _macro(name: str, definition: str, tenants: str = '["lab"]', extra: str = "") -> str:
    """One ``[[macros]]`` entry of ``splunk.toml``."""
    return (
        f'[[macros]]\nname = "{name}"\ndefinition = "{definition}"\ntenants = {tenants}\n{extra}\n'
    )


def _codes(command: Any) -> set[str]:
    """Every diagnostic code a ``validate`` or ``validate query`` document carries."""
    found = {d.get("code") for d in command.get("diagnostics", default=[]) or []}
    for key in ("issues", "warnings"):
        found |= {d.get("code") for d in command.get("report", key, default=[]) or []}
    return {code for code in found if code}


def step_macros_offline(lc: Any) -> None:
    """The workspace's macros against the real binary and a real tenant's names: the
    configuration's faults, a cycle, a definition that does not parse, a duplicate, a macro
    defined for another tenant (`splunk_macro_not_deployed`) and a call with the wrong argument
    count (`splunk_macro_arity`) are named; a well-formed macro is resolved and passes, and a
    deploy writes it before the saved search that calls it."""
    env = _env(lc)
    prefix = lc.prefix
    exports = lc.session.exports
    other = sb.tenant_block(exports, "elsewhere", strategies=("PREVIEW",))
    lab = sb.tenant_block(exports, "lab")
    good = _macro(f"{prefix}_ps", "EventCode=4688 NewProcessName=powershell.exe")
    with sb.sandbox(lc, sb.platform_toml(lab, other, macros=good)) as box:
        rule = box.add(sb.make_rule(f"{prefix} macro ok", {"query": f"index=e2e `{prefix}_ps`"}))
        box.commit()
        ok = box.run("validate", "query", "--platform", "splunk")
        lc.expect(
            ok.exit_code in (0, 1) and "splunk_macro_unknown" not in _codes(ok),
            "macros offline: a defined macro resolves",
            codes=sorted(_codes(ok)),
        )
        shown = [c for c in _codes(ok) if c.startswith("splunk_macro_")]
        lc.expect(
            shown == ["splunk_macro_not_deployed"],
            "macros offline: the macro defined for `lab` only is not deployed to `elsewhere`",
            codes=shown,
        )
        # the tenant has no macro of that name: the deploy writes the workspace's macro first,
        # then the saved search that calls it (#3996)
        splunk.delete_macro(env, f"{prefix}_ps")
        deploy = box.deploy("--all")
        held_macro = splunk.macro(env, f"{prefix}_ps")
        lc.expect(
            deploy.exit_code == 0,
            "macros offline: the deploy writes the workspace macro the tenant lacks",
            exit_code=deploy.exit_code,
            message=_quiet(deploy),
        )
        lc.expect(
            held_macro is not None
            and "powershell.exe" in str(held_macro.get("content", {}).get("definition")),
            "macros offline: the tenant holds the macro with the workspace's definition",
            macro=None if held_macro is None else held_macro.get("content", {}).get("definition"),
        )
        lc.expect(
            splunk.saved(env, rule.name) is not None,
            "macros offline: the saved search that calls it was written",
        )
        # every copy, in every app (the PREVIEW tenant `elsewhere` holds one too): the bulk
        # steps count the run's saved searches
        splunk.delete_all(env, rule.uuid)
        splunk.delete_all(env, rule.name)
        splunk.delete_macro(env, f"{prefix}_ps")
        # faults
        for label, text, want in (
            (
                "a cycle",
                _macro(f"{prefix}_a", f"`{prefix}_b`") + _macro(f"{prefix}_b", f"`{prefix}_a`"),
                "splunk_macro_cycle",
            ),
            ("a duplicate", good + good, "splunk_macro_duplicate"),
            (
                "a definition that does not parse",
                _macro(f"{prefix}_bad", "x=1 | stats count by | where ("),
                "splunk_macro_definition",
            ),
            (
                "a private macro",
                _macro(f"{prefix}_pv", "x=1", extra='sharing = "private"'),
                "splunk_macro_config",
            ),
            (
                "an unknown tenant",
                _macro(f"{prefix}_gh", "x=1", tenants='["ghost"]'),
                "splunk_macro_tenant",
            ),
        ):
            box.set_toml(sb.platform_toml(lab, macros=text))
            checked = box.run("validate")
            lc.expect(
                checked.exit_code == 1
                and want
                in _codes(checked) | _codes(box.run("validate", "query", "--platform", "splunk")),
                f"macros offline: {label} is {want}",
                codes=sorted(_codes(checked)),
            )
        # an argument count
        box.set_toml(sb.platform_toml(lab, macros=good))
        bad = box.add(
            sb.make_rule(f"{prefix} macro arity", {"query": f"index=e2e `{prefix}_ps(1)`"})
        )
        box.commit()
        arity = box.run("validate", "query", "--platform", "splunk")
        lc.expect(
            "splunk_macro_arity" in _codes(arity) and arity.exit_code == 1,
            "macros offline: a call with another argument count is splunk_macro_arity",
            codes=sorted(_codes(arity)),
        )
        box.remove(bad)


def step_macro_unknown(lc: Any) -> None:
    """A call that resolves nowhere is `splunk_macro_unknown` (docs/usage/concepts/platforms.md:
    a warning without a tenant snapshot) once the workspace defines a macro."""
    exports = lc.session.exports
    good = _macro(f"{lc.prefix}_ps", "EventCode=4688")
    with sb.sandbox(lc, sb.platform_toml(sb.tenant_block(exports, "lab"), macros=good)) as box:
        box.add(
            sb.make_rule(f"{lc.prefix} macro none", {"query": f"index=e2e `{lc.prefix}_nodef`"})
        )
        box.commit()
        for args in (
            ("validate", "query", "--platform", "splunk"),
            ("validate", "--queries", "warn"),
        ):
            checked = box.run(*args)
            lc.expect(
                "splunk_macro_unknown" in _codes(checked),
                f"macro unknown: `{' '.join(args)}` reports splunk_macro_unknown",
                codes=sorted(_codes(checked)),
            )


def step_macros_live(lc: Any) -> None:
    """Macros defined on the tenant by a Splunk admin: the live parser rejects a call the tenant
    cannot find (the message names the macro) and accepts it once defined (with and without
    arguments), a rule using it deploys as written, is in sync, and `query --rule` runs through
    the tenant's expansion; removing the macro breaks the search and nothing else."""
    env = _env(lc)
    name = f"{lc.prefix}_ps"
    named = f"{lc.prefix}_user"
    with sb.sandbox(lc, toml(lc)) as box:
        rules = [
            box.add(sb.make_rule(f"{lc.prefix} macro live", {"query": f"index=e2e `{name}`"})),
            box.add(
                sb.make_rule(f"{lc.prefix} macro args", {"query": f"index=e2e `{named}(alice)`"})
            ),
        ]
        box.commit()
        splunk.delete_macro(env, name)
        splunk.delete_macro(env, f"{named}(1)")
        try:
            missing = box.run("validate", "query", "--live", "--platform", "splunk")
            lc.expect(
                missing.exit_code == 1 and missing.get("failure", "code") == "query_rejected",
                "macros live: a macro the tenant lacks is rejected (query_rejected)",
                exit_code=missing.exit_code,
                failure=missing.get("failure"),
            )
            text = str(missing.get("rejected"))
            lc.expect(
                name in text and "macro" in text.lower(),
                "macros live: the rejection names the macro",
                rejected=text[:300],
            )
            splunk.create_macro(env, name, "EventCode=4688 NewProcessName=powershell.exe")
            splunk.create_macro(env, f"{named}(1)", "EventCode=4688 SubjectUserName=$u$", args="u")
            accepted = box.run("validate", "query", "--live", "--platform", "splunk")
            lc.expect(
                accepted.exit_code == 0 and accepted.get("queries_validated") == 2,
                "macros live: both rules are accepted once the macros exist",
                exit_code=accepted.exit_code,
                rejected=str(accepted.get("rejected"))[:300],
            )
            deployed = box.deploy("--all")
            lc.expect(
                deployed.exit_code == 0, "macros live: deploy exits 0", message=_quiet(deployed)
            )
            for rule in rules:
                held = splunk.saved(env, rule.name)
                lc.expect(
                    held is not None and held["query"] == rule.block["query"],
                    f"macros live: {rule.name} holds its call as written",
                )
            lc.expect(box.drift().exit_code == 0, "macros live: in sync")
            for rule, want in ((rules[0], 3 + 3 + 3 + 3), (rules[1], 2 + 2 + 2 + 2)):
                ran = box.run(
                    "query",
                    "--platform",
                    "splunk",
                    "--tenant",
                    "lab",
                    "--rule",
                    rule.uuid,
                    "--since",
                    "7d",
                )
                got = ran.get("results", 0, "row_count")
                truth = splunk.search(
                    env, rule.block["query"].split("`")[0] + _expanded(rule, name, named), "-7d"
                )
                lc.expect(
                    ran.exit_code == 0 and got == len(truth) and got >= 2,
                    f"macros live: `query --rule` of {rule.name} returns what the expansion does",
                    rows=got,
                    expected=len(truth),
                    exit_code=ran.exit_code,
                    want=want,
                )
            # an eval macro
            splunk.delete_macro(env, name)
            gone = box.run(
                "query", "--platform", "splunk", "--tenant", "lab", "--rule", rules[0].uuid
            )
            lc.expect(
                gone.exit_code == 1 and name in str(gone.get("results", 0, "detail")),
                "macros live: a removed macro fails the search, naming it",
                detail=str(gone.get("results", 0, "detail"))[:200],
            )
            lc.expect(box.drift().exit_code == 0, "macros live: the saved search is still in sync")
            rejected = box.run("validate", "query", "--live", "--platform", "splunk")
            lc.expect(rejected.exit_code == 1, "macros live: and the live check rejects it again")
        finally:
            splunk.delete_macro(env, name)
            splunk.delete_macro(env, f"{named}(1)")


def _expanded(rule: sb.Rule, name: str, named: str) -> str:
    """The search a rule's macro call stands for, written out (the ground truth of a count)."""
    text = rule.block["query"]
    if f"`{name}`" in text:
        return " EventCode=4688 NewProcessName=powershell.exe"
    return " EventCode=4688 SubjectUserName=alice"


def step_backtest_macro(lc: Any) -> None:
    """`opentide backtest` of a rule whose query calls a tenant macro expands it through the
    tenant's parser and counts alerts as for the same rule written out."""
    env = _env(lc)
    name = f"{lc.prefix}_ps"
    from targets._splunk_live import consecutive

    days = consecutive(seed_days(lc))
    if not days:
        lc.expect(False, "backtest macro: the index holds the seed's whole days")
        return
    # hourly: a macro makes the replay run by run (one query a run), 24 of them a day
    sched = {"schedule": {"cron": "0 * * * *"}, "timerange": {"lookback": "1h"}}
    with sb.sandbox(lc, toml(lc)) as box:
        with_macro = box.add(
            sb.make_rule(
                f"{lc.prefix} bt macro", {"query": f"index=e2e `{name}`", "scheduling": sched}
            )
        )
        plain = box.add(
            sb.make_rule(
                f"{lc.prefix} bt plain",
                {
                    "query": "index=e2e EventCode=4688 NewProcessName=powershell.exe",
                    "scheduling": sched,
                },
            )
        )
        box.commit()
        splunk.delete_macro(env, name)
        splunk.create_macro(env, name, "EventCode=4688 NewProcessName=powershell.exe")
        try:
            counts = {}
            for rule in (plain, with_macro):
                ran = box.run(
                    "backtest",
                    "--uuid",
                    rule.uuid,
                    "--platform",
                    "splunk",
                    "--from",
                    days[0],
                    "--to",
                    _next(days[-1]),
                    "--no-base",
                )
                result = ran.get("results", 0) or {}
                counts[rule.name] = result.get("alerts")
                lc.expect(
                    result.get("status") not in ("unreachable", "unsupported", "incomplete"),
                    f"backtest macro: {rule.name} could be measured",
                    status=result.get("status"),
                    cause=result.get("cause"),
                )
            lc.expect(
                counts[with_macro.name] == counts[plain.name] and counts[plain.name],
                "backtest macro: the macro's alerts are the written out rule's",
                counts=counts,
            )
        finally:
            splunk.delete_macro(env, name)


def _next(day: str) -> str:
    """The date after *day* (``YYYY-MM-DD``)."""
    import datetime

    return (datetime.date.fromisoformat(day) + datetime.timedelta(days=1)).isoformat()


def seed_days(lc: Any) -> list[str]:
    """The whole UTC days before today (newest first) that hold exactly the seed's six backfilled
    events (all in the hour 10), found by a search of the index itself, never by a clock: today
    holds the "recent" events instead and a backtest of it is incomplete."""
    import datetime

    env = _env(lc)
    index = env.get("E2E_SPLUNK_INDEX", "e2e")
    rows = splunk.search(
        env,
        f'index={index} | eval d=strftime(_time,"%F") | eval h=strftime(_time,"%H")'
        " | stats count by d h",
        "-30d",
    )
    today = datetime.datetime.now(datetime.UTC).date().isoformat()
    per_day: dict[str, dict[str, int]] = {}
    for row in rows:
        per_day.setdefault(row["d"], {})[row["h"]] = int(row["count"])
    return sorted(
        (d for d, hours in per_day.items() if d < today and hours == {"10": 6}), reverse=True
    )
