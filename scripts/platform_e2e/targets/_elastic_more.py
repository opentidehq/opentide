"""More Elastic steps: what a rule does when its type or fields change, a Kibana that goes away,
the TLS settings, what needs a trial licence, and the final removal of the run's rules.

Same conventions as ``_elastic_steps``: every step reads the tenant through ``vendor/elastic.py``
and leaves nothing the cleanup cannot find.
"""

from __future__ import annotations

import contextlib
import copy
import dataclasses
import subprocess
import time
from collections.abc import Mapping
from pathlib import Path
from typing import Any

from vendor import elastic

from targets import _elastic_cases as cases
from targets import _elastic_steps as steps
from targets._elastic_steps import (
    Placed,
    _Rule,
    drifted_paths,
    env_of,
    planned_payloads,
    sandbox,
    state,
    tenant_toml,
)

#: The capabilities of the targets that run the TLS and trial steps.
TLS = "elastic_tls"
TRIAL = "elastic_trial"
BASIC = "elastic_basic"
RESTART = "elastic_restart"


def _fresh(run: Any, case: cases.Case, index: int, label: str, *, version: int = 1) -> Placed:
    """A rule of *case* that is none of the run's tracked cases (its own uuid and name)."""
    return Placed(
        case,
        run.session.new_uuid(run.prefix, index),
        f"{run.prefix} {label}",
        version=version,
    )


def _forget(run: Any, *items: Placed) -> None:
    """Delete the rules in Kibana and leave the workspace without their files."""
    for item in items:
        elastic.delete_rule(env_of(run), item.uuid)
        run.workspace.remove_rule(_Rule(item.uuid))
    run.workspace.commit("e2e: forget the rules of a step")


# --------------------------------------------------------------------------------------------
# A rule that changes its type, or drops fields
# --------------------------------------------------------------------------------------------


def type_change(run: Any) -> None:
    """A rule whose block changes from ``query`` to ``eql`` keeps its ``rule_id`` and becomes a
    new Kibana rule (Kibana cannot change a rule's type: opentide deletes and creates it); a
    change of the query's language is an update in place."""
    env = env_of(run)
    base = cases.CASES[0]
    item = _fresh(run, base, 60, "type change")
    run.workspace.write_rule(_Rule(item.uuid), item.render())
    run.workspace.commit("e2e: a query rule")
    first = run.deploy()
    run.require(first.exit_code == 0, "the query rule deploys", exit_code=first.exit_code)
    try:
        held = elastic.get_rule(env, item.uuid)
        run.require(held is not None, "Kibana holds the query rule")
        assert held is not None
        run.expect(held["type"] == "query", "held as a query rule")
        before = held["vendor_id"]

        # Same type, another language: updated in place, the Kibana id stays.
        lucene = dataclasses.replace(item, case=cases.CASES[1], version=2)
        run.workspace.write_rule(_Rule(item.uuid), lucene.render())
        run.workspace.commit("e2e: the rule's language changes")
        dry = run.deploy("--dry-run")
        plan = planned_payloads(dry).get(item.uuid, {})
        run.expect(
            plan.get("language") == "lucene", "the plan says lucene", plan=plan.get("language")
        )
        second = run.deploy()
        row = run.results_by_uuid(second).get(item.uuid, {})
        run.expect(row.get("action") == "update", "a language change is an update", row=row)
        held = elastic.get_rule(env, item.uuid)
        assert held is not None
        run.expect(held["raw"].get("language") == "lucene", "Kibana holds lucene")
        run.expect(held["vendor_id"] == before, "the Kibana id is the same")
        run.expect_in_sync(run.drift(), "after the language change")

        # Another type: deleted and created again, a new Kibana id under the same rule_id.
        eql = dataclasses.replace(item, case=cases.CASES[2], version=3)
        run.workspace.write_rule(_Rule(item.uuid), eql.render())
        run.workspace.commit("e2e: the rule becomes an EQL rule")
        dry = run.deploy("--dry-run")
        plan = planned_payloads(dry).get(item.uuid, {})
        run.expect(plan.get("type") == "eql", "the plan says eql", plan=plan.get("type"))
        third = run.deploy()
        row = run.results_by_uuid(third).get(item.uuid, {})
        run.expect(
            third.exit_code == 0 and row.get("status") == "deployed",
            "a type change deploys",
            row=row,
            exit_code=third.exit_code,
        )
        run.expect(
            row.get("action") == "update", "and reads as an update", action=row.get("action")
        )
        held = elastic.get_rule(env, item.uuid)
        run.require(held is not None, "Kibana holds the rule after the type change")
        assert held is not None
        run.expect(held["type"] == "eql", "held as an EQL rule", held=held["type"])
        run.expect(held["raw"].get("rule_id") == item.uuid, "under the same rule_id")
        run.expect(held["vendor_id"] != before, "with a new Kibana id")
        run.expect(
            len(elastic.list_rules(env, item.name)) == 1,
            "exactly one rule of that name",
        )
        run.expect_in_sync(run.drift(), "after the type change")
        fourth = run.deploy()
        run.expect(
            run.results_by_uuid(fourth).get(item.uuid, {}).get("action") == "unchanged",
            "a redeploy changes nothing",
        )
        # Back to a query rule through a threshold (a different type again).
        threshold = dataclasses.replace(item, case=_case(cases.CASES, "threshold"), version=4)
        run.workspace.write_rule(_Rule(item.uuid), threshold.render())
        run.workspace.commit("e2e: the rule becomes a threshold rule")
        fifth = run.deploy()
        held = elastic.get_rule(env, item.uuid)
        run.expect(
            fifth.exit_code == 0 and held is not None and held["type"] == "threshold",
            "a second type change deploys",
            exit_code=fifth.exit_code,
        )
        run.expect_in_sync(run.drift(), "after the second type change")
    finally:
        _forget(run, item)


def _case(group: Any, key: str) -> cases.Case:
    return next(case for case in group if case.key == key)


def update_semantics(run: Any) -> None:
    """An update that leaves a field out removes it from Kibana, except what a block without
    that table leaves to Kibana: ``actions`` and ``exceptions`` are the block's when it has the
    table, Kibana's when it has not."""
    env, st = env_of(run), state(run)
    sink = cases.kitchen_sink(
        exception_list=st.exception_list, connector_id=st.connector_id, suppression=False
    )
    item = _fresh(run, sink, 61, "update semantics")
    run.workspace.write_rule(_Rule(item.uuid), item.render())
    run.workspace.commit("e2e: the kitchen sink again")
    first = run.deploy()
    run.require(first.exit_code == 0, "deploy exits 0", exit_code=first.exit_code)
    try:
        held = elastic.get_rule(env, item.uuid)
        assert held is not None
        raw = held["raw"]
        run.expect(bool(raw.get("actions")), "the rule holds its action")
        run.expect(bool(raw.get("exceptions_list")), "the rule holds its exception list")

        # 1. The same rule without the actions and exceptions tables: Kibana keeps both.
        block = copy.deepcopy(dict(sink.block))
        for key in ("actions", "exceptions", "filters", "highlighted_fields", "false_positives"):
            block.pop(key, None)
        block["tags"] = ["Windows"]
        lean = dataclasses.replace(item, case=dataclasses.replace(sink, block=block), version=2)
        run.workspace.write_rule(_Rule(item.uuid), lean.render())
        run.workspace.commit("e2e: fewer fields, no actions table")
        second = run.deploy()
        row = run.results_by_uuid(second).get(item.uuid, {})
        run.expect(row.get("action") == "update", "the update is sent", row=row)
        after = (elastic.get_rule(env, item.uuid) or {}).get("raw", {})
        run.expect(not after.get("filters"), "the filters are gone", filters=after.get("filters"))
        run.expect(
            not after.get("investigation_fields"),
            "the highlighted fields are gone",
            fields=after.get("investigation_fields"),
        )
        run.expect(
            not after.get("false_positives"),
            "the false positives are gone",
            value=after.get("false_positives"),
        )
        run.expect(
            "e2e-kitchen-sink" not in (after.get("tags") or []),
            "the removed tag is gone",
            tags=after.get("tags"),
        )
        run.expect(
            bool(after.get("actions")),
            "the action a person manages in Kibana stays (no actions table)",
            actions=after.get("actions"),
        )
        run.expect(
            bool(after.get("exceptions_list")),
            "so does the exception list (no exceptions table)",
            exceptions=after.get("exceptions_list"),
        )
        run.expect_in_sync(run.drift(), "after dropping fields, tables left out")

        # 2. With the tables present and empty of the notify and list: Kibana's are removed.
        block["actions"] = {"timeline": dict(sink.block["actions"]["timeline"])}
        block["exceptions"] = {"lists": []}
        empty = dataclasses.replace(item, case=dataclasses.replace(sink, block=block), version=3)
        run.workspace.write_rule(_Rule(item.uuid), empty.render())
        run.workspace.commit("e2e: the actions and exceptions tables name nothing")
        third = run.deploy()
        row = run.results_by_uuid(third).get(item.uuid, {})
        run.expect(
            third.exit_code == 0 and row.get("action") == "update",
            "the update is sent",
            row=row,
            exit_code=third.exit_code,
        )
        after = (elastic.get_rule(env, item.uuid) or {}).get("raw", {})
        run.expect(not after.get("actions"), "the action is removed", actions=after.get("actions"))
        run.expect(
            not after.get("exceptions_list"),
            "the exception list is removed",
            exceptions=after.get("exceptions_list"),
        )
        run.expect_in_sync(run.drift(), "after the tables name nothing")

        # 3. A person adds an action in Kibana: a block with the table reports it as drift.
        elastic.patch_rule(
            env,
            item.uuid,
            {
                "actions": [
                    {
                        "id": st.connector_id,
                        "action_type_id": ".server-log",
                        "group": "default",
                        "params": {"level": "info", "message": "added by hand"},
                        "frequency": {
                            "summary": False,
                            "notifyWhen": "onActiveAlert",
                            "throttle": None,
                        },
                    }
                ]
            },
            None,
        )
        drift = run.drift()
        run.expect(drift.exit_code == 1, "drift sees the added action", exit_code=drift.exit_code)
        paths = drifted_paths(drift, item.uuid)
        run.expect(any(p.startswith("actions") for p in paths), "and names actions", paths=paths)
        run.expect(
            run.deploy().exit_code == 0
            and not (elastic.get_rule(env, item.uuid) or {}).get("raw", {}).get("actions"),
            "a deploy removes it",
        )
        run.expect_in_sync(run.drift(), "after the deploy removed the action")
    finally:
        _forget(run, item)


# --------------------------------------------------------------------------------------------
# Kibana goes away between a deploy and the next command
# --------------------------------------------------------------------------------------------


def _docker(*args: str, timeout: float = 120) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["docker", *args], capture_output=True, text=True, timeout=timeout, check=False
    )


def kibana_restart(run: Any) -> None:
    """Kibana stopped between a deploy and a drift: the commands that need it fail with a clean
    error and say nothing false about the rules (no ``missing`` and no ``drifted``); once it is
    back the same commands work and nothing was lost."""
    env = env_of(run)
    name = env["E2E_ELASTIC_KIBANA_CONTAINER"]
    base = cases.CASES[0]
    item = _fresh(run, base, 62, "kibana restart")
    run.workspace.write_rule(_Rule(item.uuid), item.render())
    run.workspace.commit("e2e: a rule before Kibana stops")
    first = run.deploy()
    run.require(first.exit_code == 0, "deploy exits 0", exit_code=first.exit_code)
    stopped = _docker("stop", "--time", "30", name)
    try:
        run.require(stopped.returncode == 0, "Kibana stops", stderr=stopped.stderr[:200])
        drift = run.drift()
        summary = drift.get("summary", default={}) or {}
        run.expect(drift.exit_code != 0, "drift does not pass while Kibana is down")
        run.expect(
            not summary.get("missing") and not summary.get("drifted"),
            "and calls nothing missing or drifted",
            summary=summary,
            message=drift.get("message"),
        )
        run.expect(
            bool(summary.get("not_reached") or summary.get("unreadable")),
            "the rule is reported as not reached",
            summary=summary,
        )
        deploy = run.deploy()
        row = run.results_by_uuid(deploy).get(item.uuid, {})
        run.expect(deploy.exit_code == 1, "deploy exits 1", exit_code=deploy.exit_code)
        run.expect(
            row.get("status") in ("not_attempted", "failed"),
            "the rule is not deployed",
            row=row,
        )
        failure = (deploy.get("failure") or {}).get("message") or deploy.get("message")
        run.expect(
            bool(failure) and "panic" not in str(failure).lower(), "with a message", message=failure
        )
        query = run.run(
            "query", "--platform", "elastic", "--tenant", "lab", "FROM e2e-fixed | LIMIT 1"
        )
        run.expect(query.exit_code == 0, "ES|QL still answers (Elasticsearch is up)")
        live = run.run("validate", "query", "--live", "--platform", "elastic")
        run.expect(live.exit_code != 0, "a live check needs Kibana's preview and fails")
        run.note(
            while_down={"drift": [drift.exit_code, summary], "deploy": [deploy.exit_code, failure]}
        )

        started = _docker("start", name)
        run.require(started.returncode == 0, "Kibana starts", stderr=started.stderr[:200])
        # Kibana answers 503 while it starts: the same commands fail the same clean way.
        time.sleep(5)
        early = run.drift()
        early_summary = early.get("summary", default={}) or {}
        run.expect(
            not early_summary.get("missing") and not early_summary.get("drifted"),
            "while Kibana starts drift still says nothing false",
            summary=early_summary,
            exit_code=early.exit_code,
        )
        run.note(while_starting={"drift": [early.exit_code, early_summary]})
    finally:
        _docker("start", name)
    run.require(elastic.wait_kibana(env, 300), "Kibana is available again")
    time.sleep(5)
    try:
        run.expect_in_sync(run.drift(), "after Kibana is back")
        again = run.deploy()
        run.expect(
            run.results_by_uuid(again).get(item.uuid, {}).get("action") == "unchanged",
            "a redeploy changes nothing",
        )
        held = elastic.get_rule(env, item.uuid)
        run.expect(held is not None and held["enabled"], "the rule is still there and enabled")
        # And a new rule deploys.
        fresh = _fresh(run, cases.CASES[1], 63, "after the restart")
        run.workspace.write_rule(_Rule(fresh.uuid), fresh.render())
        run.workspace.commit("e2e: a rule after Kibana is back")
        later = run.deploy()
        run.expect(
            run.results_by_uuid(later).get(fresh.uuid, {}).get("action") == "create",
            "a new rule is created",
        )
        _forget(run, fresh)
    finally:
        _forget(run, item)


# --------------------------------------------------------------------------------------------
# TLS: ssl = false, ssl = true with the CA, ssl = true without it
# --------------------------------------------------------------------------------------------

CA_VARIABLES = ("SSL_CERT_FILE", "REQUESTS_CA_BUNDLE", "CURL_CA_BUNDLE")


def tls(run: Any) -> None:
    """Over HTTPS with a certificate of a CA made for the run: ``ssl = false`` works with no CA at
    all; ``ssl = true`` works with the CA named by each of the three variables opentide reads;
    ``ssl = true`` without it, or with a bundle that is not there or holds no certificate, fails
    before a request is sent and writes nothing."""
    env = env_of(run)
    ca = env.get("E2E_ELASTIC_CA", "")
    run.require(bool(ca) and Path(ca).is_file(), "the run has a CA file", ca=ca)
    base = cases.CASES[0]
    item = _fresh(run, base, 64, "tls")
    out: dict[str, Any] = {}

    def attempt(label: str, ssl: str, ca_env: Mapping[str, str], *, works: bool) -> None:
        box_env = dict(ca_env)
        with sandbox(run, tenant_toml(env, ssl=ssl), box_env, drop=CA_VARIABLES) as box:
            # `drop` removes the session's own CA variables first; ca_env is what is then set.
            box.opentide.env.update(box_env)
            box.write_rule(item)
            box.commit("a rule")
            ask = box.cmd(
                "query", "--platform", "elastic", "--tenant", "lab", "FROM e2e-fixed | LIMIT 1"
            )
            deploy = box.deploy("--all")
            drift = box.drift()
            row = (deploy.get("results", default=[{}]) or [{}])[0]
            held = elastic.get_rule(env, item.uuid)
            out[label] = {
                "query": [ask.exit_code, ask.get("message")],
                "deploy": [
                    deploy.exit_code,
                    (deploy.get("failure") or {}).get("code"),
                    deploy.get("message"),
                ],
                "row": row.get("status"),
                "drift": [drift.exit_code, drift.get("message")],
            }
            if works:
                run.expect(ask.exit_code == 0, f"{label}: query answers", out=out[label]["query"])
                run.expect(
                    deploy.exit_code == 0 and held is not None,
                    f"{label}: deploy writes the rule",
                    out=out[label]["deploy"],
                )
                run.expect(
                    drift.exit_code == 0, f"{label}: drift is in sync", out=out[label]["drift"]
                )
            else:
                run.expect(ask.exit_code != 0, f"{label}: query fails", out=out[label]["query"])
                run.expect(
                    deploy.exit_code == 1, f"{label}: deploy exits 1", out=out[label]["deploy"]
                )
                run.expect(held is None, f"{label}: nothing is written")
                run.expect(
                    row.get("status") == "not_attempted",
                    f"{label}: the rule is not attempted",
                    row=row,
                )
                run.expect(
                    drift.exit_code != 0 and not (drift.get("summary") or {}).get("missing"),
                    f"{label}: drift cannot read, and says nothing false",
                    out=out[label]["drift"],
                )
                text = " ".join(
                    str(part)
                    for part in (
                        deploy.get("message"),
                        (deploy.get("failure") or {}).get("message"),
                        ask.get("message"),
                    )
                ).lower()
                run.expect(
                    any(word in text for word in ("certificate", "tls", "ca bundle", "bundle")),
                    f"{label}: the error names the certificate",
                    text=text[:300],
                )
            if held is not None:
                elastic.delete_rule(env, item.uuid)

    try:
        attempt("ssl_false_no_ca", "false", {}, works=True)
        attempt("ssl_false_with_ca", "false", {"REQUESTS_CA_BUNDLE": ca}, works=True)
        for variable in CA_VARIABLES:
            attempt(f"ssl_true_{variable}", "true", {variable: ca}, works=True)
        attempt("ssl_true_no_ca", "true", {}, works=False)
        missing = str(Path(ca).with_name("not-there.crt"))
        attempt("ssl_true_missing_bundle", "true", {"SSL_CERT_FILE": missing}, works=False)
        empty = Path(ca).with_name("empty.crt")
        empty.write_text("not a certificate\n", encoding="utf-8")
        try:
            attempt("ssl_true_empty_bundle", "true", {"SSL_CERT_FILE": str(empty)}, works=False)
        finally:
            empty.unlink(missing_ok=True)
        # The deploy with the CA: the shared lifecycle already ran every step with ssl = true.
        run.expect(
            env.get("E2E_ELASTIC_SSL") == "true",
            "the lifecycle's own tenant verifies the certificate (ssl = true)",
        )
    finally:
        elastic.delete_rule(env, item.uuid)
        run.note(tls=out)


# --------------------------------------------------------------------------------------------
# Machine learning: refused on Basic, deployed on a trial
# --------------------------------------------------------------------------------------------


def ml_refused(run: Any) -> None:
    """On a Basic licence a machine learning rule is refused by Kibana (HTTP 403, the licence):
    deploy exits 1 with the status, and nothing of that rule is written."""
    env = env_of(run)
    ok = _fresh(run, cases.CASES[0], 65, "beside the ml rule")
    ml = _fresh(run, cases.MACHINE_LEARNING, 66, "ml rule")
    run.workspace.write_rule(_Rule(ml.uuid), ml.render())
    run.workspace.write_rule(_Rule(ok.uuid), ok.render())
    run.workspace.commit("e2e: a machine learning rule on a Basic licence")
    try:
        dry = run.deploy("--dry-run")
        run.expect(dry.exit_code == 0, "the dry run plans it (no tenant is asked)")
        deploy = run.deploy()
        rows = run.results_by_uuid(deploy)
        run.expect(deploy.exit_code == 1, "deploy exits 1", exit_code=deploy.exit_code)
        ml_row, ok_row = rows.get(ml.uuid, {}), rows.get(ok.uuid, {})
        # Whether the refusal stops the tenant depends on the rule's place in the batch: a
        # refusal of the first write is read as the credential's (nothing was taken, the rest
        # are not attempted); a later one fails that rule only.
        run.expect(
            ml_row.get("status") in ("failed", "not_attempted"),
            "the machine learning rule is not deployed",
            row=ml_row,
        )
        error = " ".join(
            str(part)
            for part in (
                ml_row.get("error"),
                (deploy.get("failure") or {}).get("message"),
                deploy.get("message"),
            )
        )
        run.expect(
            "403" in error and "licen" in error.lower(),
            "with Kibana's status and the licence as the reason",
            error=error,
        )
        run.expect(
            (ok_row.get("status") == "deployed") == (elastic.get_rule(env, ok.uuid) is not None),
            "the rule beside it is as its row says",
            row=ok_row,
        )
        run.expect(
            ml_row.get("status") == "failed" or ok_row.get("status") == "not_attempted",
            "a refusal that stops the tenant leaves the rest not attempted",
            rows=[ml_row.get("status"), ok_row.get("status")],
        )
        run.expect(elastic.get_rule(env, ml.uuid) is None, "nothing of the ML rule exists")
        run.note(ml_error=error)
    finally:
        _forget(run, ml, ok)


def machine_learning(run: Any) -> None:
    """On a trial licence a machine learning rule (an anomaly detection job of the run's) is
    created as such, held as planned (the job and the threshold), in sync with the repository,
    unchanged on a redeploy, and a tampered threshold is named by drift and restored."""
    env = env_of(run)
    steps.make_ml_job(run)
    item = _fresh(run, cases.MACHINE_LEARNING, 68, "machine learning")
    run.workspace.write_rule(_Rule(item.uuid), item.render())
    run.workspace.commit("e2e: a machine learning rule")
    try:
        dry = run.deploy("--dry-run")
        plan = planned_payloads(dry).get(item.uuid, {})
        run.expect(plan.get("type") == "machine_learning", "the plan says machine_learning")
        deploy = run.deploy()
        run.require(deploy.exit_code == 0, "deploy exits 0", exit_code=deploy.exit_code)
        held = elastic.get_rule(env, item.uuid)
        run.require(held is not None, "Kibana holds the rule")
        assert held is not None
        raw = held["raw"]
        run.expect(held["type"] == "machine_learning", "held as a machine learning rule")
        job = raw.get("machine_learning_job_id")
        run.expect(job in ([cases.ML_JOB], cases.ML_JOB), "with the job", job=job)
        run.expect(
            raw.get("anomaly_threshold") == plan.get("anomaly_threshold"),
            "with the planned threshold",
            held=raw.get("anomaly_threshold"),
        )
        rest = {k: v for k, v in plan.items() if k != "machine_learning_job_id"}
        run.expect(
            not cases.differences(rest, raw),
            "held as planned, the job id apart",
            diff=cases.differences(rest, raw),
        )
        run.note(kibana_job_id=job, planned_job_id=plan.get("machine_learning_job_id"))
        # Kibana answers the job as a list: a clean deploy must still be in sync.
        run.expect_in_sync(run.drift(), "with the machine learning rule")
        again = run.deploy()
        run.expect(
            run.results_by_uuid(again).get(item.uuid, {}).get("action") == "unchanged",
            "a redeploy changes nothing",
        )
        # Kibana 8.19 ignores a type's own field (here the threshold) in a PATCH that does not
        # name the rule's `type`, and still answers 200: send it, and check the change took.
        elastic.patch_rule(
            env, item.uuid, {"type": "machine_learning", "anomaly_threshold": 99}, None
        )
        tampered = (elastic.get_rule(env, item.uuid) or {}).get("raw", {})
        run.require(
            tampered.get("anomaly_threshold") == 99,
            "Kibana took the tampered threshold",
            held=tampered.get("anomaly_threshold"),
        )
        drift = run.drift()
        run.expect(drift.exit_code == 1, "drift sees the threshold", exit_code=drift.exit_code)
        paths = drifted_paths(drift, item.uuid)
        run.expect("anomaly_threshold" in paths, "and names it", paths=paths)
        run.run("drift", "fix", "--platform", "elastic", "--to", "tenant", "--yes")
        run.expect_in_sync(run.drift(), "after drift fix")
    finally:
        _forget(run, item)


def suppression_applied(run: Any) -> None:
    """Alert suppression needs a licence beyond Basic to act: with a trial licence a rule that
    groups by ``host.name`` over the seeded powershell events (three events, two hosts a day)
    raises two alerts a day where the same rule without suppression raises three."""
    env, st = env_of(run), state(run)
    days = st.days
    run.require(len(days) == 3, "the fixed events cover three days", days=days)
    plain = st.placed.get("kql")
    run.require(plain is not None, "rule_types deployed the kql rule")
    assert plain is not None
    block = copy.deepcopy(dict(plain.case.block))
    block["suppression"] = {
        "group_by": ["host.name"],
        "duration": "1h",
        "missing_fields_strategy": "suppress",
    }
    case = dataclasses.replace(plain.case, key="suppressed", block=block, per_day=2)
    item = _fresh(run, case, 67, "suppressed")
    run.workspace.write_rule(_Rule(item.uuid), item.render())
    run.workspace.commit("e2e: a suppressed rule")
    try:
        deploy = run.deploy()
        run.require(deploy.exit_code == 0, "deploy exits 0", exit_code=deploy.exit_code)
        held = elastic.get_rule(env, item.uuid)
        assert held is not None
        run.expect(
            held["raw"].get("alert_suppression", {}).get("group_by") == ["host.name"],
            "Kibana holds the suppression",
            held=held["raw"].get("alert_suppression"),
        )
        run.expect_in_sync(run.drift(), "with the suppressed rule")
        command = run.run(
            "backtest",
            "--platform",
            "elastic",
            "--no-base",
            "--from",
            days[0],
            "--to",
            steps.day_after(days[-1]),
            "--uuid",
            item.uuid,
            "--uuid",
            plain.uuid,
        )
        results = {r["rule"]["uuid"]: r for r in command.get("results", default=[]) or []}
        got = results.get(item.uuid, {})
        control = results.get(plain.uuid, {})
        run.expect(
            control.get("daily") == [3, 3, 3],
            "without suppression: three alerts a day",
            daily=control.get("daily"),
        )
        run.expect(
            got.get("daily") == [2, 2, 2],
            "with suppression by host: two alerts a day",
            daily=got.get("daily"),
            status=got.get("status"),
        )
    finally:
        _forget(run, item)


# --------------------------------------------------------------------------------------------
# The end: remove what the run deployed
# --------------------------------------------------------------------------------------------


def cases_removed(run: Any) -> None:
    """A rule whose status is ``REMOVED`` is deleted from Kibana by a RELEASE deploy, every one
    of the run's cases: Kibana holds none afterwards and drift is in sync with nothing deployed."""
    env, st = env_of(run), state(run)
    items = list(st.placed.values())
    run.require(bool(items), "the run placed cases")
    for item in items:
        run.workspace.write_rule(
            _Rule(item.uuid), dataclasses.replace(item, status="REMOVED").render()
        )
    run.workspace.commit("e2e: every case removed")
    deploy = run.deploy()
    run.expect(deploy.exit_code == 0, "deploy exits 0", exit_code=deploy.exit_code)
    rows = run.results_by_uuid(deploy)
    for item in items:
        row = rows.get(item.uuid, {})
        run.expect(
            row.get("status") == "deployed" and row.get("action") == "delete",
            f"{item.case.key}: deleted",
            row=row,
        )
        run.expect(
            elastic.get_rule(env, item.uuid) is None, f"{item.case.key}: Kibana holds no rule"
        )
    left = [r for r in elastic.list_rules(env, run.prefix) if r["name"].startswith(run.prefix)]
    run.expect(
        not [r for r in left if r["name"] in {i.name for i in items}],
        "no rule of the cases is left",
        left=[r["name"] for r in left],
    )
    for item in items:
        run.workspace.remove_rule(_Rule(item.uuid))
    run.workspace.commit("e2e: forget the removed cases")
    st.placed.clear()


def fixtures_removed(run: Any) -> None:
    """The exception list, connector and data view of the run are removed with the API that made
    them, so a run leaves the space as it found it (``cleanup`` does the same after a crash)."""
    remove_fixtures(run.session.exports, run.prefix)
    env = env_of(run)
    _, listed = elastic.kibana(env, "GET", "/api/exception_lists/_find?per_page=100", ok=(404,))
    names = [x.get("name", "") for x in (listed or {}).get("data", [])]
    run.expect(
        not [n for n in names if n.startswith(run.prefix)],
        "no exception list of the run is left",
        names=names,
    )


def remove_fixtures(env: Mapping[str, str], prefix: str) -> None:
    """Delete the exception lists, connectors and data views whose name starts with *prefix* in
    every space of the run."""
    for space in elastic.spaces(env):
        try:
            _, lists = elastic.kibana(
                env, "GET", "/api/exception_lists/_find?per_page=100", space=space, ok=(404,)
            )
            for found in (lists or {}).get("data", []):
                if str(found.get("name", "")).startswith(prefix):
                    elastic.kibana(
                        env,
                        "DELETE",
                        f"/api/exception_lists?list_id={found['list_id']}&namespace_type=single",
                        space=space,
                        ok=(404,),
                    )
            _, connectors = elastic.kibana(env, "GET", "/api/actions/connectors", space=space)
            for found in connectors or []:
                if str(found.get("name", "")).startswith(prefix):
                    elastic.kibana(
                        env,
                        "DELETE",
                        f"/api/actions/connector/{found['id']}",
                        space=space,
                        ok=(404,),
                    )
            _, views = elastic.kibana(env, "GET", "/api/data_views", space=space)
            for found in (views or {}).get("data_view", []):
                if str(found.get("name", "")).startswith(prefix):
                    elastic.kibana(
                        env,
                        "DELETE",
                        f"/api/data_views/data_view/{found['id']}",
                        space=space,
                        ok=(404,),
                    )
        except Exception:
            continue
    with contextlib.suppress(Exception):  # the job exists on a trial only
        elastic.es(env, "DELETE", f"/_ml/anomaly_detectors/{cases.ML_JOB}", ok=(404, 400))
