"""Runtime questions the read-back cannot answer. `push` deploys the variants, `read` says what they did.

    python experiments.py push sp10 ; (wait two minutes) ; python experiments.py read sp10
"""
import json, subprocess, sys, time

import lab

ACTION, HOST = sys.argv[1:3]
RULES = dict(lab.rules())
MAIL = {"to": "x@example.com", "mailserver": "172.18.0.1:2525"}
ON = {"alert_type": "number of events", "alert_comparator": "greater than", "alert_threshold": "0"}
T = {"actions": "soar_ticket", "action.soar_ticket.param.priority": "low"}
M = {"actions": "email", "action.email.to": "x@example.com", "action.email.mailserver": "172.18.0.1:2525", "action.email.inline": "0"}
EACH = {"alert.digest_mode": "0"}
def sup(fields="", **kw): return {"alert.suppress": "1", "alert.suppress.period": "1h", "alert.suppress.fields": fields}
VARIANTS = {
    "X01 subject.alert + useNSSubject, condition": {**ON, **M, "action.email.subject.alert": "S written", "action.email.message.alert": "M written", "action.email.useNSSubject": "1"},
    "X02 subject.alert + useNSSubject, always": {**M, "action.email.subject.alert": "S written", "action.email.message.alert": "M written", "action.email.useNSSubject": "1"},
    "X03 subject only, condition": {**ON, **M, "action.email.subject": "S written", "action.email.message.alert": "M written"},
    "X04 subject only, always": {**M, "action.email.subject": "S written", "action.email.message.alert": "M written"},
    "X05 always, report twins": {**M, "action.email.subject": "S written", "action.email.message.alert": "M written", "action.email.message.report": "M written"},
    "X06 always, tracked": {**M, "alert.track": "1", "action.email.subject": "S written", "action.email.message.alert": "M written"},
    "X07 tokens": {**ON, **T, "action.soar_ticket.param.queue": "[$dest$|$result.dest$|$result.nofield$]", "action.soar_ticket.param.assignee": "[$name$|$trigger_time$|$job.resultCount$|$info_min_time$|$owner$]", "action.soar_ticket.param.labels": "costs $5 and 100$"},
    "X08 each result, throttle *": {**ON, **T, **EACH, **sup("*")},
    "X09 each result, throttle on an absent field": {**ON, **T, **EACH, **sup("nofield")},
    "X10 once, throttle on dest": {**ON, **T, **sup("dest")},
    "X11 each result, more than 5 of 3": {**T, **EACH, "alert_type": "number of events", "alert_comparator": "greater than", "alert_threshold": "5"},
    "X12 rises by 50%": {**T, "alert_type": "number of events", "alert_comparator": "rises by", "alert_threshold": "50%"},
    "X13 throttle, then redeployed": {**ON, **T, **sup()},
    "X14 always, no results": {**T, "search": "index=labdata scenario=none"},
    "X15 late event by index time": {**ON, **T, "search": "index=labdata scenario=late", "dispatch.earliest_time": "-24h@h", "dispatch.index_earliest": "-5m@m", "dispatch.index_latest": "now"},
    "X16 late event by event time": {**ON, **T, "search": "index=labdata scenario=late"},
}


def form_of(name):
    _, form = lab.ref.compile_rule(RULES["17-disabled"], lab.tenant(HOST), lab.CONFIG)
    return {**form, "disabled": "0", "action.opentide.param.rule_id": "x", "alert.expires": "1h", **VARIANTS[name]}


if ACTION == "push":
    for name in VARIANTS:
        _, status, body = lab.push(HOST, name, form_of(name))
        if status > 299:
            print(name, status, lab.errors(body))
    old = {"time": int(time.time()) - 36000, "scenario": "late", "dest": "wks-09", "user": "carol", "process_name": "late.exe"}
    lab.call(HOST, "POST", "/services/receivers/simple?index=labdata&sourcetype=lab%3Aprocess&source=feed&host=wks-09", json.dumps(old).encode())
    lab.feed(HOST)
elif ACTION == "touch":
    name = "X13 throttle, then redeployed"
    print(lab.push(HOST, name, {**form_of(name), "description": f"touched {time.time()}"})[:2])
elif ACTION == "read":
    raw = subprocess.check_output(["docker", "exec", "-u", "root", HOST, "cat", "/tmp/lab/soar_ticket.jsonl"], text=True)
    calls = [json.loads(line) for line in raw.splitlines()]
    mails = [json.loads(line) for line in open("/tmp/sinks.jsonl")]
    for name in VARIANTS:
        runs = lab.spl(HOST, f'index=_internal sourcetype=scheduler savedsearch_name="{name}" | sort _time | table _time status result_count suppressed alert_actions')
        print(f"\n{name}\n  runs", [(r["_time"][11:19], r["status"], r.get("result_count"), "sup=" + r.get("suppressed", "?"), r.get("alert_actions")) for r in runs])
        for c in [c for c in calls if c.get("search_name") == name][:4]:
            print("  action got", c["rows"], "rows", {k: v for k, v in c["configuration"].items() if k in ("queue", "assignee", "labels") and v} if "tokens" in name else (c.get("result") or {}).get("dest"))
        for m in [m for m in mails if m["kind"] == "mail" and (name in m["body"]) and (f"//{HOST}:" in m["body"])][:1]:
            print("  mail", repr(m["subject"]), repr(m["body"].splitlines()[0]))
elif ACTION == "clean":
    for name in VARIANTS:
        print(name, lab.call(HOST, "DELETE", lab.entity(HOST, name))[0])
