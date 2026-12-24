"""What happens to a deployed 2.0 saved search over its life: reset, rename, copies, sharing, roles.

    python lifecycle.py sp10
"""
import copy, json, sys, urllib.parse

import lab

HOST = sys.argv[1]
ref = lab.ref
COMPLETE = dict(lab.rules(["01"]))["01-event-detection"]
UUID = "00000000-0000-4000-8030-0000000000%02d"


def made(number, name, **block):
    rule = copy.deepcopy(COMPLETE)
    rule["metadata"]["uuid"] = UUID % number
    rule["name"] = name
    section = rule["configurations"]["splunk"]
    section.pop("name")
    section["schedule"]["cron"] = "0 3 1 1 *"  # never fires during the run
    for key, value in block.items():
        section.pop(key, None) if value is None else section.__setitem__(key, value)
    return rule


def send(rule):
    name, form = ref.compile_rule(rule, lab.tenant(HOST), lab.CONFIG)
    kind, status, body = lab.push(HOST, name, form)
    assert status < 300, lab.errors(body)
    return name, form, kind


def content(name):
    return lab.call(HOST, "GET", lab.entity(HOST, name))[1]["entry"][0]["content"]


def by_uuid(uuid):
    query = urllib.parse.quote(f"action.opentide.param.rule_id={uuid}", safe="")
    _, body = lab.call(HOST, "GET", f"/servicesNS/-/-/saved/searches?count=0&search={query}")
    return [(e["name"], e["acl"]["app"], e["acl"]["owner"], e["acl"]["sharing"]) for e in body["entry"]]


def say(label, value):
    print(f"* {label}: {value}")


def main():
    # 1. every optional section removed: what is left behind
    name, form, _ = send(made(40, "Reset probe"))
    bare = made(40, "Reset probe - Rule", schedule=None, trigger=None, actions=None, enterprise_security=None)
    name2, form2, kind = send(bare)
    assert name == name2 and kind == "update"
    say("bare block, settings that differ from the request", lab.differences(HOST, name, form2))
    held = content(name)
    left = {k: lab.norm(held.get(k)) for k in form if k not in form2 and lab.norm(held.get(k)) not in ("", None)}
    say("settings of removed actions still stored", f"{len(left)} of {len(form)}; e.g. {dict(list(left.items())[:4])}")
    say("actions enabled after removal", repr(held["actions"]))

    # 2. rename: a create of the new name and a delete of the old, found by UUID
    renamed = made(40, "Reset probe renamed")
    new, _, kind = send(renamed)
    say("after rename, before cleanup", by_uuid(UUID % 40))
    for found, *_ in by_uuid(UUID % 40):
        if found != new:
            say("delete old", lab.call(HOST, "DELETE", lab.entity(HOST, found))[0])
    say("after cleanup", by_uuid(UUID % 40))

    # 3. copies a person makes keep the UUID
    held = content(new)
    keep = {k: lab.norm(v) for k, v in held.items() if k in form}
    lab.call(HOST, "POST", "/services/authentication/users", {"name": "analyst", "password": "LabPass-2030", "roles": "power", "force-change-pass": "0"})
    analyst = "Basic " + lab.base64.b64encode(b"analyst:LabPass-2030").decode()
    status, body = lab.call(HOST, "POST", "/servicesNS/analyst/lab_es/saved/searches", {"name": new + " copy", **keep}, analyst)
    say("copy by analyst", (status, lab.errors(body) if status > 299 else ""))
    say("the lookup now returns", by_uuid(UUID % 40))
    status, body = lab.call(HOST, "POST", "/servicesNS/analyst/lab_es/saved/searches", {"name": new, "search": "| makeresults"}, analyst)
    say("a private search of the same name, by analyst", (status, lab.errors(body) if status > 299 else ""))
    say("GET nobody/<app>/<name> then reads", content(new)["search"][:40])

    # 4. sharing
    acl = lab.entity(HOST, new) + "/acl"
    say("set global", lab.call(HOST, "POST", acl, {"sharing": "global", "owner": "admin", "perms.read": "*"})[0])
    send(renamed)
    say("sharing after another deploy", by_uuid(UUID % 40)[0])
    say("owner nobody", lab.call(HOST, "POST", acl, {"sharing": "global", "owner": "nobody", "perms.read": "*"})[0])
    send(renamed)
    say("owner after another deploy", by_uuid(UUID % 40)[0])

    # 5. a token of a role with only the documented capabilities
    capabilities = ["schedule_search", "edit_search_schedule_priority", "edit_search_schedule_window", "search", "rest_properties_get"]
    lab.call(HOST, "DELETE", "/services/authorization/roles/opentide_deploy")
    status, body = lab.call(HOST, "POST", "/services/authorization/roles", urllib.parse.urlencode(
        [("name", "opentide_deploy"), ("srchIndexesAllowed", "*")] + [("capabilities", c) for c in capabilities]).encode())
    say("role", (status, lab.errors(body) if status > 299 else ""))
    lab.call(HOST, "DELETE", "/services/authentication/users/deployer")
    say("user", lab.call(HOST, "POST", "/services/authentication/users", {"name": "deployer", "password": "LabPass-2030", "roles": "opentide_deploy", "force-change-pass": "0"})[0])
    say("app write", lab.call(HOST, "POST", "/services/apps/local/lab_es/acl", urllib.parse.urlencode(
        {"sharing": "global", "owner": "nobody", "perms.read": "*", "perms.write": "admin,power,opentide_deploy"}).encode())[0])
    lab.call(HOST, "POST", "/services/admin/token-auth/tokens_auth", {"disabled": "false"})
    status, body = lab.call(HOST, "POST", "/services/authorization/tokens", {"name": "deployer", "audience": "lab"})
    token = "Splunk " + body["entry"][0]["content"]["token"] if status < 300 else None
    say("token", status)
    if token:
        rule = made(41, "Deployed by the narrow role")
        name, form = ref.compile_rule(rule, lab.tenant(HOST), lab.CONFIG)
        lab.call(HOST, "DELETE", lab.entity(HOST, name))
        status, body = lab.call(HOST, "POST", lab.collection(HOST), {"name": name, **form}, token)
        say("create", (status, lab.errors(body) if status > 299 else ""))
        if status < 300:
            say("differences", lab.differences(HOST, name, form))
            say("found as", by_uuid(UUID % 41))
            say("update", lab.call(HOST, "POST", lab.entity(HOST, name), form, token)[0])
            say("delete", lab.call(HOST, "DELETE", lab.entity(HOST, name), None, token)[0])
        say("list actions", lab.call(HOST, "GET", "/services/alerts/alert_actions?count=1", None, token)[0])
        say("server info", lab.call(HOST, "GET", "/services/server/info", None, token)[0])
        say("saved/searches/_new", lab.call(HOST, "GET", "/servicesNS/nobody/lab_es/saved/searches/_new", None, token)[0])
        status, body = lab.call(HOST, "POST", lab.entity(HOST, new), {"description": "x"}, token)
        say("update of a search another account made", (status, lab.errors(body) if status > 299 else ""))
        for dropped in ("schedule_search", "edit_search_schedule_priority", "edit_search_schedule_window"):
            lab.call(HOST, "POST", "/services/authorization/roles/opentide_deploy", urllib.parse.urlencode([("capabilities", c) for c in capabilities if c != dropped]).encode())
            status, body = lab.call(HOST, "POST", lab.collection(HOST), {"name": name, **form, "schedule_priority": "higher", "schedule_window": "auto"}, token)
            diff = lab.differences(HOST, name, {**form, "schedule_priority": "higher", "schedule_window": "auto"}) if status < 300 else ""
            say(f"without {dropped}", (status, lab.errors(body) if status > 299 else diff))
            lab.call(HOST, "DELETE", lab.entity(HOST, name))
    for number in (40, 41):
        for found, app, owner, _ in by_uuid(UUID % number):
            lab.call(HOST, "DELETE", f"/servicesNS/{owner}/{app}/saved/searches/{urllib.parse.quote(found, safe='')}")
    say("left at the end", by_uuid(UUID % 40) + by_uuid(UUID % 41))


main()
