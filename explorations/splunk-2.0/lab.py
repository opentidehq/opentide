"""Push hand-written platform::splunk::2.0 rules to a lab Splunk, exactly as the specification maps them.

The mapping is the specifications repository's own reference (scripts/splunk_saved_search.py), not a copy.
Every request goes to the lab host given, past any proxy.

    python lab.py deploy sp10 [rule numbers]   check, compile, create or update, read back
    python lab.py feed sp10 [count]            index sample process events, stamped now
    python lab.py spl sp10 '<search>'          run a search and print its rows
"""
import base64, json, os, ssl, subprocess, sys, time, tomllib, urllib.error, urllib.parse, urllib.request
from pathlib import Path

import yaml

HERE = Path(__file__).parent
SPECS = Path(os.environ.get("SPECS", "/home/user/specifications"))
sys.path.insert(0, str(SPECS / "scripts"))
import splunk_saved_search as ref  # noqa: E402

CONFIG = tomllib.loads((HERE / "splunk.toml").read_text())
AUTH = "Basic " + base64.b64encode(f"admin:{os.environ.get('LAB_PASSWORD', 'LabPass-2030')}".encode()).decode()
OPENER = urllib.request.build_opener(urllib.request.ProxyHandler({}), urllib.request.HTTPSHandler(context=ssl._create_unverified_context()))
IPS = {}


def base(host):
    if host not in IPS:
        IPS[host] = subprocess.check_output(["docker", "inspect", "-f", "{{range .NetworkSettings.Networks}}{{.IPAddress}}{{end}}", host], text=True).strip()
    return f"https://{IPS[host]}:8089"


def call(host, method, path, form=None, auth=AUTH):
    """(status, JSON body or text)"""
    data = form if isinstance(form, bytes) else urllib.parse.urlencode(form).encode() if form is not None else None
    path += ("&" if "?" in path else "?") + "output_mode=json"
    request = urllib.request.Request(base(host) + path, data, {"Authorization": auth}, method=method)
    try:
        with OPENER.open(request, timeout=90) as answer:
            status, text = answer.status, answer.read().decode()
    except urllib.error.HTTPError as error:
        status, text = error.code, error.read().decode()
    try:
        return status, json.loads(text)
    except ValueError:
        return status, text


def tenant(name):
    return next(t for t in CONFIG["tenants"] if t["name"] == name)


def rules(numbers=()):
    files = sorted((HERE / "rules").glob("*.yaml"))
    return [(f.stem, yaml.safe_load(f.read_text())) for f in files if not numbers or f.stem.split("-")[0] in numbers]


def collection(host):
    return f"/servicesNS/nobody/{tenant(host)['setup']['app']}/saved/searches"


def entity(host, name):
    return f"{collection(host)}/{urllib.parse.quote(name, safe='')}"


def push(host, name, form):
    status, body = call(host, "GET", entity(host, name))
    if status == 200:
        return ("update", *call(host, "POST", entity(host, name), form))
    return ("create", *call(host, "POST", collection(host), {"name": name, **form}))


def norm(value):
    return {True: "1", False: "0", None: ""}.get(value) if value is None or isinstance(value, bool) else str(value)


def differences(host, name, form):
    status, body = call(host, "GET", entity(host, name))
    if status != 200:
        return {"GET": (status, body)}
    held, out = body["entry"][0]["content"], {}
    for key, sent in form.items():
        got = norm(held.get(key))
        if key == "actions":
            same = {a.strip() for a in got.split(",")} == {a.strip() for a in sent.split(",")}
        else:
            same = got == sent
        if not same:
            out[key] = (sent, got)
    return out


def errors(body):
    return "; ".join(m["text"].strip() for m in body.get("messages", [])) if isinstance(body, dict) else body[:200]


def deploy(host, numbers=()):
    chosen = rules(numbers)
    for error in ref.validate_routing([r for _, r in chosen], CONFIG):
        print("ROUTING", error)
    for stem, rule in chosen:
        block = rule["configurations"]["splunk"]
        found = ref.validate_block(block, rule["name"], CONFIG)
        if found:
            print(stem, "REFUSED BY CHECKER", [(e.code, e.path) for e in found])
            continue
        name, form = ref.compile_rule(rule, tenant(host), CONFIG)
        kind, status, body = push(host, name, form)
        diff = differences(host, name, form) if status < 300 else {}
        print(f"{stem:24} {kind} {status} settings={len(form)} read-back differences={len(diff)}", errors(body) if status >= 300 else "", diff or "")


def spl(host, search, **extra):
    search = search if search.lstrip().startswith("|") else "search " + search
    status, body = call(host, "POST", "/services/search/jobs", {"search": search, "exec_mode": "oneshot", "count": 0, **extra})
    return body["results"] if status == 200 else (status, errors(body))


def feed(host, count=1):
    now = time.time()
    people = [("wks-01", "alice", "procdump.exe"), ("wks-02", "bob", "rundll32.exe"), ("srv-db-1", "svc_sql", "taskmgr.exe")]
    for scenario in ("lsass", "realtime"):
        for turn in range(count):
            for dest, user, process in people:
                event = {"time": int(now) - turn, "scenario": scenario, "dest": dest, "user": user, "process_name": process}
                query = urllib.parse.urlencode({"index": "labdata", "sourcetype": "lab:process", "source": "feed", "host": dest})
                status, body = call(host, "POST", f"/services/receivers/simple?{query}", json.dumps(event).encode())
                assert status == 200, body


if __name__ == "__main__":
    command, host, *rest = sys.argv[1:]
    if command == "deploy":
        deploy(host, rest)
    elif command == "feed":
        feed(host, int(rest[0]) if rest else 1)
    elif command == "spl":
        rows = spl(host, rest[0])
        print("\n".join(json.dumps(r, ensure_ascii=False) for r in rows) if isinstance(rows, list) else rows)
