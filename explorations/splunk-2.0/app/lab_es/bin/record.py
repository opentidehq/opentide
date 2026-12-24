"""Record the payload splunkd gives an alert action, then act as a small notable or risk action."""
import csv, gzip, json, os, re, ssl, sys, time, urllib.parse, urllib.request


def fill(text, row):
    return re.sub(r"\$(?:result\.)?([^$\s]+)\$", lambda m: row.get(m.group(1), m.group(0)), text)


def ask(payload, key, path, data=None):
    req = urllib.request.Request(payload["server_uri"] + path, data, {"Authorization": "Splunk " + key})
    https = urllib.request.HTTPSHandler(context=ssl._create_unverified_context())
    text = urllib.request.build_opener(urllib.request.ProxyHandler({}), https).open(req, timeout=20).read().decode()
    return json.loads(text) if "output_mode=json" in path else text


def main():
    action = sys.argv[-1] if sys.argv[-1] != "--execute" else sys.argv[1]
    payload = json.loads(sys.stdin.read())
    key = payload.pop("session_key", None)
    rows = []
    path = payload.get("results_file")
    if path and os.path.exists(path):
        with gzip.open(path, "rt", newline="") as handle:
            rows = list(csv.DictReader(handle))
    os.makedirs("/tmp/lab", exist_ok=True)
    with open("/tmp/lab/%s.jsonl" % action, "a") as out:
        out.write(json.dumps({"at": time.time(), "rows": len(rows), "fields": sorted(rows[0]) if rows else [], **payload}) + "\n")
    conf, events = payload["configuration"], []
    if action in ("notable", "risk") and key and payload.get("search_uri"):
        # splunkd empties a $field$ token before an action sees it. Splunk's own content writes $field$
        # for these two, so read the setting as stored, as Enterprise Security must.
        stem = "action.%s.param." % action
        stored = ask(payload, key, payload["search_uri"] + "?output_mode=json")["entry"][0]["content"]
        conf = {k[len(stem):]: v for k, v in stored.items() if k.startswith(stem)}
    base = {"search_name": payload.get("search_name"), "orig_sid": payload.get("sid")}
    for row in rows:
        if action == "notable":
            events.append({**base, "rule_title": fill(conf.get("rule_title", ""), row), "severity": conf.get("severity"),
                           "entities": conf.get("_entities", ""), "dest": row.get("dest"), "user": row.get("user")})
        if action == "risk":
            items = json.loads(conf.get("_risk") or "[]")
            threats = [row.get(i["threat_object_field"]) for i in items if "threat_object_field" in i]
            for item in items:
                if "risk_object_field" in item and row.get(item["risk_object_field"]):
                    events.append({**base, "risk_object": row[item["risk_object_field"]], "risk_object_type": item["risk_object_type"],
                                   "risk_score": item["risk_score"], "threat_object": threats,
                                   "risk_message": fill(item.get("risk_message") or conf.get("_risk_message", ""), row)})
    for event in events if key else []:
        query = urllib.parse.urlencode({"index": action, "sourcetype": "lab:es", "source": payload.get("search_name") or "lab"})
        ask(payload, key, "/services/receivers/simple?" + query, json.dumps(event).encode())


main()
