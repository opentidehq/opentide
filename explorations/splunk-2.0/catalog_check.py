"""Compare the specification's action catalog and owned defaults with what a live Splunk returns."""
import sys, lab
ref = lab.ref
for host in sys.argv[1:]:
    print("==", host, lab.call(host, "GET", "/services/server/info")[1]["entry"][0]["content"]["version"])
    live = {e["name"]: e["content"] for e in lab.call(host, "GET", "/servicesNS/nobody/search/alerts/alert_actions?count=0")[1]["entry"]}
    held = ref.CATALOG["actions"]
    print("live, not in catalog:", sorted(set(live) - set(held) - {"soar_ticket"}))
    print("catalog, not live:", sorted(set(held) - set(live)))
    for name in sorted(set(live) & set(held) - {"notable", "risk"}):
        custom = held[name]["custom"]
        if custom:
            have = {k[6:]: lab.norm(v) for k, v in live[name].items() if k.startswith("param.")}
        else:
            have = {k: lab.norm(v) for k, v in live[name].items()}
        spec = held[name]["params"]
        missing = {k: v for k, v in have.items() if k not in spec and k not in ref.CATALOG["common"]}
        changed = {k: (s["default"] if "default" in s else None, have.get(k)) for k, s in spec.items() if have.get(k, "") != (s.get("default") or "")}
        print(f"{name}: not in catalog {missing if custom else sorted(missing)}; differs (catalog, live) {changed}")
    new = lab.call(host, "GET", "/servicesNS/nobody/search/saved/searches/_new")[1]["entry"][0]["content"]
    print("owned defaults that differ:", {k: (v, new.get(k)) for k, v in ref.CATALOG["saved_search_defaults"].items() if lab.norm(new.get(k)) != v})
