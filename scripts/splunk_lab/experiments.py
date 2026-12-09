"""Findings V1 to V12 of RFC 0026, as checks against a lab Splunk.

Each check sends requests, compares the outcome with the RFC's research table,
and prints `ok` or `DIFFERS`. Exit 1 when any differs. The lab apps of
docs/internal/splunk-2.0/apps/ must be installed (the `soar_ticket` action).

    python scripts/splunk_lab/experiments.py https://127.0.0.1:8089 [--container splunk94]
"""

from __future__ import annotations

import argparse
import sys
from collections.abc import Callable
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from splunk_rest import Splunk

BASE = {"search": "index=_internal | head 1", "is_scheduled": "1", "cron_schedule": "0 * * * *"}
FULL = {
    **BASE,
    "dispatch.earliest_time": "-15m@m",
    "dispatch.latest_time": "now",
    "alert_type": "number of events",
    "alert_comparator": "greater than",
    "alert_threshold": "0",
    "alert.suppress": "1",
    "alert.suppress.period": "1h",
    "alert.suppress.fields": "host",
    "alert.digest_mode": "0",
    "alert.severity": "4",
    "alert.track": "1",
    "actions": "email,logevent",
    "action.email.to": "soc@example.com",
    "action.logevent.param.event": "$result.host$",
    "schedule_window": "auto",
    "schedule_priority": "higher",
}
REFUSED = {  # V7 and V8: each one setting Splunk refuses with HTTP 400
    "conf name counttype": {"counttype": "number of events"},
    "conf name enableSched": {"enableSched": "1"},
    "unknown key": {"alert.whatever": "1"},
    "severity 9": {"alert.severity": "9"},
    "comparator": {"alert_type": "number of events", "alert_comparator": "bigger"},
    "cron, six fields": {"cron_schedule": "0 0 * * * *"},
    "earliest -5x": {"dispatch.earliest_time": "-5x"},
    "window soon": {"schedule_window": "soon"},
    "priority urgent": {"schedule_priority": "urgent"},
    "expires forever": {"alert.expires": "forever"},
    "suppress, no period": {"alert.suppress": "1"},
    "threshold many": {
        "alert_type": "number of events",
        "alert_comparator": "greater than",
        "alert_threshold": "many",
    },
    "email, no to": {"actions": "email"},
}
OWNED_DEFAULTS = {
    "alert.digest_mode": True,
    "alert.expires": "24h",
    "alert.severity": 3,
    "alert_type": "always",
    "schedule_window": "0",
    "schedule_priority": "default",
    "dispatchAs": "owner",
    "realtime_schedule": True,
    "is_scheduled": False,
    "alert.track": False,
    "allow_skew": "0",
}


def fresh(splunk: Splunk, name: str, form: dict[str, str]) -> int:
    splunk.delete(name)
    status, _ = splunk.create(name, form)
    return status


def v1(splunk: Splunk) -> bool:
    """One POST creates the whole alert, actions and suppression included."""
    if fresh(splunk, "lab V1", FULL) != 201:
        return False
    held = splunk.read("lab V1")
    return bool(held.get("alert.suppress")) and held.get("actions", "").replace(" ", "") in {
        "email,logevent",
        "logevent,email",
    }


def v2(splunk: Splunk) -> bool:
    """An update keeps the settings it does not send."""
    fresh(splunk, "lab V2", FULL)
    splunk.update("lab V2", {"description": "only this"})
    return splunk.read("lab V2").get("action.email.to") == "soc@example.com"


def v3(splunk: Splunk) -> bool:
    """`""` is no reset: refused for alert.expires, stored as empty for alert.severity."""
    fresh(splunk, "lab V3", {**BASE, "alert.expires": "2h", "alert.severity": "5"})
    refused, _ = splunk.update("lab V3", {"alert.expires": ""})
    splunk.update("lab V3", {"alert.severity": ""})
    return refused == 400 and splunk.stored("lab V3").get("alert.severity") == ""


def v4(splunk: Splunk) -> bool:
    """An unknown action is accepted without a word."""
    return fresh(splunk, "lab V4", {**BASE, "actions": "nosuchaction"}) == 201


def v5(splunk: Splunk) -> bool:
    """A misspelled parameter of a real action is stored as written."""
    form = {**BASE, "actions": "soar_ticket", "action.soar_ticket.param.bogus": "1"}
    fresh(splunk, "lab V5", form)
    return splunk.stored("lab V5").get("action.soar_ticket.param.bogus") == "1"


def v6(splunk: Splunk) -> bool:
    """`actions` decides: action.<name> = 1 sent alone does not turn an action on."""
    fresh(splunk, "lab V6", FULL)
    splunk.update("lab V6", {"actions": ""})
    splunk.update("lab V6", {"action.email": "1"})
    held = splunk.read("lab V6")
    # 10.6 then stores action.email = 0; 9.4 removes the key. Both read back as off.
    return held.get("actions") == "" and not held.get("action.email")


def v7_v8(splunk: Splunk) -> bool:
    """Each REFUSED setting is a 400."""
    ok = True
    for label, extra in REFUSED.items():
        status = fresh(splunk, f"lab V8 {label}", {**BASE, **extra})
        if status != 400:
            print(f"    {label}: HTTP {status}, expected 400")
            ok = False
    return ok


def v9(splunk: Splunk) -> bool:
    """saved/searches/_new holds the defaults the RFC codifies."""
    _, body = splunk.call("GET", "/services/saved/searches/_new")
    content = body["entry"][0]["content"]
    return all(content.get(key) == value for key, value in OWNED_DEFAULTS.items())


def v10(splunk: Splunk) -> bool:
    """alerts/alert_actions/<name> lists a third-party action's parameters and defaults."""
    _, body = splunk.call("GET", "/services/alerts/alert_actions/soar_ticket")
    content = body["entry"][0]["content"] if isinstance(body, dict) and body.get("entry") else {}
    return content.get("param.queue") == "tier1" and str(content.get("is_custom")) == "1"


CHECKS: dict[str, Callable[[Splunk], bool]] = {
    "V1": v1,
    "V2": v2,
    "V3": v3,
    "V4": v4,
    "V5": v5,
    "V6": v6,
    "V7, V8": v7_v8,
    "V9": v9,
    "V10": v10,
}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("base")
    parser.add_argument("--container")
    parser.add_argument("--user", default="admin")
    parser.add_argument("--password", default="opentide-lab-pw1")
    args = parser.parse_args()
    splunk = Splunk(args.base, args.user, args.password, args.container)
    _, info = splunk.call("GET", "/services/server/info")
    print("Splunk", info["entry"][0]["content"]["version"])
    differs = False
    for label, check in CHECKS.items():
        ok = check(splunk)
        differs |= not ok
        print(f"{label:7} {'ok' if ok else 'DIFFERS'}  {check.__doc__}")
    for name in ["lab V1", "lab V2", "lab V3", "lab V4", "lab V5", "lab V6"]:
        splunk.delete(name)
    return 1 if differs else 0


if __name__ == "__main__":
    sys.exit(main())
