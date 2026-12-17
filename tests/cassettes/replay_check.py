"""Replays the recorded cassettes against the stand-in tenants and compares each answer.

The cassettes (``tests/cassettes/<name>/*.json``, ``golden/*.json``) were recorded against the
stand-ins in ``tests/cassettes/<name>/tenant.py``. A change to a stand-in must leave every recorded
request answering exactly as recorded (status and body); this starts a fresh stand-in for each
cassette, sends its requests in order with the original ``Host``, and lists every difference.

    python3 -I tests/cassettes/replay_check.py [stand-in ...]

Exit status 1 when an answer differs. Standard library only.
"""

from __future__ import annotations

import base64
import http.client
import json
import os
import re
import subprocess
import sys
import tomllib
from pathlib import Path
from urllib.parse import urlsplit

HERE = Path(__file__).resolve().parent
SECRET = "replay-secret"
#: The environment variable each stand-in compares the credential with.
SECRETS = {
    "harfanglab": "HARFANGLAB_API_TOKEN",
    "graylog": "GRAYLOG_TOKEN",
    "carbon_black": "CBC_TOKEN",
    "defender": "DEFENDER_CLIENT_SECRET",
    "elastic": "ELASTIC_API_KEY",
    "splunk": "SPLUNK_TOKEN",
    "sentinel": "AZURE_CLIENT_SECRET",
}
#: Differences known and kept (cassette, request number): the cassette was recorded before the
#: stand-in changed (see its docstring), or in a scripted session that wrote to the stand-in first.
KNOWN = {
    ("sentinel/deploy.json", 8): "recorded before #3913: a DELETE of a rule it lacks is now 204",
    ("golden/deploy-elastic-unchanged.json", 1): "a rule written earlier in the session",
    ("golden/deploy-elastic-unchanged.json", 2): "a rule written earlier in the session",
    ("golden/deploy-splunk.json", 6): "a saved search written earlier in the session",
    ("golden/deploy-splunk.json", 7): "a saved search written earlier in the session",
    ("golden/extract-defender.json", 3): "a page token the recorder redacted",
}


def cassettes() -> list[tuple[str, Path]]:
    """``(stand-in, cassette)`` pairs: the files beside each tenant.py and the golden ones."""
    found: dict[Path, str] = {}
    for tenant in sorted(HERE.glob("*/tenant.py")):
        for path in sorted(tenant.parent.glob("*.json")):
            found[path] = tenant.parent.name
    scenarios = tomllib.loads((HERE / "scenarios.toml").read_text()).get("scenario", [])
    for scenario in scenarios:
        path = HERE / f"{scenario['name']}.json"
        tenant = next((p for p in scenario.get("tenant", []) if p.endswith("tenant.py")), None)
        if tenant and path.exists() and path.parent.name == "golden":
            found[path] = Path(tenant).parent.name
    return [(name, path) for path, name in found.items()]


def substitute(text: str, name: str) -> str:
    return text.replace("REDACTED", SECRET)


def same(recorded: str, got: str) -> bool:
    """Whether *got* is *recorded*, where the recording's ``REDACTED`` stands for any text."""
    if recorded == got:
        return True
    pattern = ".*?".join(re.escape(part) for part in recorded.split("REDACTED"))
    return "REDACTED" in recorded and re.fullmatch(pattern, got, re.DOTALL) is not None


def headers_of(request: dict, name: str, token: str) -> dict[str, str]:
    out = {}
    for key, value in request["headers"]:
        if key.lower() in ("content-length", "host", "connection", "transfer-encoding"):
            continue
        if name == "graylog" and key.lower() == "authorization":
            value = "Basic " + base64.b64encode(f"{SECRET}:token".encode()).decode()
        out[key] = value.replace("Bearer REDACTED", f"Bearer {token}") if token else value
        out[key] = substitute(out[key], name)
    return out


def replay(name: str, path: Path) -> list[str]:
    cassette = json.loads(path.read_text())
    env = {**os.environ, SECRETS.get(name, "X_UNUSED"): SECRET}
    process = subprocess.Popen(
        [sys.executable, "-I", str(HERE / name / "tenant.py")],
        stdout=subprocess.PIPE,
        text=True,
        env=env,
    )
    problems = []
    token = ""
    try:
        assert process.stdout is not None
        port = int(process.stdout.readline())
        for number, interaction in enumerate(cassette["interactions"], 1):
            request, recorded = interaction["request"], interaction["response"]
            url = urlsplit(request["url"])
            target = url.path + (f"?{url.query}" if url.query else "")
            connection = http.client.HTTPConnection("127.0.0.1", port, timeout=30)
            headers = headers_of(request, name, token)
            body = substitute(request.get("body") or "", name).encode()
            connection.request(request["method"], target, body or None, headers)
            answer = connection.getresponse()
            got = answer.read().decode()
            connection.close()
            want = recorded.get("body") or ""
            if answer.status == 200 and '"access_token"' in got:
                token = json.loads(got).get("access_token", token)
            known = (str(path.relative_to(HERE)), number) in KNOWN
            if (answer.status != recorded["status"] or not same(want, got)) and not known:
                problems.append(
                    f"{path.relative_to(HERE)} #{number} {request['method']} {target}: "
                    f"recorded {recorded['status']} {want[:90]!r}, now {answer.status} {got[:90]!r}"
                )
    finally:
        process.kill()
        process.wait()
        if process.stdout is not None:
            process.stdout.close()
    return problems


def main() -> int:
    wanted = set(sys.argv[1:])
    failed = 0
    for name, path in cassettes():
        if name not in SECRETS or (wanted and name not in wanted):
            continue
        problems = replay(name, path)
        label = "ok  " if not problems else "DIFF"
        sys.stdout.write(f"{label} {path.relative_to(HERE)} ({name})\n")
        for problem in problems:
            sys.stdout.write(f"      {problem}\n")
        failed += bool(problems)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
