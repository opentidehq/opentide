"""A minimal Splunk management-port client for the Splunk 2.0 research (RFC 0030).

Lab use only: it skips TLS verification, because a lab Splunk serves a
self-signed certificate on 127.0.0.1. Never point it at a production tenant.
"""

from __future__ import annotations

import base64
import json
import ssl
import subprocess
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import Any

LOCAL_CONF = "/opt/splunk/etc/apps/search/local/savedsearches.conf"


@dataclass
class Splunk:
    """One lab Splunk: its management URL, an admin login, and where its conf files are."""

    base: str
    user: str
    password: str
    container: str | None = None  # read conf files with `docker exec` when set

    def call(self, method: str, path: str, form: dict[str, str] | None = None) -> tuple[int, Any]:
        data = urllib.parse.urlencode(form).encode() if form is not None else None
        sep = "&" if "?" in path else "?"
        auth = base64.b64encode(f"{self.user}:{self.password}".encode()).decode()
        request = urllib.request.Request(
            f"{self.base}{path}{sep}output_mode=json",
            data=data,
            method=method,
            headers={"Authorization": f"Basic {auth}"},
        )
        context = ssl._create_unverified_context()
        try:
            with urllib.request.urlopen(request, context=context) as reply:
                status, body = reply.status, reply.read()
        except urllib.error.HTTPError as error:
            status, body = error.code, error.read()
        try:
            return status, json.loads(body)
        except ValueError:
            return status, body.decode(errors="replace")

    @staticmethod
    def entity(name: str) -> str:
        return "/servicesNS/nobody/search/saved/searches/" + urllib.parse.quote(name, safe="")

    def create(self, name: str, form: dict[str, str]) -> tuple[int, Any]:
        return self.call("POST", "/servicesNS/nobody/search/saved/searches", {"name": name, **form})

    def update(self, name: str, form: dict[str, str]) -> tuple[int, Any]:
        return self.call("POST", self.entity(name), form)

    def delete(self, name: str) -> tuple[int, Any]:
        return self.call("DELETE", self.entity(name))

    def read(self, name: str) -> dict[str, Any]:
        status, body = self.call("GET", self.entity(name))
        return body["entry"][0]["content"] if status == 200 else {}

    def stored(self, name: str) -> dict[str, str]:
        """The saved search's stanza in the search app's local savedsearches.conf."""
        if self.container:
            command = ["docker", "exec", "-u", "root", self.container, "cat", LOCAL_CONF]
            text = subprocess.run(command, capture_output=True, text=True, check=False).stdout
        else:
            path = Path(LOCAL_CONF)
            text = path.read_text(encoding="utf-8") if path.exists() else ""
        stanza: dict[str, str] = {}
        current = None
        for line in text.splitlines():
            if line.startswith("[") and line.endswith("]"):
                current = line[1:-1]
            elif current == name and "=" in line:
                key, _, value = line.partition("=")
                stanza[key.strip()] = value.strip()
        return stanza


def messages(body: Any) -> list[str]:
    """Splunk's messages, the trial-licence notice left out."""
    if not isinstance(body, dict):
        return [str(body)]
    return [
        m.get("text", "")
        for m in body.get("messages", [])
        if "Trial License" not in m.get("text", "")
    ]
