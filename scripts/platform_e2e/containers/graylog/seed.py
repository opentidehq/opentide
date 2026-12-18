#!/usr/bin/env python3
"""Make a fresh Graylog ready for opentide's end-to-end tier (stdlib only).

Reads the server from the environment (E2E_GRAYLOG_URL, E2E_GRAYLOG_ADMIN_USER,
E2E_GRAYLOG_ADMIN_PASSWORD, E2E_GRAYLOG_GELF_URL) and:

  1. creates four users, each with an API token (the secret opentide's connector sends as HTTP
     Basic `<token>:token`):
       - `opentide`, an Administrator (`token`);
       - `opentide-b`, another Administrator (`token_b`): the second tenant of a two-tenant run;
       - `e2e-reader`, the built-in `Reader` role (`token_reader`): it may search and read
         streams of its own but holds no event definition permission;
       - `e2e-scoped`, a role of its own with the permissions the connector documents and
         `streams:read` on the stream `sysmon` alone (`token_scoped`): the least-privilege user;
  2. creates the index set `e2e-sysmon` and the streams on it: `sysmon` (a stream rule routes every
     message that has an `EventID`), `network` (`EventID` is 3) and `quiet` (`EventID` is 999:
     nothing), which the rules name by alias;
  3. creates two HTTP notifications, the targets of the rules' `soc-slack` and `pager` aliases,
     and a lookup table `asset-owners` (a DNS adapter, no cache) for `event_fields` lookups;
  4. starts a GELF HTTP input and sends the messages of seed_data.py (Sysmon-like process events:
     ten in the last half hour, and the same ten on each of the three previous UTC days, at fixed
     times), then waits until the streams' searches return them all.

Prints one JSON object on stdout: the tokens and ids. Progress goes to stderr.
"""

from __future__ import annotations

import base64
import json
import os
import sys
import time
import urllib.error
import urllib.request
from datetime import UTC, datetime
from typing import Any

# `python3 -I` leaves the script's directory off the path: the sibling file needs it.
sys.path.append(os.path.dirname(os.path.abspath(__file__)))
import seed_data

URL = os.environ["E2E_GRAYLOG_URL"].rstrip("/")
USER = os.environ.get("E2E_GRAYLOG_ADMIN_USER", "admin")
PASSWORD = os.environ["E2E_GRAYLOG_ADMIN_PASSWORD"]
GELF = os.environ["E2E_GRAYLOG_GELF_URL"]
STREAM = os.environ.get("E2E_GRAYLOG_STREAM", "sysmon")
TOKEN_USER = "opentide"
ROTATION = "org.graylog2.indexer.rotation.strategies"
RETENTION = "org.graylog2.indexer.retention.strategies"
GELF_PORT = int(os.environ.get("E2E_GRAYLOG_GELF_CONTAINER_PORT", "12201"))
AUTH = "Basic " + base64.b64encode(f"{USER}:{PASSWORD}".encode()).decode()
SCOPED_ROLE = "e2e-event-definitions"


def log(message: str) -> None:
    print(f"[e2e] {message}", file=sys.stderr)


def call(
    method: str, path: str, body: Any = None, *, url: str = URL, ok: tuple[int, ...] = ()
) -> Any:
    data = json.dumps(body).encode() if body is not None else None
    request = urllib.request.Request(
        url + path,
        data=data,
        method=method,
        headers={
            "Authorization": AUTH,
            "Accept": "application/json",
            "Content-Type": "application/json",
            "X-Requested-By": "opentide-e2e",
        },
    )
    try:
        with urllib.request.urlopen(request, timeout=60) as response:
            raw = response.read()
    except urllib.error.HTTPError as error:
        raw = error.read()
        if error.code in ok:
            return json.loads(raw) if raw else None
        raise SystemExit(
            f"{method} {path} -> HTTP {error.code}: {raw.decode('utf-8', 'replace')[:800]}"
        ) from None
    return json.loads(raw) if raw else None


def create(path: str, body: dict[str, Any]) -> Any:
    """POST a new entity: Graylog 7 wraps what 6.3 takes flat in
    `{"entity": ..., "share_request": null}` (`CreateEntityRequest`)."""
    try:
        return call("POST", path, body)
    except SystemExit as error:
        if "entity cannot be null" not in str(error):
            raise
    return call("POST", path, {"entity": body, "share_request": None})


def default_index_set() -> str:
    sets = call("GET", "/api/system/indices/index_sets")["index_sets"]
    for item in sets:
        if item.get("default"):
            return item["id"]
    return sets[0]["id"]


def index_set() -> str:
    for item in call("GET", "/api/system/indices/index_sets")["index_sets"]:
        if item["title"] == "e2e sysmon":
            return item["id"]
    body = {
        "title": "e2e sysmon",
        "description": "opentide end-to-end tier",
        "index_prefix": "e2e-sysmon",
        "index_analyzer": "standard",
        "shards": 1,
        "replicas": 0,
        "index_optimization_max_num_segments": 1,
        "index_optimization_disabled": False,
        "field_type_refresh_interval": 5000,
        "writable": True,
        "use_legacy_rotation": True,
        "rotation_strategy_class": f"{ROTATION}.TimeBasedRotationStrategy",
        "rotation_strategy": {
            "type": f"{ROTATION}.TimeBasedRotationStrategyConfig",
            "rotation_period": "P1D",
        },
        "retention_strategy_class": f"{RETENTION}.DeletionRetentionStrategy",
        "retention_strategy": {
            "type": f"{RETENTION}.DeletionRetentionStrategyConfig",
            "max_number_of_indices": 3,
        },
        "creation_date": datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%S.000Z"),
    }
    return call("POST", "/api/system/indices/index_sets", body)["id"]


def stream(index_set_id: str, title: str, field: str, rule_type: int, value: str) -> str:
    """The stream `title` on the index set, routing what its one rule matches (type 5: the field is
    present; 1: it equals `value`)."""
    for item in call("GET", "/api/streams")["streams"]:
        if item["title"] == title:
            return item["id"]
    created = create(
        "/api/streams",
        {
            "title": title,
            "description": f"{title} stream of the opentide end-to-end tier",
            "index_set_id": index_set_id,
            "matching_type": "AND",
            "remove_matches_from_default_stream": False,
            "rules": [
                {
                    "field": field,
                    "type": rule_type,
                    "value": value,
                    "inverted": False,
                    "description": f"{field} {value}".strip(),
                }
            ],
        },
    )
    stream_id = created["stream_id"]
    call("POST", f"/api/streams/{stream_id}/resume", {})
    return stream_id


def wait_for_write_index(index_set_id: str) -> None:
    """A message routed to an index set whose write index does not exist yet is lost."""
    deadline = time.time() + 120
    while time.time() < deadline:
        try:
            if call("GET", f"/api/system/deflector/{index_set_id}").get("is_up"):
                return
        except SystemExit as error:
            log(f"deflector not ready: {str(error)[:120]}")
        time.sleep(2)
    raise SystemExit(f"the write index of index set {index_set_id} is not up after 120 s")


def notification(title: str, description: str) -> str:
    for item in call("GET", "/api/events/notifications?per_page=100")["notifications"]:
        if item["title"] == title:
            return item["id"]
    # Nothing listens on port 9: an event that fires only logs a failed delivery.
    return create(
        "/api/events/notifications",
        {
            "title": title,
            "description": description,
            "config": {"type": "http-notification-v1", "url": "http://127.0.0.1:9/e2e"},
        },
    )["id"]


def lookup_table() -> None:
    """`asset-owners`: a lookup table an `event_fields` entry can name. A DNS adapter and no cache
    need no file and no network."""
    tables = call("GET", "/api/system/lookup/tables?per_page=100")["lookup_tables"]
    if any(item["name"] == "asset-owners" for item in tables):
        return
    adapter = call(
        "POST",
        "/api/system/lookup/adapters",
        {
            "name": "e2e-dns",
            "title": "e2e dns",
            "description": "a lookup table for event_fields",
            "config": {
                "type": "dnslookup",
                "lookup_type": "A",
                "request_timeout": 1000,
                "server_ips": "",
                "cache_ttl_override_enabled": False,
                "cache_ttl_override": 1,
                "cache_ttl_override_unit": "SECONDS",
            },
        },
    )
    cache = call(
        "POST",
        "/api/system/lookup/caches",
        {
            "name": "e2e-nocache",
            "title": "e2e no cache",
            "description": "no cache",
            "config": {"type": "none"},
        },
    )
    call(
        "POST",
        "/api/system/lookup/tables",
        {
            "name": "asset-owners",
            "title": "asset owners",
            "description": "who owns a host",
            "cache_id": cache["id"],
            "data_adapter_id": adapter["id"],
            "default_single_value": "",
            "default_single_value_type": "NULL",
            "default_multi_value": "",
            "default_multi_value_type": "NULL",
        },
    )


def user_id(username: str, roles: list[str]) -> str:
    """The id of `username`, created with `roles` (and the end-to-end password) when it is new."""

    def find() -> str | None:
        users = call("GET", "/api/users")["users"]
        return next((user["id"] for user in users if user["username"] == username), None)

    found = find()
    if found is None:
        call(
            "POST",
            "/api/users",
            {
                "username": username,
                "password": PASSWORD,
                "email": f"{username}@example.invalid",
                "first_name": username,
                "last_name": "e2e",
                "roles": roles,
                "permissions": [],
            },
        )
        found = find()
    if found is None:
        raise SystemExit(f"the user {username} was not created")
    return found


def token(username: str, roles: list[str]) -> str:
    """A fresh API token of `username`. A token's secret is shown once, at creation, so each run
    makes its own."""
    name = f"opentide-e2e-{int(time.time())}"
    return call(
        "POST", f"/api/users/{user_id(username, roles)}/tokens/{name}", {"token_ttl": "P7D"}
    )["token"]


def scoped_role(stream_id: str) -> None:
    """The least privilege the connector documents (`eventdefinitions:create`, `read`, `edit` and
    `delete`, and `streams:read` on the streams a definition names), on one stream. The step
    `graylog_permissions` shows what else a deploy needs (`system:read`)."""
    permissions = [
        "eventdefinitions:create",
        "eventdefinitions:read",
        "eventdefinitions:edit",
        "eventdefinitions:delete",
        f"streams:read:{stream_id}",
    ]
    body = {
        "name": SCOPED_ROLE,
        "description": "opentide's documented least privilege on one stream",
        "permissions": permissions,
        "read_only": False,
    }
    names = [role["name"] for role in call("GET", "/api/roles")["roles"]]
    if SCOPED_ROLE in names:
        call("PUT", f"/api/roles/{SCOPED_ROLE}", body)
    else:
        call("POST", "/api/roles", body)


def gelf_input() -> None:
    title = "e2e gelf http"
    for item in call("GET", "/api/system/inputs")["inputs"]:
        if item["title"] == title:
            return
    call(
        "POST",
        "/api/system/inputs",
        {
            "title": title,
            "type": "org.graylog2.inputs.gelf.http.GELFHttpInput",
            "global": True,
            "configuration": {
                "bind_address": "0.0.0.0",
                "port": GELF_PORT,
                "recv_buffer_size": 1048576,
                "number_worker_threads": 2,
                "tls_enable": False,
                "tls_cert_file": "",
                "tls_key_file": "",
                "tls_key_password": "",
                "tls_client_auth": "disabled",
                "tls_client_auth_cert_file": "",
                "enable_cors": True,
                "max_chunk_size": 65536,
                "idle_writer_timeout": 60,
                "override_source": "",
                "decompress_size_limit": 8388608,
            },
        },
    )


def send_messages() -> int:
    now = time.time()
    midnight = datetime.now(UTC).replace(hour=0, minute=0, second=0, microsecond=0).timestamp()
    everything = seed_data.recent(now, midnight) + seed_data.days(midnight)
    for stamp, host, fields in everything:
        payload = {
            "version": "1.1",
            "host": host,
            "short_message": f"Sysmon event {fields['EventID']} on {host}",
            "timestamp": round(stamp, 3),
            "level": 6,
        }
        payload.update({f"_{key}": value for key, value in fields.items()})
        request = urllib.request.Request(
            GELF,
            data=json.dumps(payload).encode(),
            method="POST",
            headers={"Content-Type": "application/json"},
        )
        for attempt in range(30):
            try:
                with urllib.request.urlopen(request, timeout=10):
                    break
            except (urllib.error.URLError, ConnectionError):
                if attempt == 29:
                    raise
                time.sleep(2)  # the input is still starting
    return len(everything)


def wait_for_messages(stream_id: str, expected: int) -> None:
    body = {
        "query": "EventID:*",
        "streams": [stream_id],
        "timerange": {"type": "relative", "range": 6 * 86400},
        "size": 500,
    }
    deadline = time.time() + 180
    seen = 0
    while time.time() < deadline:
        try:
            answer = call("POST", "/api/search/messages", body)
            seen = len(answer.get("datarows") or [])
        except SystemExit as error:
            log(f"search not ready yet: {str(error)[:160]}")
        if seen >= expected:
            return
        time.sleep(3)
    raise SystemExit(f"only {seen} of {expected} messages are searchable after 180 s")


def main() -> int:
    log("creating the users and their API tokens")
    secret = token(TOKEN_USER, ["Admin"])
    secret_b = token("opentide-b", ["Admin"])
    secret_reader = token("e2e-reader", ["Reader"])
    log("creating the index set, the streams, the notifications and the lookup table")
    index_set_id = index_set()
    stream_id = stream(index_set_id, STREAM, "EventID", 5, "")
    network_id = stream(index_set_id, "network", "EventID", 1, "3")
    quiet_id = stream(index_set_id, "quiet", "EventID", 1, "999")
    scoped_role(stream_id)
    secret_scoped = token("e2e-scoped", [SCOPED_ROLE])
    wait_for_write_index(index_set_id)
    notification_id = notification("e2e soc-slack", "target of the rules' soc-slack alias")
    pager_id = notification("e2e pager", "target of the rules' pager alias")
    lookup_table()
    log("starting the GELF input and sending messages")
    gelf_input()
    count = send_messages()
    wait_for_messages(stream_id, count)
    log(f"{count} messages are searchable in stream {STREAM} ({stream_id})")
    json.dump(
        {
            "token": secret,
            "token_b": secret_b,
            "token_reader": secret_reader,
            "token_scoped": secret_scoped,
            "stream_id": stream_id,
            "network_id": network_id,
            "quiet_id": quiet_id,
            "index_set_id": index_set_id,
            "notification_id": notification_id,
            "pager_id": pager_id,
            "messages": count,
        },
        sys.stdout,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
