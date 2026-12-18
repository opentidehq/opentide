"""A real HTTP proxy in a container, for the ``proxy`` step (stdlib only).

``opentide --proxy http://127.0.0.1:<port>`` sends a tenant's requests through it; the step then
reads the proxy's own access log to prove the tenant's requests went that way. The proxy is
Squid (about 300 MB), pinned by digest, on the host's network so that it reaches the tenant's
published port on the loopback, and removed when the step ends.

Squid and not tinyproxy (the proxy this step used through #4025): tinyproxy forwards every request
to the tenant as HTTP/1.0, and Elasticsearch answers an HTTP/1.0 request to ``POST /_query`` with
``HTTP/1.0 200`` and ``Transfer-Encoding: chunked`` together, which no HTTP/1.1 client accepts
(hyper: "unexpected transfer-encoding parsed"). The fault is the pair's, not opentide's; Squid
speaks HTTP/1.1 to the tenant, as a corporate proxy does.

``opentide`` reaches a loopback tenant directly whatever ``--proxy`` says, so the step gives the
tenant a name only the proxy can resolve (``TENANT_HOST``, mapped to 127.0.0.1 in the proxy's
``/etc/hosts``): a request that arrives there went through the proxy, and the same run without
``--proxy`` cannot find the tenant at all.
"""

from __future__ import annotations

import contextlib
import os
import re
import shutil
import subprocess
import time
from collections.abc import Callable, Iterator
from pathlib import Path

#: ``repository@digest`` of the proxy image: the manifest list of ubuntu/squid (Squid 6.13), as
#: Docker Hub and mirror.gcr.io both serve it.
IMAGE_REPOSITORY = "ubuntu/squid"
IMAGE_DIGEST = "sha256:6a097f68bae708cedbabd6188d68c7e2e7a38cedd05a176e1cc0ba29e3bbe029"
#: Registries tried in turn: a registry answers a burst of pulls with 429.
REGISTRIES = ("docker.io", "mirror.gcr.io")

#: The name the tenant has when it is reached through the proxy (``.test`` is reserved: no DNS).
TENANT_HOST = "tenant.e2e.test"

#: Where Squid writes its access log in the container.
ACCESS_LOG = "/var/log/squid/access.log"

#: The configuration: every client the loopback allows, every port (CONNECT included), no cache,
#: no ``Via`` or ``X-Forwarded-For``, and a line per request, ``GET http://host:port/path 200``
#: or ``CONNECT host:port 200`` for a TLS tunnel.
CONFIG = """\
http_port 127.0.0.1:{port}
acl everyone src all
http_access allow everyone
logformat e2e %rm %ru %>Hs
access_log stdio:/var/log/squid/access.log e2e
cache deny all
cache_log /dev/stderr
pid_filename /var/run/squid/squid.pid
forwarded_for delete
via off
dns_v4_first on
shutdown_lifetime 1 seconds
"""


def docker_run(*args: str, timeout: float = 120) -> subprocess.CompletedProcess[str]:
    """``docker <args>``, captured."""
    return subprocess.run(
        ["docker", *args], capture_output=True, text=True, timeout=timeout, check=False
    )


def pull_image(log: Callable[[str], None]) -> str:
    """The pinned image, pulled when it is not here: the reference to run."""
    attempts = int(os.environ.get("E2E_PULL_ATTEMPTS", "4"))
    for registry in REGISTRIES:
        reference = f"{registry}/{IMAGE_REPOSITORY}@{IMAGE_DIGEST}"
        if docker_run("image", "inspect", reference).returncode == 0:
            return reference
    delay = float(os.environ.get("E2E_PULL_DELAY", "15"))
    for registry in REGISTRIES:
        reference = f"{registry}/{IMAGE_REPOSITORY}@{IMAGE_DIGEST}"
        for attempt in range(1, attempts + 1):
            done = docker_run("pull", "--quiet", reference, timeout=600)
            if done.returncode == 0:
                return reference
            log(f"pull {attempt} of {reference} failed: {done.stderr.strip()[:160]}")
            if attempt < attempts:
                time.sleep(delay * 2 ** (attempt - 1))
    raise RuntimeError(f"could not pull {IMAGE_REPOSITORY}@{IMAGE_DIGEST}")


class ProxyContainer:
    """A running proxy: its URL and its access log."""

    def __init__(self, name: str, port: int) -> None:
        self.name = name
        self.port = port

    @property
    def url(self) -> str:
        """``http://127.0.0.1:<port>``, what ``--proxy`` takes."""
        return f"http://127.0.0.1:{self.port}"

    def log_lines(self) -> list[str]:
        """Every line the proxy logged so far: its access log, then its own messages."""
        done = docker_run("exec", self.name, "cat", ACCESS_LOG)
        own = docker_run("logs", self.name)
        return (done.stdout + own.stdout + own.stderr).splitlines()

    def requests(self, host: str = TENANT_HOST) -> list[str]:
        """The requests the proxy logged for *host*: ``GET http://host:port/path 200`` for a
        plain request, ``CONNECT host:port 200`` for a TLS tunnel."""
        return [line for line in self.log_lines() if REQUEST.match(line) and host in line]


#: An access log line: the method, then the URL. Squid's own messages start with a date.
REQUEST = re.compile(r"[A-Z]+ \S+ \d{3}$")


@contextlib.contextmanager
def running(
    workdir: Path, port: int, log: Callable[[str], None], prefix: str = "opentide-e2e"
) -> Iterator[ProxyContainer]:
    """Start the proxy on ``127.0.0.1:<port>``; remove it on exit (also when it never came up)."""
    if shutil.which("docker") is None:
        raise RuntimeError("docker is not installed")
    image = pull_image(log)
    config = workdir / "squid.conf"
    config.write_text(CONFIG.format(port=port), encoding="utf-8")
    hosts = workdir / "proxy-hosts"
    hosts.write_text(f"127.0.0.1 localhost\n127.0.0.1 {TENANT_HOST}\n", encoding="utf-8")
    name = f"{prefix}-proxy-{os.urandom(3).hex()}"
    done = docker_run(
        "run",
        "-d",
        "--name",
        name,
        "--network",
        "host",
        "-v",
        f"{config}:/etc/squid/squid.conf:ro",
        "-v",
        f"{hosts}:/etc/hosts:ro",
        image,
    )
    try:
        if done.returncode != 0:
            raise RuntimeError(f"docker run failed: {done.stderr.strip()[:300]}")
        proxy = ProxyContainer(name, port)
        deadline = time.monotonic() + 30
        while time.monotonic() < deadline:
            if _listening(port):
                break
            state = docker_run("inspect", "--format", "{{.State.Running}}", name).stdout.strip()
            if state != "true":
                raise RuntimeError("the proxy exited: " + "\n".join(proxy.log_lines()[-5:]))
            time.sleep(0.3)
        else:
            raise RuntimeError(f"the proxy did not listen on {port} within 30s")
        yield proxy
    finally:
        docker_run("rm", "-f", "-v", name)


def _listening(port: int) -> bool:
    import socket

    with socket.socket() as probe:
        probe.settimeout(0.5)
        return probe.connect_ex(("127.0.0.1", port)) == 0
