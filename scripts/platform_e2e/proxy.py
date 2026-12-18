"""A real HTTP proxy in a container, for the ``proxy`` step (stdlib only).

``opentide --proxy http://127.0.0.1:<port>`` sends a tenant's requests through it; the step then
reads the proxy's own access log to prove the tenant's requests went that way. The proxy is
tinyproxy (about 9 MB), pinned by digest, on the host's network so that it reaches the tenant's
published port on the loopback, and removed when the step ends.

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

#: ``repository@digest`` of the proxy image: the manifest list of vimagick/tinyproxy (tinyproxy
#: 1.11.0), as Docker Hub and mirror.gcr.io both serve it.
IMAGE_REPOSITORY = "vimagick/tinyproxy"
IMAGE_DIGEST = "sha256:72b441b95ee1e641af948f68f09492f9f795ead72b73954414e339168c98ad8c"
#: Registries tried in turn: a registry answers a burst of pulls with 429.
REGISTRIES = ("docker.io", "mirror.gcr.io")

#: The name the tenant has when it is reached through the proxy (``.test`` is reserved: no DNS).
TENANT_HOST = "tenant.e2e.test"

#: The configuration: every client the loopback allows, every CONNECT port, and a log line per
#: request on stderr (``docker logs``).
CONFIG = """\
User nobody
Group nobody
Port {port}
Listen 127.0.0.1
Timeout 600
LogLevel Info
MaxClients 100
DisableViaHeader Yes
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
        """Every line the proxy logged so far."""
        done = docker_run("logs", self.name)
        return (done.stdout + done.stderr).splitlines()

    def requests(self, host: str = TENANT_HOST) -> list[str]:
        """The requests the proxy logged for *host*: ``Request (file descriptor 8): GET
        http://host:port/path HTTP/1.1`` for a plain request, ``... CONNECT host:port ...`` for
        a TLS tunnel."""
        return [line for line in self.log_lines() if REQUEST.search(line) and host in line]


REQUEST = re.compile(r"Request \(file descriptor")


@contextlib.contextmanager
def running(
    workdir: Path, port: int, log: Callable[[str], None], prefix: str = "opentide-e2e"
) -> Iterator[ProxyContainer]:
    """Start the proxy on ``127.0.0.1:<port>``; remove it on exit (also when it never came up)."""
    if shutil.which("docker") is None:
        raise RuntimeError("docker is not installed")
    image = pull_image(log)
    config = workdir / "tinyproxy.conf"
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
        f"{config}:/etc/tinyproxy/tinyproxy.conf:ro",
        "-v",
        f"{hosts}:/etc/hosts:ro",
        image,
        "tinyproxy",
        "-d",
        "-c",
        "/etc/tinyproxy/tinyproxy.conf",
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
