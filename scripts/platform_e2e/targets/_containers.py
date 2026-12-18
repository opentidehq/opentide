"""What the container targets (Elastic, Splunk, Graylog) share: reaching the product's container.

A container target runs against a product the ``containers/<product>/start.sh`` script brought up.
Who starts it depends on where the run is:

* **CI** (``platform-e2e.yml``): the job runs ``start.sh`` itself, before the harness, and feeds its
  ``export`` lines to ``$GITHUB_ENV`` (secrets masked); the target finds them in the environment.
* **Locally**, with ``E2E_START_CONTAINERS=1``: the target runs ``start.sh`` for the version it is
  named after, on free ports, and ``stop.sh`` when the run ends, whatever happens.
* **Locally**, by hand: ``eval "$(bash containers/<product>/start.sh <version>)"`` and then the
  harness, which finds the exports as in CI. Stopping is ``stop.sh``.

The exports name the version that runs (``E2E_ELASTIC_VERSION``): a target named
``elastic-8.19`` refuses a 9.5 container, so a job cannot report one version under another's name.
"""

from __future__ import annotations

import contextlib
import dataclasses
import os
import re
import shlex
import shutil
import socket
import subprocess
from collections.abc import Iterator, Mapping, Sequence
from pathlib import Path
from typing import Any

from harness import REPO_ROOT, AttachContext

CONTAINERS = REPO_ROOT / "scripts" / "platform_e2e" / "containers"

#: ``E2E_START_CONTAINERS=1``: the target starts and stops its container itself.
START_VARIABLE = "E2E_START_CONTAINERS"


def docker_problem() -> str | None:
    """Why Docker cannot be used here, or ``None``."""
    docker = shutil.which("docker")
    if docker is None:
        return "docker is not installed"
    try:
        done = subprocess.run(
            [docker, "info", "--format", "{{.ServerVersion}}"],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as error:
        return f"docker did not answer: {error}"
    if done.returncode != 0:
        return "the docker daemon is not reachable (" + done.stderr.strip()[:120] + ")"
    return None


def pinned_version(images: Path, repository: str, minor: str) -> str:
    """The version of *repository* in *images* (``images.txt``) that starts with *minor*.

    ``pinned_version(images, "splunk/splunk", "9.4")`` is ``9.4.18``: the start script takes a full
    version, the targets are named after the minor line.
    """
    found = []
    for line in images.read_text(encoding="utf-8").splitlines():
        reference = line.split()[0] if line.split() else ""
        name, _, tag = reference.rpartition(":")
        if name.endswith(repository) and re.fullmatch(rf"{re.escape(minor)}\.\d+", tag):
            found.append(tag)
    if len(found) != 1:
        raise RuntimeError(f"{images}: expected one pinned {repository} {minor}.x, found {found}")
    return found[0]


def free_port() -> int:
    """A TCP port nothing listens on at this moment (loopback)."""
    with socket.socket() as probe:
        probe.bind(("127.0.0.1", 0))
        return int(probe.getsockname()[1])


def parse_exports(text: str) -> dict[str, str]:
    """The ``export NAME=value`` lines of a start script's stdout."""
    found: dict[str, str] = {}
    for line in text.splitlines():
        match = re.fullmatch(r"export ([A-Z][A-Z0-9_]*)=(.*)", line.strip())
        if match:
            found[match.group(1)] = shlex.split(match.group(2))[0] if match.group(2) else ""
    return found


def live_rejects_bad_query(run: Any) -> None:
    """``validate query --live`` fails for a query the tenant refuses, and says which.

    The session names the query (``bad_query``), a rule that is not in the repository (the file is
    removed afterwards) is written with it, and the tenant's own parser is what rejects it: the
    offline engine need not.
    """
    session = run.session
    base = session.make_rule(run.prefix, 9000)
    bad = dataclasses.replace(base, query=session.bad_query, name=f"{run.prefix} bad query")
    run.workspace.write_rule(bad, session.render_rule(bad))
    try:
        command = run.run(
            "validate",
            "query",
            "--live",
            "--platform",
            session.platform,
            "--file",
            f"objects/rules/{bad.uuid}.yaml",
        )
    finally:
        run.workspace.remove_rule(bad)
    run.expect(
        command.exit_code == 1,
        "a query the tenant refuses fails: exit 1",
        exit_code=command.exit_code,
    )
    run.expect(command.get("ok") is False, "validate query --live says it is not ok")
    run.expect(
        session.count(run.prefix + " bad query") == 0, "the check wrote nothing to the tenant"
    )


@dataclasses.dataclass(frozen=True)
class Product:
    """What a container target needs to know about its product."""

    #: ``elastic``: the directory under ``containers/``.
    directory: str
    #: The repository ``images.txt`` pins (``splunk/splunk``).
    repository: str
    #: The export that names the version that runs.
    version_variable: str
    #: Exports the target cannot do without; their presence means "a container is up".
    required: Sequence[str]
    #: Variables a start takes a port from: set to a free port unless the caller chose one.
    port_variables: Sequence[str] = ()
    #: Variables set for a start only (a workaround kept visible in the target).
    start_environment: Mapping[str, str] = dataclasses.field(default_factory=dict)

    @property
    def script_directory(self) -> Path:
        """``containers/<product>``."""
        return CONTAINERS / self.directory

    def full_version(self, minor: str) -> str:
        """The pinned full version of the *minor* line."""
        return pinned_version(self.script_directory / "images.txt", self.repository, minor)


def job_entry(name: str, product: Product, minor: str) -> dict[str, str]:
    """The workflow matrix's row for the target *name*: the product's directory, the full version
    ``start.sh`` takes and, when the product needs a variable only for its start, ``NAME=value``."""
    return {
        "target": name,
        "product": product.directory,
        "version": product.full_version(minor),
        "start_env": " ".join(f"{k}={v}" for k, v in product.start_environment.items()),
    }


def running(
    product: Product, minor: str, environ: Mapping[str, str] | None = None
) -> dict[str, str] | None:
    """The exports of a container of line *minor* already up (in the environment), else ``None``."""
    environ = os.environ if environ is None else environ
    if not all(environ.get(name) for name in product.required):
        return None
    version = environ.get(product.version_variable, "")
    if not (version == minor or version.startswith(minor + ".")):
        return None
    return {name: environ[name] for name in environ if name.startswith("E2E_")}


def prerequisites(product: Product, minor: str) -> str | None:
    """Why a target of *product* at *minor* cannot run here, or ``None``."""
    if (reason := docker_problem()) is not None:
        return reason
    if running(product, minor) is not None:
        return None
    if os.environ.get(START_VARIABLE) == "1":
        return None
    have = os.environ.get(product.version_variable)
    return (
        f"no {product.directory} {minor} container: "
        + (f"the one in the environment is {have}; " if have else "")
        + f"set {START_VARIABLE}=1 to start one, or eval containers/{product.directory}/start.sh"
    )


@contextlib.contextmanager
def container(context: AttachContext, product: Product, minor: str) -> Iterator[dict[str, str]]:
    """The exports of a container of line *minor*: the one that is up, or one started here.

    A container started here is stopped when the block ends, also when it raised, and also when the
    start itself failed half way (the script's own containers are removed by ``stop.sh``).
    """
    existing = running(product, minor)
    if existing is not None:
        context.log(f"using the {product.directory} {minor} container of the environment")
        yield existing
        return
    if os.environ.get(START_VARIABLE) != "1":
        raise RuntimeError(prerequisites(product, minor) or "no container")
    version = product.full_version(minor)
    environment = {**os.environ, **product.start_environment}
    for name in product.port_variables:
        environment.setdefault(name, str(free_port()))
    directory = product.script_directory
    stop = [str(directory / "stop.sh")]
    try:
        context.log(f"starting {product.directory} {version} (start.sh; minutes)")
        done = subprocess.run(
            ["bash", str(directory / "start.sh"), version],
            env=environment,
            stdout=subprocess.PIPE,
            text=True,
            check=False,
        )
        if done.returncode != 0:
            raise RuntimeError(f"{product.directory}/start.sh {version} exited {done.returncode}")
        exports = parse_exports(done.stdout)
        missing = [name for name in product.required if not exports.get(name)]
        if missing:
            raise RuntimeError(f"start.sh printed no {', '.join(missing)}")
        yield {**{k: v for k, v in environment.items() if k.startswith("E2E_")}, **exports}
    finally:
        context.log(f"stopping the {product.directory} container")
        subprocess.run(["bash", *stop], env=environment, check=False)
