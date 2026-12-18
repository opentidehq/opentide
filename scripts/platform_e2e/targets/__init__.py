"""The registry of targets: every module of this package defines ``TARGETS``, a list of instances.

A new target is a new module here (``elastic_container.py``); nothing else is registered by hand.
A module that defines no ``TARGETS`` (``_containers.py``, shared code) is imported and ignored.

**Groups.** ``run.py --target <group>`` runs every member of a group, which is how the workflow
names a job's targets without listing them. A target is in the groups its ``groups`` attribute
names: ``containers`` and its product (``elastic``, ``splunk``, ``graylog``).
"""

from __future__ import annotations

import importlib
import pkgutil
from pathlib import Path

from harness import Target

#: The groups of the container targets, known even when a product has no target yet, so that a
#: job that runs the group is not a usage error (an empty group runs nothing and passes).
KNOWN_GROUPS = ("containers", "elastic", "splunk", "graylog")


def registry() -> dict[str, Target]:
    """Every registered target by name; a module that cannot be imported is reported by name."""
    found: dict[str, Target] = {}
    for info in pkgutil.iter_modules([str(Path(__file__).parent)]):
        module = importlib.import_module(f"targets.{info.name}")
        for target in getattr(module, "TARGETS", []):
            if target.name in found:
                raise RuntimeError(
                    f"target {target.name!r} is registered twice (module {info.name})"
                )
            found[target.name] = target
    return found


def groups_of(target: Target) -> tuple[str, ...]:
    """The groups *target* is in: its ``groups`` attribute."""
    return tuple(dict.fromkeys(target.groups))


def groups(found: dict[str, Target]) -> dict[str, list[str]]:
    """Every group, known or declared, to the sorted names of its members."""
    members: dict[str, list[str]] = {group: [] for group in KNOWN_GROUPS}
    for name, target in found.items():
        for group in groups_of(target):
            members.setdefault(group, []).append(name)
    return {group: sorted(names) for group, names in members.items()}


def expand(names: list[str], found: dict[str, Target]) -> tuple[list[str], list[str]]:
    """*names* (targets, groups, ``all``) as target names in order without repeats, and the
    names that are neither a target nor a group."""
    by_group = groups(found)
    expanded: list[str] = []
    unknown: list[str] = []
    for name in names:
        if name == "all":
            expanded.extend(sorted(found))
        elif name in found:
            expanded.append(name)
        elif name in by_group:
            expanded.extend(by_group[name])
        else:
            unknown.append(name)
    return list(dict.fromkeys(expanded)), unknown
