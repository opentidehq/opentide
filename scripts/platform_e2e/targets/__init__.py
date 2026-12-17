"""The registry of targets: every module of this package defines ``TARGETS``, a list of instances.

A new target is a new module here (``elastic_container.py``); nothing else is registered by hand.
A module that defines no ``TARGETS`` (``_containers.py``, shared code) is imported and ignored.

**Groups.** ``run.py --target <group>`` runs every member of a group, which is how the workflow
names a job's targets without listing them. A target is in a group when

* its name ends in ``-stand-in``: group ``stand-ins`` (a tenant of ``tests/cassettes/*/tenant.py``);
* its name ends in ``-tenant``: group ``real-tenants`` (a real tenant that secrets reach: it is
  skipped, never failed, when its secrets are missing);
* its ``groups`` attribute names it (``containers`` and the product, ``elastic``, for the container
  targets).

So a new stand-in or real-tenant target joins its group by its name alone; nothing here changes.
"""

from __future__ import annotations

import importlib
import pkgutil
from pathlib import Path

from harness import Target

#: Groups that exist even when no target is in one yet, so that a job that runs the group is not a
#: usage error on the day before its first member lands (an empty group runs nothing and passes).
KNOWN_GROUPS = ("stand-ins", "real-tenants", "containers", "elastic", "splunk", "graylog")

#: Name suffix to the group it gives.
SUFFIX_GROUPS = {"-stand-in": "stand-ins", "-tenant": "real-tenants"}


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
    """The groups *target* is in: the ones its name gives, then its ``groups``."""
    named = [group for suffix, group in SUFFIX_GROUPS.items() if target.name.endswith(suffix)]
    return tuple(dict.fromkeys([*named, *target.groups]))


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
