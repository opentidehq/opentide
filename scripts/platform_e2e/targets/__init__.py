"""The registry of targets: every module of this package defines ``TARGETS``, a list of instances.

A new target is a new module here (``elastic_container.py``); nothing else is registered by hand.
"""

from __future__ import annotations

import importlib
import pkgutil
from pathlib import Path

from harness import Target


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
