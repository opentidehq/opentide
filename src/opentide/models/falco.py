"""The Tide models of ``opentide.models.falco``: the Rust classes (ADR 0011).

An organisation's Falco macro or list (``falco::1.0``, draft; RFC 0029). Each class is
the frozen Rust model of the same name (``opentide._native.models``).
"""

from __future__ import annotations

from opentide._native.models import (
    FalcoBody,
    FalcoConfigurations,
    FalcoDefinition,
    FalcoSysdig,
)

__all__ = [
    "FalcoBody",
    "FalcoConfigurations",
    "FalcoDefinition",
    "FalcoSysdig",
]
