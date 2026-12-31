"""Each point where the engine departs from the reference, as a small patch of the reference that
gives the engine's present rule for that point.

``generate.py --explain`` excuses a result of the engine only when the reference, with one or two of
these patched in, gives that very result. So a patch changes one rule and nothing else, and it goes
with the departure: ``tests/differential.rs`` holds a smallest case of each in ``known.jsonl`` and
fails when the engine stops showing it.

A ``cap`` is how many of 1,000 generated cases the departure may excuse: some twice what it takes,
and 2 for one that takes less than one.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from typing import Any


class Lacks(Exception):
    """What a patched reference says where the engine says that it lacks something."""


@dataclass(frozen=True)
class Departure:
    name: str
    issue: str
    why: str
    cap: int
    patch: Callable[[Any], None]


DEPARTURES: list[Departure] = []


def departure(issue: str, cap: int) -> Callable:
    """A departure of the function's name, whose docstring says what the engine does."""

    def add(patch: Callable[[Any], None]) -> Callable[[Any], None]:
        name = patch.__name__.replace("_", "-")
        DEPARTURES.append(Departure(name, issue, patch.__doc__ or "", cap, patch))
        return patch

    return add


def function(mir: Any, of: tuple[str, ...], then: Callable) -> None:
    """Patch ``Run.function`` for the calls of these names: ``then(run, inner, name, term, args,
    scope)``, where ``inner`` is what it was."""
    inner = mir.Run.function

    def patched(run: Any, name: str, term: dict, args: list, scope: Any) -> Any:
        if name not in of:
            return inner(run, name, term, args, scope)
        return then(run, inner, name, term, args, scope)

    mir.Run.function = patched


BY_NAME = {d.name: d for d in DEPARTURES}
