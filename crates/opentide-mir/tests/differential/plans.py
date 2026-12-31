"""Plans: every node of the text, nested a few deep.

A plan is built as a source with stages on it. Each builder gives the node and a :class:`Table`
that says what the rows hold, so that the next stage reads columns that are there.

Where order matters (``keep``, ``window``, ``session``, ``scan``, ``sequence``, ``first``,
``last``, ``list``), an order mostly ends in the columns that tell rows apart, so that most cases
have one answer. The rest leave ties to the engine, as do ``any``, ``max_groups``, ``apply`` with a
``max``, ``pick: one``, ``ties: pick``, the numbering of sessions and a ``list`` or ``set`` without
an order. A column named ``bag…`` is such a list: the two sides compare it without its order.
"""

from __future__ import annotations

import json
from collections.abc import Callable
from dataclasses import dataclass, field, replace
from typing import Any

from terms import Scope, constant, made, predicate, term
from values import FIELDS, KEYS, TIMES, Gen, clock, references

OWN = {"$time": "time", "$arrived": "time", "$id": "str", "$source": "str"}
# The nodes after which a row may have no `$time`.
MAY_LOSE_TIME = (
    "join",
    "union",
    "values",
    "fill",
    "group",
    "ref",
    "box",
    "sequence",
    "path",
    "apply",
)


@dataclass
class Table:
    """What the rows of a plan hold, and which columns tell them apart."""

    columns: dict[str, str]
    unique: list[str] | None = None

    def with_columns(self, more: dict[str, str], unique: list[str] | None = None) -> Table:
        return Table({**self.columns, **more}, self.unique if unique is None else unique)


@dataclass
class Plans:
    """The named plans of a module, and what a plan is built in."""

    g: Gen
    rule: bool = False
    stream: bool = False
    plans: dict[str, dict] = field(default_factory=dict)
    once: list[str] = field(default_factory=list)

    def scope(self, table: Table, depth: int) -> Scope:
        return Scope(table.columns, runs=self.rule, scalar=self.scalar if depth > 0 else None)

    def scalar(self, outer: Scope, depth: int) -> dict:
        """A one-row plan as a term: a lookup by a key, or an aggregate over a source."""
        g = self.g
        node, table = self.source()
        out: dict[str, Any] = {}
        if g.chance(0.5):
            name = g.fresh("p")
            out["params"] = [[name, term(g, replace(outer, scalar=None), "key", 0)]]
            node = {
                "node": "filter",
                "input": node,
                "where": {
                    "test": {"field": g.pick(["u", "v"])},
                    "op": "eq",
                    "values": [{"param": name}],
                    "missing": False,
                },
            }
        # One row or none. Of several "the engine picks", for each row it is read for, which is
        # more results than the reference can be asked for.
        node, table = self.group(node, table, 0, keys=0)
        if not table.columns:
            table = Table({"u": "key"})
        out = {
            "scalar": node,
            "column": g.pick([c for c in table.columns if not c.startswith("bag")] or ["n"]),
            **out,
        }
        return out

    # Where rows come from

    def source(self) -> tuple[dict, Table]:
        g = self.g
        name: Any = g.weighted(
            [
                (14, "events"),
                (1, ["events", "other"]),
                (1, "events*"),
                (1, ["events*", "-events_old"]),
                (1, "*"),
                (1, ["*", "-other", "-alerts:*"]),
            ]
        )
        node: dict[str, Any] = {"node": "source", "name": name}
        if g.chance(0.08):
            node["clock"] = g.option(g.pick(["time", "arrived"]), ["time", "arrived"], 0.15)
        if g.chance(0.08):
            window = g.pick(["run", "all", "between"])
            if window == "between":
                first, last = (self.bound() for _ in range(2))
                node["window"] = {"from": first, "to": last}
            else:
                node["window"] = window
        columns = {**FIELDS, **OWN}
        return node, Table(columns, ["$id"])

    def bound(self) -> dict:
        g = self.g
        if self.rule and not self.stream and g.chance(0.4):
            return {"run": g.pick(["start", "end", "now"])}
        return {"const": clock(g.pick([0, 10, 20, 30, 45, 59, 60])), "type": "time"}

    def reference(self) -> tuple[dict, Table]:
        g = self.g
        name = g.fresh("tbl")
        references(g, name)
        node = {
            "node": "reference",
            "name": name,
            "columns": g.pick([["u", "r"], ["u"], ["u", "gone"]]),
        }
        return node, Table({"u": "key", "r": "int", "s": "str", "v": "key"})

    def values(self) -> tuple[dict, Table]:
        g = self.g
        kinds = g.pick([["key", "int"], ["key", "str", "any"], ["int"]])
        columns = [
            g.pick(["u", "n", "x", "s", "k"]) + str(i) if i else "u" for i in range(len(kinds))
        ]
        rows = [[constant(g, kind) for kind in kinds] for _ in range(g.pick([0, 1, 2, 3]))]
        return {"node": "values", "columns": columns, "rows": rows}, Table(
            dict(zip(columns, kinds, strict=True))
        )

    def alerts(self) -> tuple[dict, Table]:
        g = self.g
        node: dict[str, Any] = {"node": "alerts", "rule": "r"}
        if g.chance(0.3):
            node["window"] = g.pick(["run", "all"])
        if g.chance(0.2):
            node["clock"] = g.pick(["time", "arrived"])
        return node, Table({**FIELDS, **OWN}, ["$id"])

    # Keys and orders

    def key(self, table: Table, depth: int) -> dict:
        g = self.g
        scope = self.scope(table, 0)
        keys = [
            c
            for c, k in table.columns.items()
            if k in ("key", "int", "bool") and not c.startswith("$")
        ]
        if keys and g.chance(0.6):
            return {"field": g.pick(keys)}
        lists = [c for c, k in table.columns.items() if k in ("list", "any", "map")]
        if lists and g.chance(0.45):
            return {"field": g.pick(lists)}
        if g.chance(0.25):
            of = term(g, scope, "key", 0)
            if g.chance(0.5):
                return {"call": "lower", "args": [of], "case": g.pick(["ascii", "simple", "full"])}
            return {"call": "cast", "args": [of], "to": "string"}
        return term(g, scope, g.pick(["key", "key", "int", "any", "str", "time", "num"]), depth)

    def keyed(
        self, out: dict, keys: int, each: bool, every: bool = False, always: bool = False
    ) -> None:
        """The key options of a node: ``missing_key`` is required where there is a key."""
        g = self.g
        missing = ["same", "drop", "alone"]
        if keys or always:
            out["missing_key"] = g.option(g.pick(missing), missing)
        allowed = ["whole", "missing"] + (["each"] if each else []) + (["every"] if every else [])
        if g.chance(0.4):
            # `every` stands on a `group` alone, among the candidates of an open value too.
            # A `list_key` is never open with no known candidate.
            out["list_key"] = g.option(g.pick(allowed), allowed, unknown=False)

    def order_key(self, by: dict) -> dict:
        g = self.g
        return {
            "by": by,
            "dir": g.option(g.pick(["asc", "desc"]), ["asc", "desc"]),
            "missing": g.option(g.pick(["first", "last"]), ["first", "last"]),
        }

    def order(
        self, table: Table, total: float = 0.85, keys: int | None = None, first: dict | None = None
    ) -> tuple[list[dict], bool]:
        """An order, and whether it tells all rows apart."""
        g = self.g
        scope = self.scope(table, 0)
        many = g.pick([0, 1, 1, 2]) if keys is None else keys
        out = [self.order_key(first)] if first else []
        out += [
            self.order_key(
                term(
                    g,
                    scope,
                    g.pick(["any", "num", "time", "str", "int", "key"]),
                    g.pick([0, 0, 0, 1]),
                )
            )
            for _ in range(many)
        ]
        whole = bool(table.unique is not None and g.chance(total))
        if whole:
            out += [self.order_key({"field": c}) for c in table.unique or []]
        return out, whole

    def opened_order(self, order: list[dict]) -> Any:
        g = self.g
        if g.chance(0.02) and order:
            return g.opened(
                [order, [{**k, "dir": "desc" if k["dir"] == "asc" else "asc"} for k in order]]
            )
        return order

    # Aggregates

    def aggregates(
        self, table: Table, many: int, window: bool
    ) -> tuple[list[dict], dict[str, str]]:
        g = self.g
        out, columns = [], {}
        kinds = [
            "count",
            "count",
            "distinct",
            "sum",
            "avg",
            "min",
            "max",
            "variance",
            "percentile",
            "first",
            "last",
            "any",
            "list",
            "set",
            "stdev",
        ]
        if window:
            kinds += ["row_number", "rank", "lag", "lead"] * 2
        for _ in range(many):
            kind = g.pick(kinds)
            agg, name, of_kind = self.aggregate(table, kind)
            out.append(agg)
            columns[name] = of_kind
        return out, columns

    def aggregate(self, table: Table, kind: str) -> tuple[dict, str, str]:
        g = self.g
        scope = self.scope(table, 0)
        name = g.fresh("a")
        agg: dict[str, Any] = {"name": name, "agg": kind}
        gives = {
            "count": "int",
            "distinct": "int",
            "row_number": "int",
            "rank": "int",
            "list": "list",
            "set": "list",
        }.get(kind, "num" if kind in ("sum", "avg", "stdev", "variance", "percentile") else "any")
        # `row_number`, `rank`, `lag` and `lead` count places, and take no `where`.
        if kind not in ("row_number", "rank", "lag", "lead") and g.chance(0.15):
            agg["where"] = predicate(g, scope, 1)
        if kind in ("row_number", "rank"):
            return agg, name, gives
        if kind != "count" or g.chance(0.5):
            wanted = {
                "sum": "num",
                "avg": "num",
                "variance": "num",
                "stdev": "num",
                "percentile": "num",
            }.get(kind, "any")
            if g.chance(0.15):
                wanted = g.pick(["any", "dur", "time", "str", "list"])
            elif wanted == "num" and g.chance(0.4):
                wanted = "int"
            agg["of"] = term(g, scope, wanted, g.pick([0, 0, 0, 1]))
            gives = gives if gives != "any" else wanted
            if g.chance(0.15):
                agg["elements"] = "each"
        if kind in ("sum", "avg", "min", "max") and g.chance(0.2):
            agg["empty"] = g.pick(["missing", 0, -1, 1.5, "none", True])
        if kind in ("list", "set"):
            if g.chance(0.2):
                agg["empty"] = g.pick(["list", "missing"])
            if g.chance(0.6):
                first = {"element": "value"} if g.chance(0.6) else None
                order, whole = self.order(table, 0.8, None if not first else 0, first)
                agg["order"] = self.opened_order(order)
                by_value = bool(first)
            else:
                by_value = whole = False
            if g.chance(0.15):
                agg["max"] = g.limit(g.pick([0, 1, 2, 3]), 4)
            if not (by_value or whole):
                # Which values `max` keeps is the engine's pick too.
                agg.pop("max", None)
                name = agg["name"] = g.fresh("bag")
        if kind in ("variance", "stdev"):
            agg["over"] = g.option(g.pick(["sample", "population"]), ["sample", "population"])
            if g.chance(0.3):
                agg["one"] = g.pick(["missing", 0])
        if kind == "percentile":
            agg["p"] = g.pick([0, 1, 25, 33.3, 50, 66.7, 90, 99, 100])
            agg["method"] = g.option(g.pick(["nearest", "linear"]), ["nearest", "linear"])
        if kind in ("first", "last"):
            agg["order"], _ = self.order(table, 0.9)
        if kind in ("first", "last") and g.chance(0.3):
            agg["skip_missing"] = g.chance(0.4)
        if kind in ("lag", "lead") and g.chance(0.6):
            agg["offset"] = g.pick([1, 1, 2, 5])
        if g.chance(0.03) and kind in ("distinct", "percentile", "count"):
            said = [{}, {"exact_up_to": 100}, {"close_up_to": 10}]
            said += [{"side": "low"}, {"typical": 2}]
            # `rank_within` is a `percentile`'s alone.
            if kind == "percentile":
                said.append({"rank_within": 1})
            agg["estimate"] = g.pick(said)
        return agg, name, gives

    # Stages

    def filter(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        out = {
            "node": "filter",
            "input": node,
            "where": predicate(self.g, self.scope(table, depth), self.g.pick([1, 2, 3])),
        }
        if self.g.chance(0.05):
            out["from"] = self.g.pick(["rule", "default", "engine"])
        return out, table

    def map(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        g = self.g
        scope = self.scope(table, depth)
        new: dict[str, str] = {}
        sets = []
        for _ in range(g.pick([1, 1, 2, 3])):
            kind = g.pick(
                ["str", "int", "num", "bool", "list", "map", "time", "dur", "ip", "any", "key"]
            )
            name = g.pick(list(FIELDS)) if g.chance(0.15) else g.fresh("c")
            if name in new:
                continue
            new[name] = kind
            sets.append([name, term(g, scope, kind, g.pick([1, 2, 2, 3]))])
        out: dict[str, Any] = {"node": "map", "input": node, "set": sets}
        stay = dict(table.columns)
        if g.chance(0.25):
            visible = [c for c in table.columns if not c.startswith("$")]
            some = [c for c in visible if g.chance(0.4)]
            if g.chance(0.3):
                some += g.pick([["$id"], ["$time", "$id"], ["$source"]])
            patterns = [
                g.pick(["*", "u*", "a*", "*g*", "b", "c*", "*1", "n", "*.*", "$*"])
                for _ in range(g.pick([0, 1, 2]))
            ]
            side = g.pick(["keep", "drop"])
            if g.chance(0.6):
                out[side] = some
            if side not in out or g.chance(0.5):
                out[f"{side}_like"] = patterns

            def has(column: str) -> bool:
                like = (
                    ()
                    if column.startswith("$") and not column.startswith("$$")
                    else out.get(f"{side}_like", ())
                )
                return column in out.get(side, ()) or any(_matches(column, p) for p in like)

            stay = {c: k for c, k in table.columns.items() if has(c) == (side == "keep")}
        unique = (
            table.unique
            if table.unique is not None and all(c in stay and c not in new for c in table.unique)
            else None
        )
        return out, Table({**stay, **new}, unique)

    def expand(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        g = self.g
        lists = [c for c, k in table.columns.items() if k in ("list", "map", "any")]
        names = [
            g.pick(lists) if lists and g.chance(0.85) else g.pick(list(table.columns) or ["l"])
        ]
        if g.chance(0.3):
            names.append(g.pick(lists or ["l"]))
        columns = []
        for name in dict.fromkeys(names):
            columns.append([name, name if g.chance(0.5) else g.fresh("e")])
        out: dict[str, Any] = {"node": "expand", "input": node, "columns": columns}
        out["missing"] = g.option(g.pick(["drop", "keep"]), ["drop", "keep"])
        out["empty"] = g.option(g.pick(["drop", "keep"]), ["drop", "keep"])
        if g.chance(0.3):
            out["maps"] = g.option(g.pick(["one", "entries"]), ["one", "entries"])
        unique = None
        if g.chance(0.6):
            out["index"] = g.fresh("i")
            if table.unique is not None:
                unique = [*table.unique, out["index"]]
        new = {after: "any" for _, after in columns}
        if "index" in out:
            new[out["index"]] = "int"
        if unique and any(c in new and c != out.get("index") for c in unique):
            unique = None
        return out, Table({**table.columns, **new}, unique)

    def hop(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        g = self.g
        scope = self.scope(table, depth)
        if g.chance(0.85):
            time = (
                {"field": "$time"}
                if "$time" in table.columns
                else {"const": g.pick(TIMES[:4]), "type": "time"}
            )
        else:
            time = made(term(g, scope, "time", 1), "time")
        size, step = g.pick(
            [
                ("10m", "5m"),
                ("20m", "10m"),
                ("15m", "15m"),
                ("1h", "20m"),
                ("5m", "10m"),
                ("7m", "3m"),
            ]
        )
        out: dict[str, Any] = {
            "node": "hop",
            "input": node,
            "time": time,
            "size": g.limit(size, "30m"),
            "step": g.limit(step, "9m"),
        }
        start, end = g.fresh("hs"), g.fresh("he")
        out["as"] = [start, end]
        if g.chance(0.25):
            out["origin"] = {"const": g.pick(TIMES[:4]), "type": "time"}
        if self.rule and not self.stream and g.chance(0.4):
            out["partial"] = g.option(g.pick(["keep", "drop"]), ["keep", "drop"])
        unique = [*table.unique, start] if table.unique is not None else None
        return out, table.with_columns({start: "time", end: "time"}, unique)

    def union(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        g = self.g
        inputs, tables = [node], [table]
        for _ in range(g.pick([0, 1, 1, 2])):
            other, more = self.plan(depth - 1)
            inputs.append(other)
            tables.append(more)
        out: dict[str, Any] = {"node": "union", "inputs": inputs}
        columns: dict[str, str] = {}
        for one in tables:
            columns.update(one.columns)
        unique = None
        if g.chance(0.6):
            out["tag"] = g.fresh("tag")
            columns[out["tag"]] = "int"
            if all(one.unique is not None for one in tables):
                unique = [out["tag"], *dict.fromkeys(c for one in tables for c in one.unique or [])]
        return out, Table(columns, unique)

    def group(
        self, node: dict, table: Table, depth: int, keys: int | None = None
    ) -> tuple[dict, Table]:
        g = self.g
        many = g.pick([0, 1, 1, 1, 2]) if keys is None else keys
        named = []
        columns: dict[str, str] = {}
        for _ in range(many):
            key = self.key(table, g.pick([0, 0, 1]))
            name = (
                key["field"]
                if "field" in key and key["field"] not in columns and g.chance(0.6)
                else g.fresh("k")
            )
            while name in columns:
                name = g.fresh("k")
            named.append([name, key])
            columns[name] = table.columns.get(key.get("field", ""), "key")
        aggs, more = self.aggregates(table, g.pick([0, 1, 2, 2, 3, 4]), False)
        # A variance over the population differs from a sample's by more than rounding only over
        # several values: now and then all the rows are one group, and the values a field's.
        for agg in aggs:
            if (
                agg["agg"] == "variance"
                and "of" in agg
                and table.columns.get("n")
                and g.chance(0.5)
            ):
                agg["of"] = {"field": "n"}
                agg.pop("elements", None)
                agg.pop("where", None)
                named.clear()
                columns.clear()
        out: dict[str, Any] = {"node": "group", "input": node, "keys": named, "aggs": aggs}
        self.keyed(out, len(named), True, True)
        # A repeated value is counted again only where something counts.
        lists = [c for c, k in table.columns.items() if k in ("list", "any")]
        if "every" in str(out.get("list_key")) and lists:
            named.append([g.fresh("k"), {"field": g.pick(lists)}])
            columns[named[-1][0]] = "key"
            counted = g.fresh("a")
            aggs.append({"name": counted, "agg": "count"})
            more[counted] = "int"
            out.setdefault("missing_key", "same")
        if not named or g.chance(0.1):
            out["on_empty"] = g.option(g.pick(["row", "none"]), ["row", "none"])
        if g.chance(0.08):
            out["past"] = g.pick(["whole", "partial"])
            # Under `partial` the groups that stay "may lack rows", any of them, which the
            # reference never does: so no group is cut there.
            out["max_groups"] = g.limit(g.pick([0, 1, 2]), 3) if out["past"] == "whole" else 1000
        columns.update(more)
        return out, Table(columns, [name for name, _ in named])

    def window(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        g = self.g
        scope = self.scope(table, depth)
        partition = [self.key(table, 0) for _ in range(g.pick([0, 1, 1, 2]))]
        frame_kind = g.pick(["all", "rows", "rows", "span", "span"])
        first = None
        frame: Any = "all"
        if frame_kind == "rows":
            frame = {"rows": [g.pick([None, -3, -2, -1, 0, 1]), g.pick([None, -1, 0, 1, 2, 4])]}
        elif frame_kind == "span":
            of = (
                {"field": "$time"}
                if "$time" in table.columns and g.chance(0.6)
                else term(g, scope, g.pick(["time", "num", "int", "dur"]), 0)
            )
            timed = of.get("field") == "$time" or table.columns.get(of.get("field", "")) in (
                "time",
                "dur",
            )
            if of.get("field") != "$time":
                of = made(of, "time" if timed else "real")
            edges = (
                [None, "-10m", "-1m", "0s", "5m", "1h"] if timed else [None, -10, -1.5, -1, 0, 1, 2]
            )
            frame = {
                "span": [g.pick(edges), g.pick(edges)],
                "of": of,
                "edges": g.option(g.pick(["[]", "[)", "(]", "()"]), ["[]", "[)", "(]", "()"]),
            }
            if g.chance(0.3):
                frame["rows"] = [g.pick([None, -2, -1, 0]), g.pick([None, 0, 1])]
            first = of
        order, _ = self.order(table, 0.85, None, first if g.chance(0.6) else None)
        aggs, more = self.aggregates(table, g.pick([1, 1, 2, 3]), True)
        out: dict[str, Any] = {
            "node": "window",
            "input": node,
            "partition": partition,
            "order": self.opened_order(order),
            "frame": frame,
            "aggs": aggs,
        }
        self.keyed(out, len(partition), False)
        if g.chance(0.2):
            reset = {}
            if g.chance(0.6):
                reset["before"] = predicate(g, scope, 1)
            if g.chance(0.6):
                reset["after"] = predicate(g, scope, 1)
            out["reset"] = reset or {"before": predicate(g, scope, 1)}
        return out, table.with_columns(more)

    def session(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        g = self.g
        scope = self.scope(table, depth)
        partition = [self.key(table, 0) for _ in range(g.pick([0, 1, 1]))]
        timed = "$time" in table.columns and g.chance(0.85)
        time = {"field": "$time"} if timed else term(g, scope, g.pick(["time", "num", "int"]), 0)
        kind = table.columns.get(time.get("field", ""), "")
        if not timed:
            time = made(time, "duration" if kind in ("time", "dur") else "real")
        order, _ = self.order(table, 0.85, 0, time)
        lengths: list = (
            ["1m", "5m", "10m", "30m", "0s"] if kind in ("time", "dur") else [0, 1, 2, 5, 1.5]
        )
        out: dict[str, Any] = {
            "node": "session",
            "input": node,
            "partition": partition,
            "order": self.opened_order(order),
            "time": time,
            "as": g.fresh("sp" if partition else "sn"),
        }
        if g.chance(0.5):
            out["max_gap"] = g.limit(g.pick(lengths), lengths[1])
            # The reference takes no distance from the row before once a
            # session's first row has no time, though that is only for
            # `max_span`: where a time may be missing, it is made never to be.
            if not timed or any(f'"node": "{n}"' in json.dumps(node) for n in MAY_LOSE_TIME):
                if timed:
                    zero = {"const": "2026-01-01T00:00:00Z", "type": "time"}
                elif kind in ("time", "dur"):
                    zero = {"const": "0s", "type": "duration"}
                else:
                    zero = {"const": 0}
                out["time"] = {"call": "coalesce", "args": [time, zero]}
        if g.chance(0.3):
            out["max_span"] = g.limit(g.pick(lengths), lengths[2])
        if g.chance(0.25):
            out["max_rows"] = g.limit(g.pick([1, 2, 3]), 4)
        if "max_gap" in out or "max_span" in out or g.chance(0.2):
            out["edge"] = g.option(g.pick(["stays", "splits"]), ["stays", "splits"])
        if g.chance(0.25):
            out["starts"] = predicate(g, scope, 1)
        if g.chance(0.25):
            out["ends"] = predicate(g, scope, 1)
        more = {out["as"]: "int"}
        if g.chance(0.4):
            out["first"] = g.fresh("sf")
            more[out["first"]] = "time" if timed else "num"
        self.keyed(out, len(partition), False)
        return out, table.with_columns(more)

    def scan(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        g = self.g
        partition = [self.key(table, 0) for _ in range(g.pick([0, 1, 1]))]
        order, _ = self.order(
            table, 0.9, None, {"field": "$time"} if "$time" in table.columns else None
        )
        count, seen = g.fresh("state"), g.fresh("seen")
        state = [
            [count, {"const": g.pick([0, 0, 1, None])}],
            [seen, {"const": g.pick([None, "", []])}],
        ]
        inner = self.scope(table.with_columns({count: "int", seen: "any"}), depth)
        steps = []
        for _ in range(g.pick([1, 2, 2, 3])):
            set_ = []
            if g.chance(0.85):
                set_.append(
                    [
                        count,
                        {"call": "add", "args": [{"field": count}, {"const": 1}]}
                        if g.chance(0.6)
                        else term(g, inner, "int", 2),
                    ]
                )
            if g.chance(0.4):
                set_.append([seen, term(g, inner, "any", 1)])
            steps.append(
                {"when": predicate(g, inner, 1) if g.chance(0.7) else {"lit": True}, "set": set_}
            )
        emit = {"lit": True} if g.chance(0.4) else predicate(g, inner, 1)
        out: dict[str, Any] = {
            "node": "scan",
            "input": node,
            "partition": partition,
            "order": self.opened_order(order),
            "state": state,
            "steps": steps,
            "emit": emit,
        }
        self.keyed(out, len(partition), False)
        return out, table.with_columns({count: "int", seen: "any"})

    def fill(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        g = self.g
        timed = "$time" in table.columns
        if timed and g.chance(0.75):
            # The usual shape: a count per bin, and then the bins that have none.
            keys = [["u", {"field": "u"}]] if "u" in table.columns and g.chance(0.6) else []
            axis, count = g.fresh("tb"), g.fresh("a")
            width = g.pick(["10m", "20m", "15m"])
            node = {
                "node": "group",
                "input": node,
                "keys": [
                    *keys,
                    [axis, {"call": "bin", "args": [{"field": "$time"}], "width": width}],
                ],
                "aggs": [{"name": count, "agg": "count"}],
                "missing_key": g.pick(["same", "drop"]),
            }
            table = Table(
                {**{k: "key" for k, _ in keys}, axis: "time", count: "int"},
                [k for k, _ in keys] + [axis],
            )
            names, step = [k for k, _ in keys], g.pick([width, width, "5m", "25m"])
            low = {"const": clock(g.pick([0, 0, 10, 15])), "type": "time"}
            high = {"const": clock(g.pick([30, 45, 60, 5])), "type": "time"}
        else:
            numbers = [
                c for c, k in table.columns.items() if k in ("int", "num") and not c.startswith("$")
            ]
            axis = g.pick(numbers) if numbers and g.chance(0.85) else g.fresh("ax")
            names = [
                c for c, k in table.columns.items() if k == "key" and g.chance(0.4) and c != axis
            ]
            step = g.pick([1, 2, 5, 0.5, 1.5])
            low = {"const": g.pick([0, 0, 1, -2, 0.5, None, "0"])}
            high = {"const": g.pick([0, 3, 6, 10, 2.5, None])}
        if g.chance(0.12):
            low = g.pick(
                [
                    {"const": "1h", "type": "duration"},
                    {"run": "start"} if self.rule else {"const": None},
                    low,
                ]
            )
        if g.chance(0.08):
            high = {"const": "3h", "type": "duration"}
        out: dict[str, Any] = {
            "node": "fill",
            "input": node,
            "keys": names,
            "axis": axis,
            "from": low,
            "to": high,
            "step": g.limit(step, "30m" if isinstance(step, str) else 3),
        }
        more: dict[str, str] = {}
        sets = []
        for name in g.pick([[], ["a"], ["a", "b"]]):
            column = (
                g.pick(
                    [
                        c
                        for c in table.columns
                        if c != axis and c not in names and not c.startswith(("$", "bag"))
                    ]
                    or [name]
                )
                if g.chance(0.7)
                else g.fresh("f")
            )
            if column not in more:
                more[column] = "int"
                sets.append(
                    [
                        column,
                        {"const": 0} if g.chance(0.7) else term(g, self.scope(table, 0), "any", 1),
                    ]
                )
        out["set"] = sets
        if not names or g.chance(0.1):
            out["on_empty"] = g.option(g.pick(["row", "none"]), ["row", "none"])
        return out, table.with_columns({axis: table.columns.get(axis, "num"), **more})

    def keep(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        g = self.g
        per = [self.key(table, 0) for _ in range(g.pick([0, 0, 1, 1, 2]))]
        order, _ = self.order(table, 0.8)
        if g.chance(0.05):
            order = []
        past = g.weighted([(12, None), (2, "cut"), (1, "fail"), (1, "off")])
        out: dict[str, Any] = {
            "node": "keep",
            "input": node,
            "n": g.limit(g.pick([0, 1, 1, 2, 3, 5]), 2),
            "order": self.opened_order(order),
        }
        if per or g.chance(0.3):
            out["per"] = per
            self.keyed(out, len(per), False)
        if g.chance(0.3):
            out["ties"] = g.option(g.pick(["pick", "all"]), ["pick", "all"])
        if past:
            out["past"] = g.option(past, ["cut", "fail", "off"])
        return out, table

    def join(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        g = self.g
        right, other = self.plan(depth - 1) if g.chance(0.85) else self.reference()
        kind = g.pick(["inner", "left", "right", "full", "semi", "anti"])
        on = []
        for _ in range(g.pick([0, 1, 1, 1, 2])):
            a = self.key(table, 0)
            shared = a.get("field") in other.columns
            on.append([a, a if shared and g.chance(0.6) else self.key(other, 0)])
        out: dict[str, Any] = {"node": "join", "kind": kind, "left": node, "right": right, "on": on}
        self.keyed(out, len(on), True)
        if g.chance(0.25):
            scope = Scope({}, sides={"left": table.columns, "right": other.columns}, runs=self.rule)
            out["where"] = predicate(g, scope, 2)
        names: dict[str, str] = {}
        if g.chance(0.6):
            for column in other.columns:
                if column in (other.unique or []) and g.chance(0.85):
                    names[column] = g.fresh("r") + column.lstrip("$")
                elif (
                    column in table.columns
                    and not column.startswith(("$", "bag"))
                    and g.chance(0.2)
                ):
                    names[column] = g.fresh("r") + column
                elif g.chance(0.05) and not column.startswith(("$", "bag")):
                    # Onto a column the row may have already.
                    target = g.pick(list(other.columns))
                    if (
                        target not in names
                        and target not in names.values()
                        and not target.startswith(("$", "bag"))
                    ):
                        names[column] = target
            if len(set(names.values())) != len(names):
                names = {}
        if names:
            out["names"] = names
        if g.chance(0.25):
            out["clash"] = g.option(g.pick(["left", "right"]), ["left", "right"])
        if kind in ("semi", "anti"):
            return out, table
        renamed = {names.get(c, c): k for c, k in other.columns.items()}
        unique = None
        if table.unique is not None and other.unique is not None:
            theirs = [names.get(c, c) for c in other.unique]
            if all(c not in table.columns for c in theirs):
                unique = [*table.unique, *theirs]
        return out, Table({**renamed, **table.columns}, unique)

    def sequence(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        g = self.g
        if "$time" not in table.columns or g.chance(0.2):
            node, table = self.source()
        many = g.pick([1, 2, 2, 2, 3])
        forbidden = g.pick(range(many + 1)) if g.chance(0.25) else None
        keys = g.pick([0, 0, 0, 1, 1, 2])
        key_names = [g.pick(["u", "v", "n", "l", "x"]) for _ in range(keys)]
        steps: list[dict] = []
        wanted: list[tuple[str, Table]] = []
        total = many + (forbidden is not None)
        for i in range(total):
            forbid = i == forbidden
            inner, other = (
                (node, table)
                if g.chance(0.5)
                else self.plan(min(depth - 1, 1))
                if g.chance(0.3)
                else self.source()
            )
            # "Two rows are the same row when the same events stand behind them", and of such the
            # reference takes one, where the engine picks: each row has its own event.
            if "$time" not in other.columns or not one_row_each(inner):
                inner, other = self.source()
            # Most steps take every event: a sequence of filtered rows is seldom found.
            elif g.chance(0.5):
                inner, other = {"node": "source", "name": "events"}, self.source()[1]
            if g.chance(0.3):
                inner, other = (
                    {
                        "node": "filter",
                        "input": inner,
                        "where": predicate(g, self.scope(other, 0), 1),
                    },
                    other,
                )
            name = "abcd"[i]
            by = [{"field": k} for k in key_names]
            step: dict[str, Any] = {"name": name, "input": inner, "by": by}
            if forbid:
                step["forbid"] = True
                if g.chance(0.4):
                    step["ties"] = g.option(
                        g.pick(["apart", "together", "pick"]), ["apart", "together", "pick"]
                    )
            else:
                if g.chance(0.15):
                    step["times"] = g.limit(g.pick([2, 2, 3]), 1)
                    if g.chance(0.5):
                        step["within"] = g.limit(g.pick(["5m", "20m", "1h"]), "1m")
                        step["edge"] = g.option(g.pick(["stays", "splits"]), ["stays", "splits"])
            if g.chance(0.2):
                others = {
                    ("abcd"[j]): table.columns
                    for j in range(total)
                    if j != i and j != forbidden and (forbid or j < i)
                }
                if others:
                    step["where"] = predicate(
                        g, Scope(other.columns, sides=others, runs=self.rule), 2
                    )
            steps.append(step)
            if not forbid:
                wanted.append((name, other))
        pick = g.pick(["every", "every", "one", "pending"])
        first_time = self.order_key({"field": "$time"})
        order = [{**first_time, "dir": "asc" if g.chance(0.9) else "desc"}]
        # Of tied rows the reference takes them as they come, where the engine picks. So the order
        # ends in `$id` where rows are picked from or listed; `ties` rules the rows of one time.
        alike = pick != "every" or any(
            "times" in s or "pick" in json.dumps(s.get("ties")) for s in steps
        )
        if alike or g.chance(0.85):
            order.append(self.order_key({"field": "$id"}))
        within = None if g.chance(0.4) else g.limit(g.pick(["1m", "10m", "20m", "1h", "0s"]), "30m")
        out: dict[str, Any] = {
            "node": "sequence",
            "steps": steps,
            "order": order,
            "ties": g.option(g.pick(["apart", "together", "pick"]), ["apart", "together", "pick"]),
            "within": within,
            "pick": g.option(pick, ["every", "one", "pending"], 0.02),
        }
        if within is not None:
            out["edge"] = g.option(g.pick(["stays", "splits"]), ["stays", "splits"])
        # The answer to an open `any` stands in the environment, not in the node.
        waits_once = pick == "pending" or "pending" in str(out["pick"])
        in_order = True if waits_once else g.weighted([(3, True), (1, False)])
        reuse = False if waits_once else g.weighted([(3, False), (1, True)])
        if not in_order or g.chance(0.1):
            out["in_order"] = in_order
        if reuse or g.chance(0.1):
            out["reuse"] = reuse
        if g.chance(0.25):
            inner, _ = (node, table) if g.chance(0.5) else self.source()
            edges = ["[]", "[)", "(]", "()"]
            out["until"] = {
                "input": {
                    "node": "filter",
                    "input": inner,
                    "where": predicate(g, self.scope(table, 0), 1),
                },
                "by": [{"field": k} for k in key_names],
                "edges": g.option(g.pick(edges), edges),
            }
        # A forbidden last step says whether it is settled, and `true` needs `within`.
        if forbidden == total - 1:
            out["settled"] = False if within is None else g.option(g.chance(0.7), [True, False])
        self.keyed(out, keys, True)
        columns: dict[str, str] = {"first": "time", "last": "time"}
        unique = []
        for name, other in wanted:
            for column, kind in other.columns.items():
                if column.startswith("$") and not column.startswith("$$"):
                    columns[f"${name}.{column[1:]}"] = kind
                else:
                    columns[f"{name}.{column}"] = kind
            if "$id" in other.columns:
                unique.append(f"${name}.id")
        return out, Table(columns, unique if len(unique) == len(wanted) else None)

    def path(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        g = self.g
        if "u" not in table.columns or g.chance(0.5):
            node, table = self.source()
        # A link leads from `u` to a second key, so that chains form.
        other = g.fresh("w")
        node = {
            "node": "map",
            "input": node,
            "set": [[other, {"field": "x" if g.chance(0.2) else "v"}]],
        }
        if g.chance(0.5):
            node = {
                "node": "map",
                "input": node,
                "set": [[other, {"call": "coalesce", "args": [{"field": "v"}, {"field": "u"}]}]],
            }
        table = table.with_columns({other: "key"})
        scope = self.scope(table, 0)
        low = g.pick([1, 1, 2])
        names = [g.fresh("first"), g.fresh("last"), g.fresh("hops")]
        out: dict[str, Any] = {
            "node": "path",
            "link": node,
            "from": {"field": "u"},
            "to": {"field": g.pick([other, other, "u"])},
            "min": g.limit(low, 2),
            "max": g.limit(g.pick([low, 3, 3, 4]), 2) if g.chance(0.9) else None,
            "as": names,
        }
        if "$time" in table.columns and g.chance(0.5):
            out["time"] = {"field": "$time"}
        if g.chance(0.3):
            out["start"] = predicate(g, scope, 1)
        if g.chance(0.3):
            out["end"] = predicate(g, scope, 1)
        columns = {names[2]: "int"}
        unique = []
        for prefix in names[:2]:
            for column, kind in table.columns.items():
                under = (
                    f"${prefix}.{column[1:]}"
                    if column.startswith("$") and not column.startswith("$$")
                    else f"{prefix}.{column}"
                )
                columns[under] = kind
                if column == "$id":
                    unique.append(under)
        return out, Table(columns, [*unique, names[2]] if unique else None)

    def apply(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        g = self.g
        name = g.fresh("p")
        params = [[name, self.key(table, 0)]]
        inner, other = self.source() if g.chance(0.6) else self.reference()
        by = g.pick(["u", "v", "u"]) if "u" in other.columns else next(iter(other.columns), "u")
        scope = replace(self.scope(other, 0), params={name: "key"})
        where = {
            "test": {"field": by},
            "op": "eq",
            "values": [{"param": name}],
            "missing": g.pick([False, False, True]),
        }
        inner = {
            "node": "filter",
            "input": inner,
            "where": where if g.chance(0.8) else predicate(g, scope, 2),
        }
        if g.chance(0.45):
            inner, other = self.group(inner, other, 0, keys=g.pick([0, 0, 1]))
        elif g.chance(0.3):
            order, _ = self.order(other, 0.9)
            inner = {"node": "keep", "input": inner, "n": g.pick([1, 2]), "order": order}
        elif g.chance(0.3):
            inner = {"node": "map", "input": inner, "set": [[g.fresh("c"), {"param": name}]]}
            other = other.with_columns({inner["set"][0][0]: "key"})
        out: dict[str, Any] = {
            "node": "apply",
            "input": node,
            "params": params,
            "plan": inner,
            "kind": g.pick(["inner", "left"]),
        }
        if g.chance(0.12):
            out["max"] = g.limit(g.pick([0, 1, 2, 3]), 4)
            out["past"] = g.option(g.pick(["cut", "fail"]), ["cut", "fail"])
        columns = {**table.columns, **other.columns}
        return out, Table(columns, None)

    def box(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        g = self.g
        rows = g.pick(["each", "some", "any", None])
        name = g.fresh("box")
        scope = self.scope(table, 0)
        out: dict[str, Any] = {
            "node": "box",
            "box": name,
            "why": g.pick(["closed", "unresolved", "unsupported", "dynamic"]),
        }
        inputs = [node]
        if rows not in ("each", "some") and g.chance(0.4):
            inputs = [] if g.chance(0.5) else [node, self.source()[0]]
        out["inputs"] = inputs
        if rows:
            out["rows"] = rows
        if g.chance(0.3):
            out["reads"] = g.pick(["args", "group", "table", "outside"])
        if g.chance(0.3):
            out["same_answer"] = g.pick(["always", "run", "never"])
        if g.chance(0.3):
            out["on_failure"] = g.pick(["missing", "drop", "fail"])
        args: list = []
        if rows in ("each", "some") and g.chance(0.6):
            args = (
                [["at", term(g, scope, "key", 0)]]
                if g.chance(0.6)
                else [{"row": True}]
                if g.chance(0.4)
                else [term(g, scope, "any", 1)]
            )
        if args:
            out["args"] = args
        sets = [g.fresh("bx"), g.fresh("bx")]
        if g.chance(0.4):
            out["sets"] = sets

        def gives() -> dict:
            more = {sets[1]: g.of_kind("any")} if g.chance(0.4) else {}
            return {sets[0]: g.of_kind("key"), **more}

        if rows in ("each", "some"):
            # "`each` input row gives one row": only under `some` is a row left out.
            none = 0.2 if rows == "some" else 0.0
            answer: dict[str, Any] = {"else": None if g.chance(none) else gives()}
            if args and "at" in str(args[0]):
                answer["cases"] = [
                    {"args": [key], "gives": None if g.chance(none) else gives()}
                    for key in KEYS[: g.pick([1, 2, 3])]
                ]
                if g.chance(0.2):
                    del answer["else"]
            g.answer("boxes", name, answer)
            return out, table.with_columns({sets[0]: "key", sets[1]: "any"})
        g.answer("boxes", name, {"else": [gives() for _ in range(g.pick([0, 1, 2, 3]))]})
        return out, Table({sets[0]: "key", sets[1]: "any"})

    def write(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        return {"node": "write", "input": node, "target": self.g.pick(["t", "lookup.csv"])}, table

    def ref(self, node: dict, table: Table, depth: int) -> tuple[dict, Table]:
        g = self.g
        name = g.fresh("plan")
        self.plans[name] = node
        if g.chance(0.4):
            self.once.append(name)
        out: dict = {"node": "ref", "plan": name}
        if g.chance(0.4):
            # Read twice: with `once` or without, a pick may differ.
            unique = None
            tag = g.fresh("tag")
            return {"node": "union", "inputs": [out, dict(out)], "tag": tag}, table.with_columns(
                {tag: "int"}, unique
            )
        return out, table

    STAGES: tuple[tuple[int, str], ...] = (
        (14, "filter"),
        (12, "map"),
        (4, "expand"),
        (3, "hop"),
        (3, "union"),
        (9, "group"),
        (9, "window"),
        (4, "session"),
        (4, "scan"),
        (4, "fill"),
        (6, "keep"),
        (8, "join"),
        (7, "sequence"),
        (4, "path"),
        (4, "apply"),
        (3, "box"),
        (1, "write"),
        (2, "ref"),
    )

    def plan(self, depth: int, stages: int | None = None) -> tuple[dict, Table]:
        """A source and some stages on it; *depth* bounds how deep its other inputs go."""
        g = self.g
        start: Callable = g.weighted(
            [(20, self.source), (1, self.reference), (1, self.values), (1, self.alerts)]
        )
        node, table = start()
        if depth <= 0:
            if g.chance(0.4):
                node, table = self.filter(node, table, 0)
            return node, table
        many = g.weighted([(2, 0), (5, 1), (6, 2), (3, 3), (1, 4)]) if stages is None else stages
        for _ in range(many):
            stage = g.weighted(list(self.STAGES))
            node, table = getattr(self, stage)(node, table, depth)
            if len(table.columns) > 60:
                break
        return node, table


def one_row_each(node: Any) -> bool:
    """Whether no two rows of a plan can have the same events behind them, and
    each has its own: a `scan` row has those of the rows before it too."""
    if isinstance(node, list):
        return all(one_row_each(part) for part in node)
    if not isinstance(node, dict):
        return True
    kind = node.get("node")
    if kind not in (
        None,
        "source",
        "alerts",
        "filter",
        "map",
        "keep",
        "window",
        "session",
        "write",
    ):
        return False
    return all(one_row_each(part) for name, part in node.items() if name != "const")


def _matches(name: str, pattern: str) -> bool:
    parts = pattern.split("*")
    if len(parts) == 1:
        return name == pattern
    if (
        not name.startswith(parts[0])
        or not name.endswith(parts[-1])
        or len(name) < len(parts[0]) + len(parts[-1])
    ):
        return False
    at = len(parts[0])
    for part in parts[1:-1]:
        at = name.find(part, at)
        if at < 0:
            return False
        at += len(part)
    return at <= len(name) - len(parts[-1])
