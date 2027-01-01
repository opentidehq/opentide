//! What `join`, `union`, `lookup` and `dataset` give, and what a subquery found.
//!
//! The page (<https://app.scalyr.com/help/power-queries>) serves its text only to a browser,
//! so what stands in quotation marks here is the profile's
//! (`data/catalogs/s1ql/mir/powerquery.toml`) or, where "the reference" is said, that of
//! SentinelOne's references that the profile cites (`commands-reference.md`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_s1ql::hunt::{Branch, How, Join, Keeps, Key, Lookup};
#[cfg(verus_keep_ghost)]
use opentide_semantics::address::read_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, folded};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, key, one, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Fraction, Kind as Type, OnFail};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::kind::Kind;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{case_of, computed, core, kind_of, value};
#[cfg(verus_keep_ghost)]
use super::rows::unusable;
#[cfg(verus_keep_ghost)]
use super::{Flow, Hunted, alike, boxed, cell, in_turn, is_new, on, place_of, second, seen};
#[cfg(verus_keep_ghost)]
use crate::told::plain;

verus! {

// ---- Which are boxes
/// Whether a `lookup` is a box: one with no key, which nothing says how to match, or whose
/// columns have names that no page says what comes of.
pub open spec fn lookup_is_box(of: Lookup) -> bool {
    of.by@.len() == 0 || unusable(of.taken@.map_values(|x: (String, String)| x.1@))
}

/// The same of a `join`: one of fewer than two queries, or without a list of keys for each.
pub open spec fn join_is_box(of: Join) -> bool {
    of.queries@.len() < 2 || of.on@.len() != of.queries@.len()
}

// ---- What a subquery found
/// A value of a column that a command takes to another table: "a time is the number of
/// nanoseconds since the epoch wherever it is computed with", which is what it is where the
/// hunt says to count it.
pub open spec fn taken_value(s: Hunted, counted: bool, v: Value) -> Value {
    if counted {
        computed(s.env, Some(Kind::Time), v)
    } else {
        v
    }
}

/// What a row of a subquery's table has in the column that `in` reads.
pub open spec fn found_in(s: Hunted, column: Text, counted: bool, sub: Flow, r: int) -> Value {
    taken_value(s, counted, cell(sub.rows[r].cols, place_of(sub, column)))
}

/// Whether these are the numbers of the rows that have a value there, each once, in any
/// order. "`x in (subquery)` never matches an absent or null `x`, even when the inner itself
/// yields a null key" (the reference): a null is not one of the values.
pub open spec fn those_found(
    s: Hunted,
    column: Text,
    counted: bool,
    sub: Flow,
    which: Seq<int>,
) -> bool {
    &&& forall|k: int|
        0 <= k < which.len() ==> 0 <= #[trigger] which[k] < sub.rows.len() && !(found_in(
            s,
            column,
            counted,
            sub,
            which[k],
        ) is Missing)
    &&& forall|k: int, l: int|
        0 <= k < l < which.len() ==> #[trigger] which[k] != #[trigger] which[l]
    &&& forall|r: int|
        0 <= r < sub.rows.len() && !(#[trigger] found_in(s, column, counted, sub, r) is Missing)
            ==> which.contains(r)
}

/// Whether a list is what `in` may read of these rows: their values, one each. "A list of one
/// value is that value."
pub open spec fn lists(
    s: Hunted,
    column: Text,
    counted: bool,
    sub: Flow,
    which: Seq<int>,
    list: Seq<Value>,
) -> bool {
    &&& those_found(s, column, counted, sub, which)
    &&& list.len() == which.len()
    &&& forall|k: int|
        0 <= k < list.len() ==> one(#[trigger] list[k]) == one(
            found_in(s, column, counted, sub, which[k]),
        )
}

/// What a subquery found: the values that its table has in a column, as the list of them. Of
/// one it may be that value or a list of it; of none it is no value, or the empty list that
/// the definition's `list` aggregate gives of no rows: `in` finds nothing in either.
pub open spec fn values_found(
    s: Hunted,
    column: Text,
    counted: bool,
    sub: Flow,
    found: Value,
) -> bool {
    exists|which: Seq<int>, list: Seq<Value>| #[trigger]
        lists(s, column, counted, sub, which, list) && if list.len() == 0 {
            found == Value::Missing || found == Value::List(Seq::empty())
        } else {
            one(found) == one(Value::List(list))
        }
}

// ---- `dataset`
/// Whether the rows of a table are these rows of a table of the tenant, each once, `which`
/// saying which is where.
pub open spec fn holds_rows(after: Flow, rows: Seq<Record>, which: Seq<int>) -> bool {
    &&& is_order(which, rows.len())
    &&& after.rows.len() == rows.len()
    &&& forall|i: int|
        0 <= i < after.rows.len() ==> alike((#[trigger] after.rows[i]).cols, rows[which[i]])
}

/// `dataset 'name'`, of which the query reads these columns: "a reference to the table as the
/// source". A new table with the rows of the table, all their columns; with no name, a box.
pub open spec fn dataset(s: Hunted, name: Text, columns: Seq<String>, after: Flow) -> bool {
    if name.len() == 0 {
        boxed(after)
    } else {
        &&& is_new(after)
        &&& exists|which: Seq<int>| #[trigger] holds_rows(after, (s.env.references)(name), which)
    }
}

// ---- The columns of a query of a `join` or a `union`
/// Whether the column at `i` is the one that a query gives under a name: the last that says
/// the name.
pub open spec fn gives_at(of: Branch, name: Text, i: int) -> bool {
    &&& 0 <= i < of.columns@.len()
    &&& of.columns@[i].name@ == name
    &&& forall|j: int| i < j < of.columns@.len() ==> (#[trigger] of.columns@[j]).name@ != name
}

/// What a row of a query's table gives under a name: its column of the name that the query
/// has it by, and nothing under a name that the query does not give.
pub open spec fn given_value(s: Hunted, of: Branch, sub: Flow, r: int, name: Text) -> Value {
    if exists|i: int| #[trigger] gives_at(of, name, i) {
        let given = of.columns@[choose|i: int| #[trigger] gives_at(of, name, i)];
        taken_value(s, given.counted, cell(sub.rows[r].cols, place_of(sub, given.from@)))
    } else {
        Value::Missing
    }
}

/// Whether a row is what a query gives of a row of its table: those columns and no others.
/// "One that neither groups nor names columns hands on timestamp, message and what its stages
/// defined", which its list of columns says.
pub open spec fn gives_row(
    s: Hunted,
    of: Branch,
    sub: Flow,
    r: int,
    row: Record,
) -> bool {
    forall|name: Text|
        seen(name) ==> #[trigger] value_at(row, name) == given_value(s, of, sub, r, name)
}

// ---- `union`
/// Whether there is a row of this number in the table of this query.
pub open spec fn is_row(subs: Seq<Flow>, q: int, r: int) -> bool {
    0 <= q < subs.len() && 0 <= r < subs[q].rows.len()
}

/// Whether the rows of a table are those of the queries, `from` saying of which query and row
/// each one is.
pub open spec fn union_of(
    s: Hunted,
    of: Seq<Branch>,
    subs: Seq<Flow>,
    after: Flow,
    from: Seq<(int, int)>,
) -> bool {
    &&& of.len() == subs.len()
    &&& from.len() == after.rows.len()
    &&& forall|k: int|
        0 <= k < from.len() ==> is_row(subs, (#[trigger] from[k]).0, from[k].1) && gives_row(
            s,
            of[from[k].0],
            subs[from[k].0],
            from[k].1,
            after.rows[k].cols,
        )
    &&& forall|k: int, l: int| 0 <= k < l < from.len() ==> #[trigger] from[k] != #[trigger] from[l]
    &&& forall|q: int, r: int| #[trigger] is_row(subs, q, r) ==> from.contains((q, r))
}

/// `union (…), (…)`, whose queries give `subs`: "the rows of every query", each once, in any
/// place; a column that a query does not give is not there in its rows. "Output has no sort
/// order" (the reference).
pub open spec fn united(s: Hunted, of: Seq<Branch>, subs: Seq<Flow>, after: Flow) -> bool {
    &&& is_new(after)
    &&& exists|from: Seq<(int, int)>| #[trigger] union_of(s, of, subs, after, from)
}

// ---- `join`
/// Whether a row of the rows so far and a row of the next query agree on every key: "joins on
/// the on keys, a null matching a null". `first` are the names of the first query's keys,
/// which the rows so far have.
pub open spec fn matched(
    s: Hunted,
    of: Branch,
    first: Seq<String>,
    keys: Seq<String>,
    left: Record,
    sub: Flow,
    r: int,
) -> bool {
    forall|k: int|
        0 <= k < keys.len() && k < first.len() ==> key(one(value_at(left, (#[trigger] first[k])@)))
            == key(one(given_value(s, of, sub, r, keys[k]@)))
}

/// Whether the row of this number is the first of the next query, in its order, that matches.
pub open spec fn first_match(
    s: Hunted,
    of: Branch,
    first: Seq<String>,
    keys: Seq<String>,
    left: Record,
    sub: Flow,
    turn: Seq<int>,
    r: int,
) -> bool {
    exists|a: int|
        0 <= a < turn.len() && #[trigger] turn[a] == r && matched(s, of, first, keys, left, sub, r)
            && forall|b: int|
            0 <= b < a ==> !matched(s, of, first, keys, left, sub, #[trigger] turn[b])
}

/// Whether the rows so far and the query at `i` make a row of the pair `p`: a row of each, or
/// -1 for none.
///
/// "Without sql only the first match", in the order of the right query's table; with `sql`
/// every one ("all matching pairs", the reference). "All left rows" stay with `left`, and "all
/// rows from both" with `outer`.
pub open spec fn is_pair(
    s: Hunted,
    of: Join,
    i: int,
    left: Seq<Record>,
    sub: Flow,
    turn: Seq<int>,
    p: (int, int),
) -> bool {
    let branch = of.queries@[i];
    let (first, keys) = (of.on@[0]@, of.on@[i]@);
    let (l, r) = p;
    if 0 <= l < left.len() && 0 <= r < sub.rows.len() {
        matched(s, branch, first, keys, left[l], sub, r) && (of.every || first_match(
            s,
            branch,
            first,
            keys,
            left[l],
            sub,
            turn,
            r,
        ))
    } else if 0 <= l < left.len() && r == -1 {
        !(of.keeps is None) && forall|j: int|
            0 <= j < sub.rows.len() ==> !#[trigger] matched(s, branch, first, keys, left[l], sub, j)
    } else if l == -1 && 0 <= r < sub.rows.len() {
        of.keeps is Both && forall|m: int|
            0 <= m < left.len() ==> !matched(s, branch, first, keys, #[trigger] left[m], sub, r)
    } else {
        false
    }
}

/// Whether a row has the columns of both rows of a pair. Where both have a value under one
/// name, which are the keys, it is one of the two: no page says whose; where one has none, the
/// other's.
pub open spec fn pair_row(
    s: Hunted,
    of: Branch,
    left: Seq<Record>,
    sub: Flow,
    p: (int, int),
    row: Record,
) -> bool {
    forall|name: Text|
        seen(name) ==> {
            let a = if p.0 < 0 {
                Value::Missing
            } else {
                value_at(left[p.0], name)
            };
            let b = if p.1 < 0 {
                Value::Missing
            } else {
                given_value(s, of, sub, p.1, name)
            };
            let v = #[trigger] value_at(row, name);
            if b is Missing {
                v == a
            } else if a is Missing {
                v == b
            } else {
                v == a || v == b
            }
        }
}

/// Whether `out` are the rows of the pairs, each pair once.
pub open spec fn step_of(
    s: Hunted,
    of: Join,
    i: int,
    left: Seq<Record>,
    sub: Flow,
    turn: Seq<int>,
    pairs: Seq<(int, int)>,
    out: Seq<Record>,
) -> bool {
    &&& in_turn(sub, turn)
    &&& pairs.len() == out.len()
    &&& forall|k: int|
        0 <= k < pairs.len() ==> is_pair(s, of, i, left, sub, turn, #[trigger] pairs[k])
            && pair_row(s, of.queries@[i], left, sub, pairs[k], out[k])
    &&& forall|k: int, l: int|
        0 <= k < l < pairs.len() ==> #[trigger] pairs[k] != #[trigger] pairs[l]
    &&& forall|p: (int, int)| #[trigger]
        is_pair(s, of, i, left, sub, turn, p) ==> pairs.contains(p)
}

/// Whether the rows so far and the table of the query at `i` may give `out`. One order of that
/// table serves every row, so that rows of one key take one and the same first match.
pub open spec fn stepped(
    s: Hunted,
    of: Join,
    i: int,
    left: Seq<Record>,
    sub: Flow,
    out: Seq<Record>,
) -> bool {
    exists|turn: Seq<int>, pairs: Seq<(int, int)>| #[trigger]
        step_of(s, of, i, left, sub, turn, pairs, out)
}

/// Whether the rows after the first `i` queries and the query at `i` lead to those after it.
pub open spec fn step_at(
    s: Hunted,
    of: Join,
    subs: Seq<Flow>,
    steps: Seq<Seq<Record>>,
    i: int,
) -> bool {
    stepped(s, of, i, steps[i - 1], subs[i], steps[i])
}

/// Whether these are the rows after each query in turn: first those of the first query.
pub open spec fn join_steps(
    s: Hunted,
    of: Join,
    subs: Seq<Flow>,
    steps: Seq<Seq<Record>>,
) -> bool {
    &&& 0 < steps.len() == subs.len() == of.queries@.len()
    &&& steps[0].len() == subs[0].rows.len()
    &&& forall|r: int|
        0 <= r < steps[0].len() ==> gives_row(s, of.queries@[0], subs[0], r, #[trigger] steps[0][r])
    &&& forall|i: int| 1 <= i < steps.len() ==> #[trigger] step_at(s, of, subs, steps, i)
}

/// Whether a table has these rows.
pub open spec fn has_rows(after: Flow, rows: Seq<Record>) -> bool {
    &&& after.rows.len() == rows.len()
    &&& forall|k: int| 0 <= k < rows.len() ==> alike((#[trigger] after.rows[k]).cols, rows[k])
}

/// `join (…), (…) on x`, whose queries give `subs`: the queries joined from the left, one
/// after another; a new table.
pub open spec fn joined(s: Hunted, of: Join, subs: Seq<Flow>, after: Flow) -> bool {
    &&& is_new(after)
    &&& exists|steps: Seq<Seq<Record>>| #[trigger]
        join_steps(s, of, subs, steps) && has_rows(after, steps.last())
}

// ---- `lookup`
/// The text that a value prints as.
pub open spec fn printed(s: Hunted, v: Value) -> Value {
    core(
        s.env,
        means::Function::Cast {
            to: Type::Str,
            on_fail: means::Choice::Set(OnFail::Missing),
            unit: None,
            fraction: means::Choice::Set(Fraction::Cut),
        },
        seq![v],
    )
}

/// What a key compares, where the two are read as texts. "A table of a CSV file holds texts, and
/// no page says whether a number of an event matches the text of its digits": the second of the
/// two is that it does. What is known to be a text needs no such answer.
pub open spec fn read_as_texts(s: Hunted, text: bool) -> bool {
    !text && second(s, "lookup-key-type"@)
}

/// Whether a value of the row equals one of the table: "a null matching a null".
pub open spec fn same_key(s: Hunted, text: bool, event: Value, table: Value) -> bool {
    if read_as_texts(s, text) {
        key(printed(s, event)) == key(printed(s, table))
    } else {
        key(event) == key(table)
    }
}

/// Whether a text has a pattern: "`%` = zero or more characters, `_` = exactly one" (the
/// reference). "A `%` or `_` in the event value is matched literally."
pub open spec fn like(pattern: Text, text: Text) -> bool
    decreases pattern.len() + text.len(),
{
    if pattern.len() == 0 {
        text.len() == 0
    } else if pattern[0] == '%' {
        like(pattern.skip(1), text) || (text.len() > 0 && like(pattern, text.skip(1)))
    } else {
        text.len() > 0 && (pattern[0] == '_' || pattern[0] == text[0]) && like(
            pattern.skip(1),
            text.skip(1),
        )
    }
}

/// `=:wildcard`: "patterns are read only from the data-table value". A null matches a null.
pub open spec fn has_pattern(event: Value, table: Value) -> bool {
    if event is Missing && table is Missing {
        true
    } else {
        event matches Value::Str(text) && (table matches Value::Str(pattern) && like(pattern, text))
    }
}

/// Whether a row of the table matches one key, whose value on the row at hand is `event`, and is
/// known to be a `text`.
///
/// `=:anycase` is "exact case-insensitive" (the reference), by the folding that comparisons
/// ignore case with. "No page says whether a =:wildcard key of a lookup ignores letter case":
/// the second of the two is that it does, of the letters of ASCII. `=:cidr` is "subnet
/// membership", and "an event value that is not an IP gives a null match".
pub open spec fn key_matches(
    s: Hunted,
    how: How,
    text: bool,
    case: Case,
    event: Value,
    table: Value,
) -> bool {
    let (a, b) = (one(event), one(table));
    let (x, y) = if read_as_texts(s, text) {
        (printed(s, a), printed(s, b))
    } else {
        (a, b)
    };
    match how {
        How::Exact => same_key(s, text, a, b),
        How::Anycase => key(folded(case, x)) == key(folded(case, y)),
        How::Wildcard => if second(s, "wildcard-key-case"@) {
            has_pattern(folded(Case::Ascii, x), folded(Case::Ascii, y))
        } else {
            has_pattern(x, y)
        },
        How::Cidr => compare(s.env, s.own, plain(means::Op::Cidr, Case::Exact), a, b) is True,
    }
}

/// Whether a row of the table matches every key, for a row of the query.
pub open spec fn row_matches(
    s: Hunted,
    by: Seq<Key>,
    row: Record,
    found: Seq<Value>,
    table: Record,
) -> bool {
    let q = on(s, row, found);
    forall|i: int|
        0 <= i < by.len() ==> key_matches(
            s,
            (#[trigger] by[i]).how,
            kind_of(by[i].value) == Some(Kind::Text),
            case_of(q, false),
            value(q, by[i].value),
            cell(table, by[i].column@),
        )
}

/// How long the prefix of a network is: an address without one is a network of itself.
pub open spec fn prefix_length(v: Value) -> int {
    match one(v) {
        Value::Str(text) => match read_network(text) {
            Some((_, _, Some(prefix))) => prefix as int,
            Some((six, _, None)) => if six {
                128
            } else {
                32
            },
            None => 0,
        },
        Value::Ip(six, _) => if six {
            128
        } else {
            32
        },
        _ => 0,
    }
}

/// Whether the key at `i` is the last `=:cidr` one.
pub open spec fn last_range(by: Seq<Key>, i: int) -> bool {
    &&& 0 <= i < by.len()
    &&& by[i].how is Cidr
    &&& forall|j: int| i < j < by.len() ==> !((#[trigger] by[j]).how is Cidr)
}

/// Which of the `many` rows of a table a `lookup` takes. With no network key, the first that
/// matches: "`lookup` returns the first row in file order" (the reference). With one, a match
/// whose prefix none is longer than: "the most specific prefix wins regardless of row order";
/// among those of one length the engine picks.
pub open spec fn takes(
    matches: spec_fn(int) -> bool,
    ranged: bool,
    prefix: spec_fn(int) -> int,
    many: nat,
    j: int,
) -> bool {
    &&& 0 <= j < many
    &&& matches(j)
    &&& forall|m: int|
        0 <= m < many && #[trigger] matches(m) ==> if ranged {
            prefix(m) <= prefix(j)
        } else {
            j <= m
        }
}

/// Whether the row of this number of the table is the one that a row of the query takes.
pub open spec fn taken_row(
    s: Hunted,
    of: Lookup,
    row: Record,
    found: Seq<Value>,
    j: int,
) -> bool {
    let table = (s.env.references)(of.table@);
    let last = choose|i: int| #[trigger] last_range(of.by@, i);
    takes(
        |m: int| row_matches(s, of.by@, row, found, table[m]),
        exists|i: int| #[trigger] last_range(of.by@, i),
        |m: int| prefix_length(cell(table[m], of.by@[last].column@)),
        table.len(),
        j,
    )
}

/// Whether the column taken at `i` is the one that gets a name: the last that says it.
pub open spec fn takes_at(taken: Seq<(String, String)>, name: Text, i: int) -> bool {
    &&& 0 <= i < taken.len()
    &&& taken[i].1@ == name
    &&& forall|j: int| i < j < taken.len() ==> (#[trigger] taken[j]).1@ != name
}

/// Whether a row has, of a row of the table or of none, the columns taken under their new
/// names, missing where there is none, and beside them what it had.
pub open spec fn taken_from(
    taken: Seq<(String, String)>,
    from: Option<Record>,
    before: Record,
    after: Record,
) -> bool {
    forall|name: Text|
        seen(name) ==> #[trigger] value_at(after, name) == if exists|i: int| #[trigger]
            takes_at(taken, name, i) {
            match from {
                Some(row) => cell(
                    row,
                    taken[choose|i: int| #[trigger] takes_at(taken, name, i)].0@,
                ),
                None => Value::Missing,
            }
        } else {
            value_at(before, name)
        }
}

/// What a row of the query is after a `lookup`: "the first that matches every key, null where
/// none does".
pub open spec fn enriched(
    s: Hunted,
    of: Lookup,
    found: Seq<Value>,
    before: Record,
    after: Record,
) -> bool {
    let table = (s.env.references)(of.table@);
    ||| exists|j: int| #[trigger]
        taken_row(s, of, before, found, j) && taken_from(of.taken@, Some(table[j]), before, after)
    ||| (forall|j: int|
        0 <= j < table.len() ==> !row_matches(s, of.by@, before, found, #[trigger] table[j]))
        && taken_from(of.taken@, None, before, after)
}

/// `lookup a from table by b = x`: each row at its place and with its order, with the columns
/// taken. `timestamp` is no longer the event's time where a column is taken under that name.
pub open spec fn looked_up(
    s: Hunted,
    of: Lookup,
    found: Seq<Value>,
    wide: Flow,
    after: Flow,
) -> bool {
    &&& after.ways == wide.ways
    &&& after.sorted == wide.sorted
    &&& after.events == wide.events
    &&& after.clock == (wide.clock && !exists|i: int|
        0 <= i < of.taken@.len() && (#[trigger] of.taken@[i]).1@ == "timestamp"@)
    &&& after.rows.len() == wide.rows.len()
    &&& forall|i: int|
        0 <= i < wide.rows.len() ==> (#[trigger] after.rows[i]).rank == wide.rows[i].rank
            && enriched(s, of, found, wide.rows[i].cols, after.rows[i].cols)
}

} // verus!
#[cfg(verus_keep_ghost)]
mod checks {
    //! What the definitions allow and refuse on tables of a row or two.
    use super::*;
    use crate::s1ql::powerquery::meaning::Row;

    verus! {

    /// "`lookup` returns the first row in file order": of two rows of one key, the first and
    /// not the second.
    proof fn first_row_wins() {
        let both = |m: int| true;
        let none = |m: int| 0int;
        assert(takes(both, false, none, 2, 0));
        assert(both(0));
        assert(!takes(both, false, none, 2, 1));
    }

    /// "The most specific prefix wins regardless of row order": of a `/16` before a `/24`, the
    /// second.
    proof fn narrow_network_wins() {
        let both = |m: int| true;
        let prefix = |m: int|
            if m == 0 {
                16int
            } else {
                24int
            };
        assert(takes(both, true, prefix, 2, 1));
        assert(both(1));
        assert(!takes(both, true, prefix, 2, 0));
    }

    /// "`%` = zero or more characters": `a%` is had by `a`, and not by `b`.
    proof fn percent_matches_empty() {
        reveal_with_fuel(like, 4);
        let pattern = seq!['a', '%'];
        let (a, b) = (seq!['a'], seq!['b']);
        assert(pattern.skip(1) =~= seq!['%']);
        assert(a.skip(1) =~= Seq::<char>::empty());
        assert(seq!['%'].skip(1) =~= Seq::<char>::empty());
        assert(like(seq!['%'], Seq::empty()));
        assert(like(pattern, a));
        assert(!like(pattern, b));
    }

    /// A subquery of no rows finds nothing: not a value.
    proof fn empty_inner(s: Hunted, column: Text, sub: Flow, v: Value)
        requires
            sub.rows.len() == 0,
            v is Str,
        ensures
            values_found(s, column, false, sub, Value::Missing),
            !values_found(s, column, false, sub, v),
    {
        assert(lists(s, column, false, sub, Seq::empty(), Seq::empty()));
        assert forall|which: Seq<int>, list: Seq<Value>| #[trigger]
            lists(s, column, false, sub, which, list) implies list.len() == 0 by {
            assert(those_found(s, column, false, sub, which));
            if which.len() > 0 {
                let r = which[0];
                assert(0 <= r);
                assert(r < sub.rows.len());
            }
        }
    }

    /// `union` of two queries of a row each: two rows, not one.
    proof fn union_keeps_both(s: Hunted, of: Seq<Branch>, subs: Seq<Flow>, one_row: Flow)
        requires
            of.len() == 2,
            subs.len() == 2,
            subs[0].rows.len() == 1,
            subs[1].rows.len() == 1,
            one_row.rows.len() == 1,
        ensures
            !united(s, of, subs, one_row),
    {
        assert forall|from: Seq<(int, int)>| !#[trigger] union_of(s, of, subs, one_row, from) by {
            if union_of(s, of, subs, one_row, from) {
                assert(is_row(subs, 0, 0));
                assert(is_row(subs, 1, 0));
                assert(from.contains((0int, 0int)));
                assert(from.contains((1int, 0int)));
            }
        }
    }

    /// An inner `join` without `sql` takes one match, also where two rows match: "a cartesian
    /// product would have returned" more (the reference's pitfalls).
    proof fn join_takes_one(s: Hunted, of: Join, left: Seq<Record>, sub: Flow, out: Seq<Record>)
        requires
            of.on@.len() == 2,
            of.on@[1]@.len() == 0,
            !of.every,
            of.keeps is None,
            left.len() == 1,
            sub.rows.len() == 2,
            out.len() == 2,
        ensures
            !stepped(s, of, 1, left, sub, out),
    {
        assert forall|turn: Seq<int>, pairs: Seq<(int, int)>| !#[trigger] step_of(
            s,
            of,
            1,
            left,
            sub,
            turn,
            pairs,
            out,
        ) by {
            if step_of(s, of, 1, left, sub, turn, pairs, out) {
                let keys = of.on@[1]@;
                let first = of.on@[0]@;
                let branch = of.queries@[1];
                assert forall|k: int| 0 <= k < 2 implies #[trigger] pairs[k] == (0int, turn[0]) by {
                    let p = pairs[k];
                    assert(is_pair(s, of, 1, left, sub, turn, p));
                    assert(0 <= turn[0] < 2);
                    assert(matched(s, branch, first, keys, left[0], sub, turn[0]));
                    assert(first_match(s, branch, first, keys, left[p.0], sub, turn, p.1));
                }
                assert(pairs[0] != pairs[1]);
            }
        }
    }

    /// `dataset` gives every row of its table.
    proof fn dataset_is_whole(s: Hunted, name: Text, columns: Seq<String>, after: Flow, row: Row)
        requires
            name.len() > 0,
            (s.env.references)(name).len() == 2,
            after.rows == seq![row],
        ensures
            !dataset(s, name, columns, after),
    {
    }

    } // verus!
}
