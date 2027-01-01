//! A `map` over a grouping of all rows: it keeps what [`folded`](super::folds::folded) says
//! of the plan, and changes what holds of the one row.
//!
//! A list with a count adds a count of all rows to its `group`, takes a count of no events
//! out of the row where the open value says so, and drops the count of rows again. What
//! stands in the row after each of these two nodes is what `maps::then_holds` says.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::{lemma_listed, lemma_over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, holds, one, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::super::stages::Events;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::aggregates::{Reading, alone, gathered, stats_of};
#[cfg(verus_keep_ghost)]
use super::columns::lemma_columns_apart;
#[cfg(verus_keep_ghost)]
use super::folds::{Holds, Said, folded, grouped_row, made_of, row_of};
#[cfg(verus_keep_ghost)]
use super::folds_count::says_all;
#[cfg(verus_keep_ghost)]
use super::folds_list::{
    Worth, all_read_as, columns_named, lemma_in_list_row, lemma_list_flows, own_names, said_by,
    shown, shown_all, stands, typed,
};
#[cfg(verus_keep_ghost)]
use super::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::maps::{last_of, lemma_drops, lemma_sets, lemma_then_holds, says_map};
#[cfg(verus_keep_ghost)]
use super::ways::by_keys;
#[cfg(verus_keep_ghost)]
use super::{May, Shape, behind, events, flows, sits};
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::each_pair;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_map_on, set_on, within};
#[cfg(verus_keep_ghost)]
use crate::told::{second, worth};

verus! {

/// The columns that the terms of a `map` set.
pub open spec fn set_names(of: Seq<(String, Term)>) -> Seq<Text> {
    of.map_values(|one: (String, Term)| one.0@)
}

/// What a plan that says only what another does gives is what that one gives.
pub proof fn lemma_folded_dressed(
    r: formal::Json,
    of: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    of_none: spec_fn(Env) -> bool,
    holds: Holds,
)
    requires
        folded(of, names, s, may, of_none, holds),
        forall|p: means::Plan| #[trigger] says_plan(r, p) ==> says_plan(of, p),
    ensures
        folded(r, names, s, may, of_none, holds),
{
    reveal(table_of);
}

/// A `map` over the one row gives one row still, of which holds what holds of the row that
/// its terms make of one of which `holds` holds.
pub proof fn lemma_folded_mapped(
    j: formal::Json,
    under: formal::Json,
    of: Seq<(String, Term)>,
    drop: Seq<Text>,
    names: Names,
    s: Shape,
    may: May,
    of_none: spec_fn(Env) -> bool,
    holds: Holds,
    after: Holds,
    values: spec_fn(Env, Record) -> Seq<Value>,
    good: spec_fn(Env, Record) -> bool,
)
    requires
        folded(under, names, s, may, of_none, holds),
        forall|p: means::Plan| #[trigger] says_plan(j, p) ==> says_map(p, under, of, None, drop),
        forall|w: World, here: opentide_semantics::env::Scope, k: int|
            #![trigger worth(w, of[k].1, here, values(w.env, here.row)[k])]
            good(w.env, here.row) && 0 <= k < of.len() ==> worth(
                w,
                of[k].1,
                here,
                values(w.env, here.row)[k],
            ),
        forall|g: Ground, read: super::super::stages::Events, row: Record|
            #![trigger holds(g, read, row)]
            holds(g, read, row) ==> good(g.env, row) && forall|set: Seq<(Text, means::Term)>|
                #![trigger set_on(row, set, None, means::Naming { names: drop, like: Seq::empty() }, values(g.env, row))]
                set.len() == of.len() && (forall|k: int|
                    0 <= k < of.len() ==> (#[trigger] set[k]).0 == of[k].0@) ==> after(
                    g,
                    read,
                    set_on(
                        row,
                        set,
                        None,
                        means::Naming { names: drop, like: Seq::empty() },
                        values(g.env, row),
                    ),
                ),
    ensures
        folded(j, names, s, may, of_none, after),
{
    let first = |g: Ground, out: Table|
        exists|rows: Table| #[trigger]
            sits(g, s, may, rows) && made_of(g, s, rows, of_none, holds, out);
    let last = |g: Ground, out: Table|
        exists|rows: Table| #[trigger]
            sits(g, s, may, rows) && made_of(g, s, rows, of_none, after, out);
    assert forall|w: World, p: means::Plan, at: opentide_semantics::env::Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(out) && last(ground(w), out)) by {
        let g = ground(w);
        assert(says_map(p, under, of, None, drop));
        if let means::Plan::Map { input, set, keep, drop: go } = p {
            lemma_table_of(w, under, *input, at.part(0), names, first);
            let before = table(w, *input, at.part(0))->Ok_0;
            let rows = choose|rows: Table| #[trigger]
                sits(g, s, may, rows) && made_of(g, s, rows, of_none, holds, before);
            let value = |row: Record| values(w.env, row);
            let fine = |row: Record| good(w.env, row);
            assert forall|i: int| 0 <= i < before.len() implies fine(#[trigger] before[i].row) by {
                let read = choose|read: super::super::stages::Events| #[trigger]
                    super::super::stages::in_any_order(events(g, s, rows), read) && holds(
                        g,
                        read,
                        before[0].row,
                    );
                assert(holds(g, read, before[0].row));
            }
            assert forall|here: opentide_semantics::env::Scope, k: int|
                within(here, at) && fine(here.row) && 0 <= k
                    < set.len() implies #[trigger] crate::told::gives(
                w,
                set[k].1,
                here,
                value(here.row)[k],
            ) by {
                assert(worth(w, of[k].1, here, values(w.env, here.row)[k]));
                assert(set[k].0 == of[k].0@);
                assert(says_term(of[k].1.formal(), set[k].1));
            }
            lemma_map_on(w, p, at, value, fine);
            let out = table(w, p, at)->Ok_0;
            assert(out.len() == before.len());
            if !(rows.len() == 0 && !of_none(g.env)) {
                let read = choose|read: super::super::stages::Events| #[trigger]
                    super::super::stages::in_any_order(events(g, s, rows), read) && holds(
                        g,
                        read,
                        before[0].row,
                    );
                assert(holds(g, read, before[0].row));
                assert(out[0].row == set_on(before[0].row, set, keep, go, value(before[0].row)));
                assert(set_on(
                    before[0].row,
                    set,
                    None,
                    means::Naming { names: drop, like: Seq::empty() },
                    values(g.env, before[0].row),
                ) == out[0].row);
                assert(after(g, read, out[0].row));
            }
            assert(sits(g, s, may, rows) && made_of(g, s, rows, of_none, after, out));
        }
    }
    assert(folded(j, names, s, may, of_none, after)) by {
        reveal(table_of);
    }
}

// ---- The count of no events
/// What a count is in the row: nothing where the row counts no events and the open value says
/// that such a count gives no row, else what it was.
pub open spec fn nought_of(e: Env, row: Record, column: Text, rows: Text) -> Value {
    if value_at(row, rows) == Value::Int(0) && second(e, "cql:empty_aggregate"@) {
        Value::Missing
    } else {
        value_at(row, column)
    }
}

/// Whether a term is [`nought_of`] two columns, in a row that has both.
pub open spec fn takes_noughts(term: Term, column: Text, rows: Text) -> bool {
    forall|w: World, here: opentide_semantics::env::Scope|
        holds(here.row, rows) && value_at(here.row, rows) is Int && holds(here.row, column) && one(
            value_at(here.row, column),
        ) == value_at(here.row, column) ==> #[trigger] worth(
            w,
            term,
            here,
            nought_of(w.env, here.row, column, rows),
        )
}

/// What the terms of the `map` give of a row.
spec fn without_noughts(names: Seq<Text>, rows: Text, at: Seq<int>) -> spec_fn(Env, Record) -> Seq<
    Value,
> {
    |e: Env, row: Record|
        Seq::new(at.len(), |k: int| nought_of(e, row, column_of(names[at[k]]), column_of(rows)))
}

/// Whether these values are those of the row behind the first `map`: each column holds what
/// the list shows of the value that its aggregate said, and the count of rows is there still.
spec fn mapped_with(
    names: Seq<Text>,
    rows: Text,
    worths: Seq<Worth>,
    g: Ground,
    read: Events,
    row: Record,
    values: Seq<Value>,
) -> bool {
    &&& values.len() == names.len()
    &&& forall|i: int|
        0 <= i < names.len() ==> said_by(#[trigger] worths[i])(g.env, read, values[i])
    &&& forall|i: int|
        0 <= i < names.len() ==> value_at(row, column_of(#[trigger] names[i])) == shown(
            g.env,
            read,
            values[i],
        )
    &&& forall|c: Text| #[trigger]
        value_at(row, c) is Missing || c == column_of(rows) || exists|i: int|
            0 <= i < names.len() && c == column_of(#[trigger] names[i])
}

/// What holds of the row behind the first `map`.
spec fn mapped_row(names: Seq<Text>, rows: Text, worths: Seq<Worth>) -> Holds {
    |g: Ground, read: Events, row: Record|
        exists|values: Seq<Value>| #[trigger] mapped_with(names, rows, worths, g, read, row, values)
}

/// Whether these values are those of the row at the end.
spec fn listed_with(
    names: Seq<Text>,
    worths: Seq<Worth>,
    g: Ground,
    read: Events,
    row: Record,
    values: Seq<Value>,
) -> bool {
    &&& values.len() == names.len()
    &&& stands(names, shown_all(g.env, read, values), row)
    &&& forall|i: int|
        0 <= i < names.len() ==> said_by(#[trigger] worths[i])(g.env, read, values[i])
}

/// What holds of the row at the end.
spec fn listed_row(names: Seq<Text>, worths: Seq<Worth>) -> Holds {
    |g: Ground, read: Events, row: Record|
        exists|values: Seq<Value>| #[trigger] listed_with(names, worths, g, read, row, values)
}

/// Whether no function is `sum()`: of no event its column is 0 or no value, where the rows
/// of no events need no value.
#[verifier::opaque]
pub open spec fn no_sum(worths: Seq<Worth>) -> bool {
    forall|i: int| 0 <= i < worths.len() ==> !((#[trigger] worths[i]) is Sum)
}

/// Of no events, what an aggregate of a list may say is shown as it is, or nothing.
pub(in crate::cql) proof fn lemma_shown_of_none(w: Worth, e: Env, read: Events, v: Value)
    requires
        !(w is Count),
        !(w is Sum),
        read.len() == 0,
        said_by(w)(e, read, v),
    ensures
        v == Value::Missing,
{
    reveal(Seq::filter);
    match w {
        Worth::Furthest(f, greatest) => {
            assert(super::folds_extreme::says_extreme(f, greatest)(e, read, v));
            assert(crate::cql::stages::aggregates::numbers_of(read, f) =~= Seq::empty());
            reveal_with_fuel(opentide_semantics::function::extreme, 1);
            assert(crate::cql::stages::read::aggregates::plain_in(read, f));
            assert(opentide_semantics::value::key(v) == opentide_semantics::value::Key::Missing);
        },
        Worth::Mean(f) => {
            assert(super::folds_mean::says_mean(f)(e, read, v));
            assert(crate::cql::stages::aggregates::numbers_of(read, f) =~= Seq::empty());
            assert(crate::cql::stages::read::aggregates::plain_in(read, f));
        },
        Worth::Latest(f) => {},
        Worth::Collected(f, limit, separator) => {
            assert(super::folds_collect::says_collected(f, limit, separator)(e, read, v));
            let kept = choose|kept: Seq<Text>| #[trigger]
                crate::cql::stages::aggregates::collected(read, f, limit, kept) && v
                    == crate::cql::stages::aggregates::together(kept, separator);
            if kept.len() > 0 {
                assert(crate::cql::stages::aggregates::held(read, f, kept[0]));
            }
        },
        Worth::Count(..) => {},
        Worth::Sum(_) => {},
    }
}

/// What the row of the `group` holds under its columns.
pub(in crate::cql) proof fn lemma_grouped_columns(all: Seq<Text>, values: Seq<Value>)
    requires
        all.no_duplicates(),
        values.len() == all.len(),
    ensures
        forall|i: int|
            #![trigger all[i]]
            0 <= i < all.len() ==> value_at(row_of(columns_named(all), values), column_of(all[i]))
                == values[i] && holds(row_of(columns_named(all), values), column_of(all[i])),
{
    lemma_in_list_row(all, values);
    let columns = columns_named(all);
    let pairs = Seq::new(columns.len(), |k: int| (columns[k], values[k]));
    assert forall|i: int| #![trigger all[i]] 0 <= i < all.len() implies holds(
        row_of(columns, values),
        column_of(all[i]),
    ) by {
        lemma_over(Seq::empty(), pairs, column_of(all[i]));
        lemma_listed(pairs, column_of(all[i]));
        assert(pairs[i].0 == column_of(all[i]));
    }
}

/// The values of the row of the `group`: one a function, and how many rows it counted.
pub(in crate::cql) open spec fn of_grouped(
    names: Seq<Text>,
    rows: Text,
    worths: Seq<Worth>,
    g: Ground,
    read: Events,
    row: Record,
    values: Seq<Value>,
) -> bool {
    &&& values.len() == names.len()
    &&& forall|i: int|
        0 <= i < names.len() ==> value_at(row, column_of(#[trigger] names[i])) == values[i]
    &&& forall|i: int| 0 <= i < names.len() ==> holds(row, column_of(#[trigger] names[i]))
    &&& forall|i: int|
        0 <= i < names.len() ==> said_by(#[trigger] worths[i])(g.env, read, values[i])
    &&& holds(row, column_of(rows))
    &&& value_at(row, column_of(rows)) == Value::Int(read.len() as int)
    &&& forall|c: Text| #[trigger]
        value_at(row, c) is Missing || c == column_of(rows) || exists|i: int|
            0 <= i < names.len() && c == column_of(#[trigger] names[i])
}

/// What the row of the `group` of a list with a count holds.
pub(in crate::cql) proof fn lemma_counted_row(
    names: Seq<Text>,
    rows: Text,
    worths: Seq<Worth>,
    g: Ground,
    read: Events,
    row: Record,
)
    requires
        names.push(rows).no_duplicates(),
        worths.len() == names.len(),
        grouped_row(
            columns_named(names.push(rows)),
            worths.map_values(|w: Worth| said_by(w)).push(says_all()),
        )(g, read, row),
    ensures
        exists|mine: Seq<Value>| #[trigger] of_grouped(names, rows, worths, g, read, row, mine),
{
    let n = names.len();
    let all = names.push(rows);
    let columns = columns_named(all);
    let said: Seq<Said> = worths.map_values(|w: Worth| said_by(w)).push(says_all());
    let full = choose|full: Seq<Value>|
        #![trigger row_of(columns, full)]
        full.len() == columns.len() && row == row_of(columns, full) && forall|k: int|
            0 <= k < columns.len() ==> (#[trigger] said[k])(g.env, read, full[k]);
    let mine = full.take(n as int);
    lemma_in_list_row(all, full);
    lemma_grouped_columns(all, full);
    assert(said[n as int](g.env, read, full[n as int]));
    assert(full[n as int] == Value::Int(read.len() as int));
    assert(all[n as int] == rows);
    assert forall|i: int| 0 <= i < n implies value_at(row, column_of(#[trigger] names[i]))
        == mine[i] by {
        assert(all[i] == names[i]);
    }
    assert forall|i: int| 0 <= i < n implies holds(row, column_of(#[trigger] names[i])) by {
        assert(all[i] == names[i]);
    }
    assert forall|i: int| 0 <= i < n implies said_by(#[trigger] worths[i])(
        g.env,
        read,
        mine[i],
    ) by {
        assert(said[i](g.env, read, full[i]));
    }
    assert forall|c: Text| #[trigger]
        value_at(row, c) is Missing || c == column_of(rows) || exists|i: int|
            0 <= i < names.len() && c == column_of(#[trigger] names[i]) by {
        if !(value_at(row, c) is Missing) && c != column_of(rows) {
            let j = choose|j: int| 0 <= j < all.len() && c == column_of(#[trigger] all[j]);
            assert(all[j] == names[j]);
        }
    }
    assert(of_grouped(names, rows, worths, g, read, row, mine));
}

/// The row behind the `map` that takes the counts of no events out.
proof fn lemma_noughted(
    names: Seq<Text>,
    rows: Text,
    worths: Seq<Worth>,
    at: Seq<int>,
    targets: Seq<Text>,
    g: Ground,
    read: Events,
    row: Record,
    after: Record,
    mine: Seq<Value>,
)
    requires
        of_grouped(names, rows, worths, g, read, row, mine),
        names.push(rows).no_duplicates(),
        no_sum(worths),
        worths.len() == names.len(),
        targets.len() == at.len(),
        forall|k: int|
            0 <= k < at.len() ==> 0 <= #[trigger] at[k] < names.len() && worths[at[k]] is Count,
        forall|k: int| 0 <= k < at.len() ==> #[trigger] targets[k] == column_of(names[at[k]]),
        forall|i: int| 0 <= i < names.len() && (#[trigger] worths[i]) is Count ==> at.contains(i),
        forall|c: Text| #[trigger]
            value_at(after, c) == if targets.contains(c) {
                Seq::new(
                    at.len(),
                    |k: int| nought_of(g.env, row, column_of(names[at[k]]), column_of(rows)),
                )[last_of(targets, c)]
            } else {
                value_at(row, c)
            },
    ensures
        mapped_row(names, rows, worths)(g, read, after),
{
    reveal(no_sum);
    let n = names.len();
    let all = names.push(rows);
    assert forall|a: int, b: int| 0 <= a < n && 0 <= b < n && a != b implies names[a]
        != names[b] by {
        assert(all[a] != all[b]);
    }
    assert forall|i: int| 0 <= i < names.len() implies value_at(
        after,
        column_of(#[trigger] names[i]),
    ) == shown(g.env, read, mine[i]) by {
        let c = column_of(names[i]);
        assert(said_by(worths[i])(g.env, read, mine[i]));
        assert(value_at(row, c) == mine[i]);
        super::layouts::lemma_last(targets, c);
        if targets.contains(c) {
            let k = last_of(targets, c);
            assert(targets[k] == column_of(names[at[k]]));
            lemma_columns_apart(names[at[k]], names[i]);
            assert(at[k] == i);
        } else {
            if worths[i] is Count {
                assert(at.contains(i));
                let k = at.index_of(i);
                assert(targets[k] == column_of(names[at[k]]));
                assert(targets.contains(c));
            }
            if read.len() == 0 {
                lemma_shown_of_none(worths[i], g.env, read, mine[i]);
            }
        }
    }
    assert forall|c: Text| #[trigger]
        value_at(after, c) is Missing || c == column_of(rows) || exists|i: int|
            0 <= i < names.len() && c == column_of(#[trigger] names[i]) by {
        if !(value_at(after, c) is Missing) && c != column_of(rows) {
            super::layouts::lemma_last(targets, c);
            if targets.contains(c) {
                let k = last_of(targets, c);
                assert(c == column_of(names[at[k]]));
            } else {
                assert(value_at(row, c) == value_at(after, c));
            }
        }
    }
    assert(mapped_with(names, rows, worths, g, read, after, mine));
}

/// The row behind the `map` that drops the count of rows.
proof fn lemma_without_rows(
    names: Seq<Text>,
    rows: Text,
    worths: Seq<Worth>,
    g: Ground,
    read: Events,
    row: Record,
    after: Record,
)
    requires
        names.push(rows).no_duplicates(),
        mapped_row(names, rows, worths)(g, read, row),
        forall|c: Text| #[trigger]
            value_at(after, c) == if c == column_of(rows) {
                Value::Missing
            } else {
                value_at(row, c)
            },
    ensures
        listed_row(names, worths)(g, read, after),
{
    let n = names.len();
    let all = names.push(rows);
    let mine = choose|mine: Seq<Value>| #[trigger]
        mapped_with(names, rows, worths, g, read, row, mine);
    let out = shown_all(g.env, read, mine);
    assert(stands(names, out, after)) by {
        assert forall|i: int| 0 <= i < names.len() implies value_at(
            after,
            column_of(#[trigger] names[i]),
        ) == out[i] by {
            assert(all[i] != all[n as int]);
            lemma_columns_apart(names[i], rows);
        }
        assert forall|c: Text| #[trigger]
            value_at(after, c) is Missing || exists|i: int|
                0 <= i < names.len() && c == column_of(#[trigger] names[i]) by {
            if !(value_at(after, c) is Missing) {
                assert(value_at(row, c) == value_at(after, c));
            }
        }
    }
    assert(listed_with(names, worths, g, read, after, mine));
}

/// A list with a count in it: the `group` also counts all rows, a `map` takes the counts out
/// of the row of no events where the open value says so, and another drops the count of rows.
/// Such a plan is a flow of `stats()` of the functions.
pub(in crate::cql) proof fn lemma_counted_list_flows(
    node: formal::Json,
    placed: formal::Json,
    mapped: formal::Json,
    again: formal::Json,
    dropped: formal::Json,
    set: Seq<(String, Term)>,
    drop: Seq<String>,
    plans: Names,
    s: Shape,
    may: May,
    t: Shape,
    of: Seq<Reading>,
    names: Seq<Text>,
    worths: Seq<Worth>,
    rows: Text,
    at: Seq<int>,
    first: Holds,
)
    requires
        no_sum(worths),
        folded(node, plans, s, may, |e: Env| true, first),
        forall|g: Ground, read: Events, row: Record|
            #![trigger first(g, read, row)]
            first(g, read, row) ==> exists|mine: Seq<Value>| #[trigger]
                of_grouped(names, rows, worths, g, read, row, mine),
        forall|p: means::Plan| #[trigger] says_plan(placed, p) ==> says_plan(node, p),
        is_node(mapped, "map"@, seq![("input"@, placed), ("set"@, each_pair(set))]),
        forall|p: means::Plan| #[trigger] says_plan(again, p) ==> says_plan(mapped, p),
        is_node(
            dropped,
            "map"@,
            seq![
                ("input"@, again),
                ("set"@, each_pair(Seq::empty())),
                ("drop"@, crate::made::each(drop)),
            ],
        ),
        drop.map_values(|one: String| one@) == seq![column_of(rows)],
        own_names(names.push(rows)),
        all_read_as(of, names, worths),
        set.len() == at.len(),
        at.no_duplicates(),
        forall|k: int|
            0 <= k < at.len() ==> 0 <= #[trigger] at[k] < names.len() && worths[at[k]] is Count,
        forall|i: int| 0 <= i < names.len() && (#[trigger] worths[i]) is Count ==> at.contains(i),
        forall|k: int|
            0 <= k < at.len() ==> (#[trigger] set[k]).0@ == column_of(names[at[k]])
                && takes_noughts(set[k].1, column_of(names[at[k]]), column_of(rows)),
        t.cols == sets_in(gathered(), typed(names, worths)),
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row),
    ensures
        flows(dropped, plans, t, behind(may, alone(stats_of(of)))),
{
    hide(grouped_row);
    hide(mapped_row);
    hide(stats_of);
    let n = names.len();
    let all = names.push(rows);
    let columns = columns_named(all);
    let said: Seq<Said> = worths.map_values(|w: Worth| said_by(w)).push(says_all());
    let of_none = |e: Env| true;
    let second_holds = mapped_row(names, rows, worths);
    let last = listed_row(names, worths);
    let values = without_noughts(names, rows, at);
    let good = |e: Env, row: Record|
        holds(row, column_of(rows)) && value_at(row, column_of(rows)) is Int && forall|i: int|
            0 <= i < names.len() ==> holds(row, column_of(#[trigger] names[i])) && (
            worths[i] is Count ==> one(value_at(row, column_of(names[i]))) == value_at(
                row,
                column_of(names[i]),
            ));
    let targets = set_names(set);
    assert(names.no_duplicates()) by {
        assert forall|a: int, b: int|
            0 <= a < names.len() && 0 <= b < names.len() && a != b implies names[a] != names[b] by {
            assert(all[a] != all[b]);
        }
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] names[i] != rows by {
        assert(all[i] != all[n as int]);
    }
    assert(targets.no_duplicates()) by {
        assert forall|a: int, b: int|
            0 <= a < targets.len() && 0 <= b < targets.len() && a != b implies targets[a]
            != targets[b] by {
            assert(set[a].0@ == column_of(names[at[a]]) && set[b].0@ == column_of(names[at[b]]));
            assert(at[a] != at[b]);
            lemma_columns_apart(names[at[a]], names[at[b]]);
        }
    }
    lemma_folded_dressed(placed, node, plans, s, may, of_none, first);
    assert forall|p: means::Plan| #[trigger] says_plan(mapped, p) implies says_map(
        p,
        placed,
        set,
        None,
        Seq::empty(),
    ) by {
        lemma_sets(mapped, placed, set, p);
    }
    assert forall|w: World, here: opentide_semantics::env::Scope, k: int|
        #![trigger worth(w, set[k].1, here, values(w.env, here.row)[k])]
        good(w.env, here.row) && 0 <= k < set.len() implies worth(
        w,
        set[k].1,
        here,
        values(w.env, here.row)[k],
    ) by {
        let i = at[k];
        assert(set[k].0@ == column_of(names[i]));
        assert(holds(here.row, column_of(names[i])));
    }
    assert forall|g: Ground, read: Events, row: Record|
        #![trigger first(g, read, row)]
        first(g, read, row) implies good(g.env, row) && forall|to: Seq<(Text, means::Term)>|
        #![trigger set_on(row, to, None, means::Naming { names: Seq::empty(), like: Seq::empty() }, values(g.env, row))]
        to.len() == set.len() && (forall|k: int|
            0 <= k < set.len() ==> (#[trigger] to[k]).0 == set[k].0@) ==> second_holds(
            g,
            read,
            set_on(
                row,
                to,
                None,
                means::Naming { names: Seq::empty(), like: Seq::empty() },
                values(g.env, row),
            ),
        ) by {
        let mine = choose|mine: Seq<Value>| #[trigger]
            of_grouped(names, rows, worths, g, read, row, mine);
        assert(good(g.env, row)) by {
            assert forall|i: int| 0 <= i < names.len() implies holds(
                row,
                column_of(#[trigger] names[i]),
            ) && (worths[i] is Count ==> one(value_at(row, column_of(names[i]))) == value_at(
                row,
                column_of(names[i]),
            )) by {
                if worths[i] is Count {
                    assert(said_by(worths[i])(g.env, read, mine[i]));
                    assert(mine[i] is Int || mine[i] is Real) by {
                        assert(said_by(worths[i])(g.env, read, mine[i]));
                    }
                    reveal_with_fuel(one, 2);
                }
            }
        }
        assert forall|to: Seq<(Text, means::Term)>|
            #![trigger set_on(row, to, None, means::Naming { names: Seq::empty(), like: Seq::empty() }, values(g.env, row))]
            to.len() == set.len() && (forall|k: int|
                0 <= k < set.len() ==> (#[trigger] to[k]).0 == set[k].0@) implies second_holds(
            g,
            read,
            set_on(
                row,
                to,
                None,
                means::Naming { names: Seq::empty(), like: Seq::empty() },
                values(g.env, row),
            ),
        ) by {
            let after = set_on(
                row,
                to,
                None,
                means::Naming { names: Seq::empty(), like: Seq::empty() },
                values(g.env, row),
            );
            let put = values(g.env, row);
            assert forall|k: int| 0 <= k < targets.len() implies (#[trigger] to[k]).0 == targets[k]
                && targets[k] == column_of(names[at[k]]) by {
                assert(set[k].0@ == column_of(names[at[k]]));
            }
            assert forall|c: Text| #[trigger]
                value_at(after, c) == if targets.contains(c) {
                    put[last_of(targets, c)]
                } else {
                    value_at(row, c)
                } by {
                lemma_then_holds(row, to, targets, put, None, Seq::empty(), c);
                super::layouts::lemma_last(targets, c);
            }
            lemma_noughted(names, rows, worths, at, targets, g, read, row, after, mine);
        }
    }
    lemma_folded_mapped(
        mapped,
        placed,
        set,
        Seq::empty(),
        plans,
        s,
        may,
        of_none,
        first,
        second_holds,
        values,
        good,
    );
    lemma_folded_dressed(again, mapped, plans, s, may, of_none, second_holds);
    let nothing = Seq::<(String, Term)>::empty();
    let gone = seq![column_of(rows)];
    assert forall|p: means::Plan| #[trigger] says_plan(dropped, p) implies says_map(
        p,
        again,
        nothing,
        None,
        gone,
    ) by {
        lemma_drops(dropped, again, drop, p);
    }
    let no_values = |e: Env, row: Record| Seq::<Value>::empty();
    let fine = |e: Env, row: Record| true;
    assert forall|g: Ground, read: Events, row: Record|
        #![trigger second_holds(g, read, row)]
        second_holds(g, read, row) implies fine(g.env, row) && forall|to: Seq<(Text, means::Term)>|
        #![trigger set_on(row, to, None, means::Naming { names: gone, like: Seq::empty() }, no_values(g.env, row))]
        to.len() == nothing.len() && (forall|k: int|
            0 <= k < nothing.len() ==> (#[trigger] to[k]).0 == nothing[k].0@) ==> last(
            g,
            read,
            set_on(
                row,
                to,
                None,
                means::Naming { names: gone, like: Seq::empty() },
                no_values(g.env, row),
            ),
        ) by {
        assert forall|to: Seq<(Text, means::Term)>|
            #![trigger set_on(row, to, None, means::Naming { names: gone, like: Seq::empty() }, no_values(g.env, row))]
            to.len() == nothing.len() implies last(
            g,
            read,
            set_on(
                row,
                to,
                None,
                means::Naming { names: gone, like: Seq::empty() },
                no_values(g.env, row),
            ),
        ) by {
            let after = set_on(
                row,
                to,
                None,
                means::Naming { names: gone, like: Seq::empty() },
                no_values(g.env, row),
            );
            assert forall|c: Text| #[trigger]
                value_at(after, c) == if c == column_of(rows) {
                    Value::Missing
                } else {
                    value_at(row, c)
                } by {
                lemma_then_holds(row, to, Seq::empty(), Seq::empty(), None, gone, c);
                assert(gone[0] == column_of(rows));
                assert(gone.contains(c) == (c == column_of(rows)));
            }
            lemma_without_rows(names, rows, worths, g, read, row, after);
        }
    }
    lemma_folded_mapped(
        dropped,
        again,
        nothing,
        gone,
        plans,
        s,
        may,
        of_none,
        second_holds,
        last,
        no_values,
        fine,
    );
    assert forall|g: Ground, read: Events, row: Record|
        #![trigger last(g, read, row)]
        last(g, read, row) implies exists|mine: Seq<Value>|
        #![trigger shown_all(g.env, read, mine)]
        mine.len() == names.len() && stands(names, shown_all(g.env, read, mine), row) && forall|
            i: int,
        |
            0 <= i < names.len() ==> said_by(#[trigger] worths[i])(g.env, read, mine[i]) by {
        let mine = choose|mine: Seq<Value>| #[trigger]
            listed_with(names, worths, g, read, row, mine);
        assert(listed_with(names, worths, g, read, row, mine));
    }
    assert(own_names(names)) by {
        assert forall|i: int| 0 <= i < names.len() implies (#[trigger] names[i]).len() > 0 by {
            assert(all[i] == names[i]);
        }
    }
    lemma_list_flows(dropped, plans, s, may, of_none, last, t, of, names, worths);
}

} // verus!
