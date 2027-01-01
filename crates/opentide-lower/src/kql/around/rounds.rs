//! A `summarize` with expressions around its aggregates (#5243), as the lowering makes it: a
//! group that is asked every aggregate there is, those within an expression under a hidden
//! column, and a `map` of its rows that sets each expression and drops what is hidden.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, as_map};
use opentide_semantics::value::{Record, Text, Value, over};
use vstd::prelude::*;

use super::super::Kql;
use super::super::beside::without;
use super::super::extended::{always_there, item_value};
use super::super::frame::{covered, walks_terms};
use super::super::grouped::{
    Ask, Said, Summing, after_sums, aggregate_name, all_differ, argument_at, ask_says, covers_sums,
    is_asked, key_name, percent_at, said, sum_columns, sum_names, sums_so, tells_sums, walks_sums,
};
use super::super::meaning::tables::grouped::{
    aggregates_of, gives_several, is_bare, keys_of, of_group, of_members, percent_name, rows_at,
    summaries, summary_names,
};
use super::super::meaning::tables::rows::{Rows, any_order, in_any_order, then};
use super::super::meaning::{Asked, Tabled, type_of, value};
use super::super::scalar::Row;
use super::super::staged::{after_stage, at_work, carries, sees};
use super::super::stands::stand_name;
use super::super::tree::{Argument, Call, Expr, Gives, Item, Says, Stage};
use super::super::types::{Table, Type};
use super::percentiles::{percentile_said, reads_apart};
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each, each_pair};

verus! {

// ------------------------------------------------------------------ what is made
/// What such a `summarize` is made of.
pub(in crate::kql) ghost struct Rounding {
    /// The group: its keys, what is asked under a column of the query, and last what is asked
    /// under a hidden one.
    pub(in crate::kql) sums: Summing,
    /// The calls that stand as the hidden columns, in the order of those: the byte where each is
    /// written, and its type.
    pub(in crate::kql) list: Seq<(usize, Type)>,
    /// The expressions, each under its column.
    pub(in crate::kql) sets: Seq<(Text, Expr)>,
    /// Of each column of the result, which it is: of those the group has under a column of the
    /// query, or after them of the expressions.
    pub(in crate::kql) from: Seq<int>,
}

/// How many columns the group has that are the query's.
pub(in crate::kql) open spec fn shown(g: Rounding) -> int {
    sum_names(g.sums).len() - g.list.len()
}

/// The names of the hidden columns.
pub(in crate::kql) open spec fn hidden_names(g: Rounding) -> Seq<Text> {
    g.list.map_values(|c: (usize, Type)| stand_name(c.1, c.0 as nat))
}

/// The name of a column of the group that is shown, or of an expression.
pub(in crate::kql) open spec fn round_name(g: Rounding, i: int) -> Text {
    if i < shown(g) {
        sum_names(g.sums)[i]
    } else {
        g.sets[i - shown(g)].0
    }
}

/// Whether it is put together so: the hidden columns come last in the group, no two calls are
/// written at one byte, no column of the query looks like a hidden one, and each column of the
/// result is another.
pub(in crate::kql) open spec fn tells_rounds(g: Rounding) -> bool {
    &&& tells_sums(g.sums)
    &&& g.list.len() <= g.sums.asks.len()
    &&& sum_names(g.sums).skip(shown(g)) == hidden_names(g)
    &&& forall|i: int, j: int|
        0 <= i < j < g.list.len() ==> (#[trigger] g.list[i]).0 != (#[trigger] g.list[j]).0
    &&& g.from.len() == shown(g) + g.sets.len()
    &&& forall|i: int| 0 <= i < g.from.len() ==> 0 <= #[trigger] g.from[i] < g.from.len()
    &&& forall|i: int, j: int|
        0 <= i < j < g.from.len() ==> #[trigger] g.from[i] != #[trigger] g.from[j]
    &&& forall|i: int, j: int|
        0 <= i < j < g.from.len() ==> #[trigger] round_name(g, i) != #[trigger] round_name(g, j)
    &&& forall|i: int, ty: Type, start: nat|
        0 <= i < g.from.len() ==> #[trigger] round_name(g, i) != #[trigger] stand_name(ty, start)
}

// ------------------------------------------------------------------ what it gives
/// Whether a row is what the `map` makes of a row of the group: what is hidden is gone, and each
/// expression is set.
pub(in crate::kql) open spec fn is_set(
    g: Rounding,
    row: Record,
    vals: Seq<Value>,
    out: Record,
) -> bool {
    &&& vals.len() == g.sets.len()
    &&& out == over(
        without(row, hidden_names(g)),
        Seq::new(g.sets.len(), |k: int| (g.sets[k].0, vals[k])),
    )
}

/// Whether the group gives `mid` of some rows, the expressions come to these values at its rows,
/// and this is what the `map` makes of them.
pub(in crate::kql) open spec fn rounds_so(
    q: Asked,
    t: Tabled,
    g: Rounding,
    rows: Seq<Record>,
    keyed: Seq<Seq<Value>>,
    groups: Seq<Seq<int>>,
    says: Seq<Seq<Value>>,
    mid: Seq<Record>,
    vals: Seq<Seq<Value>>,
    out: Seq<Record>,
) -> bool {
    &&& sums_so(q, t, g.sums, rows, keyed, groups, says, mid)
    &&& vals.len() == groups.len()
    &&& out.len() == groups.len()
    &&& forall|n: int| 0 <= n < groups.len() ==> (#[trigger] vals[n]).len() == g.sets.len()
    &&& forall|n: int, k: int|
        0 <= n < groups.len() && 0 <= k < g.sets.len() ==> value(
            of_members(q, t, rows_at(rows, groups[n]), mid[n]),
            g.sets[k].1,
        )(Ok(#[trigger] vals[n][k]))
    &&& forall|n: int| 0 <= n < groups.len() ==> is_set(g, mid[n], vals[n], #[trigger] out[n])
}

/// What it may give of some rows; it never stops.
pub(in crate::kql) open spec fn rounds(q: Asked, t: Tabled, g: Rounding) -> spec_fn(
    Seq<Record>,
) -> Rows {
    |rows: Seq<Record>|
        |f: Fate<Seq<Record>>|
            f is Ok && exists|
                keyed: Seq<Seq<Value>>,
                groups: Seq<Seq<int>>,
                says: Seq<Seq<Value>>,
                mid: Seq<Record>,
                vals: Seq<Seq<Value>>,
            | #[trigger]
                rounds_so(q, t, g, rows, keyed, groups, says, mid, vals, f->Ok_0)
}

/// The type of a column of the group that is shown, or of an expression.
pub(in crate::kql) open spec fn round_type(q: Asked, t: Tabled, g: Rounding, i: int) -> Type {
    if i < shown(g) {
        sum_columns(q, t, g.sums)[i].1
    } else {
        type_of(of_group(q, t, Seq::empty()), g.sets[i - shown(g)].1)
    }
}

/// The columns of the result.
pub(in crate::kql) open spec fn round_columns(q: Asked, t: Tabled, g: Rounding) -> Seq<
    (Text, Type),
> {
    g.from.map_values(|i: int| (round_name(g, i), round_type(q, t, g, i)))
}

/// The table after it.
pub(in crate::kql) open spec fn after_rounds(q: Asked, t: Tabled, g: Rounding) -> Tabled {
    Tabled {
        columns: round_columns(q, t, g),
        open: false,
        stored: Map::empty(),
        may: in_any_order(then(t.may, rounds(q, t, g))),
        given: t.given,
        untold: t.untold,
    }
}

// ------------------------------------------------------------------ what is covered
/// Whether some rows are a group of rows that the table may have.
pub(in crate::kql) open spec fn is_of_table(t: Tabled, members: Seq<Record>) -> bool {
    exists|rows: Seq<Record>, places: Seq<int>|
        (t.may)(Ok(rows)) && (forall|i: int|
            0 <= i < places.len() ==> 0 <= #[trigger] places[i] < rows.len()) && members
            == #[trigger] rows_at(rows, places)
}

/// Whether a row holds, under the name of each thing asked, what may be said of it of these
/// rows, and no other column that looks hidden.
pub(in crate::kql) open spec fn holds_asks(
    q: Asked,
    t: Tabled,
    g: Rounding,
    members: Seq<Record>,
    row: Record,
) -> bool {
    &&& forall|k: int|
        0 <= k < g.sums.asks.len() ==> {
            let of = #[trigger] g.sums.asks[k];
            &&& as_map(row).contains_key(of.name)
            &&& ask_says(q, t, members, of.said, as_map(row)[of.name])
        }
    &&& forall|ty: Type, start: nat| #[trigger]
        as_map(row).contains_key(stand_name(ty, start)) ==> hidden_names(g).contains(
            stand_name(ty, start),
        )
}

/// Whether the walk covers each expression, at a row of the group.
pub(in crate::kql) open spec fn covers_sets(
    q: Asked,
    t: Tabled,
    g: Rounding,
    members: Seq<Record>,
    row: Record,
) -> bool {
    let here = of_members(q, t, members, row);
    forall|k: int|
        0 <= k < g.sets.len() ==> {
            let e = (#[trigger] g.sets[k]).1;
            &&& covered(here, e)
            &&& forall|stop: Stop| !(#[trigger] value(here, e)(Err(stop)))
            &&& type_of(here, e) == Type::Str ==> always_there(value(here, e))
        }
}

/// Whether the proof covers it.
pub(in crate::kql) open spec fn covers_rounds(q: Asked, t: Tabled, g: Rounding) -> bool {
    &&& tells_rounds(g)
    &&& covers_sums(q, t, g.sums)
    &&& forall|k: int|
        0 <= k < g.sets.len() ==> doubled((#[trigger] g.sets[k]).0) == g.sets[k].0
    &&& exists|members: Seq<Record>, row: Record| #[trigger]
        holds_asks(q, t, g, members, row) && covers_sets(q, t, g, members, row)
    &&& forall|members: Seq<Record>, row: Record|
        is_of_table(t, members) && #[trigger] holds_asks(q, t, g, members, row) ==> covers_sets(
            q,
            t,
            g,
            members,
            row,
        )
}

// ------------------------------------------------------------------ the lowering gives it
/// Whether a table is the group's with the expressions set, and what is hidden dropped.
pub(in crate::kql) open spec fn is_rounded(
    few: Table,
    to: Table,
    g: Rounding,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    made: Seq<(Term, Type)>,
) -> bool {
    &&& set.len() == g.sets.len() && made.len() == g.sets.len()
    &&& forall|k: int|
        0 <= k < set.len() ==> (#[trigger] set[k]).0@ == g.sets[k].0 && set[k].1 == made[k].0
    &&& gone.map_values(|x: String| x@) == hidden_names(g)
    &&& is_node(
        to.plan.formal(),
        "map"@,
        seq![("input"@, few.plan.formal()), ("set"@, each_pair(set)), ("drop"@, each(gone))],
    )
    &&& to.columns@.len() == g.from.len()
    &&& forall|i: int|
        0 <= i < g.from.len() ==> (#[trigger] to.columns@[i]).0@ == round_name(g, g.from[i])
            && to.columns@[i].1 == if g.from[i] < shown(g) {
            few.columns@[g.from[i]].1
        } else {
            made[g.from[i] - shown(g)].1
        }
    &&& !to.open
    &&& to.order@.len() == 0
    &&& to.split@.len() == 0
    &&& to.copies.keeps_none()
}

/// The row that the expressions are read at: one of the group, whose hidden columns stand for
/// the calls.
pub(in crate::kql) open spec fn is_grouped_row(row: Row, from: Table, g: Rounding) -> bool {
    &&& row.columns@ == from.columns@
    &&& row.open == from.open
    &&& row.side is None
    &&& row.search is None
    &&& row.aggregates is None
    &&& row.stands matches Some(list) && list@ == g.list
}

/// What is said of the lowering of such a `summarize`.
pub(in crate::kql) open spec fn walks_rounds(
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    g: Rounding,
) -> bool {
    forall|q: Asked, w: opentide_semantics::meaning::World, t: Tabled|
        #![trigger at_work(before, from, q, t), sees(q, w)]
        at_work(before, from, q, t) && sees(q, w) && covers_rounds(q, t, g) ==> carries(
            before,
            from,
            after,
            to,
            q,
            t,
            after_rounds(q, t, g),
        )
}

/// The `map` over the group gives what the expressions mean.
pub(in crate::kql) proof fn lemma_rounds(
    k: Kql,
    from: Table,
    mid: Kql,
    few: Table,
    row0: Row,
    after: Kql,
    row1: Row,
    g: Rounding,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    made: Seq<(Term, Type)>,
    to: Table,
)
    requires
        tells_rounds(g),
        walks_sums(k, from, mid, few, g.sums),
        is_grouped_row(row0, from, g),
        walks_terms(mid, row0, after, row1, g.sets.map_values(|s: (Text, Expr)| s.1), made),
        few.columns@.len() == sum_names(g.sums).len(),
        is_rounded(few, to, g, set, gone, made),
    ensures
        walks_rounds(k, from, after, to, g),
{
    admit();
}

// ------------------------------------------------------------------ the stage is that
/// Whether the columns that an item of the stage gives are these of the lowering's.
pub(in crate::kql) open spec fn is_part(g: Rounding, it: Item, part: Seq<int>) -> bool {
    let e = item_value(it);
    let first = g.sums.keys.len() as int;
    if aggregate_name(it) is Some {
        // One aggregate alone.
        &&& part.len() == 1
        &&& first <= part[0] < shown(g)
        &&& g.sums.asks[part[0] - first] == Ask { name: aggregate_name(it)->0, said: said(e)->0 }
    } else if gives_several(e) {
        // `percentiles`, each of its columns asked alone.
        &&& it.gives is Unnamed
        &&& e.says matches Says::Call(c) && c.name@ == "percentiles"@ && c.args@.len() >= 2
            && title_said(c) is Some && part.len() == c.args@.len() - 1 && forall|i: int|
            0 <= i < part.len() ==> {
                &&& first <= #[trigger] part[i] < shown(g)
                &&& percentile_said(c, i) is Some
                &&& g.sums.asks[part[i] - first] == Ask {
                    name: "percentile_"@ + title_said(c)->0 + "_"@ + percent_name(c, i + 1),
                    said: percentile_said(c, i)->0,
                }
            }
    } else {
        // An expression, under the name that the query gives it.
        &&& !is_bare(e)
        &&& part.len() == 1
        &&& shown(g) <= part[0] < g.from.len()
        &&& it.gives matches Gives::Named(name, Some(_)) && g.sets[part[0] - shown(g)] == (
            name@,
            e,
        )
    }
}

/// What the column of a call is named after: its first argument.
pub(in crate::kql) open spec fn title_said(c: Call) -> Option<Text> {
    super::super::grouped::argument_title(c)
}

/// Whether these are the keys and items of the stage.
pub(in crate::kql) open spec fn is_rounding(
    keys: Seq<Item>,
    aggs: Seq<Item>,
    g: Rounding,
    parts: Seq<Seq<int>>,
) -> bool {
    &&& tells_rounds(g)
    &&& g.sums.keys == keys
    &&& parts.len() == aggs.len()
    &&& forall|k: int| 0 <= k < aggs.len() ==> is_part(g, #[trigger] aggs[k], parts[k])
    &&& g.from == Seq::new(keys.len(), |i: int| i) + parts.flatten()
}

/// What the first column of a `percentiles` asks.
pub(in crate::kql) open spec fn first_percentile(e: Expr) -> Option<Said> {
    match e.says {
        Says::Call(c) => percentile_said(c, 0),
        _ => None,
    }
}

/// Of a `percentiles`, that no two of the values read stand alike and are not one: nothing says
/// in which order they are read.
pub(in crate::kql) open spec fn reads_one_way(q: Asked, t: Tabled, aggs: Seq<Item>) -> bool {
    any_order(t) ==> forall|k: int, members: Seq<Record>|
        #![trigger aggs[k], is_of_table(t, members)]
        0 <= k < aggs.len() && is_of_table(t, members) ==> (first_percentile(
            item_value(aggs[k]),
        ) matches Some(of) ==> reads_apart(q, t, of, members))
}

/// Whether the proof covers a `summarize` with such items.
pub(in crate::kql) open spec fn covers_around(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
) -> bool {
    &&& reads_one_way(q, t, aggs)
    &&& exists|g: Rounding, parts: Seq<Seq<int>>| #[trigger]
        is_rounding(keys, aggs, g, parts)
    &&& forall|g: Rounding, parts: Seq<Seq<int>>| #[trigger]
        is_rounding(keys, aggs, g, parts) && types_right(q, t, g) ==> covers_rounds(q, t, g)
}

/// Whether each hidden column says the type that its call has.
pub(in crate::kql) open spec fn types_right(q: Asked, t: Tabled, g: Rounding) -> bool {
    forall|i: int|
        0 <= i < g.list.len() ==> (#[trigger] g.list[i]).1 == sum_columns(q, t, g.sums)[shown(g) + i].1
}

/// What the lowering gives, the stage may give, under the columns that it has.
pub(in crate::kql) proof fn lemma_rounds_of_stage(
    q: Asked,
    t: Tabled,
    s: Stage,
    g: Rounding,
    parts: Seq<Seq<int>>,
)
    requires
        s.is is Summarize,
        is_rounding(keys_of(s), aggregates_of(s), g, parts),
        covers_rounds(q, t, g),
        reads_one_way(q, t, aggregates_of(s)),

    ensures
        ({
            let (u, v) = (after_rounds(q, t, g), after_stage(q, t, s));
            &&& v.columns == u.columns
            &&& v.open == u.open
            &&& v.stored == u.stored
            &&& v.given == u.given
            &&& forall|f: Fate<Seq<Record>>| #[trigger] (u.may)(f) ==> (v.may)(f)
        }),
{
    admit();
}

} // verus!
