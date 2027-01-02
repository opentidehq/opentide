//! `summarize arg_max(t, *) by a`: the row of each group that has the greatest value, as it is,
//! and the same of the least (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6015
use opentide_semantics::env::Fate;
use opentide_semantics::keys::with_ints;
use opentide_semantics::number::is_finite;
use opentide_semantics::value::{Record, Text, Value, in_order, key, one};
use vstd::prelude::*;

use super::extended::item_value;
use super::grouped::{all_differ, key_name};
use super::meaning::tables::grouped::{
    aggregate_at, aggregates_of, arg_star, better, gives_the_row, in_a_group, is_grouping,
    is_internal, keys_at, keys_of, of_as_many, rows_at, rows_of, shown_alike, shown_as,
    shows_alike, stop_of, summaries, summary_names, summary_of, summary_row,
};
use super::meaning::tables::{cell, on_row};
use super::meaning::{Asked, Tabled, found};
use super::staged::{all_fit, fits_row};
use super::tree::{Argument, Expr, Gives, Item, Says, Stage};
use super::types::Type;
use crate::esql::value::doubled;

pub(in crate::kql) mod alone;
pub(in crate::kql) mod beside;
mod columns;
mod rows;
mod told;

pub(in crate::kql) use columns::lemma_picked_columns;
use columns::*;
use rows::*;
pub(in crate::kql) use told::{
    covers_picked, lemma_picked, lemma_same_picked, lemma_told_picks_none,
};

verus! {

/// The column that an expression is by its name alone.
pub(in crate::kql) open spec fn column_said(e: Expr) -> Option<Text> {
    match e.says {
        Says::Name(n) => Some(n.text@),
        _ => None,
    }
}

/// What an aggregate that picks a row gives, beside its keys: whether a column that it picks by
/// comes first, as in `arg_max`, and then every other column, or those that it names.
pub(in crate::kql) ghost struct Shown {
    pub ordered: bool,
    pub names: Option<Seq<Text>>,
}

/// The columns that the rows are grouped by, of those picked by.
pub(in crate::kql) open spec fn few_of(by: Seq<Text>, shown: Shown) -> Seq<Text> {
    if shown.ordered {
        by.drop_last()
    } else {
        by
    }
}

/// The column that a row is picked by, as a list: none for `take_any`.
pub(in crate::kql) open spec fn x_list(by: Seq<Text>, shown: Shown) -> Seq<Text> {
    if shown.ordered {
        seq![by.last()]
    } else {
        Seq::empty()
    }
}

/// The same, where there is one.
pub(in crate::kql) open spec fn x_of(by: Seq<Text>, shown: Shown) -> Option<Text> {
    if shown.ordered {
        Some(by.last())
    } else {
        None
    }
}

/// The column that an argument is by its name alone.
pub(in crate::kql) open spec fn argument_column(a: Argument) -> Option<Text> {
    match a {
        Argument::Of(e) => column_said(e),
        _ => None,
    }
}

/// What follows `x` in such a call: `*`, or names of columns, at least one.
pub(in crate::kql) open spec fn shown_by(args: Seq<Argument>) -> Option<Shown> {
    if args.len() == 2 && arg_star(args[1]) {
        Some(Shown { ordered: true, names: None })
    } else if args.len() >= 2 && forall|i: int|
        1 <= i < args.len() ==> argument_column(#[trigger] args[i]) is Some {
        Some(
            Shown {
                ordered: true,
                names: Some(
                    Seq::new((args.len() - 1) as nat, |i: int| argument_column(args[i + 1])->0),
                ),
            },
        )
    } else {
        None
    }
}

/// What `take_any(*)` and `take_any(a, b)` give: `*`, or names of columns, at least two. `any`
/// would name its columns anew, and one of one column passes over the empty texts.
pub(in crate::kql) open spec fn taken_by(args: Seq<Argument>) -> Option<Shown> {
    if args.len() == 1 && arg_star(args[0]) {
        Some(Shown { ordered: false, names: None })
    } else if args.len() >= 2 && forall|i: int|
        0 <= i < args.len() ==> argument_column(#[trigger] args[i]) is Some {
        Some(
            Shown {
                ordered: false,
                names: Some(Seq::new(args.len(), |i: int| argument_column(args[i])->0)),
            },
        )
    } else {
        None
    }
}

/// What `arg_max(x, ...)`, `arg_min(x, ...)` and `take_any(...)` pick by: whether it is the
/// greatest and the column, which `take_any` has not, and what they give after it.
pub(in crate::kql) open spec fn pick_of(it: Item) -> Option<(bool, Text, Shown)> {
    match it.gives {
        Gives::Unnamed(e) => match e.says {
            Says::Call(c) => if c.name@ == "take_any"@ {
                match taken_by(c.args@) {
                    Some(shown) => Some((false, Seq::empty(), shown)),
                    None => None,
                }
            } else if (c.name@ == "arg_max"@ || c.name@ == "arg_min"@) && c.args@.len() >= 2 {
                match (argument_column(c.args@[0]), shown_by(c.args@)) {
                    (Some(name), Some(shown)) => Some((c.name@ == "arg_max"@, name, shown)),
                    _ => None,
                }
            } else {
                None
            },
            _ => None,
        },
        _ => None,
    }
}

/// What is given after the column picked by.
pub(in crate::kql) open spec fn shown_of(aggs: Seq<Item>) -> Shown {
    match pick_of(aggs[0]) {
        Some((_, _, shown)) => shown,
        None => Shown { ordered: true, names: None },
    }
}

/// The columns that the call names after `x`: none for `*`.
pub(in crate::kql) open spec fn named_in(shown: Shown) -> Seq<Text> {
    match shown.names {
        None => Seq::empty(),
        Some(names) => names,
    }
}

/// The column of a key that is one by its name alone.
pub(in crate::kql) open spec fn key_column(it: Item) -> Option<Text> {
    match it.gives {
        Gives::Unnamed(e) => column_said(e),
        _ => None,
    }
}

/// Whether the greatest value is picked, and not the least.
pub(in crate::kql) open spec fn greatest_of(aggs: Seq<Item>) -> bool {
    pick_of(aggs[0]) matches Some((greatest, _, _)) && greatest
}

/// The column that a row is picked by.
pub(in crate::kql) open spec fn value_of(aggs: Seq<Item>) -> Text {
    match pick_of(aggs[0]) {
        Some((_, x, _)) => x,
        None => Seq::empty(),
    }
}

/// The columns that the rows are grouped by, then the one that a row is picked by.
pub(in crate::kql) open spec fn picked_by(keys: Seq<Item>, aggs: Seq<Item>) -> Seq<Text> {
    let few = keys.map_values(|it: Item| key_column(it)->0);
    if shown_of(aggs).ordered {
        few.push(value_of(aggs))
    } else {
        few
    }
}

/// What both forms ask of the words, of keys or of none: the columns follow from this alone.
pub(in crate::kql) open spec fn picks_some(keys: Seq<Item>, aggs: Seq<Item>) -> bool {
    &&& aggs.len() == 1
    &&& pick_of(aggs[0]) is Some
    &&& forall|i: int| 0 <= i < keys.len() ==> key_column(#[trigger] keys[i]) is Some
    &&& all_differ(picked_by(keys, aggs) + named_in(shown_of(aggs)))
}

/// Whether a `summarize` is written as one that picks a row of each group.
pub(in crate::kql) open spec fn picks_rows(keys: Seq<Item>, aggs: Seq<Item>) -> bool {
    &&& aggs.len() == 1
    &&& pick_of(aggs[0]) is Some
    &&& keys.len() > 0
    &&& forall|i: int| 0 <= i < keys.len() ==> key_column(#[trigger] keys[i]) is Some
    &&& all_differ(picked_by(keys, aggs) + named_in(shown_of(aggs)))
}

/// The columns of the rows that are picked: those of the keys, the one they are picked by,
/// then every other one as the table has them, or those that are named.
pub(in crate::kql) open spec fn picked_columns(
    columns: Seq<(Text, Type)>,
    by: Seq<Text>,
    shown: Shown,
) -> Seq<(Text, Type)> {
    match shown.names {
        None => by.map_values(|name: Text| (name, found(columns, name)->0)) + columns.filter(
            |c: (Text, Type)| !by.contains(c.0),
        ),
        Some(names) => (by + names).map_values(|name: Text| (name, found(columns, name)->0)),
    }
}

/// Whether a key's cell is a value that a group tells apart as KQL does, and shows as it is.
pub(in crate::kql) open spec fn is_simple(v: Value) -> bool {
    &&& one(v) == v
    &&& with_ints(v) == v
    &&& !(v is List) && !(v is Map) && !(v is Real)
}

/// Whether the proof covers the picking at a row: each key is a plain value, and the one that a
/// row is picked by has an order, a null being the one value without. Kusto picks a `real(nan)`
/// whichever end is asked for, so a `real` is a number here.
pub(in crate::kql) open spec fn picks_at(
    t: Tabled,
    row: Record,
    by: Seq<Text>,
    shown: Shown,
) -> bool {
    &&& in_order(row)
    &&& forall|i: int|
        0 <= i < named_in(shown).len() ==> one(cell(t, row, #[trigger] named_in(shown)[i])) == cell(
            t,
            row,
            named_in(shown)[i],
        )
    &&& forall|i: int|
        0 <= i < few_of(by, shown).len() ==> is_simple(cell(t, row, #[trigger] by[i]))
    &&& shown.ordered ==> {
        &&& one(cell(t, row, by.last())) == cell(t, row, by.last())
        &&& key(cell(t, row, by.last())) is Missing <==> cell(t, row, by.last()) is Missing
        &&& cell(t, row, by.last()) matches Value::Real(bits) ==> is_finite(bits)
    }
}

/// Whether no column is one of the engine's own, which `*` leaves out.
pub(in crate::kql) open spec fn none_internal(columns: Seq<(Text, Type)>) -> bool {
    forall|i: int| 0 <= i < columns.len() ==> !is_internal((#[trigger] columns[i]).0)
}

/// A table whose names a module has as they are has no such column.
pub(in crate::kql) proof fn lemma_as_they_are(columns: Seq<(Text, Type)>)
    requires
        forall|i: int|
            0 <= i < columns.len() ==> doubled((#[trigger] columns[i]).0) == columns[i].0,
    ensures
        none_internal(columns),
{
    assert forall|i: int| 0 <= i < columns.len() implies !is_internal(
        (#[trigger] columns[i]).0,
    ) by {
        let name = columns[i].0;
        assert(doubled(name) == name);
        assert((seq!['$'] + name).len() == name.len() + 1);
    }
}

/// Whether the columns are those of a closed table, each with a type that says how it is read.
/// Where the call names its columns, no name of one that is given has a `.`: a row that does not
/// have such a one would have the name read a part of another column, which is taken away.
pub(in crate::kql) open spec fn picks_from(t: Tabled, by: Seq<Text>, shown: Shown) -> bool {
    &&& !t.open
    &&& shown.names is Some ==> forall|i: int|
        0 <= i < (by + named_in(shown)).len() ==> !(#[trigger] (by + named_in(shown))[i]).contains(
            '.',
        )
    &&& forall|i: int|
        0 <= i < named_in(shown).len() ==> found(t.columns, #[trigger] named_in(shown)[i]) is Some
    &&& t.stored == Map::<Text, Text>::empty()
    &&& all_differ(t.columns.map_values(|c: (Text, Type)| c.0))
    &&& forall|i: int|
        0 <= i < t.columns.len() ==> doubled((#[trigger] t.columns[i]).0) == t.columns[i].0
    &&& forall|i: int| 0 <= i < by.len() ==> found(t.columns, #[trigger] by[i]) is Some
    &&& shown.ordered ==> {
        &&& found(t.columns, by.last()) != Some(Type::Str)
        &&& found(t.columns, by.last()) != Some(Type::Unknown)
        &&& found(t.columns, by.last()) != Some(Type::Dyn)
        &&& found(t.columns, by.last()) != Some(Type::Guid)
    }
}

/// The cells of some columns.
pub(in crate::kql) open spec fn cells_of(t: Tabled, row: Record, names: Seq<Text>) -> Seq<Value> {
    names.map_values(|name: Text| cell(t, row, name))
}

/// Whether two rows are of one group: each key's cell is the same.
pub(in crate::kql) open spec fn is_one_group(
    t: Tabled,
    a: Record,
    b: Record,
    keys: Seq<Text>,
) -> bool {
    cells_of(t, a, keys) == cells_of(t, b, keys)
}

/// Whether rows are in groups by their keys' cells, each group's rows as the table has them.
pub(in crate::kql) open spec fn groups_rows(
    t: Tabled,
    rows: Seq<Record>,
    keys: Seq<Text>,
    groups: Seq<Seq<int>>,
) -> bool {
    &&& forall|g: int| 0 <= g < groups.len() ==> (#[trigger] groups[g]).len() > 0
    &&& forall|g: int, k: int|
        0 <= g < groups.len() && 0 <= k < groups[g].len() ==> 0 <= #[trigger] groups[g][k]
            < rows.len()
    &&& forall|g: int, k: int, m: int|
        0 <= g < groups.len() && 0 <= k < m < groups[g].len() ==> #[trigger] groups[g][k]
            < #[trigger] groups[g][m] && is_one_group(
            t,
            rows[groups[g][k]],
            rows[groups[g][m]],
            keys,
        )
    &&& forall|g: int, h: int|
        0 <= g < h < groups.len() ==> !is_one_group(
            t,
            rows[(#[trigger] groups[g])[0]],
            rows[(#[trigger] groups[h])[0]],
            keys,
        )
    &&& forall|i: int| 0 <= i < rows.len() ==> #[trigger] in_a_group(groups, i)
}

/// Whether a row of a group is the one that is picked: no row has a better value, and one with
/// none is picked only where no row has any. With nothing to pick by, any of its rows is.
pub(in crate::kql) open spec fn is_best(
    t: Tabled,
    rows: Seq<Record>,
    members: Seq<int>,
    pick: int,
    greatest: bool,
    x: Option<Text>,
) -> bool {
    &&& members.contains(pick)
    &&& x is Some ==> forall|k: int|
        0 <= k < members.len() ==> {
            let (a, b) = (cell(t, rows[#[trigger] members[k]], x->0), cell(t, rows[pick], x->0));
            b is Missing ==> a is Missing
        }
    &&& x is Some ==> forall|k: int|
        0 <= k < members.len() ==> {
            let (a, b) = (cell(t, rows[#[trigger] members[k]], x->0), cell(t, rows[pick], x->0));
            a is Missing || !better(a, b, greatest)
        }
}

/// What the aggregate reads at each row of each group.
spec fn read_of(t: Tabled, rows: Seq<Record>, groups: Seq<Seq<int>>, x: Option<Text>) -> Seq<
    Seq<Seq<Fate<Value>>>,
> {
    Seq::new(groups.len(), |g: int| seq![x_fates(t, rows_at(rows, groups[g]), x)])
}

/// What the aggregate gives each group: the cells of its picked row.
spec fn given_of(t: Tabled, rows: Seq<Record>, picks: Seq<int>, by: Seq<Text>, shown: Shown) -> Seq<
    Seq<Fate<Seq<Value>>>,
> {
    Seq::new(picks.len(), |g: int| seq![said_of(t, rows[picks[g]], by, shown)])
}

/// Whether each group's aggregate may give what is said.
#[verifier::opaque]
spec fn all_given(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    groups: Seq<Seq<int>>,
    xs: Seq<Seq<Seq<Fate<Value>>>>,
    vs: Seq<Seq<Fate<Seq<Value>>>>,
) -> bool {
    forall|g: int|
        0 <= g < groups.len() ==> (#[trigger] vs[g]).len() == aggregates_of(s).len() && xs[g].len()
            == aggregates_of(s).len() && forall|k: int|
            0 <= k < aggregates_of(s).len() ==> aggregate_at(
                q,
                t,
                s,
                rows_at(rows, groups[g]),
                k,
                xs[g][k],
                #[trigger] vs[g][k],
            )
}

/// Each group's aggregate may give the cells of its picked row.
proof fn lemma_each_given(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    groups: Seq<Seq<int>>,
    picks: Seq<int>,
)
    requires
        s.is is Summarize,
        picks_some(keys_of(s), aggregates_of(s)),
        picks_from(t, picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
        forall|i: int|
            0 <= i < rows.len() ==> picks_at(
                t,
                #[trigger] rows[i],
                picked_by(keys_of(s), aggregates_of(s)),
                shown_of(aggregates_of(s)),
            ),
        groups_rows(
            t,
            rows,
            few_of(picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
            groups,
        ),
        picks.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_best(
                t,
                rows,
                groups[g],
                #[trigger] picks[g],
                greatest_of(aggregates_of(s)),
                x_of(picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
            ),
    ensures
        ({
            let by = picked_by(keys_of(s), aggregates_of(s));
            let (xs, vs) = (
                read_of(t, rows, groups, x_of(by, shown_of(aggregates_of(s)))),
                given_of(t, rows, picks, by, shown_of(aggregates_of(s))),
            );
            all_given(q, t, s, rows, groups, xs, vs)
        }),
{
    reveal(all_given);
    let aggs = aggregates_of(s);
    let by = picked_by(keys_of(s), aggregates_of(s));
    let (xs, vs) = (
        read_of(t, rows, groups, x_of(by, shown_of(aggregates_of(s)))),
        given_of(t, rows, picks, by, shown_of(aggregates_of(s))),
    );
    assert forall|g: int| 0 <= g < groups.len() implies (#[trigger] vs[g]).len() == aggs.len()
        && xs[g].len() == aggs.len() && forall|k: int|
        0 <= k < aggs.len() ==> aggregate_at(
            q,
            t,
            s,
            rows_at(rows, groups[g]),
            k,
            xs[g][k],
            #[trigger] vs[g][k],
        ) by {
        lemma_aggregate_said(q, t, s, rows, groups[g], picks[g]);
        assert forall|k: int| 0 <= k < aggs.len() implies aggregate_at(
            q,
            t,
            s,
            rows_at(rows, groups[g]),
            k,
            xs[g][k],
            #[trigger] vs[g][k],
        ) by {
            assert(k == 0);
        }
    }
}

/// The row made of one group shows what its picked row does.
proof fn lemma_one_shown(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    groups: Seq<Seq<int>>,
    picks: Seq<int>,
    g: int,
)
    requires
        s.is is Summarize,
        picks_some(keys_of(s), aggregates_of(s)),
        picks_from(t, picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
        forall|i: int|
            0 <= i < rows.len() ==> picks_at(
                t,
                #[trigger] rows[i],
                picked_by(keys_of(s), aggregates_of(s)),
                shown_of(aggregates_of(s)),
            ),
        groups_rows(
            t,
            rows,
            few_of(picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
            groups,
        ),
        picks.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_best(
                t,
                rows,
                groups[g],
                #[trigger] picks[g],
                greatest_of(aggregates_of(s)),
                x_of(picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
            ),
        0 <= g < groups.len(),
    ensures
        ({
            let by = picked_by(keys_of(s), aggregates_of(s));
            let ks = keys_fates(t, rows, few_of(by, shown_of(aggregates_of(s))));
            let vs = given_of(t, rows, picks, by, shown_of(aggregates_of(s)));
            let made = rows_of(summary_names(t, s), keys_of(s).len(), ks, groups, vs);
            shows_alike(shown_as(q, t, s), rows[picks[g]], made[g])
        }),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let by = picked_by(keys, aggs);
    let (few, names) = (few_of(by, shown_of(aggs)), summary_names(t, s));
    let ks = keys_fates(t, rows, few);
    let vs = given_of(t, rows, picks, by, shown_of(aggregates_of(s)));
    let made = rows_of(names, keys.len(), ks, groups, vs);
    let u = shown_as(q, t, s);
    let p = picks[g];
    lemma_picked_columns(q, t, s);
    lemma_pick_in(t, rows, few, groups, g, p);
    let first = groups[g][0];
    lemma_made_values(t, rows[first], rows[p], by, shown_of(aggs));
    lemma_flat_one(vs[g], said_cells(t, rows[p], by, shown_of(aggs)));
    assert(ks[first].map_values(|v: Fate<Value>| v->Ok_0) =~= cells_of(t, rows[first], few));
    assert(made[g] == summary_row(
        names,
        cells_of(t, rows[p], names_for(t, by, shown_of(aggs))),
        names.len(),
    ));
    lemma_shown_columns(q, t, s);
    lemma_row_shows(t, u, rows[p], by, shown_of(aggs));
}

/// The columns by which the rows are read are what [`lemma_row_shows`] asks.
proof fn lemma_shown_columns(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        picks_some(keys_of(s), aggregates_of(s)),
        picks_from(t, picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
    ensures
        ({
            let u = shown_as(q, t, s);
            let names = names_for(
                t,
                picked_by(keys_of(s), aggregates_of(s)),
                shown_of(aggregates_of(s)),
            );
            &&& u.stored == Map::<Text, Text>::empty()
            &&& all_differ(names)
            &&& u.columns.len() == names.len()
            &&& forall|c: int|
                0 <= c < names.len() ==> (#[trigger] u.columns[c]).0 == names[c] && found(
                    u.columns,
                    names[c],
                ) == found(t.columns, names[c]) && doubled(names[c]) == names[c]
        }),
{
    let by = picked_by(keys_of(s), aggregates_of(s));
    let names = names_for(t, by, shown_of(aggregates_of(s)));
    lemma_picked_columns(q, t, s);
    assert forall|c: int| 0 <= c < names.len() implies doubled(#[trigger] names[c]) == names[c] by {
        lemma_made_named(t, by, shown_of(aggregates_of(s)), c);
    }
}

/// Of all that is shown of its parts, rows are what a `summarize` that takes a row whole gives.
#[verifier::spinoff_prover]
proof fn lemma_summary_is(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    names: Seq<Text>,
    ks: Seq<Seq<Fate<Value>>>,
    groups: Seq<Seq<int>>,
    xs: Seq<Seq<Seq<Fate<Value>>>>,
    vs: Seq<Seq<Fate<Seq<Value>>>>,
    out: Seq<Record>,
)
    requires
        s.is is Summarize,
        keys_at(q, t, s, rows, ks),
        stop_of(ks.flatten()) is None,
        is_grouping(ks, keys_of(s).len() > 0, groups),
        ks.len() == rows.len(),
        xs.len() == groups.len(),
        vs.len() == groups.len(),
        all_given(q, t, s, rows, groups, xs, vs),
        stop_of(vs.flatten()) is None,
        gives_the_row(aggregates_of(s)),
        shown_alike(shown_as(q, t, s), out, rows_of(names, keys_of(s).len(), ks, groups, vs)),
    ensures
        summary_of(q, t, s, rows, names, ks, groups, xs, vs, Ok(out)),
{
    reveal(all_given);
}

/// What a `summary_of` allows is among what the stage gives.
proof fn lemma_among_summaries(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    names: Seq<Text>,
    ks: Seq<Seq<Fate<Value>>>,
    groups: Seq<Seq<int>>,
    xs: Seq<Seq<Seq<Fate<Value>>>>,
    vs: Seq<Seq<Fate<Seq<Value>>>>,
    f: Fate<Seq<Record>>,
)
    requires
        of_as_many(rows, ks, groups, xs, vs),
        summary_of(q, t, s, rows, names, ks, groups, xs, vs, f),
    ensures
        summaries(q, t, s, names)(rows)(f),
{
}

/// What a `summarize` that takes a row whole gives, of all that is shown of its parts.
#[verifier::spinoff_prover]
proof fn lemma_summaries_are(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    names: Seq<Text>,
    ks: Seq<Seq<Fate<Value>>>,
    groups: Seq<Seq<int>>,
    xs: Seq<Seq<Seq<Fate<Value>>>>,
    vs: Seq<Seq<Fate<Seq<Value>>>>,
    out: Seq<Record>,
)
    requires
        s.is is Summarize,
        keys_at(q, t, s, rows, ks),
        stop_of(ks.flatten()) is None,
        is_grouping(ks, keys_of(s).len() > 0, groups),
        ks.len() == rows.len(),
        xs.len() == groups.len(),
        vs.len() == groups.len(),
        all_given(q, t, s, rows, groups, xs, vs),
        stop_of(vs.flatten()) is None,
        gives_the_row(aggregates_of(s)),
        shown_alike(shown_as(q, t, s), out, rows_of(names, keys_of(s).len(), ks, groups, vs)),
    ensures
        summaries(q, t, s, names)(rows)(Ok(out)),
{
    hide(summary_of);
    hide(summaries);
    hide(shown_alike);
    hide(is_grouping);
    hide(keys_at);
    lemma_summary_is(q, t, s, rows, names, ks, groups, xs, vs, out);
    assert(of_as_many(rows, ks, groups, xs, vs));
    lemma_among_summaries(q, t, s, rows, names, ks, groups, xs, vs, Ok(out));
}

/// The rows made of the groups show what their picked rows do.
#[verifier::spinoff_prover]
proof fn lemma_all_shown(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    groups: Seq<Seq<int>>,
    picks: Seq<int>,
)
    requires
        s.is is Summarize,
        picks_some(keys_of(s), aggregates_of(s)),
        picks_from(t, picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
        forall|i: int|
            0 <= i < rows.len() ==> picks_at(
                t,
                #[trigger] rows[i],
                picked_by(keys_of(s), aggregates_of(s)),
                shown_of(aggregates_of(s)),
            ),
        groups_rows(
            t,
            rows,
            few_of(picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
            groups,
        ),
        picks.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_best(
                t,
                rows,
                groups[g],
                #[trigger] picks[g],
                greatest_of(aggregates_of(s)),
                x_of(picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
            ),
    ensures
        ({
            let by = picked_by(keys_of(s), aggregates_of(s));
            let ks = keys_fates(t, rows, few_of(by, shown_of(aggregates_of(s))));
            let vs = given_of(t, rows, picks, by, shown_of(aggregates_of(s)));
            let made = rows_of(summary_names(t, s), keys_of(s).len(), ks, groups, vs);
            shown_alike(shown_as(q, t, s), picks.map_values(|i: int| rows[i]), made)
        }),
{
    let by = picked_by(keys_of(s), aggregates_of(s));
    let ks = keys_fates(t, rows, few_of(by, shown_of(aggregates_of(s))));
    let vs = given_of(t, rows, picks, by, shown_of(aggregates_of(s)));
    let made = rows_of(summary_names(t, s), keys_of(s).len(), ks, groups, vs);
    let out = picks.map_values(|i: int| rows[i]);
    let u = shown_as(q, t, s);
    assert forall|g: int| 0 <= g < out.len() implies shows_alike(u, #[trigger] out[g], made[g]) by {
        lemma_one_shown(q, t, s, rows, groups, picks, g);
    }
}

/// Rows picked so, one of each group, are what KQL gives.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_picked_sums_up(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    groups: Seq<Seq<int>>,
    picks: Seq<int>,
    out: Seq<Record>,
)
    requires
        s.is is Summarize,
        picks_rows(keys_of(s), aggregates_of(s)),
        picks_from(t, picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
        all_fit(q, t, rows),
        forall|i: int|
            0 <= i < rows.len() ==> picks_at(
                t,
                #[trigger] rows[i],
                picked_by(keys_of(s), aggregates_of(s)),
                shown_of(aggregates_of(s)),
            ),
        groups_rows(
            t,
            rows,
            few_of(picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
            groups,
        ),
        picks.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_best(
                t,
                rows,
                groups[g],
                #[trigger] picks[g],
                greatest_of(aggregates_of(s)),
                x_of(picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
            ),
        out.len() == picks.len(),
        forall|g: int|
            0 <= g < out.len() ==> shows_alike(
                shown_as(q, t, s),
                #[trigger] out[g],
                rows[picks[g]],
            ),
    ensures
        summaries(q, t, s, summary_names(t, s))(rows)(Ok(out)),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let by = picked_by(keys, aggs);
    let (names, few) = (summary_names(t, s), few_of(by, shown_of(aggs)));
    let ks = keys_fates(t, rows, few);
    let xs = read_of(t, rows, groups, x_of(by, shown_of(aggregates_of(s))));
    let vs = given_of(t, rows, picks, by, shown_of(aggregates_of(s)));
    lemma_keys_said(q, t, s, rows);
    lemma_groups_said(t, rows, by, groups, shown_of(aggs));
    lemma_gives_the_row(aggs);
    lemma_each_given(q, t, s, rows, groups, picks);
    lemma_vs_said(vs);
    lemma_all_shown(q, t, s, rows, groups, picks);
    let u = shown_as(q, t, s);
    let made = rows_of(names, keys.len(), ks, groups, vs);
    let picked = picks.map_values(|i: int| rows[i]);
    assert forall|g: int| 0 <= g < out.len() implies shows_alike(u, #[trigger] out[g], made[g]) by {
        assert(shows_alike(u, picked[g], made[g]));
        assert(shows_alike(u, out[g], rows[picks[g]]));
    }
    lemma_summaries_are(q, t, s, rows, names, ks, groups, xs, vs, out);
}

} // verus!
