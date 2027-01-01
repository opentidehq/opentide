//! What the row of a picking aggregate without a key means in KQL (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6133
use opentide_semantics::env::as_map;
use opentide_semantics::env::{Fate, Stop};
use opentide_semantics::value::{Record, Text, Value, column, in_order, lemma_one_is_settled, one};
use vstd::prelude::*;

use super::super::super::super::esql::value::doubled;
use super::super::super::super::told::applied::lemma_column_there;
use super::super::super::extended::item_value;
use super::super::super::grouped::covers_keys;
use super::super::super::grouped::{lemma_after_is, lemma_given};
use super::super::super::meaning::tables::grouped::{
    Gets, aggregate_at, aggregates_of, column_argument, gets_of, gives_a_row, gives_several,
    in_a_group, is_grouping, keyed_plainly, keys_at, keys_of, member, none_of, none_picked,
    of_group, picks_a_row, places, rows_at, rows_of, several_of, several_types, shown_alike,
    shown_as, shows_alike, stop_of, summaries, summary_names, summary_row, types_given, values_at,
};
use super::super::super::meaning::tables::rows::then;
use super::super::super::meaning::tables::{cell, on_row};
use super::super::super::meaning::{Asked, Members, Tabled, type_of};
use super::super::super::meaning::{found, kept_as};
use super::super::super::projected::lemma_found_typed;
use super::super::super::sorted::lemma_stop_orders;
use super::super::super::staged::{after_stage, all_fit, fits_row};
use super::super::super::tabular::picked::picked_expr;
use super::super::super::tree::Argument;
use super::super::super::tree::Item;
use super::super::super::tree::{Gives, Says, Stage};
use super::super::super::types::Type;
use super::super::columns::call_of;
use super::super::columns::{
    after, lemma_gets, lemma_pick_said, lemma_pick_types, lemma_picked_columns, names_for,
};
use super::super::lemma_shown_columns;
use super::super::rows::lemma_row_holds;
use super::super::rows::{
    keys_fates, lemma_flat_one, lemma_gives_the_row, lemma_keys_said, lemma_vs_said,
};
use super::super::told::{ends, lemma_ends_said, lemma_long_covered, picked_covers};
use super::super::x_list;
use super::super::{Shown, named_in, pick_of, picked_columns, picks_from};
use super::super::{
    all_given, cells_of, few_of, given_of, greatest_of, groups_rows, is_best, is_one_group,
    lemma_all_shown, lemma_each_given, lemma_summaries_are, picked_by, picks_at, picks_some,
    read_of, shown_of, x_of,
};
use super::*;

verus! {

/// What is kept of all rows of a table: nothing of none, else one that shows what the best row
/// does.
pub(super) open spec fn is_kept(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    kept: Seq<Record>,
) -> bool {
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let by = picked_by(keys, aggs);
    &&& (t.may)(Ok(all))
    &&& all_fit(q, t, all)
    &&& forall|i: int| 0 <= i < all.len() ==> picks_at(t, #[trigger] all[i], by, shown_of(aggs))
    &&& if all.len() == 0 {
        kept.len() == 0
    } else {
        &&& kept.len() == 1
        &&& fits_row(q, after_stage(q, t, s), kept[0])
        &&& exists|pick: int|
            {
                &&& 0 <= pick < all.len()
                &&& #[trigger] is_best(
                    t,
                    all,
                    places(all.len()),
                    pick,
                    greatest_of(aggs),
                    x_of(by, shown_of(aggs)),
                )
                &&& shows_alike(shown_as(q, t, s), kept[0], all[pick])
            }
    }
}

/// The row that KQL gives of no rows.
pub(super) open spec fn none_row(q: Asked, t: Tabled, s: Stage) -> Record {
    let c = call_of(aggregates_of(s));
    let names = summary_names(t, s);
    summary_row(
        names,
        none_picked(
            of_group(q, t, Seq::empty()),
            t,
            item_value(aggregates_of(s)[0]),
            gets_of(t, keys_of(s), c, c.args@.len()),
        ),
        names.len(),
    )
}

/// Whether a row is what is left of at most one that is kept.
pub(super) open spec fn is_last(
    q: Asked,
    t: Tabled,
    s: Stage,
    kept: Seq<Record>,
    last: Record,
) -> bool {
    &&& fits_row(q, after_stage(q, t, s), last)
    &&& shows_alike(
        shown_as(q, t, s),
        last,
        if kept.len() == 0 {
            none_row(q, t, s)
        } else {
            kept[0]
        },
    )
}

/// The aggregate may give of no rows what it gives of none.
proof fn lemma_alone_none_given(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
    ensures
        aggregate_at(q, t, s, Seq::empty(), 0, Seq::empty(), Ok(none_said(q, t, s))),
{
    let aggs = aggregates_of(s);
    let e = item_value(aggs[0]);
    assert(aggs[0].gives == Gives::Unnamed(e));
    reveal_strlit("arg_max");
    reveal_strlit("arg_min");
    reveal_strlit("percentiles");
    reveal_strlit("take_any");
    reveal_strlit("argmax");
    reveal_strlit("argmin");
    lemma_gives_the_row(aggs);
    assert(gives_a_row(aggs[0]));
    let c = call_of(aggs);
    assert(e.says == Says::Call(c));
    let of = of_group(q, t, Seq::empty());
    let none = Seq::<Fate<Value>>::empty();
    let said = Ok::<Seq<Value>, Stop>(none_said(q, t, s));
    assert(of.group == Some(Members { of: Seq::<Record>::empty(), free: false }));
    if picks_a_row(c.name@) {
        assert(c.args@.len() >= 2);
        reveal_with_fuel(values_at, 2);
        assert(values_at(of, e, 0, none));
        assert(stop_of(none) is None);
    }
    reveal_with_fuel(several_of, 2);
    assert(several_of(of, t, keys_of(s), e, none, said));
}

/// What the aggregate gives of no rows, asked of their group as the summary asks it.
spec fn none_said(q: Asked, t: Tabled, s: Stage) -> Seq<Value> {
    let c = call_of(aggregates_of(s));
    none_picked(
        of_group(q, t, Seq::empty()),
        t,
        item_value(aggregates_of(s)[0]),
        gets_of(t, keys_of(s), c, c.args@.len()),
    )
}

/// The one row made of no rows is the one that KQL gives of none.
proof fn lemma_alone_none_row(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        keys_of(s).len() == 0,
    ensures
        rows_of(
            summary_names(t, s),
            0,
            Seq::empty(),
            seq![Seq::<int>::empty()],
            seq![seq![Ok::<Seq<Value>, Stop>(none_said(q, t, s))]],
        ) == seq![summary_row(summary_names(t, s), none_said(q, t, s), summary_names(t, s).len())],
{
    let names = summary_names(t, s);
    let said = seq![Ok::<Seq<Value>, Stop>(none_said(q, t, s))];
    lemma_flat_one(said, none_said(q, t, s));
    let keys = Seq::new(0, |j: int| Value::Missing);
    assert(keys + said.map_values(|v: Fate<Seq<Value>>| v->Ok_0).flatten() =~= none_said(q, t, s));
    assert(rows_of(names, 0, Seq::empty(), seq![Seq::<int>::empty()], seq![said]) =~= seq![
        summary_row(names, none_said(q, t, s), names.len()),
    ]);
}

/// Of no rows, such a row is what the summary gives.
proof fn lemma_alone_of_none(q: Asked, t: Tabled, s: Stage, all: Seq<Record>, last: Record)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        all.len() == 0,
        shows_alike(
            shown_as(q, t, s),
            last,
            summary_row(summary_names(t, s), none_said(q, t, s), summary_names(t, s).len()),
        ),
    ensures
        summaries(q, t, s, summary_names(t, s))(all)(Ok(seq![last])),
{
    let ks = Seq::<Seq<Fate<Value>>>::empty();
    let groups = seq![Seq::<int>::empty()];
    let xs = seq![seq![Seq::<Fate<Value>>::empty()]];
    let vs = seq![seq![Ok::<Seq<Value>, Stop>(none_said(q, t, s))]];
    assert(keys_of(s).len() == 0);
    assert(all =~= Seq::empty());
    assert(keys_at(q, t, s, all, ks));
    assert(ks.flatten() =~= Seq::empty());
    assert(groups[0] =~= Seq::new(0, |i: int| i));
    assert(is_grouping(ks, false, groups));
    assert(all_given(q, t, s, all, groups, xs, vs)) by {
        reveal(all_given);
        lemma_alone_none_given(q, t, s);
        assert(rows_at(all, groups[0]) =~= Seq::empty());
    }
    lemma_vs_said(vs);
    lemma_gives_the_row(aggregates_of(s));
    lemma_alone_none_row(q, t, s);
    assert(shown_alike(
        shown_as(q, t, s),
        seq![last],
        rows_of(summary_names(t, s), 0, ks, groups, vs),
    ));
    lemma_summaries_are(q, t, s, all, summary_names(t, s), ks, groups, xs, vs, seq![last]);
}

/// Without a key all rows are one group.
proof fn lemma_alone_grouped(q: Asked, t: Tabled, s: Stage, all: Seq<Record>)
    requires
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        all.len() > 0,
    ensures
        groups_rows(
            t,
            all,
            few_of(picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
            seq![places(all.len())],
        ),
{
    let few = few_of(picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s)));
    assert(few.len() == 0);
    let groups = seq![places(all.len())];
    assert forall|g: int, k: int, m: int|
        0 <= g < groups.len() && 0 <= k < m < groups[g].len() implies #[trigger] groups[g][k]
        < #[trigger] groups[g][m] && is_one_group(t, all[groups[g][k]], all[groups[g][m]], few) by {
        assert(cells_of(t, all[groups[g][k]], few) =~= cells_of(t, all[groups[g][m]], few));
    }
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] in_a_group(groups, i) by {
        assert(groups[0][i] == i);
        assert(groups[0].contains(i));
    }
}

/// Of some rows, a row that shows what the best one does is what the summary gives.
#[verifier::spinoff_prover]
proof fn lemma_alone_of_some(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    pick: int,
    last: Record,
)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        all.len() > 0,
        forall|i: int|
            0 <= i < all.len() ==> picks_at(
                t,
                #[trigger] all[i],
                picked_by(keys_of(s), aggregates_of(s)),
                shown_of(aggregates_of(s)),
            ),
        0 <= pick < all.len(),
        is_best(
            t,
            all,
            places(all.len()),
            pick,
            greatest_of(aggregates_of(s)),
            x_of(picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
        ),
        shows_alike(shown_as(q, t, s), last, all[pick]),
    ensures
        summaries(q, t, s, summary_names(t, s))(all)(Ok(seq![last])),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let by = picked_by(keys, aggs);
    let (names, few) = (summary_names(t, s), few_of(by, shown_of(aggs)));
    let groups = seq![places(all.len())];
    let picks = seq![pick];
    let ks = keys_fates(t, all, few);
    let xs = read_of(t, all, groups, x_of(by, shown_of(aggs)));
    let vs = given_of(t, all, picks, by, shown_of(aggs));
    assert(picks_some(keys, aggs));
    lemma_alone_grouped(q, t, s, all);
    lemma_keys_said(q, t, s, all);
    assert(groups == seq![Seq::new(ks.len(), |i: int| i)]);
    assert(is_grouping(ks, false, groups));
    lemma_each_given(q, t, s, all, groups, picks);
    lemma_vs_said(vs);
    lemma_gives_the_row(aggs);
    lemma_all_shown(q, t, s, all, groups, picks);
    let u = shown_as(q, t, s);
    let made = rows_of(names, keys.len(), ks, groups, vs);
    let picked = picks.map_values(|i: int| all[i]);
    assert(shows_alike(u, picked[0], made[0]));
    assert(shows_alike(u, last, made[0]));
    lemma_summaries_are(q, t, s, all, names, ks, groups, xs, vs, seq![last]);
}

/// The best row shows no list of one value in a column of the stage.
#[verifier::spinoff_prover]
proof fn lemma_alone_row_whole(q: Asked, t: Tabled, s: Stage, all: Seq<Record>, pick: int)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        (t.may)(Ok(all)),
        all_fit(q, t, all),
        0 <= pick < all.len(),
        picks_at(t, all[pick], picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
    ensures
        is_whole(shown_as(q, t, s), all[pick]),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let (by, shown) = (picked_by(keys, aggs), shown_of(aggs));
    let u = shown_as(q, t, s);
    let row = all[pick];
    assert(picks_some(keys, aggs));
    assert(picks_from(t, by, shown));
    assert(picked_covers(q, t, keys, aggs, all[pick]));
    lemma_picked_columns(q, t, s);
    let columns = picked_columns(t.columns, by, shown);
    assert forall|c: int| 0 <= c < u.columns.len() implies one(
        cell(u, row, (#[trigger] u.columns[c]).0),
    ) == cell(u, row, u.columns[c].0) by {
        let n = u.columns[c].0;
        assert(n == summary_names(t, s)[c]);
        assert(found(u.columns, n) == found(t.columns, n));
        assert(cell(u, row, n) == cell(t, row, n));
        assert(n == columns[c].0);
        match shown.names {
            None => {
                let d = if c < by.len() {
                    assert(n == by[c]);
                    assert(found(t.columns, by[c]) is Some);
                    let ty = found(t.columns, n)->0;
                    lemma_found_typed(t.columns, n, ty);
                    choose|d: int| 0 <= d < t.columns.len() && #[trigger] t.columns[d] == (n, ty)
                } else {
                    let left = |c: (Text, Type)| !by.contains(c.0);
                    let of = t.columns.filter(left);
                    assert(columns[c] == of[c - by.len()]);
                    assert(of.contains(columns[c]));
                    t.columns.lemma_filter_contains_rev(left, columns[c]);
                    choose|d: int| 0 <= d < t.columns.len() && #[trigger] t.columns[d] == columns[c]
                };
                assert(t.columns[d].0 == n);
            },
            Some(_) => {
                if c < by.len() {
                    assert(n == by.last());
                } else {
                    assert(n == named_in(shown)[c - by.len()]);
                }
            },
        }
    }
}

/// The row that is kept holds no list of one value.
pub(super) proof fn lemma_alone_whole(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    kept: Seq<Record>,
)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        is_kept(q, t, s, all, kept),
    ensures
        kept.len() == 1 ==> is_whole(shown_as(q, t, s), kept[0]),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let by = picked_by(keys, aggs);
    if all.len() > 0 {
        let pick = choose|pick: int|
            {
                &&& 0 <= pick < all.len()
                &&& #[trigger] is_best(
                    t,
                    all,
                    places(all.len()),
                    pick,
                    greatest_of(aggs),
                    x_of(by, shown_of(aggs)),
                )
                &&& shows_alike(shown_as(q, t, s), kept[0], all[pick])
            };
        let u = shown_as(q, t, s);
        assert(picks_at(t, all[pick], by, shown_of(aggs)));
        lemma_alone_row_whole(q, t, s, all, pick);
        assert forall|c: int| 0 <= c < u.columns.len() implies one(
            cell(u, kept[0], (#[trigger] u.columns[c]).0),
        ) == cell(u, kept[0], u.columns[c].0) by {
            assert(cell(u, kept[0], u.columns[c].0) == cell(u, all[pick], u.columns[c].0));
        }
    }
}

/// Such a row is what the stage allows of all rows.
pub(super) proof fn lemma_alone_means(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    kept: Seq<Record>,
    last: Record,
)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        is_kept(q, t, s, all, kept),
        is_last(q, t, s, kept, last),
    ensures
        (after_stage(q, t, s).may)(Ok(seq![last])),
        all_fit(q, after_stage(q, t, s), seq![last]),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    if all.len() == 0 {
        lemma_alone_of_none(q, t, s, all, last);
    } else {
        let pick = choose|pick: int|
            {
                &&& 0 <= pick < all.len()
                &&& #[trigger] is_best(
                    t,
                    all,
                    places(all.len()),
                    pick,
                    greatest_of(aggs),
                    x_of(picked_by(keys, aggs), shown_of(aggs)),
                )
                &&& shows_alike(shown_as(q, t, s), kept[0], all[pick])
            };
        assert(shows_alike(shown_as(q, t, s), last, all[pick]));
        lemma_alone_of_some(q, t, s, all, pick, last);
    }
    assert(keyed_plainly(s));
    lemma_after_is(q, t, s);
    lemma_given(t.may, summaries(q, t, s, summary_names(t, s)), all, seq![last]);
}

/// A table that stops stops the stage.
pub(super) proof fn lemma_alone_stops(q: Asked, t: Tabled, s: Stage, stop: Stop)
    requires
        s.is is Summarize,
        picks_alone(keys_of(s), aggregates_of(s)),
        (t.may)(Err(stop)),
    ensures
        (after_stage(q, t, s).may)(Err(stop)),
{
    assert(keyed_plainly(s));
    lemma_after_is(q, t, s);
    let may = then(t.may, summaries(q, t, s, summary_names(t, s)));
    let g = Err::<Seq<Record>, Stop>(stop);
    assert((t.may)(g));
    assert(may(g));
    lemma_stop_orders(may, stop);
}

/// `summarize arg_max(t, *)` without a key is covered, over a closed table of two columns of
/// whole numbers.
#[verifier::spinoff_prover]
proof fn check_a_picking_without_a_key_is_covered(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    row: Record,
)
    requires
        keys.len() == 0,
        aggs.len() == 1,
        pick_of(aggs[0]) == Some((true, "t"@, Shown { ordered: true, names: None })),
        picked_expr(aggs).says matches Says::Name(n) && n.stands is Nothing,
        t.columns == seq![("a"@, Type::Long), ("t"@, Type::Long)],
        !t.open,
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, row),
        column(Value::Map(row), "a"@) is Int,
        column(Value::Map(row), "t"@) is Int,
        in_order(row),
        forall|rows: Seq<Record>, i: int|
            #![trigger rows[i], (t.may)(Ok(rows))]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() ==> in_order(rows[i]) && column(
                Value::Map(rows[i]),
                "a"@,
            ) is Int && column(Value::Map(rows[i]), "t"@) is Int,
    ensures
        covers_alone(q, t, keys, aggs),
{
    reveal_strlit("a");
    reveal_strlit("t");
    let by = picked_by(keys, aggs);
    let e = ends(keys, aggs);
    assert(by =~= seq!["t"@]);
    assert("a"@[0] != "t"@[0]);
    assert(t.columns[0] == ("a"@, Type::Long) && t.columns[1] == ("t"@, Type::Long));
    assert(found(t.columns, "t"@) == Some(Type::Long)) by {
        reveal_with_fuel(found, 3);
    }
    assert(kept_as(t.stored, "t"@) == "t"@);
    assert(by + named_in(shown_of(aggs)) =~= by);
    assert(picks_alone(keys, aggs));
    assert(picks_from(t, by, shown_of(aggs)));
    lemma_ends_said(keys, aggs);
    assert forall|r: Record|
        column(Value::Map(r), "a"@) is Int && column(Value::Map(r), "t"@) is Int && in_order(
            r,
        ) implies #[trigger] picked_covers(q, t, keys, aggs, r) by {
        assert(item_value(e[0]) == picked_expr(aggs));
        lemma_long_covered(q, t, r, item_value(e[0]), "t"@);
        assert(cell(t, r, "a"@) == column(Value::Map(r), "a"@));
        assert(cell(t, r, "t"@) == column(Value::Map(r), "t"@));
    }
    assert(picked_covers(q, t, keys, aggs, row));
    assert(fits_row(q, t, row) && covers_keys(
        on_row(q, t, row),
        on_row(q, t, Seq::empty()),
        ends(keys, aggs),
    ));
    assert forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i
            < rows.len() implies #[trigger] picked_covers(q, t, keys, aggs, rows[i]) by {
        assert(column(Value::Map(rows[i]), "a"@) is Int);
    }
}

} // verus!

verus! {

/// A cell as it is shown: `""` for a text that is not there.
pub(super) open spec fn filled_cell(columns: Seq<(Text, Type)>, name: Text, v: Value) -> Value {
    if v is Missing && found(columns, name) == Some(Type::Str) {
        Value::Str(Seq::empty())
    } else {
        v
    }
}

/// What the aggregate gives of no rows is, column by column, what KQL gives of no value.
#[verifier::spinoff_prover]
proof fn lemma_alone_none_cells(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
    ensures
        none_said(q, t, s).len() == summary_names(t, s).len(),
        forall|c: int|
            0 <= c < summary_names(t, s).len() ==> #[trigger] none_said(q, t, s)[c] == none_of(
                Type::Unknown,
            ) || (none_said(q, t, s)[c] == none_of(Type::Str) && found(
                t.columns,
                summary_names(t, s)[c],
            ) == Some(Type::Str)),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let (by, shown) = (picked_by(keys, aggs), shown_of(aggs));
    assert(picks_some(keys, aggs));
    assert(picks_from(t, by, shown));
    let c = call_of(aggs);
    let e = item_value(aggs[0]);
    lemma_picked_columns(q, t, s);
    lemma_pick_said(t, keys, aggs);
    lemma_pick_types(q, t, keys, aggs);
    lemma_gets(t, s);
    assert(c.name@ != "percentiles"@) by {
        reveal_strlit("percentiles");
        reveal_strlit("arg_max");
        reveal_strlit("arg_min");
        reveal_strlit("take_any");
        reveal_strlit("argmax");
        reveal_strlit("argmin");
        reveal_strlit("any");
    }
    let given = several_types(t, keys, c);
    assert(types_given(q, t, keys, e) == given) by {
        reveal(types_given);
    }
    let gets = gets_of(t, keys, c, c.args@.len());
    let names = x_list(by, shown) + after(t, by, shown);
    assert(by =~= x_list(by, shown));
    assert(names_for(t, by, shown) =~= names);
    assert(summary_names(t, s) =~= names);
    let of = of_group(q, t, Seq::empty());
    assert(member(of, Seq::empty()) == on_row(q, t, Seq::empty()));
    let said = none_said(q, t, s);
    assert(said.len() == gets.len());
    assert forall|i: int| 0 <= i < names.len() implies #[trigger] said[i] == none_of(Type::Unknown)
        || (said[i] == none_of(Type::Str) && found(t.columns, names[i]) == Some(Type::Str)) by {
        assert(Some(given[i]) == found(t.columns, names[i]));
        match gets[i] {
            Gets::Column(x) => {},
            Gets::Arg(j) => {
                if shown.ordered && i == 0 {
                    assert(gets[0] == Gets::Arg(0));
                } else {
                    assert(gets[i] == Gets::Arg(i));
                }
                lemma_alone_arg_type(q, t, c.args@[j], names[i], given[i]);
            },
        }
    }
}

} // verus!

verus! {

/// An argument that gives its column a type is of that type.
proof fn lemma_alone_arg_type(q: Asked, t: Tabled, a: Argument, x: Text, ty: Type)
    requires
        found(t.columns, x) == Some(ty),
        match column_argument(a) {
            Some(y) => y == x,
            None => false,
        },
    ensures
        match a {
            Argument::Of(e) => type_of(on_row(q, t, Seq::empty()), e) == ty,
            Argument::Named(_, Some(e), _) => type_of(on_row(q, t, Seq::empty()), e) == ty,
            _ => false,
        },
{
}

/// A row with each column's first value, filled where a text is not there, is what is left of at
/// most one that is kept.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_alone_row_last(
    q: Asked,
    t: Tabled,
    s: Stage,
    kept: Seq<Record>,
    last: Record,
)
    requires
        s.is is Summarize,
        covers_alone(q, t, keys_of(s), aggregates_of(s)),
        kept.len() <= 1,
        kept.len() == 1 ==> is_whole(shown_as(q, t, s), kept[0]),
        in_order(last),
        forall|c: int|
            0 <= c < after_stage(q, t, s).columns.len() ==> {
                let n = (#[trigger] after_stage(q, t, s).columns[c]).0;
                &&& as_map(last).contains_key(n)
                &&& as_map(last)[n] == filled_cell(
                    after_stage(q, t, s).columns,
                    n,
                    if kept.len() == 0 {
                        Value::Missing
                    } else {
                        one(column(Value::Map(kept[0]), n))
                    },
                )
            },
    ensures
        is_last(q, t, s, kept, last),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let (by, shown) = (picked_by(keys, aggs), shown_of(aggs));
    assert(picks_some(keys, aggs));
    assert(picks_from(t, by, shown));
    assert(keyed_plainly(s));
    lemma_after_is(q, t, s);
    let u = after_stage(q, t, s);
    let seen = shown_as(q, t, s);
    assert(u.columns == seen.columns);
    assert(u.stored == Map::<Text, Text>::empty());
    lemma_picked_columns(q, t, s);
    lemma_shown_columns(q, t, s);
    let names = summary_names(t, s);
    assert(names =~= names_for(t, by, shown));
    assert forall|name: Text| #[trigger]
        found(u.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
        last,
    ).contains_key(kept_as(u.stored, name)) && !(one(
        as_map(last)[kept_as(u.stored, name)],
    ) is Missing) by {
        lemma_found_typed(u.columns, name, Type::Str);
        let c = choose|c: int|
            0 <= c < u.columns.len() && #[trigger] u.columns[c] == (name, Type::Str);
        assert(kept_as(u.stored, name) == name);
        if kept.len() == 1 {
            lemma_one_is_settled(column(Value::Map(kept[0]), name));
        }
    }
    let base = if kept.len() == 0 {
        none_row(q, t, s)
    } else {
        kept[0]
    };
    let said = none_said(q, t, s);
    if kept.len() == 0 {
        lemma_alone_none_cells(q, t, s);
        assert forall|c: int| 0 <= c < names.len() implies doubled(#[trigger] names[c])
            == names[c] by {
            assert(seen.columns[c].0 == names[c]);
        }
        lemma_row_holds(names, said);
        assert(base == summary_row(names, said, names.len()));
    }
    assert forall|c: int| 0 <= c < seen.columns.len() implies cell(
        seen,
        last,
        (#[trigger] seen.columns[c]).0,
    ) == cell(seen, base, seen.columns[c].0) by {
        let n = seen.columns[c].0;
        assert(u.columns[c].0 == n);
        assert(n == names[c]);
        assert(kept_as(seen.stored, n) == n);
        lemma_column_there(last, n);
        if kept.len() == 0 {
            assert(column(Value::Map(base), n) == said[c]);
            assert(found(seen.columns, n) == found(t.columns, n));
        } else {
            let col = column(Value::Map(base), n);
            assert(one(cell(seen, base, n)) == cell(seen, base, n));
        }
    }
}

} // verus!
