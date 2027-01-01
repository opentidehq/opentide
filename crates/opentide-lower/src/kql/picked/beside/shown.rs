//! The columns named of a picked row with what the other aggregates say show the row that the
//! meaning makes of the group (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6100
use opentide_semantics::env::{Fate, Stop, as_map};
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over};
use vstd::prelude::*;

use super::super::super::extended::item_value;
use super::super::super::grouped::{aggregate_name, all_differ, item_type, lemma_after_is};
use super::super::super::meaning::tables::cell;
use super::super::super::meaning::tables::grouped::{
    aggregates_of, keys_of, rows_at, shown_as, shows_alike, summary_columns, summary_names,
    summary_row,
};
use super::super::super::meaning::tables::on_row;
use super::super::super::meaning::{Asked, Tabled, found, kept_as};
use super::super::super::projected::{lemma_filled, lemma_found_typed, lemma_held};
use super::super::super::staged::{after_stage, fits_row};
use super::super::super::tree::{Item, Stage};
use super::super::super::types::{Table, Type};
use super::super::columns::{after, lemma_names_differ, lemma_picked_named, names_for};
use super::super::rows::{keys_fates, lemma_row_holds, said_of};
use super::super::told::cut;
use super::super::{
    Shown, cells_of, few_of, greatest_of, is_best, is_one_group, key_column, named_in, picked_by,
    picked_columns, picks_from, picks_rows, shown_of, x_list, x_of,
};
use super::columns::{is_meant, is_parted, lemma_columns_beside, lemma_merged_apart};
use super::kept::{added, is_kept};
use super::told::{given_each, lemma_beside_plainly, made_rows, other_at};
use super::*;
use crate::esql::value::doubled;
use crate::told::applied::{
    lemma_column_there, lemma_filter_in_order, lemma_less_map, lemma_over_in_order, lemma_over_map,
    less,
};

verus! {

/// The columns of the others with the types that the meaning says.
spec fn typed_by(q: Asked, t: Tabled, aggs: Seq<Item>) -> Seq<(Text, Type)> {
    Seq::new(
        others_of(aggs).len(),
        |j: int| (other_names(aggs)[j], item_type(on_row(q, t, Seq::empty()), others_of(aggs)[j])),
    )
}

/// `a`'s first `nk`, `b`'s first `p`, the rest of `a`, then the rest of `b`.
spec fn woven<A>(a: Seq<A>, b: Seq<A>, nk: int, p: int) -> Seq<A> {
    a.take(nk) + b.take(p) + a.skip(nk) + b.skip(p)
}

/// Whether the place `c` of those is one of `a`'s, which are `m`.
spec fn is_ours(m: int, nk: int, p: int, c: int) -> bool {
    c < nk || nk + p <= c < p + m
}

/// The place in `a` or `b` of the place `c`.
spec fn place(m: int, nk: int, p: int, c: int) -> int {
    if c < nk {
        c
    } else if c < nk + p {
        c - nk
    } else if c < p + m {
        c - p
    } else {
        c - m
    }
}

proof fn lemma_woven<A>(a: Seq<A>, b: Seq<A>, nk: int, p: int)
    requires
        0 <= nk <= a.len(),
        0 <= p <= b.len(),
    ensures
        woven(a, b, nk, p).len() == a.len() + b.len(),
        forall|c: int|
            0 <= c < a.len() + b.len() ==> {
                let (m, i) = (a.len() as int, place(a.len() as int, nk, p, c));
                &&& is_ours(m, nk, p, c) ==> 0 <= i < a.len() && #[trigger] woven(a, b, nk, p)[c]
                    == a[i]
                &&& !is_ours(m, nk, p, c) ==> 0 <= i < b.len() && woven(a, b, nk, p)[c] == b[i]
            },
{
}

/// Lists of one joined are the values.
proof fn lemma_flat_ones(of: Seq<Value>)
    ensures
        of.map_values(|v: Value| seq![v]).flatten() == of,
    decreases of.len(),
{
    let ones = of.map_values(|v: Value| seq![v]);
    if of.len() > 0 {
        let rest = of.drop_first();
        lemma_flat_ones(rest);
        assert(ones.drop_first() =~= rest.map_values(|v: Value| seq![v]));
        assert(ones.flatten() =~= ones.first() + ones.drop_first().flatten());
        assert(ones.flatten() =~= of);
    } else {
        assert(ones.flatten() =~= of);
    }
}

/// Lists of one with one list among them, joined.
proof fn lemma_flat_among(w: Seq<Value>, mine: Seq<Value>, p: int, lists: Seq<Seq<Value>>)
    requires
        0 <= p <= w.len(),
        lists.len() == w.len() + 1,
        forall|k: int|
            0 <= k < lists.len() ==> #[trigger] lists[k] == if k == p {
                mine
            } else if k < p {
                seq![w[k]]
            } else {
                seq![w[k - 1]]
            },
    ensures
        lists.flatten() == w.take(p) + mine + w.skip(p),
{
    let one = |v: Value| seq![v];
    let (a, b) = (w.take(p).map_values(one), w.skip(p).map_values(one));
    assert forall|k: int| 0 <= k < lists.len() implies #[trigger] lists[k] == (a + seq![mine]
        + b)[k] by {}
    assert(lists =~= a + seq![mine] + b);
    vstd::seq_lib::lemma_flatten_concat(a + seq![mine], b);
    vstd::seq_lib::lemma_flatten_concat(a, seq![mine]);
    seq![mine].lemma_flatten_one_element();
    lemma_flat_ones(w.take(p));
    lemma_flat_ones(w.skip(p));
}

/// What the stage says of what picks and of the others' names.
#[verifier::spinoff_prover]
proof fn lemma_shown_parts(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
    ensures
        picks_beside(keys_of(s), aggregates_of(s)),
        picks_rows(keys_of(s), the_pick(aggregates_of(s))),
        all_differ(
            picked_by(keys_of(s), the_pick(aggregates_of(s))) + named_in(
                shown_of(the_pick(aggregates_of(s))),
            ),
        ),
        is_parted(q, t, s, typed_by(q, t, aggregates_of(s)), picking_at(aggregates_of(s))),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let p = picking_at(aggs);
    let (pick, others) = (the_pick(aggs), others_of(aggs));
    let typed = typed_by(q, t, aggs);
    let first = picked_by(keys, pick) + named_in(shown_of(pick));
    assert(picks_beside(keys, aggs));
    assert forall|i: int, j: int| 0 <= i < j < first.len() implies #[trigger] first[i]
        != #[trigger] first[j] by {
        assert(names_beside(keys, aggs)[i] == first[i]);
        assert(names_beside(keys, aggs)[j] == first[j]);
    }
    assert(picks_rows(keys, pick));
    let o = other_names(aggs);
    assert(typed.map_values(|c: (Text, Type)| c.0) =~= o);
    assert(all_differ(o)) by {
        assert forall|i: int, j: int| 0 <= i < j < o.len() implies #[trigger] o[i]
            != #[trigger] o[j] by {
            assert(names_beside(keys, aggs)[first.len() + i] == o[i]);
            assert(names_beside(keys, aggs)[first.len() + j] == o[j]);
        }
    }
    assert forall|j: int| 0 <= j < typed.len() implies found(
        t.columns,
        (#[trigger] typed[j]).0,
    ) is None by {
        assert(typed[j].0 == o[j]);
    }
    assert forall|i: int| 0 <= i < aggs.len() && i != p implies {
        let j = if i < p {
            i
        } else {
            i - 1
        };
        let it = #[trigger] aggs[i];
        &&& aggregate_name(it) is Some
        &&& typed[j] == (aggregate_name(it)->0, item_type(on_row(q, t, Seq::empty()), it))
    } by {
        let j = if i < p {
            i
        } else {
            i - 1
        };
        assert(others[j] == aggs[i]);
    }
}

/// Each column picked is one of the table's, found as it is there, with no `.` and written as
/// it is.
#[verifier::spinoff_prover]
proof fn lemma_shown_picked(t: Tabled, by: Seq<Text>, shown: Shown)
    requires
        picks_from(t, by, shown),
        all_differ(by + named_in(shown)),
        shown.names is None ==> forall|c: int|
            0 <= c < t.columns.len() ==> !(#[trigger] t.columns[c]).0.contains('.'),
    ensures
        all_differ(names_for(t, by, shown)),
        picked_columns(t.columns, by, shown).len() == names_for(t, by, shown).len(),
        forall|c: int|
            0 <= c < names_for(t, by, shown).len() ==> {
                let name = #[trigger] names_for(t, by, shown)[c];
                let column = picked_columns(t.columns, by, shown)[c];
                &&& column.0 == name
                &&& found(t.columns, name) == Some(column.1)
                &&& !name.contains('.')
                &&& doubled(name) == name
            },
{
    assert(all_differ(by)) by {
        assert forall|i: int, j: int| 0 <= i < j < by.len() implies #[trigger] by[i]
            != #[trigger] by[j] by {
            assert((by + named_in(shown))[i] != (by + named_in(shown))[j]);
        }
    }
    lemma_picked_named(t, by, shown);
    lemma_names_differ(t, by, shown);
    let names = names_for(t, by, shown);
    let picked = picked_columns(t.columns, by, shown);
    let listed = picked.map_values(|c: (Text, Type)| c.0);
    assert(listed =~= names);
    assert forall|c: int| 0 <= c < names.len() implies {
        let name = #[trigger] names[c];
        &&& picked[c].0 == name
        &&& found(t.columns, name) == Some(picked[c].1)
        &&& !name.contains('.')
        &&& doubled(name) == name
    } by {
        let name = names[c];
        assert(listed[c] == name);
        let ty = picked[c].1;
        lemma_found_typed(t.columns, name, ty);
        let i = choose|i: int| 0 <= i < t.columns.len() && #[trigger] t.columns[i] == (name, ty);
        assert(doubled(t.columns[i].0) == t.columns[i].0);
        if shown.names is Some {
            assert(names =~= by + named_in(shown));
        }
    }
}

/// A column that no aggregate adds is read of the row cut as of the row.
proof fn lemma_cut_old(row: Record, set: Record, names: Seq<Text>, name: Text)
    requires
        in_order(row),
        names.contains(name),
        !name.contains('.'),
        !as_map(set).contains_key(name),
    ensures
        column(Value::Map(cut(over(row, set), names)), name) == column(Value::Map(row), name),
{
    let all = over(row, set);
    let gone = |c: Text| !names.contains(c);
    let left = |c: (Text, Value)| !gone(c.0);
    let same = |c: (Text, Value)| names.contains(c.0);
    assert(left =~= same);
    assert(cut(all, names) == less(all, gone));
    lemma_over_in_order(row, set);
    lemma_over_map(row, set);
    lemma_less_map(all, gone);
    lemma_filter_in_order(all, left);
    lemma_held(cut(all, names), name);
    lemma_held(row, name);
}

/// One that an aggregate adds is what it says.
proof fn lemma_cut_new(row: Record, set: Record, names: Seq<Text>, name: Text, v: Value)
    requires
        in_order(row),
        names.contains(name),
        as_map(set).contains_key(name),
        as_map(set)[name] == v,
    ensures
        column(Value::Map(cut(over(row, set), names)), name) == v,
        as_map(cut(over(row, set), names)).contains_key(name),
        as_map(cut(over(row, set), names))[name] == v,
{
    let all = over(row, set);
    let gone = |c: Text| !names.contains(c);
    let left = |c: (Text, Value)| !gone(c.0);
    let same = |c: (Text, Value)| names.contains(c.0);
    assert(left =~= same);
    assert(cut(all, names) == less(all, gone));
    lemma_over_in_order(row, set);
    lemma_over_map(row, set);
    lemma_less_map(all, gone);
    lemma_filter_in_order(all, left);
    lemma_column_there(cut(all, names), name);
}

/// The row cut is in order, and holds each column of the row that it keeps.
proof fn lemma_cut_holds(row: Record, set: Record, names: Seq<Text>, name: Text)
    requires
        in_order(row),
    ensures
        in_order(cut(over(row, set), names)),
        names.contains(name) && as_map(row).contains_key(name) && !as_map(set).contains_key(name)
            ==> as_map(cut(over(row, set), names)).contains_key(name) && as_map(
            cut(over(row, set), names),
        )[name] == as_map(row)[name],
{
    let all = over(row, set);
    let gone = |c: Text| !names.contains(c);
    let left = |c: (Text, Value)| !gone(c.0);
    let same = |c: (Text, Value)| names.contains(c.0);
    assert(left =~= same);
    assert(cut(all, names) == less(all, gone));
    lemma_over_in_order(row, set);
    lemma_over_map(row, set);
    lemma_less_map(all, gone);
    lemma_filter_in_order(all, left);
}

/// What the other aggregates add holds each of them under its name.
proof fn lemma_added(aggs: Seq<Item>, said: Seq<Value>)
    requires
        all_differ(other_names(aggs)),
        other_names(aggs).len() == others_of(aggs).len(),
    ensures
        forall|name: Text| #[trigger]
            as_map(added(aggs, said)).contains_key(name) ==> other_names(aggs).contains(name),
        forall|j: int|
            0 <= j < others_of(aggs).len() ==> as_map(added(aggs, said)).contains_key(
                #[trigger] other_names(aggs)[j],
            ) && as_map(added(aggs, said))[other_names(aggs)[j]] == said[j],
{
    let set = added(aggs, said);
    lemma_filled(set, other_names(aggs));
}

/// What the row made of a group holds: the cells of the picked row and what the others say,
/// woven.
#[verifier::spinoff_prover]
proof fn lemma_shown_made(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    picks: Seq<int>,
    vals: Seq<Seq<Value>>,
    g: int,
)
    requires
        s.is is Summarize,
        picks_beside(keys_of(s), aggregates_of(s)),
        super::told::is_made(q, t, s, all, members, picks, vals),
        0 <= g < members.len(),
    ensures
        ({
            let (keys, aggs) = (keys_of(s), aggregates_of(s));
            let pick = the_pick(aggs);
            let (by, shown) = (picked_by(keys, pick), shown_of(pick));
            let mine = cells_of(t, all[picks[g]], names_for(t, by, shown));
            let values = woven(mine, vals[g], keys.len() as int, picking_at(aggs));
            made_rows(t, s, all, members, picks, vals)[g] == summary_row(
                summary_names(t, s),
                values,
                summary_names(t, s).len(),
            )
        }),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let p = picking_at(aggs);
    let pick = the_pick(aggs);
    let (by, shown) = (picked_by(keys, pick), shown_of(pick));
    let few = few_of(by, shown);
    let nk = keys.len() as int;
    let row = all[picks[g]];
    let w = vals[g];
    let said = cells_of(t, row, x_list(by, shown) + after(t, by, shown));
    let fates = given_each(t, s, all, picks, vals)[g];
    let lists = fates.map_values(|v: Fate<Seq<Value>>| v->Ok_0);
    assert(w.len() == others_of(aggs).len());
    assert(said_of(t, row, by, shown)->Ok_0 == said);
    assert forall|k: int| 0 <= k < lists.len() implies #[trigger] lists[k] == if k == p {
        said
    } else if k < p {
        seq![w[k]]
    } else {
        seq![w[k - 1]]
    } by {
        assert(lists[k] == fates[k]->Ok_0);
    }
    lemma_flat_among(w, said, p, lists);
    assert(few =~= keys.map_values(|it: Item| key_column(it)->0));
    assert(is_best(t, all, members[g], picks[g], greatest_of(pick), x_of(by, shown)));
    assert(members[g].contains(picks[g]));
    let i = choose|i: int| 0 <= i < members[g].len() && members[g][i] == picks[g];
    assert(members[g].len() > 0);
    let first = members[g][0];
    if i > 0 {
        assert(is_one_group(t, all[members[g][0]], all[members[g][i]], few));
    }
    assert(cells_of(t, all[first], few) == cells_of(t, row, few));
    let ks = keys_fates(t, all, few);
    assert(0 <= first < all.len());
    let keyed = ks[first].map_values(|v: Fate<Value>| v->Ok_0);
    assert(keyed =~= cells_of(t, row, few));
    let names = names_for(t, by, shown);
    assert(names =~= few + (x_list(by, shown) + after(t, by, shown)));
    let mine = cells_of(t, row, names);
    assert(mine.take(nk) =~= cells_of(t, row, few));
    assert(mine.skip(nk) =~= said);
    assert(keyed + (w.take(p) + said + w.skip(p)) =~= woven(mine, w, nk, p));
}

/// Whether each value that the others say is there where its column is a `string`.
spec fn texts_there(q: Asked, t: Tabled, aggs: Seq<Item>, said: Seq<Value>) -> bool {
    forall|j: int|
        0 <= j < others_of(aggs).len() && item_type(
            on_row(q, t, Seq::empty()),
            #[trigger] others_of(aggs)[j],
        ) == Type::Str ==> !(one(said[j]) is Missing)
}

/// So it is of what the stage may say.
proof fn lemma_texts_there(
    q: Asked,
    t: Tabled,
    aggs: Seq<Item>,
    rows: Seq<Record>,
    said: Seq<Value>,
)
    requires
        super::kept::is_said_beside(q, t, aggs, rows, said),
    ensures
        texts_there(q, t, aggs, said),
{
}

/// (R) The columns named of such a row show what the meaning makes of the group.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_beside_shown(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    picks: Seq<int>,
    vals: Seq<Seq<Value>>,
    kept: Seq<Record>,
    names: Seq<Text>,
    typed: Seq<(Text, Type)>,
    g: int,
)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        is_kept(q, t, s, all, members, picks, vals, kept),
        0 <= g < kept.len(),
        beside_columns(
            t.columns,
            picked_by(keys_of(s), the_pick(aggregates_of(s))),
            shown_of(the_pick(aggregates_of(s))),
            typed,
            picking_at(aggregates_of(s)),
        ).map_values(|c: (Text, Type)| c.0) == names,
        typed.map_values(|c: (Text, Type)| c.0) == other_names(aggregates_of(s)),
        after_stage(q, t, s).columns.map_values(|c: (Text, Type)| c.0) == names,
    ensures
        shows_alike(
            shown_as(q, t, s),
            cut(kept[g], names),
            made_rows(t, s, all, members, picks, vals)[g],
        ),
        fits_row(q, after_stage(q, t, s), cut(kept[g], names)),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let pick = the_pick(aggs);
    let p = picking_at(aggs);
    assert(super::told::is_made(q, t, s, all, members, picks, vals));
    let row = all[picks[g]];
    let w = vals[g];
    assert(fits_row(q, t, row));
    assert(kept[g] == over(row, added(aggs, w)));
    let there = rows_at(all, members[g]);
    assert(is_best(
        t,
        all,
        members[g],
        picks[g],
        greatest_of(pick),
        x_of(picked_by(keys, pick), shown_of(pick)),
    ));
    assert(members[g].contains(picks[g]));
    assert forall|i: int| 0 <= i < there.len() implies fits_row(q, t, #[trigger] there[i]) by {
        assert(there[i] == all[members[g][i]]);
    }
    lemma_shown_parts(q, t, s);
    assert(w.len() == others_of(aggs).len());
    assert(super::kept::is_said_beside(q, t, aggs, rows_at(all, members[g]), vals[g]));
    lemma_texts_there(q, t, aggs, there, w);
    lemma_shown_made(q, t, s, all, members, picks, vals, g);
    assert(picks_from(t, picked_by(keys, pick), shown_of(pick)));
    lemma_columns_beside(q, t, s, typed_by(q, t, aggs), p);
    lemma_beside_plainly(s);
    lemma_after_is(q, t, s);
    lemma_shown_row(q, t, s, row, w, names, typed);
}

/// Whether the row cut shows at a name what the row made does, and has its text there.
spec fn shows_at(q: Asked, seen: Tabled, few: Record, made: Record, name: Text, ty: Type) -> bool {
    &&& found(seen.columns, name) == Some(ty)
    &&& cell(seen, few, name) == cell(seen, made, name)
    &&& ty == Type::Str && q.names.contains(name) ==> as_map(few).contains_key(name) && !(one(
        as_map(few)[name],
    ) is Missing)
}

/// So it does at a column of the picked row.
#[verifier::spinoff_prover]
proof fn lemma_shown_old(
    q: Asked,
    t: Tabled,
    seen: Tabled,
    row: Record,
    set: Record,
    names: Seq<Text>,
    made: Record,
    name: Text,
    ty: Type,
)
    requires
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        seen.stored == Map::<Text, Text>::empty(),
        found(seen.columns, name) == Some(ty),
        found(t.columns, name) == Some(ty),
        !name.contains('.'),
        doubled(name) == name,
        names.contains(name),
        !as_map(set).contains_key(name),
        column(Value::Map(made), name) == cell(t, row, name),
    ensures
        shows_at(q, seen, cut(over(row, set), names), made, name, ty),
{
    assert(kept_as(t.stored, name) == name);
    assert(kept_as(seen.stored, name) == name);
    lemma_cut_old(row, set, names, name);
    lemma_cut_holds(row, set, names, name);
}

/// And at one that another aggregate adds.
#[verifier::spinoff_prover]
proof fn lemma_shown_new(
    q: Asked,
    seen: Tabled,
    row: Record,
    set: Record,
    names: Seq<Text>,
    made: Record,
    name: Text,
    ty: Type,
    v: Value,
)
    requires
        in_order(row),
        seen.stored == Map::<Text, Text>::empty(),
        found(seen.columns, name) == Some(ty),
        doubled(name) == name,
        names.contains(name),
        as_map(set).contains_key(name),
        as_map(set)[name] == v,
        column(Value::Map(made), name) == v,
        ty == Type::Str ==> !(one(v) is Missing),
    ensures
        shows_at(q, seen, cut(over(row, set), names), made, name, ty),
{
    assert(kept_as(seen.stored, name) == name);
    lemma_cut_new(row, set, names, name, v);
}

/// So the row cut shows the row made, and fits the table after.
#[verifier::spinoff_prover]
proof fn lemma_shown_all(
    q: Asked,
    seen: Tabled,
    u: Tabled,
    few: Record,
    made: Record,
    names: Seq<Text>,
)
    requires
        in_order(few),
        u.stored == Map::<Text, Text>::empty(),
        seen.columns == u.columns,
        u.columns.len() == names.len(),
        forall|c: int| 0 <= c < names.len() ==> doubled(#[trigger] names[c]) == names[c],
        forall|c: int|
            0 <= c < names.len() ==> (#[trigger] u.columns[c]).0 == names[c] && shows_at(
                q,
                seen,
                few,
                made,
                names[c],
                u.columns[c].1,
            ),
    ensures
        shows_alike(seen, few, made),
        fits_row(q, u, few),
{
    assert forall|c: int| 0 <= c < seen.columns.len() implies cell(
        seen,
        few,
        (#[trigger] seen.columns[c]).0,
    ) == cell(seen, made, seen.columns[c].0) by {
        assert(u.columns[c].0 == names[c]);
    }
    assert forall|name: Text| #[trigger]
        found(u.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
        few,
    ).contains_key(kept_as(u.stored, name)) && !(one(
        as_map(few)[kept_as(u.stored, name)],
    ) is Missing) by {
        lemma_found_typed(u.columns, name, Type::Str);
        let c = choose|c: int|
            0 <= c < u.columns.len() && #[trigger] u.columns[c] == (name, Type::Str);
        assert(u.columns[c].0 == names[c]);
        assert(doubled(names[c]) == names[c]);
        assert(shows_at(q, seen, few, made, names[c], u.columns[c].1));
    }
}

/// How the columns picked and those of the others are woven: their names are all apart, and
/// each is one of the table's or one that the table has not.
spec fn is_woven(
    t: Tabled,
    ours: Seq<Text>,
    o: Seq<Text>,
    columns: Seq<(Text, Type)>,
    theirs: Seq<(Text, Type)>,
    nk: int,
    p: int,
) -> bool {
    &&& columns.len() == ours.len()
    &&& theirs.len() == o.len()
    &&& 0 <= nk <= ours.len()
    &&& 0 <= p <= o.len()
    &&& all_differ(o)
    &&& forall|i: int|
        0 <= i < ours.len() ==> {
            let name = #[trigger] ours[i];
            &&& columns[i].0 == name
            &&& found(t.columns, name) == Some(columns[i].1)
            &&& !name.contains('.')
            &&& doubled(name) == name
            &&& !o.contains(name)
        }
    &&& forall|j: int| 0 <= j < o.len() ==> doubled(#[trigger] o[j]) == o[j] && theirs[j].0 == o[j]
}

/// The columns of such a stage are woven so.
#[verifier::spinoff_prover]
proof fn lemma_shown_layout(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        is_parted(q, t, s, typed_by(q, t, aggregates_of(s)), picking_at(aggregates_of(s))),
        all_differ(
            picked_by(keys_of(s), the_pick(aggregates_of(s))) + named_in(
                shown_of(the_pick(aggregates_of(s))),
            ),
        ),
    ensures
        ({
            let (keys, aggs) = (keys_of(s), aggregates_of(s));
            let pick = the_pick(aggs);
            let (by, shown) = (picked_by(keys, pick), shown_of(pick));
            let ours = names_for(t, by, shown);
            let o = other_names(aggs);
            &&& t.stored == Map::<Text, Text>::empty()
            &&& all_differ(ours)
            &&& is_woven(
                t,
                ours,
                o,
                picked_columns(t.columns, by, shown),
                typed_by(q, t, aggs),
                keys.len() as int,
                picking_at(aggs),
            )
        }),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let pick = the_pick(aggs);
    let p = picking_at(aggs);
    let (by, shown) = (picked_by(keys, pick), shown_of(pick));
    let ours = names_for(t, by, shown);
    let o = other_names(aggs);
    let theirs = typed_by(q, t, aggs);
    assert(picks_from(t, by, shown));
    assert(shown.names is None ==> forall|c: int|
        0 <= c < t.columns.len() ==> !(#[trigger] t.columns[c]).0.contains('.'));
    lemma_shown_picked(t, by, shown);
    assert(few_of(by, shown).len() == keys.len()) by {
        assert(few_of(by, shown) =~= keys.map_values(|it: Item| key_column(it)->0));
    }
    assert(theirs.map_values(|c: (Text, Type)| c.0) =~= o);
    assert forall|j: int| 0 <= j < o.len() implies doubled(#[trigger] o[j]) == o[j] && theirs[j].0
        == o[j] by {}
    assert forall|i: int| 0 <= i < ours.len() implies !o.contains(#[trigger] ours[i]) by {
        if o.contains(ours[i]) {
            let j = choose|j: int| 0 <= j < o.len() && o[j] == ours[i];
            assert(theirs[j].0 == o[j]);
            assert(found(t.columns, theirs[j].0) is None);
            assert(found(t.columns, ours[i]) is Some);
        }
    }
}

/// The woven names are all apart and written as they are.
#[verifier::spinoff_prover]
proof fn lemma_woven_names(
    t: Tabled,
    ours: Seq<Text>,
    o: Seq<Text>,
    columns: Seq<(Text, Type)>,
    theirs: Seq<(Text, Type)>,
    nk: int,
    p: int,
)
    requires
        is_woven(t, ours, o, columns, theirs, nk, p),
        all_differ(ours),
    ensures
        all_differ(woven(ours, o, nk, p)),
        woven(ours, o, nk, p).len() == ours.len() + o.len(),
        forall|c: int|
            0 <= c < ours.len() + o.len() ==> doubled(#[trigger] woven(ours, o, nk, p)[c]) == woven(
                ours,
                o,
                nk,
                p,
            )[c],
        woven(columns, theirs, nk, p).len() == ours.len() + o.len(),
        forall|c: int|
            0 <= c < ours.len() + o.len() ==> (#[trigger] woven(columns, theirs, nk, p)[c]).0
                == woven(ours, o, nk, p)[c],
        woven(columns, theirs, nk, p).map_values(|c: (Text, Type)| c.0) == woven(ours, o, nk, p),
{
    let names = woven(ours, o, nk, p);
    let m = ours.len() as int;
    lemma_woven(ours, o, nk, p);
    lemma_woven(columns, theirs, nk, p);
    assert forall|i: int, j: int| 0 <= i < ours.len() && 0 <= j < o.len() implies #[trigger] ours[i]
        != #[trigger] o[j] by {
        assert(!o.contains(ours[i]));
    }
    let (keyed, rest) = (ours.take(nk), ours.skip(nk));
    assert(keyed + rest =~= ours);
    lemma_merged_apart(keyed, rest, o, p);
    assert(keyed + (o.take(p) + rest + o.skip(p)) =~= names);
    assert forall|c: int| 0 <= c < m + o.len() implies doubled(#[trigger] names[c]) == names[c]
        && woven(columns, theirs, nk, p)[c].0 == names[c] by {
        let i = place(m, nk, p, c);
        if is_ours(m, nk, p, c) {
            assert(doubled(ours[i]) == ours[i]);
        } else {
            assert(doubled(o[i]) == o[i]);
        }
    }
    assert(woven(columns, theirs, nk, p).map_values(|c: (Text, Type)| c.0) =~= names);
}

/// The row cut shows at each woven name what the row made of the values does.
#[verifier::spinoff_prover]
proof fn lemma_shown_each(
    q: Asked,
    t: Tabled,
    seen: Tabled,
    row: Record,
    set: Record,
    ours: Seq<Text>,
    o: Seq<Text>,
    columns: Seq<(Text, Type)>,
    theirs: Seq<(Text, Type)>,
    nk: int,
    p: int,
    w: Seq<Value>,
    c: int,
)
    requires
        is_woven(t, ours, o, columns, theirs, nk, p),
        all_differ(ours),
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        seen.stored == Map::<Text, Text>::empty(),
        seen.columns == woven(columns, theirs, nk, p),
        w.len() == o.len(),
        forall|name: Text| #[trigger] as_map(set).contains_key(name) ==> o.contains(name),
        forall|j: int|
            0 <= j < o.len() ==> as_map(set).contains_key(#[trigger] o[j]) && as_map(set)[o[j]]
                == w[j],
        forall|j: int|
            0 <= j < o.len() && (#[trigger] theirs[j]).1 == Type::Str ==> !(one(w[j]) is Missing),
        0 <= c < ours.len() + o.len(),
    ensures
        ({
            let names = woven(ours, o, nk, p);
            let values = woven(cells_of(t, row, ours), w, nk, p);
            shows_at(
                q,
                seen,
                cut(over(row, set), names),
                summary_row(names, values, names.len()),
                names[c],
                seen.columns[c].1,
            )
        }),
{
    let names = woven(ours, o, nk, p);
    let mine = cells_of(t, row, ours);
    let values = woven(mine, w, nk, p);
    let made = summary_row(names, values, names.len());
    let m = ours.len() as int;
    let i = place(m, nk, p, c);
    let name = names[c];
    let ty = seen.columns[c].1;
    lemma_woven_names(t, ours, o, columns, theirs, nk, p);
    lemma_woven(ours, o, nk, p);
    lemma_woven(columns, theirs, nk, p);
    lemma_woven(mine, w, nk, p);
    lemma_row_holds(names, values);
    assert(column(Value::Map(made), name) == values[c]);
    assert(names.contains(name));
    assert forall|k: int| 0 <= k <= c implies (#[trigger] seen.columns[k]).0 == names[k] by {}
    lemma_found_here(seen.columns, names, c);
    if is_ours(m, nk, p, c) {
        assert(name == ours[i] && seen.columns[c] == columns[i]);
        assert(values[c] == mine[i]);
        assert(!o.contains(name));
        lemma_shown_old(q, t, seen, row, set, names, made, name, ty);
    } else {
        assert(name == o[i] && seen.columns[c] == theirs[i]);
        assert(values[c] == w[i]);
        lemma_shown_new(q, seen, row, set, names, made, name, ty, w[i]);
    }
}

/// The names of woven columns are their names, woven.
#[verifier::spinoff_prover]
proof fn lemma_names_woven(a: Seq<(Text, Type)>, b: Seq<(Text, Type)>, nk: int, p: int)
    requires
        0 <= nk <= a.len(),
        0 <= p <= b.len(),
    ensures
        woven(a, b, nk, p).map_values(|c: (Text, Type)| c.0) == woven(
            a.map_values(|c: (Text, Type)| c.0),
            b.map_values(|c: (Text, Type)| c.0),
            nk,
            p,
        ),
{
    let f = |c: (Text, Type)| c.0;
    assert(woven(a, b, nk, p).map_values(f) =~= woven(a.map_values(f), b.map_values(f), nk, p));
}

/// What a stage names its columns is what its columns are named.
#[verifier::spinoff_prover]
proof fn lemma_names_of_columns(q: Asked, t: Tabled, s: Stage)
    ensures
        summary_columns(q, t, s).map_values(|c: (Text, Type)| c.0) == summary_names(t, s),
{
    assert(summary_columns(q, t, s).map_values(|c: (Text, Type)| c.0) =~= summary_names(t, s));
}

/// The columns beside a picked row are woven.
#[verifier::spinoff_prover]
proof fn lemma_beside_woven(
    columns: Seq<(Text, Type)>,
    by: Seq<Text>,
    shown: Shown,
    typed: Seq<(Text, Type)>,
    p: int,
)
    requires
        few_of(by, shown).len() <= picked_columns(columns, by, shown).len(),
        0 <= p <= typed.len(),
    ensures
        beside_columns(columns, by, shown, typed, p) == woven(
            picked_columns(columns, by, shown),
            typed,
            few_of(by, shown).len() as int,
            p,
        ),
{
    hide(picked_columns);
    hide(few_of);
    assert(beside_columns(columns, by, shown, typed, p) =~= woven(
        picked_columns(columns, by, shown),
        typed,
        few_of(by, shown).len() as int,
        p,
    ));
}

/// The names given, the columns of the table after and the stage's names are the woven ones.
#[verifier::spinoff_prover]
proof fn lemma_shown_tables(
    q: Asked,
    t: Tabled,
    s: Stage,
    by: Seq<Text>,
    shown: Shown,
    names: Seq<Text>,
    typed: Seq<(Text, Type)>,
    theirs: Seq<(Text, Type)>,
    nk: int,
    p: int,
)
    requires
        is_woven(
            t,
            names_for(t, by, shown),
            other_names(aggregates_of(s)),
            picked_columns(t.columns, by, shown),
            theirs,
            nk,
            p,
        ),
        all_differ(names_for(t, by, shown)),
        few_of(by, shown).len() == nk,
        summary_columns(q, t, s) == beside_columns(t.columns, by, shown, theirs, p),
        after_stage(q, t, s).columns == summary_columns(q, t, s),
        beside_columns(t.columns, by, shown, typed, p).map_values(|c: (Text, Type)| c.0) == names,
        typed.map_values(|c: (Text, Type)| c.0) == other_names(aggregates_of(s)),
        after_stage(q, t, s).columns.map_values(|c: (Text, Type)| c.0) == names,
    ensures
        names == woven(names_for(t, by, shown), other_names(aggregates_of(s)), nk, p),
        after_stage(q, t, s).columns == woven(picked_columns(t.columns, by, shown), theirs, nk, p),
        summary_names(t, s) == names,
{
    hide(after_stage);
    let ours = names_for(t, by, shown);
    let o = other_names(aggregates_of(s));
    let columns = picked_columns(t.columns, by, shown);
    let u = after_stage(q, t, s);
    let listed = columns.map_values(|c: (Text, Type)| c.0);
    assert(listed =~= ours);
    assert(typed.len() == typed.map_values(|c: (Text, Type)| c.0).len());
    lemma_beside_woven(t.columns, by, shown, typed, p);
    lemma_beside_woven(t.columns, by, shown, theirs, p);
    lemma_names_woven(columns, typed, nk, p);
    assert(names == woven(ours, o, nk, p));
    assert(u.columns == woven(columns, theirs, nk, p));
    lemma_names_of_columns(q, t, s);
}

/// So the row cut shows the row made of the woven values.
#[verifier::spinoff_prover]
proof fn lemma_shown_close(
    q: Asked,
    t: Tabled,
    seen: Tabled,
    u: Tabled,
    row: Record,
    set: Record,
    ours: Seq<Text>,
    o: Seq<Text>,
    columns: Seq<(Text, Type)>,
    theirs: Seq<(Text, Type)>,
    nk: int,
    p: int,
    w: Seq<Value>,
)
    requires
        is_woven(t, ours, o, columns, theirs, nk, p),
        all_differ(ours),
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        seen.stored == Map::<Text, Text>::empty(),
        u.stored == Map::<Text, Text>::empty(),
        seen.columns == u.columns,
        u.columns == woven(columns, theirs, nk, p),
        w.len() == o.len(),
        forall|name: Text| #[trigger] as_map(set).contains_key(name) ==> o.contains(name),
        forall|j: int|
            0 <= j < o.len() ==> as_map(set).contains_key(#[trigger] o[j]) && as_map(set)[o[j]]
                == w[j],
        forall|j: int|
            0 <= j < o.len() && (#[trigger] theirs[j]).1 == Type::Str ==> !(one(w[j]) is Missing),
    ensures
        ({
            let names = woven(ours, o, nk, p);
            let values = woven(cells_of(t, row, ours), w, nk, p);
            let few = cut(over(row, set), names);
            &&& shows_alike(seen, few, summary_row(names, values, names.len()))
            &&& fits_row(q, u, few)
        }),
{
    hide(shows_alike);
    hide(shows_at);
    hide(is_woven);
    hide(summary_row);
    hide(woven);
    hide(cut);
    let names = woven(ours, o, nk, p);
    let values = woven(cells_of(t, row, ours), w, nk, p);
    let few = cut(over(row, set), names);
    let made = summary_row(names, values, names.len());
    lemma_woven_names(t, ours, o, columns, theirs, nk, p);
    assert forall|c: int| 0 <= c < names.len() implies (#[trigger] u.columns[c]).0 == names[c]
        && shows_at(q, seen, few, made, names[c], u.columns[c].1) by {
        assert(woven(columns, theirs, nk, p)[c].0 == woven(ours, o, nk, p)[c]);
        lemma_shown_each(q, t, seen, row, set, ours, o, columns, theirs, nk, p, w, c);
    }
    assert forall|c: int| 0 <= c < names.len() implies doubled(#[trigger] names[c]) == names[c] by {
        assert(doubled(woven(ours, o, nk, p)[c]) == woven(ours, o, nk, p)[c]);
    }
    assert(in_order(few)) by {
        lemma_cut_holds(row, set, names, Seq::empty());
    }
    lemma_shown_all(q, seen, u, few, made, names);
}

/// So no value of a column of text is missing.
proof fn lemma_texts_kept(q: Asked, t: Tabled, aggs: Seq<Item>, w: Seq<Value>)
    requires
        w.len() == others_of(aggs).len(),
        texts_there(q, t, aggs, w),
    ensures
        forall|j: int|
            0 <= j < w.len() && (#[trigger] typed_by(q, t, aggs)[j]).1 == Type::Str ==> !(one(
                w[j],
            ) is Missing),
{
    assert forall|j: int|
        0 <= j < w.len() && (#[trigger] typed_by(q, t, aggs)[j]).1 == Type::Str implies !(one(
        w[j],
    ) is Missing) by {
        assert(item_type(on_row(q, t, Seq::empty()), others_of(aggs)[j]) == Type::Str) by {
            reveal(typed_by);
        }
        reveal(texts_there);
    }
}

/// The same by the picked row and the values alone.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_shown_row(
    q: Asked,
    t: Tabled,
    s: Stage,
    row: Record,
    w: Seq<Value>,
    names: Seq<Text>,
    typed: Seq<(Text, Type)>,
)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        is_parted(q, t, s, typed_by(q, t, aggregates_of(s)), picking_at(aggregates_of(s))),
        all_differ(
            picked_by(keys_of(s), the_pick(aggregates_of(s))) + named_in(
                shown_of(the_pick(aggregates_of(s))),
            ),
        ),
        is_meant(q, t, s, typed_by(q, t, aggregates_of(s)), picking_at(aggregates_of(s))),
        after_stage(q, t, s).columns == summary_columns(q, t, s),
        after_stage(q, t, s).stored == t.stored,
        fits_row(q, t, row),
        w.len() == others_of(aggregates_of(s)).len(),
        texts_there(q, t, aggregates_of(s), w),
        beside_columns(
            t.columns,
            picked_by(keys_of(s), the_pick(aggregates_of(s))),
            shown_of(the_pick(aggregates_of(s))),
            typed,
            picking_at(aggregates_of(s)),
        ).map_values(|c: (Text, Type)| c.0) == names,
        typed.map_values(|c: (Text, Type)| c.0) == other_names(aggregates_of(s)),
        after_stage(q, t, s).columns.map_values(|c: (Text, Type)| c.0) == names,
    ensures
        ({
            let (keys, aggs) = (keys_of(s), aggregates_of(s));
            let pick = the_pick(aggs);
            let (by, shown) = (picked_by(keys, pick), shown_of(pick));
            let mine = cells_of(t, row, names_for(t, by, shown));
            let values = woven(mine, w, keys.len() as int, picking_at(aggs));
            let few = cut(over(row, added(aggs, w)), names);
            &&& shows_alike(
                shown_as(q, t, s),
                few,
                summary_row(summary_names(t, s), values, summary_names(t, s).len()),
            )
            &&& fits_row(q, after_stage(q, t, s), few)
        }),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let pick = the_pick(aggs);
    let p = picking_at(aggs);
    let (by, shown) = (picked_by(keys, pick), shown_of(pick));
    let nk = keys.len() as int;
    let ours = names_for(t, by, shown);
    let o = other_names(aggs);
    let columns = picked_columns(t.columns, by, shown);
    let theirs = typed_by(q, t, aggs);
    let u = after_stage(q, t, s);
    let seen = shown_as(q, t, s);
    let set = added(aggs, w);
    let mine = cells_of(t, row, ours);
    let values = woven(mine, w, nk, p);
    lemma_shown_layout(q, t, s);
    assert(few_of(by, shown).len() == nk) by {
        assert(few_of(by, shown) =~= keys.map_values(|it: Item| key_column(it)->0));
    }
    lemma_shown_tables(q, t, s, by, shown, names, typed, theirs, nk, p);
    assert(seen.columns == u.columns);
    assert(all_differ(o) && o.len() == others_of(aggs).len()) by {
        reveal(is_woven);
    }
    lemma_added(aggs, w);
    assert(o.len() == others_of(aggs).len());
    lemma_texts_kept(q, t, aggs, w);
    lemma_shown_close(q, t, seen, u, row, set, ours, o, columns, theirs, nk, p, w);
}

/// A column of a table whose names are all apart is found at its place.
proof fn lemma_found_here(columns: Seq<(Text, Type)>, names: Seq<Text>, c: int)
    requires
        all_differ(names),
        columns.len() == names.len(),
        0 <= c < names.len(),
        forall|i: int| 0 <= i <= c ==> (#[trigger] columns[i]).0 == names[i],
    ensures
        found(columns, names[c]) == Some(columns[c].1),
    decreases c,
{
    if c > 0 {
        assert(columns[0].0 == names[0] && names[0] != names[c]);
        let (a, b) = (columns.drop_first(), names.drop_first());
        assert forall|i: int, j: int| 0 <= i < j < b.len() implies #[trigger] b[i]
            != #[trigger] b[j] by {
            assert(names[i + 1] != names[j + 1]);
        }
        assert forall|i: int| 0 <= i <= c - 1 implies (#[trigger] a[i]).0 == b[i] by {
            assert(columns[i + 1].0 == names[i + 1]);
        }
        lemma_found_here(a, b, c - 1);
    }
}

} // verus!
