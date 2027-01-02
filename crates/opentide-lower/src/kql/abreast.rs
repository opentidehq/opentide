//! `join` and `lookup` with the columns of both sides (#5243): the plan that the lowering
//! makes of them gives what KQL's meaning allows.
//!
//! The plan is up to four nodes, one over the other: of `innerunique`, a `keep` of one left
//! row for each key; the `join`, with the new names of the right side's columns; a `map`
//! without the keys that `lookup` leaves out; a `map` that sets each text that the query names.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples, Tuple, both, taken};
use opentide_semantics::json as formal;
use opentide_semantics::keys::{Group, as_keys, those};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::staying;
use opentide_semantics::value::{Record, Text, Value, column, in_order, key, over};
use opentide_semantics::words::{Clash, JoinKind, KeepTies, ListKey, MissingKey, PastKeep};
use vstd::prelude::*;

use super::beside::{alike, names_beside, without};
use super::distinct::lemma_field_here;
use super::matched::{covers_keys, keys_say, lemma_key_value, side_of_pairs, values_of};
use super::meaning::tables::as_kql_has;
use super::meaning::tables::joined::{
    Kind, are_join_rows, are_joined, join_columns, join_gives, join_of, join_open, join_rows,
    join_stored, keeps_one, key_value, one_of_each, same_left, texts_among,
};
use super::meaning::tables::rows::{in_any_order, in_order_of, reorders};
use super::meaning::{Asked, Tabled};
use super::paired::{
    all_declared, covers_beside, lemma_rows_beside, lemma_texts_alike, rows_alike, rows_beside,
    sound_rows, word_beside,
};
use super::sourced::{lemma_map_read, names_of_query, sets_kept};
use super::staged::{all_fit, bare, bare_rows, fits_row, gives, gives_so, runs, stood};
use super::types::Type;
use super::united::{lemma_kept_over, lemma_texts_fit, plain_names, puts_texts, set_in, set_of};
use crate::cql::flow::maps::{lemma_drops, lemma_sets, says_map};
use crate::form::{Plan, Term, Value as _};
use crate::made::nodes::{
    by_name, by_whom, each_equal, equal, is_node, lemma_count, lemma_join_says, lemma_keep_says,
    lemma_order, lemma_set,
};
use crate::made::{Reads as _, each, each_pair, lemma_absent, lemma_there, says_plan, says_term};
use crate::told::applied::lemma_staying_dropped;
use crate::told::groups::{
    has_key, in_a_group, is_grouped, is_some_of, keys_by, keys_in, lemma_keep_each_on,
    lemma_one_key_in,
};
use crate::told::joined::{beside_by, lemma_join_tables};
use crate::told::rows::{lemma_map_on, set_on, within};
use crate::told::windowed::ones;

verus! {

// ------------------------------------------------------------------ what it makes
/// What a `join` of these two with the columns of both makes.
pub(in crate::kql) open spec fn abreast(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
) -> Tabled {
    Tabled {
        columns: join_columns(t, u, pairs, looks_up, kind),
        open: join_open(t, u, kind),
        stored: join_stored(t, u, kind),
        may: in_any_order(join_rows(q.names, t, u, pairs, looks_up, kind)),
        given: u.given,
        untold: t.untold || u.untold,
        sorted: false,
        beside: t.beside,
    }
}

/// What a plan gives, by its rows alone.
pub(in crate::kql) open spec fn fate_of(f: Fate<Tuples>) -> Fate<Seq<Record>> {
    match f {
        Ok(rows) => Ok(bare_rows(rows)),
        Err(stop) => Err(stop),
    }
}

// ------------------------------------------------------------------ one row for each key
/// The left rows that are kept: one for each key.
proof fn lemma_one_kept_here(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        covers_keys(q, t, u, Some(pairs)),
        p matches means_as::Plan::Keep { input, n, per, order, ties, past } && {
            &&& n == means_as::Choice::Set(1nat)
            &&& order == means_as::Choice::Set(Seq::<means_as::OrderKey>::empty())
            &&& ties == means_as::Choice::Set(KeepTies::Pick)
            &&& past == means_as::Choice::Set(PastKeep::Cut)
            &&& per.missing == Some(means_as::Choice::Set(MissingKey::Same))
            &&& per.list == means_as::Choice::Set(ListKey::Whole)
            &&& per.terms.len() == pairs.len()
            &&& forall|k: int|
                0 <= k < pairs.len() ==> #[trigger] per.terms[k] == means_as::Term::Field(
                    pairs[k].0,
                    None,
                )
        },
        table(w, *p->Keep_input, at.part(0)) matches Ok(rows) ==> all_fit(q, t, bare_rows(rows)),
    ensures
        match table(w, *p->Keep_input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Tuples, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && one_of_each(
                t,
                pairs,
                bare_rows(rows),
                bare_rows(out),
            ),
        },
{
    let names = side_of_pairs(pairs, false);
    let values = values_of(names);
    let good = |row: Record| true;
    if let means_as::Plan::Keep { input, per, n, .. } = p {
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k
                < per.terms.len() implies #[trigger] crate::told::gives(
            w,
            per.terms[k],
            here,
            values(here.row)[k],
        ) by {
            lemma_field_here(w, names[k], here);
        }
        lemma_keep_each_on(w, p, at, values, good);
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let out = table(w, p, at)->Ok_0;
            let by = keys_by(w.env, per, values);
            let (groups, picked) = choose|groups: Seq<Group>, picked: Seq<Seq<int>>|
                #![trigger groups.len(), picked.len()]
                {
                    &&& is_grouped(rows, by, groups)
                    &&& picked.len() == groups.len()
                    &&& forall|g: int|
                        0 <= g < groups.len() ==> is_some_of(
                            #[trigger] picked[g],
                            groups[g].rows,
                            taken(w.env, n),
                        )
                    &&& out == those(rows, picked.flatten())
                };
            let of = Seq::new(picked.len(), |g: int| picked[g][0]);
            assert forall|g: int| 0 <= g < picked.len() implies #[trigger] picked[g] =~= seq![of[g]]
                && groups[g].rows.contains(of[g]) by {
                assert(groups[g].rows.len() > 0);
                assert(is_some_of(picked[g], groups[g].rows, 1));
            }
            lemma_ones_flat(picked, of);
            lemma_kept_each(q, t, u, pairs, rows, by, groups, of);
            assert(bare_rows(out) =~= rows_at(rows, of));
        }
    }
}

/// Lists of one each, one after the other.
proof fn lemma_ones_flat(all: Seq<Seq<int>>, of: Seq<int>)
    requires
        all.len() == of.len(),
        forall|g: int| 0 <= g < all.len() ==> #[trigger] all[g] == seq![of[g]],
    ensures
        all.flatten() == of,
    decreases all.len(),
{
    if all.len() == 0 {
        assert(all.flatten() =~= of);
    } else {
        assert forall|g: int| 0 <= g < all.len() - 1 implies #[trigger] all.drop_first()[g] == seq![
            of.drop_first()[g],
        ] by {
            assert(all.drop_first()[g] == all[g + 1]);
        }
        lemma_ones_flat(all.drop_first(), of.drop_first());
        assert(all.first() == seq![of[0]]) by {
            assert(all[0] == seq![of[0]]);
        }
        assert(all.flatten() =~= of);
    }
}

/// Two left rows have the same keys where a module says so.
proof fn lemma_same_left(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    a: Record,
    b: Record,
)
    requires
        covers_keys(q, t, u, Some(pairs)),
        fits_row(q, t, a),
        fits_row(q, t, b),
    ensures
        ({
            let x = values_of(side_of_pairs(pairs, false));
            same_left(t, pairs, a, b) <==> as_keys(ones(x(a))) == as_keys(ones(x(b)))
        }),
{
    let of = values_of(side_of_pairs(pairs, false));
    let (x, y) = (as_keys(ones(of(a))), as_keys(ones(of(b))));
    assert forall|k: int| 0 <= k < pairs.len() implies x[k] == key(
        key_value(t, a, (#[trigger] pairs[k]).0),
    ) && y[k] == key(key_value(t, b, pairs[k].0)) by {
        assert(super::matched::compares(t.columns, u.columns, pairs[k]));
        assert(super::matched::covers_pair(q, t.columns, pairs[k]));
        lemma_key_value(q, t, a, pairs[k].0);
        lemma_key_value(q, t, b, pairs[k].0);
        super::united::lemma_one_twice(column(Value::Map(a), pairs[k].0));
        super::united::lemma_one_twice(column(Value::Map(b), pairs[k].0));
    }
    if same_left(t, pairs, a, b) {
        assert forall|k: int| 0 <= k < x.len() implies x[k] == y[k] by {
            assert(key(key_value(t, a, pairs[k].0)) == key(key_value(t, b, pairs[k].0)));
        }
        assert(x =~= y);
    }
    if x == y {
        assert forall|k: int| 0 <= k < pairs.len() implies key(
            key_value(t, a, (#[trigger] pairs[k]).0),
        ) == key(key_value(t, b, pairs[k].0)) by {
            assert(x[k] == y[k]);
        }
    }
}

/// The rows with these numbers.
spec fn rows_at(rows: Tuples, of: Seq<int>) -> Seq<Record> {
    Seq::new(of.len(), |g: int| rows[of[g]].row)
}

/// Whether the row with each number is one of the group in its place.
spec fn stands_for(
    q: Asked,
    t: Tabled,
    pairs: Seq<(Text, Text)>,
    all: Seq<Record>,
    groups: Seq<Group>,
    of: Seq<int>,
) -> bool {
    &&& of.len() == groups.len()
    &&& forall|g: int|
        0 <= g < of.len() ==> 0 <= #[trigger] of[g] < all.len() && fits_row(q, t, all[of[g]])
            && as_keys(ones(values_of(side_of_pairs(pairs, false))(all[of[g]]))) == as_keys(
            groups[g].values,
        )
}

/// The rows of two groups have other keys.
proof fn lemma_kept_apart(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    rows: Tuples,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
    of: Seq<int>,
    g: int,
    h: int,
)
    requires
        covers_keys(q, t, u, Some(pairs)),
        is_grouped(rows, by, groups),
        stands_for(q, t, pairs, bare_rows(rows), groups, of),
        0 <= g < h < of.len(),
    ensures
        !same_left(t, pairs, rows_at(rows, of)[g], rows_at(rows, of)[h]),
{
    let all = bare_rows(rows);
    assert(0 <= of[g] < all.len() && 0 <= of[h] < all.len());
    lemma_same_left(q, t, u, pairs, all[of[g]], all[of[h]]);
    assert(as_keys(groups[g].values) != as_keys(groups[h].values));
}

/// Each row has the keys of a row that stands for a group.
proof fn lemma_kept_has(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    rows: Tuples,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
    of: Seq<int>,
    j: int,
)
    requires
        covers_keys(q, t, u, Some(pairs)),
        is_grouped(rows, by, groups),
        stands_for(q, t, pairs, bare_rows(rows), groups, of),
        0 <= j < rows.len(),
        fits_row(q, t, bare_rows(rows)[j]),
        by(rows[j].row) == seq![ones(values_of(side_of_pairs(pairs, false))(rows[j].row))],
    ensures
        super::meaning::tables::joined::has_same_left(
            t,
            pairs,
            rows_at(rows, of),
            bare_rows(rows)[j],
        ),
{
    let all = bare_rows(rows);
    let mine = by(rows[j].row)[0];
    assert(in_a_group(groups, by(rows[j].row)[0]));
    let g = choose|g: int|
        0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(mine);
    assert(0 <= of[g] < all.len());
    lemma_same_left(q, t, u, pairs, all[of[g]], all[j]);
    assert(rows_at(rows, of)[g] == all[of[g]]);
}

/// A row of each group is one for each key.
proof fn lemma_kept_each(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    rows: Tuples,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
    of: Seq<int>,
)
    requires
        covers_keys(q, t, u, Some(pairs)),
        all_fit(q, t, bare_rows(rows)),
        forall|row: Record| #[trigger]
            by(row) == keys_in(
                MissingKey::Same,
                ListKey::Whole,
                values_of(side_of_pairs(pairs, false))(row),
            ),
        is_grouped(rows, by, groups),
        of.len() == groups.len(),
        forall|g: int| 0 <= g < of.len() ==> (#[trigger] groups[g]).rows.contains(of[g]),
    ensures
        one_of_each(t, pairs, bare_rows(rows), rows_at(rows, of)),
{
    let x = values_of(side_of_pairs(pairs, false));
    let all = bare_rows(rows);
    let some = rows_at(rows, of);
    assert forall|row: Record| #[trigger] by(row) == seq![ones(x(row))] by {
        lemma_one_key_in(x(row));
    }
    assert forall|g: int| 0 <= g < of.len() implies 0 <= #[trigger] of[g] < all.len() && fits_row(
        q,
        t,
        all[of[g]],
    ) && as_keys(ones(x(all[of[g]]))) == as_keys(groups[g].values) by {
        assert(groups[g].rows.contains(of[g]));
        assert(has_key(by(rows[of[g]].row), groups[g].values));
        assert(fits_row(q, t, all[of[g]]));
    }
    assert(stands_for(q, t, pairs, all, groups, of));
    assert forall|g: int| 0 <= g < some.len() implies all.contains(#[trigger] some[g]) by {
        assert(0 <= of[g] < all.len());
        assert(all[of[g]] == some[g]);
    }
    assert forall|j: int| 0 <= j < all.len() implies super::meaning::tables::joined::has_same_left(
        t,
        pairs,
        some,
        #[trigger] all[j],
    ) by {
        assert(fits_row(q, t, all[j]));
        assert(by(rows[j].row) == seq![ones(x(rows[j].row))]);
        lemma_kept_has(q, t, u, pairs, rows, by, groups, of, j);
    }
    assert forall|g: int, h: int| 0 <= g < h < some.len() implies !same_left(
        t,
        pairs,
        #[trigger] some[g],
        #[trigger] some[h],
    ) by {
        lemma_kept_apart(q, t, u, pairs, rows, by, groups, of, g, h);
    }
}

// ------------------------------------------------------------------ the join
/// The `join` gives the rows of both sides with the columns that go still there.
proof fn lemma_beside_here(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    gone: Seq<Text>,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        covers_beside(q, t, u, Some(pairs)),
        t.beside is None,
        u.beside is None,
        looks_up ==> !(kind is RightOuter) && !(kind is FullOuter),
        p matches means_as::Plan::Join {
            kind: word,
            left,
            right,
            on,
            missing,
            list,
            condition,
            names,
            clash,
        } && {
            &&& word == word_beside(kind)
            &&& names_beside(t, u, pairs, looks_up, names, gone)
            &&& on.len() == pairs.len()
            &&& forall|k: int|
                0 <= k < on.len() ==> (#[trigger] on[k]).0 == means_as::Term::Field(
                    pairs[k].0,
                    None,
                ) && on[k].1 == means_as::Term::Field(pairs[k].1, None)
            &&& missing == Some(means_as::Choice::Set(MissingKey::Same))
            &&& list == means_as::Choice::Set(ListKey::Whole)
            &&& condition is None
            &&& clash == means_as::Choice::Set(Clash::Left)
        },
        table(w, *p->Join_left, at.part(0)) matches Ok(rows) ==> sound_rows(q, t, rows),
        table(w, *p->Join_right, at.part(1)) matches Ok(rows) ==> sound_rows(q, u, rows),
    ensures
        match both(table(w, *p->Join_left, at.part(0)), table(w, *p->Join_right, at.part(1))) {
            Err(stop) => table(w, p, at) == Err::<Tuples, Stop>(stop),
            Ok((ls, rs)) => table(w, p, at) matches Ok(out) && rows_alike(
                gone,
                out,
                rows_beside(t, u, pairs, looks_up, kind, bare_rows(ls), bare_rows(rs)),
            ),
        },
{
    let (m, n) = (side_of_pairs(pairs, false), side_of_pairs(pairs, true));
    let (x, y) = (values_of(m), values_of(n));
    let any = |row: Record| true;
    if let means_as::Plan::Join { left, right, on, names, .. } = p {
        assert forall|here: Scope, k: int|
            within(here, at) && any(here.row) && 0 <= k
                < on.len() implies #[trigger] crate::told::gives(
            w,
            on[k].0,
            here,
            x(here.row)[k],
        ) by {
            assert(on[k].0 == means_as::Term::Field(m[k], None));
            lemma_field_here(w, m[k], here);
        }
        assert forall|here: Scope, k: int|
            within(here, at) && any(here.row) && 0 <= k
                < on.len() implies #[trigger] crate::told::gives(
            w,
            on[k].1,
            here,
            y(here.row)[k],
        ) by {
            assert(on[k].1 == means_as::Term::Field(n[k], None));
            lemma_field_here(w, n[k], here);
        }
        lemma_join_tables(w, p, at, MissingKey::Same, x, y, any, any);
        if let (Ok(ls), Ok(rs)) = (table(w, *left, at.part(0)), table(w, *right, at.part(1))) {
            lemma_rows_beside(q, t, u, pairs, looks_up, kind, names, gone, ls, rs);
        }
    }
}

// ------------------------------------------------------------------ the maps
/// Whether each row says what the one in its place does.
pub(in crate::kql) open spec fn each_alike(rows: Seq<Record>, want: Seq<Record>) -> bool {
    &&& rows.len() == want.len()
    &&& forall|i: int| 0 <= i < rows.len() ==> alike(#[trigger] rows[i], want[i])
}

/// Each row without some columns.
pub(in crate::kql) open spec fn all_without(rows: Seq<Record>, gone: Seq<Text>) -> Seq<Record> {
    rows.map_values(|row: Record| without(row, gone))
}

/// A `map` without some columns gives the rows without them.
pub(in crate::kql) proof fn lemma_drop_here(w: World, p: means_as::Plan, at: Scope, gone: Seq<Text>)
    requires
        p matches means_as::Plan::Map { set, keep, drop, .. } && set.len() == 0 && keep is None
            && drop == (means_as::Naming { names: gone, like: Seq::empty() }),
    ensures
        match table(w, *p->Map_input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Tuples, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && bare_rows(out) == all_without(
                bare_rows(rows),
                gone,
            ),
        },
{
    let none = |row: Record| Seq::<Value>::empty();
    let good = |row: Record| true;
    lemma_map_on(w, p, at, none, good);
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let out = table(w, p, at)->Ok_0;
            let want = all_without(bare_rows(rows), gone);
            assert forall|i: int| 0 <= i < want.len() implies #[trigger] bare_rows(out)[i]
                == want[i] by {
                let row = rows[i].row;
                lemma_staying_dropped(row, drop);
                let put = Seq::new(set.len(), |k: int| (set[k].0, none(row)[k]));
                assert(put =~= Seq::empty());
                assert(over(staying(row, None, drop), put) == staying(row, None, drop));
                assert(out[i].row == set_on(row, set, keep, drop, none(row)));
            }
            assert(bare_rows(out) =~= want);
        }
    }
}

/// A row without no column is itself.
proof fn lemma_without_none(row: Record)
    ensures
        without(row, Seq::empty()) == row,
{
    let none = Seq::<Text>::empty();
    let stays = |c: (Text, Value)| !none.contains(c.0);
    assert forall|i: int| 0 <= i < row.len() implies stays(#[trigger] row[i]) by {}
    lemma_all_stay(row, stays);
    let gone = |c: Text| none.contains(c);
    assert((|c: (Text, Value)| !gone(c.0)) =~= stays);
}

/// A filter that every one passes leaves them all.
proof fn lemma_all_stay(row: Record, stays: spec_fn((Text, Value)) -> bool)
    requires
        forall|i: int| 0 <= i < row.len() ==> stays(#[trigger] row[i]),
    ensures
        row.filter(stays) == row,
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        assert forall|i: int| 0 <= i < row.drop_last().len() implies stays(
            #[trigger] row.drop_last()[i],
        ) by {
            assert(row.drop_last()[i] == row[i]);
        }
        lemma_all_stay(row.drop_last(), stays);
        assert(stays(row[row.len() - 1]));
        assert(row.drop_last().push(row.last()) =~= row);
    }
}

// ------------------------------------------------------------------ the meaning
/// With each text there, rows that say what the meaning's do are allowed, and fit.
proof fn lemma_allowed(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    ls: Seq<Record>,
    rs: Seq<Record>,
    made: Seq<Record>,
    rows: Seq<Record>,
)
    requires
        !keeps_one(kind),
        covers_beside(q, t, u, Some(pairs)),
        (t.may)(Ok::<Seq<Record>, Stop>(ls)),
        (u.may)(Ok::<Seq<Record>, Stop>(rs)),
        join_gives(t, u, pairs, looks_up, kind, ls, rs, made),
        each_alike(rows, made),
    ensures
        ({
            let v = abreast(q, t, u, pairs, looks_up, kind);
            let out = set_in(texts_among(q.names, v.columns, v.columns.len()), rows);
            (v.may)(Ok::<Seq<Record>, Stop>(out)) && all_fit(q, v, out)
        }),
{
    let v = abreast(q, t, u, pairs, looks_up, kind);
    let texts = texts_among(q.names, v.columns, v.columns.len());
    let out = set_in(texts, rows);
    super::paired::lemma_columns_plain(q, t, u, pairs, looks_up, kind);
    assert(plain_names(v.columns)) by {
        assert forall|m: int| 0 <= m < v.columns.len() implies crate::esql::value::doubled(
            (#[trigger] v.columns[m]).0,
        ) == v.columns[m].0 by {
            assert(super::beside::plain_name(v.columns[m].0));
        }
    }
    assert forall|i: int| 0 <= i < out.len() implies fits_row(q, v, #[trigger] out[i])
        && super::meaning::tables::joined::is_join_row(q.names, v.columns, made[i], out[i]) by {
        assert(alike(rows[i], made[i]));
        assert(out[i] == as_kql_has(texts, rows[i]));
        lemma_texts_alike(q.names, v.columns, rows[i], made[i]);
        lemma_texts_fit(q, v, rows[i]);
    }
    assert(are_join_rows(q.names, v.columns, made, out));
    let (a, b) = (Ok::<Seq<Record>, Stop>(ls), Ok::<Seq<Record>, Stop>(rs));
    let f = Ok::<Seq<Record>, Stop>(out);
    lemma_join_of(q.names, t, u, pairs, looks_up, kind, ls, rs, made, out);
    lemma_any_order(q, t, u, pairs, looks_up, kind, a, b, f);
}

/// Rows that say what those of the meaning do are ones of the `join`.
proof fn lemma_join_of(
    names: vstd::set::Set<Text>,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    ls: Seq<Record>,
    rs: Seq<Record>,
    made: Seq<Record>,
    out: Seq<Record>,
)
    requires
        !keeps_one(kind),
        (t.may)(Ok::<Seq<Record>, Stop>(ls)),
        (u.may)(Ok::<Seq<Record>, Stop>(rs)),
        join_gives(t, u, pairs, looks_up, kind, ls, rs, made),
        are_join_rows(names, join_columns(t, u, pairs, looks_up, kind), made, out),
    ensures
        are_joined(names, t, u, pairs, looks_up, kind, ls, rs, out),
{
}

/// Rows in the order they come are ones in some order.
proof fn lemma_any_order(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    a: Fate<Seq<Record>>,
    b: Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
)
    requires
        join_of(q.names, t, u, pairs, looks_up, kind, a, b, f),
    ensures
        (abreast(q, t, u, pairs, looks_up, kind).may)(f),
{
    let may = join_rows(q.names, t, u, pairs, looks_up, kind);
    assert(may(f));
    match f {
        Err(_) => {
            assert(reorders(may, f, Seq::empty(), f));
        },
        Ok(out) => {
            let order = Seq::new(out.len(), |i: int| i);
            assert(in_order_of(out, order) =~= out);
            assert(reorders(may, f, order, f));
        },
    }
}

// ------------------------------------------------------------------ the plans
/// Whether the module can read new names.
pub(in crate::kql) open spec fn names_read(names: Seq<(String, String)>) -> bool {
    opentide_semantics::form::names_by_name(by_name(names)) is Some
}

/// The new names as the module reads them.
pub(in crate::kql) open spec fn names_map(names: Seq<(String, String)>) -> Map<Text, Text> {
    opentide_semantics::form::names_by_name(by_name(names))->0
}

/// Whether a plan is the `join` of two others with the columns of both.
pub(in crate::kql) open spec fn is_joined(
    j: formal::Json,
    kind: Kind,
    left: formal::Json,
    right: formal::Json,
    keys: Seq<(Term, Term)>,
    names: Seq<(String, String)>,
) -> bool {
    let of = seq![
        ("kind"@, word_beside(kind).formal()),
        ("left"@, left),
        ("right"@, right),
        ("on"@, each_equal(keys)),
    ] + seq![("missing_key"@, MissingKey::Same.formal())];
    is_node(
        j,
        "join"@,
        if names.len() == 0 {
            of
        } else {
            of + seq![("names"@, by_name(names))]
        },
    )
}

/// Whether a plan is another without some columns.
pub(in crate::kql) open spec fn is_without(
    j: formal::Json,
    of: formal::Json,
    gone: Seq<String>,
) -> bool {
    if gone.len() == 0 {
        j == of
    } else {
        is_node(
            j,
            "map"@,
            seq![("input"@, of), ("set"@, each_pair(Seq::empty())), ("drop"@, each(gone))],
        )
    }
}

/// Whether a plan is one row of another for each key of the left side.
pub(in crate::kql) open spec fn is_one_of_each(
    j: formal::Json,
    of: formal::Json,
    per: Seq<Term>,
) -> bool {
    exists|n: formal::Json| #[trigger]
        is_one(n) && is_node(
            j,
            "keep"@,
            seq![("input"@, of), ("n"@, n), ("per"@, each(per))] + seq![
                ("missing_key"@, MissingKey::Same.formal()),
            ] + seq![("order"@, formal::Json::List(Seq::empty()))],
        )
}

/// Whether a limit is one, whoever says it.
pub(in crate::kql) open spec fn is_one(n: formal::Json) -> bool {
    n == 1u32.formal() || n == by_whom(1u32.formal(), crate::form::From::Default)
}

/// Whether the keys are the columns of these pairs.
pub(in crate::kql) open spec fn lefts_say(per: Seq<Term>, pairs: Seq<(Text, Text)>) -> bool {
    &&& per.len() == pairs.len()
    &&& forall|k: int|
        0 <= k < per.len() ==> super::distinct::is_field(#[trigger] per[k], pairs[k].0)
}

/// The left one of each two keys.
pub(in crate::kql) open spec fn firsts_of(keys: Seq<(Term, Term)>) -> Seq<Term> {
    keys.map_values(|k: (Term, Term)| k.0)
}

/// Whether a plan is that of the two sides, but for the texts.
pub(in crate::kql) open spec fn is_side_by_side(
    c: formal::Json,
    kind: Kind,
    left: formal::Json,
    right: formal::Json,
    keys: Seq<(Term, Term)>,
    names: Seq<(String, String)>,
    gone: Seq<String>,
) -> bool {
    exists|a: formal::Json, b: formal::Json|
        {
            &&& if kind is InnerUnique {
                is_one_of_each(a, left, firsts_of(keys))
            } else {
                a == left
            }
            &&& #[trigger] is_joined(b, kind, a, right, keys, names)
            &&& is_without(c, b, gone)
        }
}

/// Whether a plan is the whole of it.
pub(in crate::kql) open spec fn is_abreast(
    writes: std::collections::BTreeSet<String>,
    r: formal::Json,
    kind: Kind,
    left: formal::Json,
    right: formal::Json,
    keys: Seq<(Term, Term)>,
    names: Seq<(String, String)>,
    gone: Seq<String>,
    columns: Seq<(Text, Type)>,
) -> bool {
    exists|c: formal::Json| #[trigger]
        is_side_by_side(c, kind, left, right, keys, names, gone) && puts_texts(
            writes,
            c,
            columns,
            r,
        )
}

/// What the `join` is read as.
proof fn lemma_joined_read(
    j: formal::Json,
    kind: Kind,
    left: formal::Json,
    right: formal::Json,
    keys: Seq<(Term, Term)>,
    names: Seq<(String, String)>,
    p: means_as::Plan,
)
    requires
        is_joined(j, kind, left, right, keys, names),
        says_plan(j, p),
    ensures
        p matches means_as::Plan::Join {
            kind: word,
            left: l,
            right: r,
            on,
            missing,
            list,
            condition,
            names: map,
            clash,
        } && {
            &&& word == word_beside(kind)
            &&& says_plan(left, *l)
            &&& says_plan(right, *r)
            &&& on.len() == keys.len()
            &&& forall|k: int|
                0 <= k < on.len() ==> says_term(keys[k].0.formal(), (#[trigger] on[k]).0)
                    && says_term(keys[k].1.formal(), on[k].1)
            &&& missing == Some(means_as::Choice::Set(MissingKey::Same))
            &&& list == means_as::Choice::Set(ListKey::Whole)
            &&& condition is None
            &&& if names.len() == 0 {
                map == Map::<Text, Text>::empty()
            } else {
                names_read(names) && map == names_map(names)
            }
            &&& clash == means_as::Choice::Set(Clash::Left)
        },
{
    letters!["node" "kind" "left" "right" "on" "missing_key" "list_key" "where" "names" "clash" "join"];
    let first = seq![
        ("kind"@, word_beside(kind).formal()),
        ("left"@, left),
        ("right"@, right),
        ("on"@, each_equal(keys)),
    ] + seq![("missing_key"@, MissingKey::Same.formal())];
    let of = if names.len() == 0 {
        first
    } else {
        first + seq![("names"@, by_name(names))]
    };
    let all = seq![("node"@, formal::Json::Str("join"@))] + of;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_there(all, 5);
    if names.len() > 0 {
        lemma_there(all, 6);
    }
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "kind"@) == member(all, "kind"@));
    assert(get(j, "left"@) == member(all, "left"@));
    assert(get(j, "right"@) == member(all, "right"@));
    assert(get(j, "on"@) == member(all, "on"@));
    assert(get(j, "missing_key"@) == member(all, "missing_key"@));
    assert(get(j, "list_key"@) == member(all, "list_key"@));
    assert(get(j, "where"@) == member(all, "where"@));
    assert(get(j, "names"@) == member(all, "names"@));
    assert(get(j, "clash"@) == member(all, "clash"@));
    lemma_join_says(j, p);
    word_beside(kind).lemma_reads();
    let missing = p->Join_missing;
    lemma_set::<MissingKey>(MissingKey::Same, missing->0);
    let on = p->Join_on;
    let written = each_equal(keys)->List_0;
    assert forall|k: int| 0 <= k < on.len() implies says_term(
        keys[k].0.formal(),
        (#[trigger] on[k]).0,
    ) && says_term(keys[k].1.formal(), on[k].1) by {
        assert(written[k] == equal(keys[k]));
        assert(equal(keys[k])->List_0 =~= seq![keys[k].0.formal(), keys[k].1.formal()]);
    }
}

/// What the `keep` is read as.
proof fn lemma_one_read(j: formal::Json, of: formal::Json, per: Seq<Term>, p: means_as::Plan)
    requires
        is_one_of_each(j, of, per),
        says_plan(j, p),
    ensures
        p matches means_as::Plan::Keep { input, n, per: by, order, ties, past } && {
            &&& says_plan(of, *input)
            &&& n == means_as::Choice::Set(1nat)
            &&& order == means_as::Choice::Set(Seq::<means_as::OrderKey>::empty())
            &&& ties == means_as::Choice::Set(KeepTies::Pick)
            &&& past == means_as::Choice::Set(PastKeep::Cut)
            &&& by.missing == Some(means_as::Choice::Set(MissingKey::Same))
            &&& by.list == means_as::Choice::Set(ListKey::Whole)
            &&& by.terms.len() == per.len()
            &&& forall|k: int|
                0 <= k < per.len() ==> says_term(per[k].formal(), #[trigger] by.terms[k])
        },
{
    letters!["node" "input" "n" "per" "missing_key" "order" "list_key" "ties" "past" "keep"];
    let n = choose|n: formal::Json| #[trigger]
        is_one(n) && is_node(
            j,
            "keep"@,
            seq![("input"@, of), ("n"@, n), ("per"@, each(per))] + seq![
                ("missing_key"@, MissingKey::Same.formal()),
            ] + seq![("order"@, formal::Json::List(Seq::empty()))],
        );
    let members = seq![("input"@, of), ("n"@, n), ("per"@, each(per))] + seq![
        ("missing_key"@, MissingKey::Same.formal()),
    ] + seq![("order"@, formal::Json::List(Seq::empty()))];
    let all = seq![("node"@, formal::Json::Str("keep"@))] + members;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_there(all, 5);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "n"@) == member(all, "n"@));
    assert(get(j, "per"@) == member(all, "per"@));
    assert(get(j, "missing_key"@) == member(all, "missing_key"@));
    assert(get(j, "order"@) == member(all, "order"@));
    assert(get(j, "list_key"@) == member(all, "list_key"@));
    assert(get(j, "ties"@) == member(all, "ties"@));
    assert(get(j, "past"@) == member(all, "past"@));
    lemma_keep_says(j, p);
    if let means_as::Plan::Keep { n: count, per: by, order, .. } = p {
        lemma_count(1, count);
        lemma_set::<MissingKey>(MissingKey::Same, by.missing->0);
        lemma_no_order(order);
        let written = each(per)->List_0;
        assert forall|k: int| 0 <= k < per.len() implies says_term(
            per[k].formal(),
            #[trigger] by.terms[k],
        ) by {
            assert(written[k] == per[k].formal());
        }
    }
}

/// An order without a key is read as none.
proof fn lemma_no_order(o: means_as::Choice<Seq<means_as::OrderKey>>)
    requires
        crate::made::nodes::says_order(formal::Json::List(Seq::empty()), o),
    ensures
        o == means_as::Choice::Set(Seq::<means_as::OrderKey>::empty()),
{
    reveal(crate::made::nodes::says_order);
    reveal(opentide_semantics::form::order);
    assert(o->Set_0 =~= Seq::empty());
}

// ------------------------------------------------------------------ one place
/// Whether a plan gives one left row for each key, or for other kinds all of them.
spec fn gives_lefts(
    q: Asked,
    t: Tabled,
    pairs: Seq<(Text, Text)>,
    kind: Kind,
    f: Fate<Tuples>,
) -> bool {
    match f {
        Err(stop) => (t.may)(Err::<Seq<Record>, Stop>(stop)),
        Ok(rows) => sound_rows(q, t, rows) && exists|ls: Seq<Record>| #[trigger]
            (t.may)(Ok::<Seq<Record>, Stop>(ls)) && if kind is InnerUnique {
                one_of_each(t, pairs, ls, bare_rows(rows))
            } else {
                bare_rows(rows) == ls
            },
    }
}

/// Rows that a table may have are sound.
proof fn lemma_sound(q: Asked, t: Tabled, rows: Tuples)
    requires
        all_declared(t),
        (t.may)(Ok::<Seq<Record>, Stop>(bare_rows(rows))),
        all_fit(q, t, bare_rows(rows)),
    ensures
        sound_rows(q, t, rows),
{
    assert forall|i: int| 0 <= i < rows.len() implies super::beside::declared(
        t.columns,
        (#[trigger] rows[i]).row,
    ) by {
        assert(bare_rows(rows)[i] == rows[i].row);
    }
}

/// One of each of sound rows are sound.
proof fn lemma_some_sound(q: Asked, t: Tabled, pairs: Seq<(Text, Text)>, rows: Tuples, some: Tuples)
    requires
        sound_rows(q, t, rows),
        one_of_each(t, pairs, bare_rows(rows), bare_rows(some)),
    ensures
        sound_rows(q, t, some),
{
    assert forall|i: int| 0 <= i < some.len() implies fits_row(q, t, #[trigger] bare_rows(some)[i])
        && super::beside::declared(t.columns, some[i].row) by {
        assert(bare_rows(rows).contains(bare_rows(some)[i]));
        let j = choose|j: int| 0 <= j < rows.len() && bare_rows(rows)[j] == bare_rows(some)[i];
        assert(rows[j].row == some[i].row);
    }
    assert forall|i: int| 0 <= i < some.len() implies super::beside::declared(
        t.columns,
        (#[trigger] some[i]).row,
    ) by {
        assert(fits_row(q, t, bare_rows(some)[i]));
    }
}

/// Whether some rows are those of the meaning but for its texts and the columns that go.
spec fn made_of(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    gone: Seq<Text>,
    rows: Seq<Record>,
) -> bool {
    exists|ls: Seq<Record>, rs: Seq<Record>, made: Seq<Record>|
        {
            &&& (t.may)(Ok::<Seq<Record>, Stop>(ls))
            &&& (u.may)(Ok::<Seq<Record>, Stop>(rs))
            &&& #[trigger] join_gives(t, u, pairs, looks_up, kind, ls, rs, made)
            &&& #[trigger] each_alike(all_without(rows, gone), made)
        }
}

/// What the plan below the texts gives: the rows of the meaning but for its texts.
spec fn gives_made(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    gone: Seq<Text>,
    f: Fate<Seq<Record>>,
) -> bool {
    match f {
        Err(stop) => {
            ||| (t.may)(Err::<Seq<Record>, Stop>(stop)) && exists|b: Fate<Seq<Record>>| #[trigger]
                (u.may)(b)
            ||| (u.may)(Err::<Seq<Record>, Stop>(stop)) && exists|ls: Seq<Record>| #[trigger]
                (t.may)(Ok::<Seq<Record>, Stop>(ls))
        },
        Ok(rows) => made_of(t, u, pairs, looks_up, kind, gone, rows),
    }
}

/// The `join` and what is under it.
proof fn lemma_made_here(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    gone: Seq<Text>,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        t.beside is None,
        u.beside is None,
        !keeps_one(kind),
        covers_beside(q, t, u, Some(pairs)),
        looks_up ==> !(kind is RightOuter) && !(kind is FullOuter),
        p matches means_as::Plan::Join {
            kind: word,
            left,
            right,
            on,
            missing,
            list,
            condition,
            names,
            clash,
        } && {
            &&& word == word_beside(kind)
            &&& names_beside(t, u, pairs, looks_up, names, gone)
            &&& on.len() == pairs.len()
            &&& forall|k: int|
                0 <= k < on.len() ==> (#[trigger] on[k]).0 == means_as::Term::Field(
                    pairs[k].0,
                    None,
                ) && on[k].1 == means_as::Term::Field(pairs[k].1, None)
            &&& missing == Some(means_as::Choice::Set(MissingKey::Same))
            &&& list == means_as::Choice::Set(ListKey::Whole)
            &&& condition is None
            &&& clash == means_as::Choice::Set(Clash::Left)
            &&& gives_lefts(q, t, pairs, kind, table(w, *left, at.part(0)))
            &&& gives_so(q, u, w, *right, at.part(1))
        },
    ensures
        gives_made(t, u, pairs, looks_up, kind, gone, fate_of(table(w, p, at))),
{
    if let means_as::Plan::Join { left, right, .. } = p {
        let (a, b) = (table(w, *left, at.part(0)), table(w, *right, at.part(1)));
        if let Ok(rs) = b {
            lemma_sound(q, u, rs);
        }
        lemma_beside_here(q, t, u, pairs, looks_up, kind, gone, w, p, at);
        if let Ok(lefts) = a {
            let ls = choose|ls: Seq<Record>| #[trigger]
                (t.may)(Ok::<Seq<Record>, Stop>(ls)) && if kind is InnerUnique {
                    one_of_each(t, pairs, ls, bare_rows(lefts))
                } else {
                    bare_rows(lefts) == ls
                };
            assert((t.may)(Ok::<Seq<Record>, Stop>(ls)));
            if let Ok(rs) = b {
                let out = table(w, p, at)->Ok_0;
                let (x, y) = (bare_rows(lefts), bare_rows(rs));
                let made = rows_beside(t, u, pairs, looks_up, kind, x, y);
                let less = all_without(bare_rows(out), gone);
                assert forall|i: int| 0 <= i < less.len() implies alike(
                    #[trigger] less[i],
                    made[i],
                ) by {
                    assert(alike(without(out[i].row, gone), made[i]));
                }
                assert(each_alike(less, made));
                lemma_gives_beside(t, u, pairs, looks_up, kind, ls, x, y);
                lemma_is_made(t, u, pairs, looks_up, kind, gone, ls, y, made, bare_rows(out));
            }
        } else {
            assert((u.may)(fate_of(b)));
        }
    }
}

/// The rows of the kept left ones and the right ones are what the kind gives of them all.
proof fn lemma_gives_beside(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    ls: Seq<Record>,
    some: Seq<Record>,
    rs: Seq<Record>,
)
    requires
        !keeps_one(kind),
        if kind is InnerUnique {
            one_of_each(t, pairs, ls, some)
        } else {
            some == ls
        },
    ensures
        join_gives(
            t,
            u,
            pairs,
            looks_up,
            kind,
            ls,
            rs,
            rows_beside(t, u, pairs, looks_up, kind, some, rs),
        ),
{
}

/// What makes rows ones that the plan below the texts may give.
proof fn lemma_is_made(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    gone: Seq<Text>,
    ls: Seq<Record>,
    rs: Seq<Record>,
    made: Seq<Record>,
    rows: Seq<Record>,
)
    requires
        (t.may)(Ok::<Seq<Record>, Stop>(ls)),
        (u.may)(Ok::<Seq<Record>, Stop>(rs)),
        join_gives(t, u, pairs, looks_up, kind, ls, rs, made),
        each_alike(all_without(rows, gone), made),
    ensures
        made_of(t, u, pairs, looks_up, kind, gone, rows),
{
}

// ------------------------------------------------------------------ the whole
/// Rows with the texts set are allowed where the rows without them say what the meaning's do.
proof fn lemma_made_allowed(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    gone: Seq<Text>,
    f: Fate<Seq<Record>>,
)
    requires
        !keeps_one(kind),
        covers_beside(q, t, u, Some(pairs)),
        gives_made(t, u, pairs, looks_up, kind, gone, f),
    ensures
        ({
            let v = abreast(q, t, u, pairs, looks_up, kind);
            match f {
                Err(stop) => (v.may)(Err::<Seq<Record>, Stop>(stop)),
                Ok(rows) => {
                    let out = set_in(
                        texts_among(q.names, v.columns, v.columns.len()),
                        all_without(rows, gone),
                    );
                    (v.may)(Ok::<Seq<Record>, Stop>(out)) && all_fit(q, v, out)
                },
            }
        }),
{
    match f {
        Err(stop) => {
            let stopped = Err::<Seq<Record>, Stop>(stop);
            if (t.may)(stopped) && exists|b: Fate<Seq<Record>>| #[trigger] (u.may)(b) {
                let b = choose|b: Fate<Seq<Record>>| #[trigger] (u.may)(b);
                assert(join_of(q.names, t, u, pairs, looks_up, kind, stopped, b, f));
                lemma_any_order(q, t, u, pairs, looks_up, kind, stopped, b, f);
            } else {
                let ls = choose|ls: Seq<Record>| #[trigger] (t.may)(Ok::<Seq<Record>, Stop>(ls));
                let a = Ok::<Seq<Record>, Stop>(ls);
                assert(join_of(q.names, t, u, pairs, looks_up, kind, a, stopped, f));
                lemma_any_order(q, t, u, pairs, looks_up, kind, a, stopped, f);
            }
        },
        Ok(rows) => {
            let less = all_without(rows, gone);
            let (ls, rs, made) = choose|ls: Seq<Record>, rs: Seq<Record>, made: Seq<Record>|
                {
                    &&& (t.may)(Ok::<Seq<Record>, Stop>(ls))
                    &&& (u.may)(Ok::<Seq<Record>, Stop>(rs))
                    &&& #[trigger] join_gives(t, u, pairs, looks_up, kind, ls, rs, made)
                    &&& #[trigger] each_alike(less, made)
                };
            lemma_allowed(q, t, u, pairs, looks_up, kind, ls, rs, made, less);
        },
    }
}

/// The plan without the texts, wherever it stands.
proof fn lemma_under_texts(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    keys: Seq<(Term, Term)>,
    per: Seq<Term>,
    names: Seq<(String, String)>,
    gone: Seq<String>,
    left: formal::Json,
    right: formal::Json,
    a: formal::Json,
    b: formal::Json,
    c: formal::Json,
    named: Seq<(Text, formal::Json)>,
    w: World,
    p: means_as::Plan,
    at: Scope,
) -> (f: Fate<Seq<Record>>)
    requires
        t.beside is None,
        u.beside is None,
        !keeps_one(kind),
        covers_beside(q, t, u, Some(pairs)),
        looks_up ==> !(kind is RightOuter) && !(kind is FullOuter),
        keys_say(keys, pairs, false),
        kind is InnerUnique ==> lefts_say(per, pairs),
        names.len() == 0 || names_read(names) ==> names_beside(
            t,
            u,
            pairs,
            looks_up,
            if names.len() == 0 {
                Map::empty()
            } else {
                names_map(names)
            },
            gone.map_values(|n: String| n@),
        ),
        gives(left, named, q, t),
        gives(right, named, q, u),
        if kind is InnerUnique {
            is_one_of_each(a, left, per)
        } else {
            a == left
        },
        is_joined(b, kind, a, right, keys, names),
        is_without(c, b, gone),
        says_plan(c, p),
        runs(q, w, named),
        bare(at),
    ensures
        gives_made(t, u, pairs, looks_up, kind, gone.map_values(|n: String| n@), f),
        fate_of(table(w, p, at)) == match f {
            Err(stop) => Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => Ok(all_without(rows, gone.map_values(|n: String| n@))),
        },
{
    let out = gone.map_values(|n: String| n@);
    if gone.len() == 0 {
        lemma_join_under(
            q,
            t,
            u,
            pairs,
            looks_up,
            kind,
            keys,
            per,
            names,
            out,
            left,
            right,
            a,
            b,
            named,
            w,
            p,
            at,
        );
        let f = fate_of(table(w, p, at));
        if let Ok(rows) = f {
            assert(out =~= Seq::empty());
            let less = all_without(rows, out);
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] less[i] == rows[i] by {
                lemma_without_none(rows[i]);
            }
            assert(less =~= rows);
        }
        f
    } else {
        lemma_drops(c, b, gone, p);
        let input = *p->Map_input;
        assert(p->Map_set.len() == 0);
        lemma_join_under(
            q,
            t,
            u,
            pairs,
            looks_up,
            kind,
            keys,
            per,
            names,
            out,
            left,
            right,
            a,
            b,
            named,
            w,
            input,
            at.part(0),
        );
        lemma_drop_here(w, p, at, out);
        fate_of(table(w, input, at.part(0)))
    }
}

/// The `join` with the plans under it, wherever it stands.
proof fn lemma_join_under(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    keys: Seq<(Term, Term)>,
    per: Seq<Term>,
    names: Seq<(String, String)>,
    gone: Seq<Text>,
    left: formal::Json,
    right: formal::Json,
    a: formal::Json,
    b: formal::Json,
    named: Seq<(Text, formal::Json)>,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        t.beside is None,
        u.beside is None,
        !keeps_one(kind),
        covers_beside(q, t, u, Some(pairs)),
        looks_up ==> !(kind is RightOuter) && !(kind is FullOuter),
        keys_say(keys, pairs, false),
        kind is InnerUnique ==> lefts_say(per, pairs),
        names.len() == 0 || names_read(names) ==> names_beside(
            t,
            u,
            pairs,
            looks_up,
            if names.len() == 0 {
                Map::empty()
            } else {
                names_map(names)
            },
            gone,
        ),
        gives(left, named, q, t),
        gives(right, named, q, u),
        if kind is InnerUnique {
            is_one_of_each(a, left, per)
        } else {
            a == left
        },
        is_joined(b, kind, a, right, keys, names),
        says_plan(b, p),
        runs(q, w, named),
        bare(at),
    ensures
        gives_made(t, u, pairs, looks_up, kind, gone, fate_of(table(w, p, at))),
{
    lemma_joined_read(b, kind, a, right, keys, names, p);
    if let means_as::Plan::Join { left: first, right: second, on, .. } = p {
        assert(bare(at.part(0)) && bare(at.part(1)) && bare(at.part(0).part(0)));
        super::staged::lemma_gives(right, named, q, u, w, *second, at.part(1));
        if kind is InnerUnique {
            lemma_one_read(a, left, per, *first);
            let input = *(*first)->Keep_input;
            super::staged::lemma_gives(left, named, q, t, w, input, at.part(0).part(0));
            lemma_one_kept_here(q, t, u, pairs, w, *first, at.part(0));
            if let Ok(rows) = table(w, input, at.part(0).part(0)) {
                lemma_sound(q, t, rows);
                lemma_some_sound(q, t, pairs, rows, table(w, *first, at.part(0))->Ok_0);
                assert((t.may)(Ok::<Seq<Record>, Stop>(bare_rows(rows))));
            }
        } else {
            super::staged::lemma_gives(left, named, q, t, w, *first, at.part(0));
            if let Ok(rows) = table(w, *first, at.part(0)) {
                lemma_sound(q, t, rows);
                assert((t.may)(Ok::<Seq<Record>, Stop>(bare_rows(rows))));
            }
        }
        lemma_made_here(q, t, u, pairs, looks_up, kind, gone, w, p, at);
    }
}

/// Without a text to set, rows stay as they are.
proof fn lemma_no_texts(rows: Seq<Record>, kept: Seq<super::meaning::tables::Kept>)
    requires
        kept.len() == 0,
    ensures
        set_in(kept, rows) == rows,
{
    assert(set_in(kept, rows) =~= rows) by {
        assert forall|i: int| 0 <= i < rows.len() implies as_kql_has(kept, #[trigger] rows[i])
            == rows[i] by {
            assert(set_of(kept, rows[i]) =~= Seq::empty());
            assert(as_kql_has(kept, rows[i]) == over(rows[i], set_of(kept, rows[i])));
        }
    }
}

/// The whole plan gives what the meaning allows.
pub(in crate::kql) proof fn lemma_abreast(
    q: Asked,
    writes: std::collections::BTreeSet<String>,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    keys: Seq<(Term, Term)>,
    names: Seq<(String, String)>,
    gone: Seq<String>,
    left: formal::Json,
    right: formal::Json,
    r: formal::Json,
    named: Seq<(Text, formal::Json)>,
)
    requires
        t.beside is None,
        u.beside is None,
        !keeps_one(kind),
        covers_beside(q, t, u, Some(pairs)),
        q.names == names_of_query(writes),
        looks_up ==> !(kind is RightOuter) && !(kind is FullOuter),
        keys_say(keys, pairs, false),
        names.len() == 0 || names_read(names) ==> names_beside(
            t,
            u,
            pairs,
            looks_up,
            if names.len() == 0 {
                Map::empty()
            } else {
                names_map(names)
            },
            gone.map_values(|n: String| n@),
        ),
        gives(left, named, q, t),
        gives(right, named, q, u),
        is_abreast(
            writes,
            r,
            kind,
            left,
            right,
            keys,
            names,
            gone,
            join_columns(t, u, pairs, looks_up, kind),
        ),
    ensures
        gives(r, named, q, abreast(q, t, u, pairs, looks_up, kind)),
{
    let v = abreast(q, t, u, pairs, looks_up, kind);
    let out = gone.map_values(|n: String| n@);
    let kept = texts_among(q.names, v.columns, v.columns.len());
    let per = firsts_of(keys);
    let c = choose|c: formal::Json| #[trigger]
        is_side_by_side(c, kind, left, right, keys, names, gone) && puts_texts(
            writes,
            c,
            v.columns,
            r,
        );
    let (a, b) = choose|a: formal::Json, b: formal::Json|
        {
            &&& if kind is InnerUnique {
                is_one_of_each(a, left, per)
            } else {
                a == left
            }
            &&& #[trigger] is_joined(b, kind, a, right, keys, names)
            &&& is_without(c, b, gone)
        };
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && stood(v, at) implies #[trigger] gives_so(
        q,
        v,
        w,
        p,
        at,
    ) by {
        if kept.len() == 0 {
            let f = lemma_under_texts(
                q,
                t,
                u,
                pairs,
                looks_up,
                kind,
                keys,
                per,
                names,
                gone,
                left,
                right,
                a,
                b,
                c,
                named,
                w,
                p,
                at,
            );
            lemma_made_allowed(q, t, u, pairs, looks_up, kind, out, f);
            if let Ok(rows) = f {
                lemma_no_texts(all_without(rows, out), kept);
            }
        } else {
            let set = choose|set: Seq<(String, Term)>| #[trigger]
                sets_kept(set, kept) && is_node(
                    r,
                    "map"@,
                    seq![("input"@, c), ("set"@, each_pair(set))],
                );
            lemma_map_read(r, c, set, p);
            let input = *p->Map_input;
            assert(bare(at.part(0)));
            let f = lemma_under_texts(
                q,
                t,
                u,
                pairs,
                looks_up,
                kind,
                keys,
                per,
                names,
                gone,
                left,
                right,
                a,
                b,
                c,
                named,
                w,
                input,
                at.part(0),
            );
            lemma_made_allowed(q, t, u, pairs, looks_up, kind, out, f);
            lemma_kept_over(w, p, at, set, kept);
        }
    }
    reveal(gives);
}

} // verus!
