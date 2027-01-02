//! `join` and `lookup` with the columns of both sides (#5243): the rows that the plan of the
//! lowering gives are those that the meaning does.
//!
//! Covered are all kinds that give such rows (`inner`, `innerunique`, `leftouter`,
//! `rightouter`, `fullouter`, and `lookup`), of two tables whose columns are all known, each
//! of a plain name, where no row has a column that its table does not declare
//! ([`covers_beside`]): an event with a column `a1` that the catalogue does not list would
//! stand in the place of the `a1` that the `join` makes.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples, Tuple, as_map};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::{paired as laid, renamed};
use opentide_semantics::value::{Record, Text, Value, holds, in_order, key, one, own, value_at};
use opentide_semantics::words::{Clash, JoinKind, MissingKey};
use vstd::prelude::*;

use super::beside::{
    alike, all_plain, cell, declared, either, lacks_both, lemma_beside_row, lemma_renamed_order,
    lemma_was_there, lemma_without, names_beside, plain_name, plain_sides, without,
};
use super::matched::{
    covers_keys, lemma_kept_rows, lemma_key_value, lemma_matches, side_of_pairs, stop_alike,
    values_of,
};
use super::meaning::tables::joined::{
    Kind, are_join_rows, inner_rows, is_join_row, join_columns, join_gives, left_alone, matches,
    one_of_each, paired, right_alone, right_kept, right_named, texts_among,
};
use super::meaning::tables::rows::has_column;
use super::meaning::tables::{as_kql_has, kept_value};
use super::meaning::{Asked, Tabled};
use super::projected::lemma_held;
use super::staged::{all_fit, bare_rows, fits_row};
use super::types::Type;
use super::united::{lemma_set_has, lemma_texts_among, lemma_texts_fit, set_of};
use crate::told::applied::{
    lemma_keys, lemma_over_in_order, lemma_over_map, lemma_staying_dropped,
};
use crate::told::joined::{
    all_pairs, beside_by, has_left, has_pair, is_out, is_pair, lemma_pair_columns, right_without,
    without_pair,
};
use crate::told::kept;
use crate::told::rows::lemma_map_on;

verus! {

// ------------------------------------------------------------------ what is covered
/// Whether no row that a table may have has a column that the table does not declare.
pub(in crate::kql) open spec fn all_declared(t: Tabled) -> bool {
    forall|rows: Seq<Record>, i: int|
        #![trigger (t.may)(Ok::<Seq<Record>, Stop>(rows)), rows[i]]
        (t.may)(Ok::<Seq<Record>, Stop>(rows)) && 0 <= i < rows.len() ==> declared(
            t.columns,
            rows[i],
        )
}

/// Whether the proof covers a `join` of these two with the columns of both.
pub(in crate::kql) open spec fn covers_beside(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Option<Seq<(Text, Text)>>,
) -> bool {
    &&& covers_keys(q, t, u, pairs)
    &&& stop_alike(t, u)
    &&& !t.open && !u.open
    &&& plain_sides(t, u)
    &&& all_declared(t) && all_declared(u)
}

// ------------------------------------------------------------------ one row
/// Whether each row, without the columns that go, says what the one of the meaning in its
/// place does.
pub(in crate::kql) open spec fn rows_alike(
    gone: Seq<Text>,
    rows: Tuples,
    want: Seq<Record>,
) -> bool {
    &&& rows.len() == want.len()
    &&& forall|i: int|
        0 <= i < rows.len() ==> in_order(rows[i].row) && alike(
            without((#[trigger] rows[i]).row, gone),
            want[i],
        )
}

/// One after the other they are so where each is.
proof fn lemma_alike_add(gone: Seq<Text>, a: Tuples, b: Tuples, x: Seq<Record>, y: Seq<Record>)
    requires
        rows_alike(gone, a, x),
        rows_alike(gone, b, y),
    ensures
        rows_alike(gone, a + b, x + y),
{
    let all = a + b;
    assert forall|i: int| 0 <= i < all.len() implies in_order(all[i].row) && alike(
        without((#[trigger] all[i]).row, gone),
        (x + y)[i],
    ) by {
        if i < a.len() {
            assert(all[i] == a[i]);
        } else {
            assert(all[i] == b[i - a.len()]);
        }
    }
}

/// The same of any number of tables.
proof fn lemma_alike_flat(gone: Seq<Text>, of: Seq<Tuples>, want: Seq<Seq<Record>>)
    requires
        of.len() == want.len(),
        forall|i: int| 0 <= i < of.len() ==> rows_alike(gone, #[trigger] of[i], want[i]),
    ensures
        rows_alike(gone, of.flatten(), want.flatten()),
    decreases of.len(),
{
    if of.len() > 0 {
        let (rest, more) = (of.drop_first(), want.drop_first());
        assert forall|i: int| 0 <= i < rest.len() implies rows_alike(
            gone,
            #[trigger] rest[i],
            more[i],
        ) by {
            assert(rest[i] == of[i + 1]);
        }
        lemma_alike_flat(gone, rest, more);
        assert(rows_alike(gone, of[0], want[0]));
        lemma_alike_add(gone, of.first(), rest.flatten(), want.first(), more.flatten());
    }
}

/// Of a row of each side that match, the left one lacks a key just where the right does.
proof fn lemma_lacks(q: Asked, t: Tabled, u: Tabled, pairs: Seq<(Text, Text)>, l: Record, r: Record)
    requires
        covers_keys(q, t, u, Some(pairs)),
        fits_row(q, t, l),
        fits_row(q, u, r),
        plain_sides(t, u),
        matches(t, u, pairs, l, r),
    ensures
        lacks_both(pairs, l, r),
{
    assert forall|k: int|
        0 <= k < pairs.len() && (#[trigger] pairs[k]).0 == pairs[k].1 && one(
            value_at(l, pairs[k].0),
        ) is Missing implies one(value_at(r, pairs[k].0)) is Missing by {
        let c = pairs[k].0;
        assert(super::matched::compares(t.columns, u.columns, pairs[k]));
        assert(super::matched::covers_pair(q, t.columns, pairs[k]));
        lemma_key_value(q, t, l, c);
        lemma_key_value(q, u, r, c);
        super::beside::lemma_found_plain(t.columns, c);
        lemma_held(l, c);
        lemma_held(r, c);
        lemma_keys(l, c);
        lemma_keys(r, c);
        super::united::lemma_one_twice(value_at(l, c));
        super::united::lemma_one_twice(value_at(r, c));
        crate::told::joined::lemma_one_is_key(value_at(l, c));
        crate::told::joined::lemma_one_is_key(value_at(r, c));
        crate::told::joined::lemma_one_is_key(one(value_at(l, c)));
        crate::told::joined::lemma_one_is_key(one(value_at(r, c)));
    }
}

/// A pair of rows is the meaning's row of the two.
proof fn lemma_pair_alike(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    names: Map<Text, Text>,
    gone: Seq<Text>,
    l: Record,
    r: Record,
)
    requires
        covers_beside(q, t, u, Some(pairs)),
        names_beside(t, u, pairs, looks_up, names, gone),
        fits_row(q, t, l),
        fits_row(q, u, r),
        declared(t.columns, l),
        declared(u.columns, r),
        matches(t, u, pairs, l, r),
    ensures
        in_order(laid(l, renamed(r, names), Clash::Left)),
        alike(
            without(laid(l, renamed(r, names), Clash::Left), gone),
            paired(t, u, pairs, looks_up, Some(l), Some(r)),
        ),
{
    let new = renamed(r, names);
    let m = laid(l, new, Clash::Left);
    lemma_lacks(q, t, u, pairs, l, r);
    lemma_renamed_order(t, u, pairs, looks_up, names, gone, r);
    let stays = l.filter(|c: (Text, Value)| !(value_at(l, c.0) is Missing) || !holds(new, c.0));
    lemma_over_in_order(new, stays);
    assert forall|c: Text| #[trigger] cell(m, c) == either(cell(l, c), cell(new, c)) by {
        lemma_pair_columns(l, new, Clash::Left, c);
    }
    lemma_beside_row(t, u, pairs, looks_up, names, gone, l, r, m);
}

/// A right row alone is the meaning's.
proof fn lemma_right_alike(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    names: Map<Text, Text>,
    gone: Seq<Text>,
    r: Record,
)
    requires
        covers_beside(q, t, u, Some(pairs)),
        names_beside(t, u, pairs, false, names, gone),
        fits_row(q, u, r),
        declared(u.columns, r),
    ensures
        in_order(renamed(r, names)),
        alike(without(renamed(r, names), gone), paired(t, u, pairs, false, None, Some(r))),
{
    let m = renamed(r, names);
    let none = Record::empty();
    lemma_renamed_order(t, u, pairs, false, names, gone, r);
    assert forall|c: Text| #[trigger] cell(m, c) == either(cell(none, c), cell(m, c)) by {
        lemma_keys(none, c);
        lemma_keys(m, c);
    }
    assert forall|c: Text| #[trigger] holds(none, c) implies false by {
        lemma_keys(none, c);
    }
    lemma_beside_row(t, u, pairs, false, names, gone, none, r, m);
}

/// A left row alone is itself: none of the columns that go is one of its own.
proof fn lemma_left_alike(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    names: Map<Text, Text>,
    gone: Seq<Text>,
    l: Record,
)
    requires
        covers_beside(q, t, u, Some(pairs)),
        names_beside(t, u, pairs, looks_up, names, gone),
        fits_row(q, t, l),
        declared(t.columns, l),
    ensures
        alike(without(l, gone), paired(t, u, pairs, looks_up, Some(l), None)),
{
    lemma_without(l, gone);
    let out = without(l, gone);
    assert forall|c: Text| !own(c) implies one(#[trigger] value_at(out, c)) == one(value_at(l, c))
        && (c.contains('.') ==> holds(out, c) == holds(l, c)) by {
        assert(cell(out, c) == if gone.contains(c) {
            (false, Value::Missing)
        } else {
            cell(l, c)
        });
        if gone.contains(c) && holds(l, c) {
            super::beside::lemma_goes_from_right(t, u, pairs, looks_up, names, gone, c);
        }
    }
}

// ------------------------------------------------------------------ the rows
/// A row that a filter keeps is one of the rows, and passes.
proof fn lemma_one_kept(rows: Tuples, holds: spec_fn(Record) -> bool, k: int) -> (i: int)
    requires
        0 <= k < kept(rows, holds).len(),
    ensures
        0 <= i < rows.len(),
        rows[i] == kept(rows, holds)[k],
        holds(rows[i].row),
{
    lemma_was_there(rows, |one: Tuple| holds(one.row), k)
}

/// Whether each row is one of its table, with no column that it does not declare.
pub(in crate::kql) open spec fn sound_rows(q: Asked, t: Tabled, rows: Tuples) -> bool {
    &&& all_fit(q, t, bare_rows(rows))
    &&& forall|i: int| 0 <= i < rows.len() ==> declared(t.columns, (#[trigger] rows[i]).row)
}

/// A left row with each right row that matches it.
proof fn lemma_pairs_of_one(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    names: Map<Text, Text>,
    gone: Seq<Text>,
    l: Tuple,
    rs: Tuples,
)
    requires
        covers_beside(q, t, u, Some(pairs)),
        names_beside(t, u, pairs, looks_up, names, gone),
        fits_row(q, t, l.row),
        declared(t.columns, l.row),
        sound_rows(q, u, rs),
    ensures
        ({
            let (x, y) = (
                values_of(side_of_pairs(pairs, false)),
                values_of(side_of_pairs(pairs, true)),
            );
            rows_alike(
                gone,
                kept(rs, |row: Record| is_pair(MissingKey::Same, x(l.row), y(row))).map_values(
                    |r: Tuple|
                        Tuple {
                            row: laid(l.row, renamed(r.row, names), Clash::Left),
                            behind: l.behind.union(r.behind),
                        },
                ),
                bare_rows(rs).filter(|r: Record| matches(t, u, pairs, l.row, r)).map_values(
                    |r: Record| paired(t, u, pairs, looks_up, Some(l.row), Some(r)),
                ),
            )
        }),
{
    let (x, y) = (values_of(side_of_pairs(pairs, false)), values_of(side_of_pairs(pairs, true)));
    let keep = |row: Record| is_pair(MissingKey::Same, x(l.row), y(row));
    let same = |r: Record| matches(t, u, pairs, l.row, r);
    assert forall|j: int| 0 <= j < rs.len() implies keep((#[trigger] rs[j]).row) == same(
        rs[j].row,
    ) by {
        assert(fits_row(q, u, bare_rows(rs)[j]));
        lemma_matches(q, t, u, pairs, l.row, rs[j].row);
    }
    lemma_kept_rows(q, u, rs, keep, same);
    let of = kept(rs, keep);
    let out = of.map_values(
        |r: Tuple|
            Tuple {
                row: laid(l.row, renamed(r.row, names), Clash::Left),
                behind: l.behind.union(r.behind),
            },
    );
    let want = bare_rows(rs).filter(same).map_values(
        |r: Record| paired(t, u, pairs, looks_up, Some(l.row), Some(r)),
    );
    assert(bare_rows(of) == bare_rows(rs).filter(same));
    assert(of.len() == bare_rows(of).len());
    assert forall|k: int| 0 <= k < out.len() implies in_order(out[k].row) && alike(
        without((#[trigger] out[k]).row, gone),
        want[k],
    ) by {
        let j = lemma_one_kept(rs, keep, k);
        let r = rs[j].row;
        assert(bare_rows(of)[k] == r);
        assert(fits_row(q, u, bare_rows(rs)[j]));
        lemma_pair_alike(q, t, u, pairs, looks_up, names, gone, l.row, r);
    }
}

/// All pairs are those of the meaning.
proof fn lemma_pairs_alike(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    names: Map<Text, Text>,
    gone: Seq<Text>,
    ls: Tuples,
    rs: Tuples,
)
    requires
        covers_beside(q, t, u, Some(pairs)),
        names_beside(t, u, pairs, looks_up, names, gone),
        sound_rows(q, t, ls),
        sound_rows(q, u, rs),
    ensures
        rows_alike(
            gone,
            all_pairs(
                MissingKey::Same,
                ls,
                rs,
                values_of(side_of_pairs(pairs, false)),
                values_of(side_of_pairs(pairs, true)),
                names,
                Clash::Left,
            ),
            inner_rows(t, u, pairs, looks_up, bare_rows(ls), bare_rows(rs)),
        ),
{
    let (x, y) = (values_of(side_of_pairs(pairs, false)), values_of(side_of_pairs(pairs, true)));
    let (a, b) = (bare_rows(ls), bare_rows(rs));
    let of = Seq::new(
        ls.len(),
        |i: int|
            kept(rs, |row: Record| is_pair(MissingKey::Same, x(ls[i].row), y(row))).map_values(
                |r: Tuple|
                    Tuple {
                        row: laid(ls[i].row, renamed(r.row, names), Clash::Left),
                        behind: ls[i].behind.union(r.behind),
                    },
            ),
    );
    let want = Seq::new(
        a.len(),
        |i: int|
            b.filter(|r: Record| matches(t, u, pairs, a[i], r)).map_values(
                |r: Record| paired(t, u, pairs, looks_up, Some(a[i]), Some(r)),
            ),
    );
    assert forall|i: int| 0 <= i < of.len() implies rows_alike(gone, #[trigger] of[i], want[i]) by {
        assert(a[i] == ls[i].row);
        assert(fits_row(q, t, a[i]));
        lemma_pairs_of_one(q, t, u, pairs, looks_up, names, gone, ls[i], rs);
    }
    lemma_alike_flat(gone, of, want);
}

/// The left rows with no match are those of the meaning.
proof fn lemma_lefts_alike(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    names: Map<Text, Text>,
    gone: Seq<Text>,
    ls: Tuples,
    rs: Tuples,
)
    requires
        covers_beside(q, t, u, Some(pairs)),
        names_beside(t, u, pairs, looks_up, names, gone),
        sound_rows(q, t, ls),
        sound_rows(q, u, rs),
    ensures
        rows_alike(
            gone,
            without_pair(
                MissingKey::Same,
                ls,
                rs,
                values_of(side_of_pairs(pairs, false)),
                values_of(side_of_pairs(pairs, true)),
            ),
            left_alone(t, u, pairs, bare_rows(ls), bare_rows(rs), false).map_values(
                |l: Record| paired(t, u, pairs, looks_up, Some(l), None),
            ),
        ),
{
    let (x, y) = (values_of(side_of_pairs(pairs, false)), values_of(side_of_pairs(pairs, true)));
    let (a, b) = (bare_rows(ls), bare_rows(rs));
    let keep = |row: Record|
        !is_out(MissingKey::Same, x(row)) && !has_pair(MissingKey::Same, x(row), rs, y);
    let same = |l: Record|
        (exists|j: int| 0 <= j < b.len() && matches(t, u, pairs, l, #[trigger] b[j])) == false;
    assert forall|i: int| 0 <= i < ls.len() implies keep((#[trigger] ls[i]).row) == same(
        ls[i].row,
    ) by {
        let l = ls[i].row;
        assert(fits_row(q, t, a[i]));
        assert forall|j: int| 0 <= j < rs.len() implies matches(t, u, pairs, l, b[j]) == is_pair(
            MissingKey::Same,
            x(l),
            #[trigger] y(rs[j].row),
        ) by {
            assert(fits_row(q, u, b[j]));
            lemma_matches(q, t, u, pairs, l, b[j]);
        }
        if has_pair(MissingKey::Same, x(l), rs, y) {
            let j = choose|j: int|
                0 <= j < rs.len() && is_pair(MissingKey::Same, x(l), #[trigger] y(rs[j].row));
            assert(matches(t, u, pairs, l, b[j]));
        }
        if exists|j: int| 0 <= j < b.len() && matches(t, u, pairs, l, #[trigger] b[j]) {
            let j = choose|j: int| 0 <= j < b.len() && matches(t, u, pairs, l, #[trigger] b[j]);
            assert(is_pair(MissingKey::Same, x(l), y(rs[j].row)));
        }
    }
    lemma_kept_rows(q, t, ls, keep, same);
    let of = kept(ls, keep);
    assert(of == without_pair(MissingKey::Same, ls, rs, x, y));
    let lone = left_alone(t, u, pairs, a, b, false);
    assert(a.filter(same) == lone);
    let want = lone.map_values(|l: Record| paired(t, u, pairs, looks_up, Some(l), None));
    assert(of.len() == bare_rows(of).len());
    assert forall|k: int| 0 <= k < of.len() implies in_order(of[k].row) && alike(
        without((#[trigger] of[k]).row, gone),
        want[k],
    ) by {
        let i = lemma_one_kept(ls, keep, k);
        assert(bare_rows(of)[k] == ls[i].row);
        assert(fits_row(q, t, a[i]));
        lemma_left_alike(q, t, u, pairs, looks_up, names, gone, ls[i].row);
    }
}

/// The right rows with no match are those of the meaning.
proof fn lemma_rights_alike(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    names: Map<Text, Text>,
    gone: Seq<Text>,
    ls: Tuples,
    rs: Tuples,
)
    requires
        covers_beside(q, t, u, Some(pairs)),
        names_beside(t, u, pairs, false, names, gone),
        sound_rows(q, t, ls),
        sound_rows(q, u, rs),
    ensures
        rows_alike(
            gone,
            right_without(
                MissingKey::Same,
                ls,
                rs,
                values_of(side_of_pairs(pairs, false)),
                values_of(side_of_pairs(pairs, true)),
                names,
            ),
            right_alone(t, u, pairs, bare_rows(ls), bare_rows(rs), false).map_values(
                |r: Record| paired(t, u, pairs, false, None, Some(r)),
            ),
        ),
{
    let (x, y) = (values_of(side_of_pairs(pairs, false)), values_of(side_of_pairs(pairs, true)));
    let (a, b) = (bare_rows(ls), bare_rows(rs));
    let keep = |row: Record|
        !is_out(MissingKey::Same, y(row)) && !has_left(MissingKey::Same, y(row), ls, x);
    let same = |r: Record|
        (exists|i: int| 0 <= i < a.len() && matches(t, u, pairs, #[trigger] a[i], r)) == false;
    assert forall|j: int| 0 <= j < rs.len() implies keep((#[trigger] rs[j]).row) == same(
        rs[j].row,
    ) by {
        let r = rs[j].row;
        assert(fits_row(q, u, b[j]));
        assert forall|i: int| 0 <= i < ls.len() implies matches(t, u, pairs, a[i], r) == is_pair(
            MissingKey::Same,
            #[trigger] x(ls[i].row),
            y(r),
        ) by {
            assert(fits_row(q, t, a[i]));
            lemma_matches(q, t, u, pairs, a[i], r);
        }
        if has_left(MissingKey::Same, y(r), ls, x) {
            let i = choose|i: int|
                0 <= i < ls.len() && is_pair(MissingKey::Same, #[trigger] x(ls[i].row), y(r));
            assert(matches(t, u, pairs, a[i], r));
        }
        if exists|i: int| 0 <= i < a.len() && matches(t, u, pairs, #[trigger] a[i], r) {
            let i = choose|i: int| 0 <= i < a.len() && matches(t, u, pairs, #[trigger] a[i], r);
            assert(is_pair(MissingKey::Same, x(ls[i].row), y(r)));
        }
    }
    lemma_kept_rows(q, u, rs, keep, same);
    let of = kept(rs, keep);
    let out = right_without(MissingKey::Same, ls, rs, x, y, names);
    assert(out == of.map_values(|r: Tuple| Tuple { row: renamed(r.row, names), behind: r.behind }));
    let lone = right_alone(t, u, pairs, a, b, false);
    assert(b.filter(same) == lone);
    let want = lone.map_values(|r: Record| paired(t, u, pairs, false, None, Some(r)));
    assert(of.len() == bare_rows(of).len());
    assert forall|k: int| 0 <= k < out.len() implies in_order(out[k].row) && alike(
        without((#[trigger] out[k]).row, gone),
        want[k],
    ) by {
        let j = lemma_one_kept(rs, keep, k);
        assert(bare_rows(of)[k] == rs[j].row);
        assert(fits_row(q, u, b[j]));
        lemma_right_alike(q, t, u, pairs, names, gone, rs[j].row);
    }
}

/// The module's word for a kind that gives the columns of both sides.
pub(in crate::kql) open spec fn word_beside(kind: Kind) -> JoinKind {
    match kind {
        Kind::LeftOuter => JoinKind::Left,
        Kind::RightOuter => JoinKind::Right,
        Kind::FullOuter => JoinKind::Full,
        _ => JoinKind::Inner,
    }
}

/// The rows that such a kind gives of these of the left and the right, before the names of the
/// query are looked at; of `innerunique`, these are the left rows that it keeps.
pub(in crate::kql) open spec fn rows_beside(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    ls: Seq<Record>,
    rs: Seq<Record>,
) -> Seq<Record> {
    let inner = inner_rows(t, u, pairs, looks_up, ls, rs);
    let pad_left = left_alone(t, u, pairs, ls, rs, false).map_values(
        |l: Record| paired(t, u, pairs, looks_up, Some(l), None),
    );
    let pad_right = right_alone(t, u, pairs, ls, rs, false).map_values(
        |r: Record| paired(t, u, pairs, looks_up, None, Some(r)),
    );
    match kind {
        Kind::LeftOuter => inner + pad_left,
        Kind::RightOuter => inner + pad_right,
        Kind::FullOuter => inner + pad_left + pad_right,
        _ => inner,
    }
}

/// The module's `join` gives them.
pub(in crate::kql) proof fn lemma_rows_beside(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    names: Map<Text, Text>,
    gone: Seq<Text>,
    ls: Tuples,
    rs: Tuples,
)
    requires
        covers_beside(q, t, u, Some(pairs)),
        names_beside(t, u, pairs, looks_up, names, gone),
        looks_up ==> !(kind is RightOuter) && !(kind is FullOuter),
        sound_rows(q, t, ls),
        sound_rows(q, u, rs),
    ensures
        rows_alike(
            gone,
            beside_by(
                word_beside(kind),
                MissingKey::Same,
                ls,
                rs,
                values_of(side_of_pairs(pairs, false)),
                values_of(side_of_pairs(pairs, true)),
                names,
                Clash::Left,
            ),
            rows_beside(t, u, pairs, looks_up, kind, bare_rows(ls), bare_rows(rs)),
        ),
{
    let (x, y) = (values_of(side_of_pairs(pairs, false)), values_of(side_of_pairs(pairs, true)));
    let (a, b) = (bare_rows(ls), bare_rows(rs));
    let one = all_pairs(MissingKey::Same, ls, rs, x, y, names, Clash::Left);
    let two = without_pair(MissingKey::Same, ls, rs, x, y);
    let three = right_without(MissingKey::Same, ls, rs, x, y, names);
    let inner = inner_rows(t, u, pairs, looks_up, a, b);
    let pad_left = left_alone(t, u, pairs, a, b, false).map_values(
        |l: Record| paired(t, u, pairs, looks_up, Some(l), None),
    );
    let pad_right = right_alone(t, u, pairs, a, b, false).map_values(
        |r: Record| paired(t, u, pairs, looks_up, None, Some(r)),
    );
    lemma_pairs_alike(q, t, u, pairs, looks_up, names, gone, ls, rs);
    if kind is LeftOuter || kind is FullOuter {
        lemma_lefts_alike(q, t, u, pairs, looks_up, names, gone, ls, rs);
        lemma_alike_add(gone, one, two, inner, pad_left);
    }
    if kind is RightOuter || kind is FullOuter {
        lemma_rights_alike(q, t, u, pairs, names, gone, ls, rs);
        if kind is RightOuter {
            lemma_alike_add(gone, one, three, inner, pad_right);
        } else {
            lemma_alike_add(gone, one + two, three, inner + pad_left, pad_right);
        }
    }
}

// ------------------------------------------------------------------ the texts
/// With each text there that the query names, rows that say alike still do.
pub(in crate::kql) proof fn lemma_texts_alike(
    names: Set<Text>,
    columns: Seq<(Text, Type)>,
    out: Record,
    want: Record,
)
    requires
        alike(out, want),
        all_plain(columns),
    ensures
        is_join_row(
            names,
            columns,
            want,
            as_kql_has(texts_among(names, columns, columns.len()), out),
        ),
{
    let texts = texts_among(names, columns, columns.len());
    let (a, b) = (as_kql_has(texts, out), as_kql_has(texts, want));
    let (x, y) = (set_of(texts, out), set_of(texts, want));
    lemma_texts_among(names, columns, columns.len());
    lemma_over_in_order(out, x);
    lemma_over_map(out, x);
    lemma_over_map(want, y);
    assert(x.take(texts.len() as int) =~= x);
    assert(y.take(texts.len() as int) =~= y);
    assert forall|c: Text| !own(c) implies one(#[trigger] value_at(a, c)) == one(value_at(b, c))
        && (c.contains('.') ==> holds(a, c) == holds(b, c)) by {
        lemma_set_has(texts, out, c, texts.len());
        lemma_set_has(texts, want, c, texts.len());
        lemma_keys(a, c);
        lemma_keys(b, c);
        lemma_keys(out, c);
        lemma_keys(want, c);
        assert(one(value_at(out, c)) == one(value_at(want, c)));
        if as_map(x).contains_key(c) {
            let i = choose|i: int| 0 <= i < texts.len() && (#[trigger] texts[i]).name == c;
            let m = choose|m: int| 0 <= m < columns.len() && columns[m] == (c, Type::Str);
            assert(super::beside::plain_name(columns[m].0));
            lemma_held(out, c);
            lemma_held(want, c);
        }
    }
}

/// The columns of both sides together have plain names.
pub(in crate::kql) proof fn lemma_columns_plain(
    q: Asked,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
)
    requires
        !super::meaning::tables::joined::keeps_one(kind),
        covers_beside(q, t, u, Some(pairs)),
    ensures
        all_plain(join_columns(t, u, pairs, looks_up, kind)),
{
    let kept = right_kept(u, pairs, looks_up);
    super::beside::lemma_right_kept(u, pairs, looks_up);
    super::beside::lemma_named(t.columns, u.columns, kept, kept.len());
}

/// A table of one `string` column that the query names, with one row.
spec fn one_text(name: Text) -> Tabled {
    Tabled {
        columns: seq![(name, Type::Str)],
        open: false,
        stored: Map::empty(),
        may: |r: Fate<Seq<Record>>|
            r == Ok::<Seq<Record>, Stop>(seq![seq![(name, Value::Str("x"@))]]),
        given: Map::empty(),
        untold: false,
        sorted: false,
        beside: None,
    }
}

/// What is covered is not nothing: two tables of a `string` of one name, joined by it.
proof fn check_two_tables_are_covered(q: Asked, name: Text)
    requires
        plain_name(name),
        q.names.contains(name),
    ensures
        covers_beside(q, one_text(name), one_text(name), Some(seq![(name, name)])),
{
    let t = one_text(name);
    assert(t.columns[0] == (name, Type::Str));
    assert forall|rows: Seq<Record>, i: int|
        #![trigger (t.may)(Ok::<Seq<Record>, Stop>(rows)), rows[i]]
        (t.may)(Ok::<Seq<Record>, Stop>(rows)) && 0 <= i < rows.len() implies declared(
        t.columns,
        rows[i],
    ) by {
        assert(rows[i] == seq![(name, Value::Str("x"@))]);
        assert forall|c: Text| #[trigger] holds(rows[i], c) && !own(c) implies has_column(
            t.columns,
            c,
        ) by {
            reveal_with_fuel(opentide_semantics::value::place, 2);
            assert(c == name);
            assert(t.columns[0].0 == c);
        }
    }
    super::beside::lemma_found_has(t.columns, name);
}

} // verus!
