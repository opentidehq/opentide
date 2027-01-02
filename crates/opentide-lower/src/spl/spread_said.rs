//! What the nodes of an `mvexpand` make of rows is what the meaning says of it: the rows that each
//! row gives, one row after the other in the order of the table, and the first ones of each where
//! a limit stands ([`lemma_rows`]). Each has the number of its row and its place among the values,
//! so the order of both is the order of the rows ([`lemma_one_way`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Table as Tuples, Tuple, is_order};
use opentide_semantics::json as formal;
use opentide_semantics::keys::as_keys;
use opentide_semantics::value::{Record, Text, Value, key, listed, one, over, own as is_own, with};
use opentide_semantics::words::{Dir, DropKeep, Maps, Place};
use vstd::prelude::*;

use super::cells::{cell, is_plain_row, lemma_put, lemma_reads_itself, lemma_written};
use super::held::is_flat;
use super::mapped::{lemma_made_row, made_row, no_names};
use super::meaning::stages::rows::{at, put};
use super::pins::{is_read, row_alike};
use crate::told::arranged::arranged;
use crate::told::expanded::{Opening, count, lemma_count, lists_of, row_at, rows_of, spread};
use crate::told::expanded::{from_one, lemma_spread_whence};
use crate::told::kept;
use crate::told::rows::{is_sorted, stands};
use crate::told::windows::numbered;

verus! {

/// The column that numbers the rows before an `mvexpand`.
pub open spec fn row_name() -> Text {
    "$row"@
}

/// The column that has the place of a value in its field.
pub open spec fn place_name() -> Text {
    "$index"@
}

/// The column that says how many rows have the field before an `mvexpand`.
pub open spec fn have_name() -> Text {
    "$have"@
}

/// Whether a row says how many rows have the field: more than none where `some` has it.
pub open spec fn have_said(row: Record, some: bool) -> bool {
    at(row, have_name()) matches Value::Int(k) && k >= 0 && (k > 0) == some
}

pub proof fn lemma_names()
    ensures
        row_name() != place_name(),
        is_own(row_name()) && is_own(place_name()),
        !is_read(row_name()) && !is_read(place_name()),
        have_name() != row_name() && have_name() != place_name(),
        is_own(have_name()) && !is_read(have_name()),
{
    reveal_strlit("$row");
    reveal_strlit("$index");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    assert("$row"@.len() == 4 && "$index"@.len() == 6 && "$time"@.len() == 5);
    assert("$arrived"@.len() == 8);
    reveal_strlit("$have");
    assert("$have"@.len() == 5);
    assert("$have"@[1] != "$time"@[1]);
}

// ---- Rows with a number and a place
/// Whether a row has this number and this place.
pub open spec fn is_at(row: Record, j: int, i: int) -> bool {
    at(row, row_name()) == Value::Int(j) && at(row, place_name()) == Value::Int(i)
}

/// The number of a row, and its place.
pub open spec fn number(row: Record) -> (int, int) {
    (at(row, row_name())->Int_0, at(row, place_name())->Int_0)
}

/// Whether a row has a number and a place, and its number is no less than another.
pub open spec fn numbered_from(row: Record, least: int) -> bool {
    is_at(row, number(row).0, number(row).1) && number(row).0 >= least
}

/// Whether one comes before another.
pub open spec fn comes(a: Record, b: Record) -> bool {
    let (x, y) = (number(a), number(b));
    x.0 < y.0 || (x.0 == y.0 && x.1 < y.1)
}

/// Whether rows have numbers, and each comes before those after it.
pub open spec fn in_line(rows: Seq<Record>, least: int) -> bool {
    &&& forall|k: int| 0 <= k < rows.len() ==> numbered_from(#[trigger] rows[k], least)
    &&& forall|k: int, l: int|
        0 <= k < l < rows.len() ==> comes(#[trigger] rows[k], #[trigger] rows[l])
}

/// Whether the rows that each row gives have its number, and their places.
pub open spec fn well_placed(all: Seq<Seq<Record>>, least: int) -> bool {
    forall|j: int, i: int|
        0 <= j < all.len() && 0 <= i < all[j].len() ==> is_at(#[trigger] all[j][i], least + j, i)
}

/// Put one after the other, they are in line.
proof fn lemma_in_line(all: Seq<Seq<Record>>, least: int)
    requires
        well_placed(all, least),
    ensures
        in_line(all.flatten(), least),
    decreases all.len(),
{
    if all.len() > 0 {
        let (first, rest) = (all.first(), all.drop_first());
        assert forall|j: int, i: int| 0 <= j < rest.len() && 0 <= i < rest[j].len() implies is_at(
            #[trigger] rest[j][i],
            least + 1 + j,
            i,
        ) by {
            assert(rest[j] == all[j + 1]);
            assert(is_at(all[j + 1][i], least + (j + 1), i));
        }
        lemma_in_line(rest, least + 1);
        let (b, both) = (rest.flatten(), all.flatten());
        assert(both == first + b);
        assert forall|k: int| 0 <= k < first.len() implies is_at(#[trigger] first[k], least, k) by {
            assert(is_at(all[0][k], least + 0, k));
        }
        assert forall|k: int| 0 <= k < both.len() implies numbered_from(
            #[trigger] both[k],
            least,
        ) by {
            if k >= first.len() {
                assert(both[k] == b[k - first.len()]);
            } else {
                assert(both[k] == first[k]);
            }
        }
        assert forall|k: int, l: int| 0 <= k < l < both.len() implies comes(
            #[trigger] both[k],
            #[trigger] both[l],
        ) by {
            if k >= first.len() {
                assert(both[k] == b[k - first.len()] && both[l] == b[l - first.len()]);
            } else {
                assert(both[k] == first[k]);
                if l >= first.len() {
                    assert(both[l] == b[l - first.len()]);
                    assert(numbered_from(b[l - first.len()], least + 1));
                } else {
                    assert(both[l] == first[l]);
                }
            }
        }
    } else {
        assert(all.flatten() =~= Seq::empty());
    }
}

// ---- Their order
/// The values that the rows run by.
pub open spec fn places(row: Record) -> Seq<Value> {
    seq![at(row, row_name()), at(row, place_name())]
}

/// The directions of an order by number and place.
pub open spec fn up() -> Seq<(Dir, Place)> {
    seq![(Dir::Asc, Place::Last), (Dir::Asc, Place::Last)]
}

/// A row that comes before another stands before it.
proof fn lemma_stands_before(a: Record, b: Record)
    requires
        numbered_from(a, number(a).0),
        numbered_from(b, number(b).0),
        comes(a, b),
    ensures
        stands(up(), as_keys(places(b)), as_keys(places(a)), 2) is After,
{
    let (x, y) = (number(a), number(b));
    let unit = opentide_semantics::value::two_to(1074);
    opentide_semantics::algebra::values::lemma_two_to(1074, 0);
    assert(unit >= 1);
    reveal_with_fuel(stands, 3);
    let (k, l) = (as_keys(places(b)), as_keys(places(a)));
    assert(k[0] == key(Value::Int(y.0)) && k[1] == key(Value::Int(y.1)));
    assert(l[0] == key(Value::Int(x.0)) && l[1] == key(Value::Int(x.1)));
    if x.0 < y.0 {
        assert(x.0 * unit < y.0 * unit) by (nonlinear_arith)
            requires
                unit >= 1,
                x.0 < y.0,
        ;
    } else {
        assert(x.1 * unit < y.1 * unit) by (nonlinear_arith)
            requires
                unit >= 1,
                x.1 < y.1,
        ;
    }
}

/// Numbers that go up, each below `n`, are those of their places.
proof fn lemma_going_up(found: Seq<int>, n: nat)
    requires
        is_order(found, n),
        forall|a: int, b: int| 0 <= a < b < n ==> #[trigger] found[a] < #[trigger] found[b],
    ensures
        forall|i: int| 0 <= i < n ==> #[trigger] found[i] == i,
{
    assert forall|i: int| 0 <= i < n implies #[trigger] found[i] == i by {
        lemma_not_below(found, n, i);
        lemma_not_above(found, n, i);
    }
}

proof fn lemma_not_below(found: Seq<int>, n: nat, i: int)
    requires
        is_order(found, n),
        forall|a: int, b: int| 0 <= a < b < n ==> #[trigger] found[a] < #[trigger] found[b],
        0 <= i < n,
    ensures
        found[i] >= i,
    decreases i,
{
    if i > 0 {
        lemma_not_below(found, n, i - 1);
        assert(found[i - 1] < found[i]);
    }
}

proof fn lemma_not_above(found: Seq<int>, n: nat, i: int)
    requires
        is_order(found, n),
        forall|a: int, b: int| 0 <= a < b < n ==> #[trigger] found[a] < #[trigger] found[b],
        0 <= i < n,
    ensures
        found[i] <= i,
    decreases n - i,
{
    if i < n - 1 {
        lemma_not_above(found, n, i + 1);
        assert(found[i] < found[i + 1]);
    }
}

/// Rows in line have one order by number and place: the one they are in.
pub proof fn lemma_one_way(
    rows: Tuples,
    found: Seq<int>,
    values: spec_fn(Record) -> Seq<Value>,
    least: int,
)
    requires
        in_line(rows.map_values(|t: Tuple| t.row), least),
        is_order(found, rows.len()),
        is_sorted(rows, found, up(), values),
        forall|i: int|
            0 <= i < rows.len() ==> values((#[trigger] rows[i]).row) == places(rows[i].row),
    ensures
        arranged(rows, found) == rows.map_values(|t: Tuple| t.row),
{
    let all = rows.map_values(|t: Tuple| t.row);
    assert forall|a: int, b: int| 0 <= a < b < found.len() implies #[trigger] found[a]
        < #[trigger] found[b] by {
        let (i, j) = (found[a], found[b]);
        if j < i {
            assert(comes(all[j], all[i]));
            assert(numbered_from(all[j], least) && numbered_from(all[i], least));
            lemma_stands_before(all[j], all[i]);
            assert(values(rows[i].row) == places(rows[i].row));
            assert(values(rows[j].row) == places(rows[j].row));
        }
    }
    lemma_going_up(found, rows.len());
    assert(arranged(rows, found) =~= all);
}

// ---- Rows of rows
/// What is done with each row of some tables, one after the other, is done with each table.
proof fn lemma_each_table(
    all: Seq<Tuples>,
    holds: spec_fn(Record) -> bool,
    made: spec_fn(Tuple) -> Record,
)
    ensures
        kept(all.flatten(), holds).map_values(made) == all.map_values(
            |rows: Tuples| kept(rows, holds).map_values(made),
        ).flatten(),
    decreases all.len(),
{
    let f = |rows: Tuples| kept(rows, holds).map_values(made);
    if all.len() > 0 {
        let (first, rest) = (all.first(), all.drop_first());
        lemma_each_table(rest, holds, made);
        let b = rest.flatten();
        assert(all.flatten() == first + b);
        let passes = |t: Tuple| holds(t.row);
        lemma_filter_both(first, b, passes);
        assert(kept(first + b, holds) == kept(first, holds) + kept(b, holds));
        assert((kept(first, holds) + kept(b, holds)).map_values(made) =~= kept(
            first,
            holds,
        ).map_values(made) + kept(b, holds).map_values(made));
        let after = all.map_values(f);
        assert(after.first() == f(first));
        assert(after.drop_first() =~= rest.map_values(f));
    } else {
        reveal(Seq::filter);
        assert(all.flatten() =~= Seq::<Tuple>::empty());
        assert(all.map_values(f).flatten() =~= Seq::<Record>::empty());
        assert(kept(all.flatten(), holds).map_values(made) =~= Seq::<Record>::empty());
    }
}

proof fn lemma_filter_both(a: Tuples, b: Tuples, f: spec_fn(Tuple) -> bool)
    ensures
        (a + b).filter(f) == a.filter(f) + b.filter(f),
    decreases b.len(),
{
    reveal(Seq::filter);
    if b.len() > 0 {
        let rest = b.drop_last();
        lemma_filter_both(a, rest, f);
        assert((a + b).drop_last() =~= a + rest);
        assert((a + b).last() == b.last());
        let had = rest.filter(f);
        assert((a.filter(f) + had).push(b.last()) =~= a.filter(f) + had.push(b.last()));
    } else {
        assert(a + b =~= a);
        assert(a.filter(f) + b.filter(f) =~= a.filter(f));
    }
}

/// Tables that are alike, row by row, are so one after the other.
proof fn lemma_alike_tables(a: Seq<Seq<Record>>, b: Seq<Seq<Record>>)
    requires
        a.len() == b.len(),
        forall|j: int| 0 <= j < a.len() ==> are_alike(#[trigger] a[j], b[j]),
    ensures
        are_alike(a.flatten(), b.flatten()),
    decreases a.len(),
{
    if a.len() > 0 {
        let (x, y) = (a.drop_first(), b.drop_first());
        assert forall|j: int| 0 <= j < x.len() implies are_alike(#[trigger] x[j], y[j]) by {
            assert(x[j] == a[j + 1] && y[j] == b[j + 1]);
        }
        lemma_alike_tables(x, y);
        let (p, q) = (a.first(), b.first());
        assert(are_alike(a[0], b[0]));
        let (s, t) = (x.flatten(), y.flatten());
        assert(a.flatten() == p + s && b.flatten() == q + t);
        assert forall|i: int| 0 <= i < (p + s).len() implies row_alike(
            #[trigger] (p + s)[i],
            (q + t)[i],
        ) by {
            if i < p.len() {
                assert(row_alike(p[i], q[i]));
            } else {
                assert(row_alike(s[i - p.len()], t[i - p.len()]));
            }
        }
    } else {
        assert(a.flatten() =~= Seq::<Record>::empty());
        assert(b.flatten() =~= Seq::<Record>::empty());
    }
}

/// Whether the rows of two tables are alike, one by one.
pub open spec fn are_alike(a: Seq<Record>, b: Seq<Record>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> row_alike(#[trigger] a[i], b[i])
}

/// Of rows of which the first `m` hold, a filter keeps those.
proof fn lemma_kept_upto(rows: Tuples, holds: spec_fn(Record) -> bool, m: int)
    requires
        0 <= m <= rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> holds((#[trigger] rows[i]).row) == (i < m),
    ensures
        kept(rows, holds) == rows.take(m),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        let rest = rows.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies holds((#[trigger] rest[i]).row) == (i
            < m) by {
            assert(rest[i] == rows[i]);
        }
        assert(rows.last() == rows[rows.len() - 1]);
        if m == rows.len() {
            lemma_kept_upto(rest, holds, m - 1);
            assert(rest.take(m - 1).push(rows.last()) =~= rows.take(m));
        } else {
            lemma_kept_upto(rest, holds, m);
            assert(rest.take(m) =~= rows.take(m));
        }
    } else {
        assert(kept(rows, holds) =~= rows.take(m));
    }
}

// ---- One row
/// What the node that opens a field is told.
pub open spec fn opening(c: Text) -> Opening {
    Opening {
        columns: seq![(c, c)],
        index: Some(place_name()),
        missing: DropKeep::Keep,
        empty: DropKeep::Drop,
        maps: Maps::One,
        most: None,
    }
}

/// The value, or another where there is none.
pub open spec fn or_else(v: Value, other: Value) -> Value {
    if v is Missing {
        other
    } else {
        v
    }
}

/// A row with the column set to what it has there, or to a value where it has none.
pub open spec fn filled(c: Text, set: Seq<(Text, formal::Json)>, other: Value) -> spec_fn(
    Record,
) -> Record {
    |row: Record| made_row(row, set, None, no_names(), seq![or_else(at(row, c), other)])
}

/// Whether the place of a row is one of the first `most`; all are where it is 0.
pub open spec fn is_early(most: nat) -> spec_fn(Record) -> bool {
    |row: Record| most > 0 ==> number(row).1 < most
}

/// Whether the rows of a field's values are told of: it holds no list within a list.
pub open spec fn opens(row: Record, c: Text) -> bool {
    let (v, w) = (cell(row, c), at(row, c));
    &&& is_plain_row(row)
    &&& v is Missing <==> w is Missing
    &&& !(v is Map)
    &&& listed(v) == listed(w)
    &&& listed(w).len() > 0
}

/// The rows that the meaning says one row gives.
pub open spec fn given_by(row: Record, c: Text, most: nat, other: Value) -> Seq<Record> {
    let v = at(row, c);
    if v is Missing {
        seq![put(row, c, other)]
    } else {
        let items = listed(v);
        (if most == 0 || items.len() <= most {
            items
        } else {
            items.take(most as int)
        }).map_values(|x: Value| put(row, c, x))
    }
}

/// How many rows the node gives of a row.
proof fn lemma_how_many(t: Tuple, c: Text)
    requires
        opens(t.row, c),
    ensures
        count(t, opening(c)) == listed(at(t.row, c)).len(),
        at(t.row, c) is Missing ==> count(t, opening(c)) == 1,
{
    let o = opening(c);
    lemma_reads_itself(t.row, c);
    assert(o.columns[0] == (c, c));
    let v = cell(t.row, c);
    assert(crate::told::expanded::cell(t, c) == v);
    let lists = lists_of(t, o);
    assert(lists.len() == 1);
    assert(lists =~= seq![crate::told::expanded::elements(v, Maps::One)]);
    crate::told::expanded::lemma_longest(lists);
    lemma_count(t, o);
    if v is Missing {
        assert(at(t.row, c) == Value::Missing);
        assert(listed(at(t.row, c)) =~= seq![Value::Missing]);
        assert(lists[0].len() == 0);
        assert(crate::told::expanded::some_missing(t, o));
    } else {
        assert(lists[0] == listed(v));
    }
}

/// The row at a place, once the column is set again.
proof fn lemma_opened_row(
    t: Tuple,
    c: Text,
    set: Seq<(Text, formal::Json)>,
    other: Value,
    i: int,
    j: int,
)
    requires
        opens(t.row, c),
        is_read(c),
        0 <= i < listed(at(t.row, c)).len(),
        set.len() == 1 && set[0].0 == c,
        is_flat(one(other)),
    ensures
        ({
            let row = row_at(t, opening(c), i).row;
            let out = filled(c, set, other)(row);
            let x = or_else(listed(at(t.row, c))[i], other);
            &&& is_plain_row(row)
            &&& at(row, place_name()) == Value::Int(i)
            &&& at(t.row, row_name()) == Value::Int(j) ==> is_at(row, j, i) && is_at(out, j, i)
            &&& at(row, have_name()) == at(t.row, have_name())
            &&& row_alike(out, put(t.row, c, x))
        }),
{
    lemma_names();
    let o = opening(c);
    let (v, items) = (at(t.row, c), listed(at(t.row, c)));
    lemma_reads_itself(t.row, c);
    lemma_reads_itself(t.row, row_name());
    let list = lists_of(t, o)[0];
    let got = crate::told::expanded::element_at(list, i);
    let x = items[i];
    assert(is_flat(v));
    assert(one(x) == x) by {
        assert(!(x is List));
    }
    assert(got == x) by {
        assert(o.columns[0] == (c, c));
        assert(crate::told::expanded::cell(t, c) == cell(t.row, c));
        if v is Missing {
            assert(items =~= seq![Value::Missing]);
        }
    }
    let placed = crate::told::expanded::set_at(t, o, i);
    assert(placed =~= seq![(c, x)]);
    assert(placed.drop_last() =~= Seq::<(Text, Value)>::empty());
    reveal_with_fuel(over, 3);
    assert(over(t.row, placed) == with(t.row, c, x));
    let row = row_at(t, o, i).row;
    assert(row == with(with(t.row, c, x), place_name(), Value::Int(i)));
    assert(is_flat(one(x))) by {
        assert(listed(x) =~= seq![x]);
    }
    assert(is_flat(one(Value::Int(i)))) by {
        assert(listed(Value::Int(i)) =~= seq![Value::Int(i)]);
    }
    lemma_written(t.row, c, x);
    lemma_written(with(t.row, c, x), place_name(), Value::Int(i));
    assert(c != place_name() && c != row_name());
    lemma_reads_itself(row, c);
    lemma_reads_itself(row, place_name());
    lemma_reads_itself(row, row_name());
    lemma_reads_itself(row, have_name());
    lemma_reads_itself(t.row, have_name());
    assert(cell(row, have_name()) == cell(t.row, have_name()));
    assert(at(row, c) == x);
    let y = or_else(x, other);
    let out = filled(c, set, other)(row);
    super::mapped::lemma_all_stay();
    lemma_made_row(row, set, None, no_names(), seq![y]);
    assert forall|n: Text| #[trigger]
        cell(out, n) == (if n == c {
            y
        } else {
            cell(row, n)
        }) by {
        if n == c {
            assert(cell(out, set[0].0) == seq![y][0]);
        }
    }
    lemma_reads_itself(out, place_name());
    lemma_reads_itself(out, row_name());
    lemma_put(t.row, c, y);
}

/// The values of a field that is there are.
proof fn lemma_reads_itself_opened(row: Record, c: Text, i: int)
    requires
        opens(row, c),
        !(at(row, c) is Missing),
        0 <= i < listed(at(row, c)).len(),
    ensures
        !(listed(at(row, c))[i] is Missing),
{
    lemma_reads_itself(row, c);
}

/// The rows that the nodes make of one row are those that the meaning says it gives.
proof fn lemma_one_row(
    t: Tuple,
    c: Text,
    set: Seq<(Text, formal::Json)>,
    other: Value,
    most: nat,
    j: int,
)
    requires
        opens(t.row, c),
        is_read(c),
        set.len() == 1 && set[0].0 == c,
        is_flat(one(other)),
    ensures
        ({
            let made = |u: Tuple| filled(c, set, other)(u.row);
            let out = kept(rows_of(t, opening(c)), is_early(most)).map_values(made);
            &&& are_alike(out, given_by(t.row, c, most, other))
            &&& at(t.row, row_name()) == Value::Int(j) ==> forall|i: int|
                0 <= i < out.len() ==> is_at(#[trigger] out[i], j, i)
        }),
{
    hide(row_at);
    hide(filled);
    hide(opens);
    let o = opening(c);
    let all = rows_of(t, o);
    let items = listed(at(t.row, c));
    lemma_how_many(t, c);
    let n = all.len();
    let m = if most == 0 || n <= most {
        n as int
    } else {
        most as int
    };
    assert(items.len() > 0) by {
        reveal(opens);
    }
    assert forall|i: int| 0 <= i < n implies is_early(most)((#[trigger] all[i]).row) == (i < m) by {
        lemma_opened_row(t, c, set, other, i, j);
        assert(all[i] == row_at(t, o, i));
    }
    lemma_kept_upto(all, is_early(most), m);
    let made = |u: Tuple| filled(c, set, other)(u.row);
    let out = all.take(m).map_values(made);
    let said = given_by(t.row, c, most, other);
    assert(said.len() == m);
    assert forall|i: int| 0 <= i < m implies (at(t.row, row_name()) == Value::Int(j) ==> is_at(
        #[trigger] out[i],
        j,
        i,
    )) && row_alike(out[i], said[i]) by {
        lemma_opened_row(t, c, set, other, i, j);
        assert(all[i] == row_at(t, o, i));
        if at(t.row, c) is Missing {
            assert(items =~= seq![Value::Missing]);
        } else {
            assert(!(items[i] is Missing)) by {
                lemma_reads_itself_opened(t.row, c, i);
            }
        }
    }
}

// ---- The rows of a table
/// The rows that the nodes make of a table whose rows are numbered.
pub open spec fn spread_rows(
    rows: Tuples,
    c: Text,
    set: Seq<(Text, formal::Json)>,
    other: Value,
    most: nat,
) -> Tuples {
    kept(spread(rows, opening(c)), is_early(most)).map_values(
        |t: Tuple| Tuple { row: filled(c, set, other)(t.row), ..t },
    )
}

/// They are those that the meaning says, and in line.
pub proof fn lemma_rows(
    rows: Tuples,
    c: Text,
    set: Seq<(Text, formal::Json)>,
    other: Value,
    most: nat,
    was: Seq<Record>,
)
    requires
        is_read(c),
        set.len() == 1 && set[0].0 == c,
        is_flat(one(other)),
        rows.len() == was.len(),
        forall|j: int| 0 <= j < was.len() ==> opens(#[trigger] was[j], c),
        forall|j: int|
            0 <= j < rows.len() ==> (#[trigger] rows[j]).row == with(
                was[j],
                row_name(),
                Value::Int(j + 1),
            ),
    ensures
        ({
            let out = spread_rows(rows, c, set, other, most).map_values(|t: Tuple| t.row);
            &&& in_line(out, 1)
            &&& are_alike(
                out,
                was.map_values(|row: Record| given_by(row, c, most, other)).flatten(),
            )
        }),
{
    hide(given_by);
    hide(filled);
    hide(opens);
    hide(is_early);
    let o = opening(c);
    let made = |u: Tuple| filled(c, set, other)(u.row);
    let f = |t: Tuple| rows_of(t, o);
    let g = |some: Tuples| kept(some, is_early(most)).map_values(made);
    let h = |row: Record| given_by(row, c, most, other);
    let tables = rows.map_values(f);
    lemma_each_table(tables, is_early(most), made);
    let pieces = tables.map_values(g);
    let out = spread_rows(rows, c, set, other, most).map_values(|t: Tuple| t.row);
    assert(out =~= kept(spread(rows, o), is_early(most)).map_values(made));
    assert(out == pieces.flatten());
    let said = was.map_values(h);
    assert forall|j: int| 0 <= j < rows.len() implies are_alike(#[trigger] pieces[j], said[j]) && (
    forall|i: int| 0 <= i < pieces[j].len() ==> is_at(#[trigger] pieces[j][i], 1 + j, i)) by {
        assert(opens(was[j], c));
        lemma_names();
        lemma_numbered_opens(was[j], c, row_name(), j + 1, most, other);
        lemma_one_row(rows[j], c, set, other, most, j + 1);
        assert(pieces[j] == g(f(rows[j])));
        lemma_alike_follow(pieces[j], given_by(rows[j].row, c, most, other), said[j]);
    }
    lemma_in_line(pieces, 1);
    lemma_alike_tables(pieces, said);
}

/// The rows that the nodes make of a table whose rows have no number: those that the meaning says,
/// and each that a node opens has a place.
pub proof fn lemma_loose_rows(
    rows: Tuples,
    c: Text,
    set: Seq<(Text, formal::Json)>,
    other: Value,
    most: nat,
    some: bool,
)
    requires
        is_read(c),
        set.len() == 1 && set[0].0 == c,
        is_flat(one(other)),
        forall|j: int| 0 <= j < rows.len() ==> opens((#[trigger] rows[j]).row, c),
        forall|j: int| 0 <= j < rows.len() ==> have_said((#[trigger] rows[j]).row, some),
    ensures
        forall|k: int|
            0 <= k < spread(rows, opening(c)).len() ==> has_place(
                (#[trigger] spread(rows, opening(c))[k]).row,
            ) && have_said(spread(rows, opening(c))[k].row, some),
        are_alike(
            spread_rows(rows, c, set, other, most).map_values(|t: Tuple| t.row),
            rows.map_values(|t: Tuple| given_by(t.row, c, most, other)).flatten(),
        ),
{
    hide(given_by);
    hide(filled);
    hide(opens);
    hide(is_early);
    hide(row_at);
    let o = opening(c);
    let out = spread(rows, o);
    lemma_spread_whence(rows, o);
    assert forall|k: int| 0 <= k < out.len() implies has_place((#[trigger] out[k]).row)
        && have_said(out[k].row, some) by {
        assert(from_one(rows, o, k));
        let (j, i) = choose|j: int, i: int|
            0 <= j < rows.len() && 0 <= i < count(rows[j], o) && out[k] == #[trigger] row_at(
                rows[j],
                o,
                i,
            );
        assert(opens(rows[j].row, c));
        assert(have_said(rows[j].row, some));
        lemma_how_many(rows[j], c);
        lemma_opened_row(rows[j], c, set, other, i, 0);
    }
    let made = |u: Tuple| filled(c, set, other)(u.row);
    let f = |t: Tuple| rows_of(t, o);
    let g = |some: Tuples| kept(some, is_early(most)).map_values(made);
    let h = |t: Tuple| given_by(t.row, c, most, other);
    let tables = rows.map_values(f);
    lemma_each_table(tables, is_early(most), made);
    let pieces = tables.map_values(g);
    let got = spread_rows(rows, c, set, other, most).map_values(|t: Tuple| t.row);
    assert(got =~= kept(spread(rows, o), is_early(most)).map_values(made));
    assert(got == pieces.flatten());
    let said = rows.map_values(h);
    assert forall|j: int| 0 <= j < rows.len() implies are_alike(#[trigger] pieces[j], said[j]) by {
        assert(opens(rows[j].row, c));
        lemma_one_row(rows[j], c, set, other, most, 0);
        assert(pieces[j] == g(f(rows[j])));
    }
    lemma_alike_tables(pieces, said);
}

/// The rows that a node opens of a table whose rows are numbered have a number and a place.
pub proof fn lemma_opened_rows(rows: Tuples, c: Text, was: Seq<Record>, some: bool)
    requires
        forall|j: int| 0 <= j < was.len() ==> have_said(#[trigger] was[j], some),
        is_read(c),
        rows.len() == was.len(),
        forall|j: int| 0 <= j < was.len() ==> opens(#[trigger] was[j], c),
        forall|j: int|
            0 <= j < rows.len() ==> (#[trigger] rows[j]).row == with(
                was[j],
                row_name(),
                Value::Int(j + 1),
            ),
    ensures
        forall|k: int|
            0 <= k < spread(rows, opening(c)).len() ==> has_place(
                (#[trigger] spread(rows, opening(c))[k]).row,
            ) && have_said(spread(rows, opening(c))[k].row, some),
{
    hide(opens);
    hide(filled);
    hide(row_at);
    let o = opening(c);
    let out = spread(rows, o);
    lemma_spread_whence(rows, o);
    assert forall|k: int| 0 <= k < out.len() implies has_place((#[trigger] out[k]).row)
        && have_said(out[k].row, some) by {
        assert(from_one(rows, o, k));
        let (j, i) = choose|j: int, i: int|
            0 <= j < rows.len() && 0 <= i < count(rows[j], o) && out[k] == #[trigger] row_at(
                rows[j],
                o,
                i,
            );
        assert(opens(was[j], c));
        let other = Value::Missing;
        assert(is_flat(one(other))) by {
            assert(listed(other) =~= seq![other]);
        }
        lemma_names();
        assert(have_said(was[j], some));
        lemma_numbered_opens(was[j], c, row_name(), j + 1, 0, other);
        lemma_how_many(rows[j], c);
        lemma_opened_row(rows[j], c, seq![(c, formal::Json::Null)], other, i, j + 1);
    }
}

/// Whether a row has a place.
pub open spec fn has_place(row: Record) -> bool {
    is_plain_row(row) && at(row, place_name()) is Int
}

/// Rows that are alike rows that are alike others are alike these.
pub proof fn lemma_alike_follow(a: Seq<Record>, b: Seq<Record>, c: Seq<Record>)
    requires
        are_alike(a, b),
        are_alike(b, c),
    ensures
        are_alike(a, c),
{
    assert forall|i: int| 0 <= i < a.len() implies row_alike(#[trigger] a[i], c[i]) by {
        assert(row_alike(a[i], b[i]) && row_alike(b[i], c[i]));
    }
}

/// Rows with a number of the lowering's own give what they give without.
pub proof fn lemma_counted_rows(
    was: Seq<Record>,
    with_count: Seq<Record>,
    c: Text,
    most: nat,
    other: Value,
    some: bool,
)
    requires
        is_read(c),
        is_flat(one(other)),
        with_count.len() == was.len(),
        forall|j: int| 0 <= j < was.len() ==> opens(#[trigger] was[j], c),
        forall|j: int|
            0 <= j < was.len() ==> have_said(#[trigger] with_count[j], some) && with_count[j]
                == with(was[j], have_name(), at(with_count[j], have_name())),
    ensures
        forall|j: int| 0 <= j < with_count.len() ==> opens(#[trigger] with_count[j], c),
        are_alike(
            with_count.map_values(|row: Record| given_by(row, c, most, other)).flatten(),
            was.map_values(|row: Record| given_by(row, c, most, other)).flatten(),
        ),
{
    hide(opens);
    hide(given_by);
    let h = |row: Record| given_by(row, c, most, other);
    let (a, b) = (with_count.map_values(h), was.map_values(h));
    assert forall|j: int| 0 <= j < was.len() implies opens(#[trigger] with_count[j], c)
        && are_alike(a[j], b[j]) by {
        lemma_names();
        assert(have_said(with_count[j], some));
        assert(opens(was[j], c));
        let k = at(with_count[j], have_name())->Int_0;
        lemma_numbered_opens(was[j], c, have_name(), k, most, other);
    }
    assert forall|j: int| 0 <= j < a.len() implies are_alike(#[trigger] a[j], b[j]) by {
        assert(opens(with_count[j], c));
    }
    lemma_alike_tables(a, b);
}

/// A row with a number gives the rows that it gives without.
proof fn lemma_numbered_opens(row: Record, c: Text, name: Text, j: int, most: nat, other: Value)
    requires
        opens(row, c),
        is_read(c),
        is_own(name),
        !is_read(name),
        is_flat(one(other)),
    ensures
        ({
            let t = with(row, name, Value::Int(j));
            &&& opens(t, c)
            &&& at(t, name) == Value::Int(j)
            &&& name != have_name() ==> at(t, have_name()) == at(row, have_name())
            &&& are_alike(given_by(t, c, most, other), given_by(row, c, most, other))
        }),
{
    let v = Value::Int(j);
    let t = with(row, name, v);
    assert(is_flat(one(v))) by {
        assert(listed(v) =~= seq![v]);
    }
    lemma_written(row, name, v);
    lemma_reads_itself(t, c);
    lemma_reads_itself(row, c);
    lemma_reads_itself(t, name);
    lemma_names();
    lemma_reads_itself(t, have_name());
    lemma_reads_itself(row, have_name());
    let (a, b) = (given_by(t, c, most, other), given_by(row, c, most, other));
    assert(at(t, c) == at(row, c));
    let items = listed(at(row, c));
    assert forall|i: int| 0 <= i < a.len() implies row_alike(#[trigger] a[i], b[i]) by {
        let x = if at(row, c) is Missing {
            other
        } else {
            items[i]
        };
        assert(is_flat(one(x))) by {
            if !(at(row, c) is Missing) {
                assert(!(x is List));
                assert(listed(x) =~= seq![x]);
            }
        }
        lemma_put(t, c, x);
        lemma_put(row, c, x);
    }
}

} // verus!
