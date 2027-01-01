//! What one row of the query gives in a `join()`: a row for each of its pairs, which is
//! the event that the pages say, or for a left join itself. For
//! [`joins_pairs`](super::joins_pairs).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::meaning::{column_of, field};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::stages::joins::{no_better, takes};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::joins::joined;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events, joins};
#[cfg(verus_keep_ghost)]
use super::columns::{can_set, lemma_columns_apart, lemma_reads};
#[cfg(verus_keep_ghost)]
use super::joins::places;
#[cfg(verus_keep_ghost)]
use super::joins_all::{Joining, carries, joinable, keyed, or_empty};
#[cfg(verus_keep_ghost)]
use super::joins_meets::{
    lemma_included, lemma_keyed, lemma_picked, main_values, meets, pairs_with, right_values, sides,
    unmatched,
};
#[cfg(verus_keep_ghost)]
use super::joins_pairs::{added, outlives};
#[cfg(verus_keep_ghost)]
use super::joins_parts::{lemma_filter_places, lemma_places};
#[cfg(verus_keep_ghost)]
use super::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::layouts::{columns_of, lemma_fields_set, lemma_last, of_the_event, sets, with_all};
#[cfg(verus_keep_ghost)]
use super::maps::last_of;
#[cfg(verus_keep_ghost)]
use super::{Shape, alike, all_alike, asked, event_of, fit, sound};
#[cfg(verus_keep_ghost)]
use crate::told::joined::{is_pair, lemma_pair_columns, pairs_for};
#[cfg(verus_keep_ghost)]
use crate::told::kept;
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::paired;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one, own, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Clash, MissingKey as Missing};
use vstd::prelude::*;

verus! {

// ---- What a pair is, and a row that stays alone
/// The values that a join sets on a row from a row of the subquery.
pub open spec fn set_values(g: Ground, t: Shape, inc: Seq<Text>, u: Record) -> Seq<Value> {
    inc.map_values(|name: Text| or_empty(field(asked(g, t.query, t.cols, u), name)))
}

/// Where the last of the columns that are set has this name, it is that field's.
pub(in crate::cql) proof fn lemma_added_at(inc: Seq<Text>, c: Text) -> (i: int)
    ensures
        i == last_of(columns_of(added(inc)), c),
        -1 <= i < inc.len(),
        i >= 0 ==> column_of(inc[i]) == c,
        i < 0 ==> forall|k: int| 0 <= k < inc.len() ==> column_of(#[trigger] inc[k]) != c,
{
    let set = columns_of(added(inc));
    lemma_last(set, c);
    assert(set.len() == inc.len());
    assert forall|k: int| 0 <= k < inc.len() implies #[trigger] set[k] == column_of(inc[k]) by {}
    assert(last_of(set, c) < 0 ==> forall|k: int|
        0 <= k < inc.len() ==> column_of(#[trigger] inc[k]) != c) by {
        if last_of(set, c) < 0 {
            assert forall|k: int| 0 <= k < inc.len() implies column_of(#[trigger] inc[k]) != c by {
                assert(set[k] == column_of(inc[k]));
            }
        }
    }
    last_of(set, c)
}

/// The row of a pair: the row of the query with the included fields set, which is the
/// event that `join()` gives of the two.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_pair_row(
    g: Ground,
    s: Shape,
    after: Shape,
    t: Shape,
    a: Joining,
    include: Seq<Text>,
    x: Record,
    u: Record,
    r: Record,
    way: Clash,
    row: Event,
)
    requires
        sound(g, s.query, s.cols, x),
        (s.also)(g, x),
        sound(g, t.query, t.cols, u),
        carries(g, t, a, u, r),
        outlives(s, after, a),
        joinable(a),
        !a.hit,
        forall|i: int| 0 <= i < a.inc.len() ==> can_set(s.cols, #[trigger] a.inc[i]),
        forall|name: Text| #[trigger] include.contains(name) <==> a.inc.contains(name),
        a.inc.len() > 0 ==> way == Clash::Right,
        alike(row, event_of(g, t.query, t.cols, u)),
    ensures
        fit(g, after, paired(x, r, way)),
        alike(
            joins::joined(event_of(g, s.query, s.cols, x), row, include),
            event_of(g, after.query, after.cols, paired(x, r, way)),
        ),
{
    hide(sound);
    hide(carries);
    hide(field);
    hide(outlives);
    let y = paired(x, r, way);
    let values = set_values(g, t, a.inc, u);
    let to = added(a.inc);
    assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(y, c) == {
        let i = last_of(columns_of(to), c);
        if i >= 0 {
            values[i]
        } else {
            value_at(x, c)
        }
    } by {
        lemma_pair_column(g, t, a, x, u, r, way, c);
    }
    assert(sets(x, y, to, values));
    assert forall|i: int| 0 <= i < to.len() implies can_set(s.cols, (#[trigger] to[i]).0)
        && super::columns::settled(values[i]) && one_string(values[i]) && (to[i].1
        ==> super::numeral(values[i]) || values[i] is Missing) by {
        assert(to[i] == (a.inc[i], false));
        assert(a.inc[i].len() > 0);
        lemma_included(g, t, a.inc[i], u);
    }
    assert(to.len() == values.len());
    lemma_fields_set(g, s.query, s.cols, x, y, to, values);
    assert(after.cols == sets_in(s.cols, to) && after.query == s.query) by {
        reveal(outlives);
    }
    lemma_keeps(g, s, after, a, x, y, values);
    lemma_pair_event(g, s, t, a.inc, include, x, u, row);
    let want = joins::joined(event_of(g, s.query, s.cols, x), row, include);
    let set = with_all(event_of(g, s.query, s.cols, x), to, values);
    let got = event_of(g, after.query, after.cols, y);
    assert forall|name: Text| name.len() > 0 implies #[trigger] want(name) == got(name) by {
        assert(want(name) == set(name));
        assert(got(name) == set(name));
    }
}

/// What else is known of a row of the query holds of the row of its pair, which differs
/// from it only in the fields set and in columns of the module's own.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_keeps(
    g: Ground,
    s: Shape,
    after: Shape,
    a: Joining,
    x: Record,
    y: Record,
    values: Seq<Value>,
)
    requires
        (s.also)(g, x),
        outlives(s, after, a),
        values.len() == a.inc.len(),
        sets(x, y, added(a.inc), values),
    ensures
        (after.also)(g, y),
{
    assert forall|c: Text|
        !own(c) && !a.inc.map_values(|name: Text| column_of(name)).contains(
            c,
        ) implies #[trigger] value_at(y, c) == value_at(x, c) by {
        let i = lemma_added_at(a.inc, c);
        if i >= 0 {
            assert(a.inc.map_values(|name: Text| column_of(name))[i] == c);
        }
    }
}

/// What a column of the event holds in the row of a pair.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_pair_column(
    g: Ground,
    t: Shape,
    a: Joining,
    x: Record,
    u: Record,
    r: Record,
    way: Clash,
    c: Text,
)
    requires
        sound(g, t.query, t.cols, u),
        carries(g, t, a, u, r),
        joinable(a),
        !a.hit,
        a.inc.len() > 0 ==> way == Clash::Right,
        !own(c) || of_the_event(c),
    ensures
        value_at(paired(x, r, way), c) == {
            let i = last_of(columns_of(added(a.inc)), c);
            if i >= 0 {
                set_values(g, t, a.inc, u)[i]
            } else {
                value_at(x, c)
            }
        },
{
    hide(sound);
    let i = lemma_added_at(a.inc, c);
    lemma_pair_columns(x, r, way, c);
    if i >= 0 {
        assert(a.inc[i].len() > 0);
        lemma_included(g, t, a.inc[i], u);
        assert(value_at(r, column_of(a.inc[i])) == or_empty(
            field(asked(g, t.query, t.cols, u), a.inc[i]),
        ));
    } else {
        assert forall|k: int| 0 <= k < a.by.len() implies c != #[trigger] keyed(k) by {
            lemma_keyed(k);
        }
        assert(value_at(r, c) is Missing);
    }
}

/// The event of the query's row with the included fields set is what `join()` gives.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_pair_event(
    g: Ground,
    s: Shape,
    t: Shape,
    inc: Seq<Text>,
    include: Seq<Text>,
    x: Record,
    u: Record,
    row: Event,
)
    requires
        forall|name: Text| #[trigger] include.contains(name) <==> inc.contains(name),
        alike(row, event_of(g, t.query, t.cols, u)),
    ensures
        alike(
            joins::joined(event_of(g, s.query, s.cols, x), row, include),
            with_all(event_of(g, s.query, s.cols, x), added(inc), set_values(g, t, inc, u)),
        ),
{
    let e = event_of(g, s.query, s.cols, x);
    let to = added(inc);
    let values = set_values(g, t, inc, u);
    assert forall|name: Text| name.len() > 0 implies #[trigger] joins::joined(e, row, include)(name)
        == with_all(e, to, values)(name) by {
        super::layouts::lemma_last_name(to, name);
        let i = last_of(columns_of(to), column_of(name));
        if i >= 0 {
            assert(to[i] == (inc[i], false));
            assert(inc.contains(name));
            assert(row(name) == event_of(g, t.query, t.cols, u)(name));
        } else {
            if inc.contains(name) {
                let k = inc.index_of(name);
                assert(to[k].0 == name);
            }
        }
    }
}

/// Whether a field of a row that no row was found for is still what it was when it is
/// read as a column: `@timestamp`, `@ingesttimestamp` and `@id` are read from the
/// event's own columns until a stage has set one of that name.
pub open spec fn read_stays(cols: super::Layout, name: Text) -> bool {
    cols.made.contains(column_of(name)) || (name != "@timestamp"@ && (cols.changed || (name
        != "@ingesttimestamp"@ && name != "@id"@)))
}

/// A row that no row was found for stays, and is the same event.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_lone_row(g: Ground, s: Shape, after: Shape, a: Joining, x: Record)
    requires
        sound(g, s.query, s.cols, x),
        (s.also)(g, x),
        outlives(s, after, a),
        joinable(a),
        forall|i: int| 0 <= i < a.inc.len() ==> can_set(s.cols, #[trigger] a.inc[i]),
        forall|i: int| 0 <= i < a.inc.len() ==> read_stays(s.cols, #[trigger] a.inc[i]),
    ensures
        fit(g, after, x),
        alike(event_of(g, s.query, s.cols, x), event_of(g, after.query, after.cols, x)),
{
    let to = added(a.inc);
    let values = a.inc.map_values(|name: Text| value_at(x, column_of(name)));
    assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(x, c) == {
        let i = last_of(columns_of(to), c);
        if i >= 0 {
            values[i]
        } else {
            value_at(x, c)
        }
    } by {
        let i = lemma_added_at(a.inc, c);
    }
    assert(sets(x, x, to, values));
    assert forall|i: int| 0 <= i < to.len() implies can_set(s.cols, (#[trigger] to[i]).0)
        && super::columns::settled(values[i]) && one_string(values[i]) && (to[i].1
        ==> super::numeral(values[i]) || values[i] is Missing) by {
        assert(to[i] == (a.inc[i], false));
        lemma_column_value(g, s.query, s.cols, x, a.inc[i]);
    }
    assert(to.len() == values.len());
    lemma_fields_set(g, s.query, s.cols, x, x, to, values);
    assert((after.also)(g, x));
    let e = event_of(g, s.query, s.cols, x);
    assert forall|name: Text| name.len() > 0 implies #[trigger] e(name) == with_all(e, to, values)(
        name,
    ) by {
        super::layouts::lemma_last_name(to, name);
        let i = last_of(columns_of(to), column_of(name));
        if i >= 0 {
            assert(to[i] == (a.inc[i], false));
            assert(values[i] == value_at(x, column_of(name)));
            assert(can_set(s.cols, a.inc[i]) && read_stays(s.cols, a.inc[i]));
            lemma_field_column(g, s.query, s.cols, x, name);
        }
    }
}

/// The column of a field that can be set holds what a field may hold.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_column_value(
    g: Ground,
    query: Text,
    cols: super::Layout,
    x: Record,
    name: Text,
)
    requires
        sound(g, query, cols, x),
        can_set(cols, name),
    ensures
        ({
            let v = value_at(x, column_of(name));
            super::columns::settled(v) && one_string(v)
        }),
{
    lemma_columns_apart(name, name);
    assert(one_string(value_at(x, column_of(name))));
}

/// Such a field is what its column holds.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_field_column(
    g: Ground,
    query: Text,
    cols: super::Layout,
    x: Record,
    name: Text,
)
    requires
        sound(g, query, cols, x),
        can_set(cols, name),
        read_stays(cols, name),
    ensures
        field(asked(g, query, cols, x), name) == value_at(x, column_of(name)),
{
    lemma_column_value(g, query, cols, x, name);
    lemma_columns_apart(name, name);
    assert(cols.elements == Map::<Text, Text>::empty());
    lemma_reads(g, query, cols, x, column_of(name));
}

// ---- The rows that one row of the query gives
/// The rows that one row of the query gives: its pairs, or for a left join itself.
pub open spec fn parts_of(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    one: Tuple,
    right: Table,
    left: bool,
    way: Clash,
) -> Table {
    let pairs = pairs_for(
        unmatched(left),
        one,
        right,
        main_values(g, s, fields),
        right_values(fields.len()),
        way,
    );
    if left && pairs.len() == 0 {
        seq![one]
    } else {
        pairs
    }
}

/// The pairs of one row, by the places of the rows of the right side.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_pairs_at(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    one: Tuple,
    right: Table,
    left: bool,
    way: Clash,
    has: spec_fn(int) -> bool,
)
    requires
        forall|r: int|
            0 <= r < right.len() ==> #[trigger] has(r) == pairs_with(
                g,
                s,
                fields,
                left,
                one.row,
                right,
                r,
            ),
    ensures
        ({
            let pairs = pairs_for(
                unmatched(left),
                one,
                right,
                main_values(g, s, fields),
                right_values(fields.len()),
                way,
            );
            let hits = places(right.len(), has);
            &&& pairs.len() == hits.len()
            &&& forall|m: int|
                0 <= m < hits.len() ==> (#[trigger] pairs[m]).row == paired(
                    one.row,
                    right[hits[m]].row,
                    way,
                )
        }),
{
    let (lv, rv) = (main_values(g, s, fields), right_values(fields.len()));
    let p = |row: Record| is_pair(unmatched(left), lv(one.row), rv(row));
    let q = |t: Tuple| p(t.row);
    assert forall|r: int| 0 <= r < right.len() implies #[trigger] has(r) == q(right[r]) by {}
    lemma_filter_places(right, q, has);
    lemma_places(right.len(), has);
    assert(kept(right, p) =~= right.filter(q)) by {
        assert((|t: Tuple| p(t.row)) =~= q);
    }
}

/// What `join()` makes of the event of one row of the query are the events of the rows
/// that the row gives, and each of those is a row of the flow behind it.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_one_row(
    g: Ground,
    s: Shape,
    after: Shape,
    t: Shape,
    a: Joining,
    fields: Seq<Text>,
    include: Seq<Text>,
    left: bool,
    one: Tuple,
    under: Table,
    first: Seq<int>,
    kat: Seq<int>,
    right: Table,
    rows: Events,
    way: Clash,
) -> (made: Events)
    requires
        sound(g, s.query, s.cols, one.row),
        (s.also)(g, one.row),
        sides(g, t, a, under, first, kat, right, rows),
        outlives(s, after, a),
        joinable(a),
        !a.hit,
        forall|i: int| 0 <= i < a.inc.len() ==> can_set(s.cols, #[trigger] a.inc[i]),
        forall|name: Text| #[trigger] include.contains(name) <==> a.inc.contains(name),
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        left ==> forall|i: int| 0 <= i < a.inc.len() ==> read_stays(s.cols, #[trigger] a.inc[i]),
        a.inc.len() > 0 ==> way == Clash::Right,
    ensures
        joins::join_event(
            rows,
            fields,
            a.by,
            include,
            a.max,
            left,
            event_of(g, s.query, s.cols, one.row),
            made,
        ),
        all_alike(
            made,
            parts_of(g, s, fields, one, right, left, way).map_values(
                |t: Tuple| event_of(g, after.query, after.cols, t.row),
            ),
        ),
        forall|k: int|
            0 <= k < parts_of(g, s, fields, one, right, left, way).len() ==> fit(
                g,
                after,
                (#[trigger] parts_of(g, s, fields, one, right, left, way)[k]).row,
            ),
{
    hide(sound);
    hide(pairs_with);
    hide(meets);
    hide(carries);
    hide(fit);
    hide(outlives);
    hide(read_stays);
    let x = one.row;
    let e = event_of(g, s.query, s.cols, x);
    let has = |r: int| pairs_with(g, s, fields, left, x, right, r);
    let hits = places(right.len(), has);
    lemma_places(right.len(), has);
    lemma_pairs_at(g, s, fields, one, right, left, way, has);
    let at = lemma_picked(g, s, t, a, fields, left, x, under, first, kat, right, rows, has);
    let parts = parts_of(g, s, fields, one, right, left, way);
    let ev = |t: Tuple| event_of(g, after.query, after.cols, t.row);
    let made = if at.len() == 0 {
        if left {
            seq![e]
        } else {
            Seq::<Event>::empty()
        }
    } else {
        at.map_values(|j: int| joins::joined(e, rows[j], include))
    };
    assert(at.len() == hits.len());
    if at.len() == 0 {
        if left {
            lemma_lone_row(g, s, after, a, x);
            assert(parts == seq![one]);
            assert(all_alike(made, parts.map_values(ev)));
        } else {
            assert(parts.len() == 0);
        }
    } else {
        assert forall|m: int| 0 <= m < at.len() implies fit(g, after, (#[trigger] parts[m]).row)
            && alike(made[m], ev(parts[m])) by {
            let r = hits[m];
            let k = kat[r];
            assert(0 <= r < right.len());
            lemma_kept_row(g, t, a, under, first, kat, right, rows, r);
            assert(made[m] == joins::joined(e, rows[k], include));
            lemma_pair_row(
                g,
                s,
                after,
                t,
                a,
                include,
                x,
                under[first[k]].row,
                right[r].row,
                way,
                rows[k],
            );
        }
        assert(all_alike(made, parts.map_values(ev)));
    }
    let met = |j: int| joins::keys_meet(e, fields, rows[j], a.by);
    assert(met =~= (|k: int| meets(g, s, fields, a.by, x, rows, k))) by {
        reveal(meets);
    }
    assert(takes(at, rows.len(), met, no_better(), a.max));
    assert(joins::join_event(rows, fields, a.by, include, a.max, left, e, made)) by {
        assert(at.len() <= a.max);
    }
    made
}

/// A row of the right side was made of a row of the subquery, which is an event of it.
pub(in crate::cql) proof fn lemma_kept_row(
    g: Ground,
    t: Shape,
    a: Joining,
    under: Table,
    first: Seq<int>,
    kat: Seq<int>,
    right: Table,
    rows: Events,
    r: int,
)
    requires
        sides(g, t, a, under, first, kat, right, rows),
        0 <= r < right.len(),
    ensures
        0 <= kat[r] < first.len(),
        carries(g, t, a, under[first[kat[r]]].row, right[r].row),
        sound(g, t.query, t.cols, under[first[kat[r]]].row),
        alike(rows[kat[r]], event_of(g, t.query, t.cols, under[first[kat[r]]].row)),
{
    let k = kat[r];
    assert(0 <= first[k] < under.len());
}

} // verus!
