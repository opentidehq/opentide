//! Which rows of the right side of a `join()` are pairs with a row of the query: those
//! made of the rows of the subquery that the row's event meets. For
//! [`joins_pairs`](super::joins_pairs).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::keyed_test::cell_of;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{column_of, field};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::stages::joins::{no_better, takes, within_limit};
#[cfg(verus_keep_ghost)]
use super::super::stages::there;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events, joins};
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_field_settled, lemma_reads};
#[cfg(verus_keep_ghost)]
use super::joins::{key_of, key_says, lemma_keys_of_texts, lemma_there, places};
#[cfg(verus_keep_ghost)]
use super::joins_all::right_plan;
#[cfg(verus_keep_ghost)]
use super::joins_all::{
    Joining, carries, has_keys, joinable, kept_rows, keyed, mark, one_key, or_empty, pair_plan,
    sets_right,
};
#[cfg(verus_keep_ghost)]
use super::joins_pairs::reads_sub;
#[cfg(verus_keep_ghost)]
use super::joins_parts::{lemma_filter_places, lemma_places};
#[cfg(verus_keep_ghost)]
use super::joins_right::lemma_right_rows;
#[cfg(verus_keep_ghost)]
use super::layouts::of_the_event;
#[cfg(verus_keep_ghost)]
use super::{
    May, Shape, Stage, alike, all_alike, arranged, asked, event_of, events, fit, flows, in_turn,
    sits, sound, worth_there,
};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as Part;
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
#[cfg(verus_keep_ghost)]
use crate::told::joined::{is_pair, lacks_key, lemma_join_pairs, pairs_of, without_pair};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, is_order, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{decimal, digit};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, key, one, own, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Clash, Fraction, Kind, MissingKey as Missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::{json as formal, module as means};
use vstd::prelude::*;

verus! {

// ---- The names of the keys
/// The digits of a number are no dots.
pub(in crate::cql) proof fn lemma_no_dot(n: nat)
    ensures
        forall|i: int| 0 <= i < decimal(n).len() ==> #[trigger] decimal(n)[i] != '.',
    decreases n,
{
    assert forall|d: int| 0 <= d < 10 implies #[trigger] digit(d) != '.' by {
        assert(digit(d) as int == 48 + d);
    }
    if n >= 10 {
        lemma_no_dot(n / 10);
        let less = decimal(n / 10);
        assert(decimal(n) == less.push(digit((n % 10) as int)));
        assert forall|i: int| 0 <= i < decimal(n).len() implies #[trigger] decimal(n)[i] != '.' by {
            if i < less.len() {
                assert(decimal(n)[i] == less[i]);
            }
        }
    }
}

/// A key's column is the module's own, no column of the event, and has no dot.
pub(in crate::cql) proof fn lemma_keyed(i: int)
    requires
        0 <= i,
    ensures
        own(keyed(i)),
        !of_the_event(keyed(i)),
        forall|k: int| 0 <= k < keyed(i).len() ==> #[trigger] keyed(i)[k] != '.',
        keyed(i) != mark(),
{
    let head = seq!['$', 'k'];
    let c = keyed(i);
    assert(c == head + decimal(i as nat));
    assert(c[0] == head[0] && c[1] == head[1]) by {
        lemma_decimal_there(i as nat);
    }
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$hit");
    assert("$time"@[1] == 't' && "$arrived"@[1] == 'a' && "$id"@[1] == 'i' && mark()[1] == 'h');
    lemma_no_dot(i as nat);
    assert forall|k: int| 0 <= k < c.len() implies #[trigger] c[k] != '.' by {
        if k >= 2 {
            assert(c[k] == decimal(i as nat)[k - 2]);
        }
    }
}

/// A number has a digit.
pub(in crate::cql) proof fn lemma_decimal_there(n: nat)
    ensures
        decimal(n).len() >= 1,
{
}

/// The mark of a row found is the module's own, no column of the event, and has no dot.
pub(in crate::cql) proof fn lemma_mark()
    ensures
        own(mark()),
        !of_the_event(mark()),
        forall|k: int| 0 <= k < mark().len() ==> #[trigger] mark()[k] != '.',
{
    reveal_strlit("$hit");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    assert("$time"@[1] == 't' && "$arrived"@[1] == 'a' && "$id"@[1] == 'i' && mark()[1] == 'h');
}

// ---- The two sides
/// The key's texts of a row of the query.
pub open spec fn main_values(g: Ground, s: Shape, fields: Seq<Text>) -> spec_fn(Record) -> Seq<
    Value,
> {
    |r: Record| Seq::new(fields.len(), |i: int| key_of(g, s, fields[i], r))
}

/// What the key's columns of a row of the right side hold.
pub open spec fn right_values(n: nat) -> spec_fn(Record) -> Seq<Value> {
    |r: Record| Seq::new(n, |i: int| cell_of(r, keyed(i)))
}

/// What a row without a match does: it is left out, or stays alone.
pub open spec fn unmatched(left: bool) -> Missing {
    if left {
        Missing::Alone
    } else {
        Missing::Drop
    }
}

/// What the `join` node gives of the two sides.
pub open spec fn joined_table(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    main: Table,
    right: Table,
    left: bool,
    way: Clash,
) -> Table {
    let (m, lv, rv) = (unmatched(left), main_values(g, s, fields), right_values(fields.len()));
    let pairs = pairs_of(m, main, right, lv, rv, way);
    if left {
        pairs + without_pair(m, main, right, lv, rv)
    } else {
        pairs
    }
}

/// The `join` node over the two sides gives their pairs, and for a left join the rows
/// without one behind them.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_sides(
    w: World,
    p: means::Plan,
    at: Scope,
    j_main: formal::Json,
    j_sub: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    t: Shape,
    sub_may: May,
    fields: Seq<Text>,
    a: Joining,
    of: Seq<(String, Term)>,
    mains: Seq<Term>,
    left: bool,
) -> (r: (Table, Table, Seq<int>, Seq<int>, Table))
    requires
        has_plans(w, names),
        flows(j_main, names, s, may),
        flows(j_sub, names, t, sub_may),
        joinable(a),
        sets_right(names, t, a, of),
        fields.len() == a.by.len(),
        mains.len() == fields.len(),
        forall|i: int|
            0 <= i < fields.len() ==> worth_there(
                names,
                s.query,
                s.cols,
                #[trigger] mains[i],
                key_says(fields[i]),
            ),
        pair_plan(p, j_main, j_sub, a, of, mains, left),
    ensures
        sits(ground(w), s, may, r.0),
        sits(ground(w), t, sub_may, r.1),
        kept_rows(ground(w), t, a, r.1, r.2, r.3, r.4),
        table(w, p, at) == Ok::<Table, Stop>(
            joined_table(ground(w), s, fields, r.0, r.4, left, taken(w.env, p->Join_clash)),
        ),
{
    hide(sits);
    hide(kept_rows);
    hide(sound);
    hide(key_of);
    hide(cell_of);
    hide(right_plan);
    let g = ground(w);
    let (l, r, on) = (*p->Join_left, *p->Join_right, p->Join_on);
    let main_sat = |g: Ground, rows: Table| sits(g, s, may, rows);
    assert(table_of(j_main, names, main_sat)) by {
        reveal(table_of);
    }
    lemma_table_of(w, j_main, l, at.part(0), names, main_sat);
    let main = table(w, l, at.part(0))->Ok_0;
    let (under, first, kat, right) = lemma_right_rows(
        w,
        j_sub,
        names,
        t,
        sub_may,
        a,
        of,
        r,
        at.part(1),
    );
    assert forall|i: int| 0 <= i < main.len() implies sound(
        g,
        s.query,
        s.cols,
        #[trigger] main[i].row,
    ) by {
        reveal(sits);
        assert(fit(g, s, main[i].row));
    }
    let lv = main_values(g, s, fields);
    let rv = right_values(fields.len());
    let good_left = |r: Record| sound(g, s.query, s.cols, r);
    let good_right = |r: Record| true;
    assert forall|here: Scope, k: int|
        within(here, at) && good_left(here.row) && 0 <= k < on.len() implies #[trigger] gives(
        w,
        on[k].0,
        here,
        lv(here.row)[k],
    ) by {
        assert(says_term(mains[k].formal(), on[k].0));
        assert(worth_there(names, s.query, s.cols, mains[k], key_says(fields[k])));
        lemma_there(w, names, s.query, s.cols, mains[k], fields[k], here);
        reveal(key_of);
    }
    assert forall|here: Scope, k: int|
        within(here, at) && good_right(here.row) && 0 <= k < on.len() implies #[trigger] gives(
        w,
        on[k].1,
        here,
        rv(here.row)[k],
    ) by {
        assert(says_term(mains[k].formal(), on[k].0));
        reveal(cell_of);
        lemma_plain_gives(w, on[k].1, here, cell_of(here.row, keyed(k)));
    }
    lemma_join_pairs(w, p, at, unmatched(left), lv, rv, good_left, good_right);
    (main, under, first, kat, right)
}

// ---- The rows of the subquery
/// The first rows of what the subquery gives, as events.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_rows(
    g: Ground,
    t: Shape,
    source_may: May,
    sub: Stage,
    sub_may: May,
    limit: nat,
    under: Table,
    first: Seq<int>,
) -> (r: (Events, Events, Events))
    requires
        sits(g, t, sub_may, under),
        reads_sub(source_may, sub, sub_may),
        first.no_duplicates(),
        forall|x: int| 0 <= x < first.len() ==> 0 <= #[trigger] first[x] < under.len(),
        first.len() == if under.len() < limit {
            under.len()
        } else {
            limit
        },
    ensures
        source_may(g, r.0),
        sub(g, r.0, r.1),
        within_limit(r.1, limit, r.2),
        r.2.len() == first.len(),
        forall|k: int|
            0 <= k < first.len() ==> alike(
                #[trigger] r.2[k],
                event_of(g, t.query, t.cols, under[first[k]].row),
            ),
{
    hide(sound);
    let turn = choose|turn: Seq<int>| #[trigger] in_turn(g, t.by, under, turn);
    let read = arranged(events(g, t, under), turn);
    assert(sub_may(g, read));
    let (source, result) = choose|source: Events, result: Events|
        #![trigger sub(g, source, result)]
        source_may(g, source) && sub(g, source, result) && all_alike(result, read);
    assert(is_order(turn, under.len()));
    let place = first.map_values(|x: int| turn.index_of(x));
    assert forall|k: int| 0 <= k < first.len() implies 0 <= #[trigger] place[k] < turn.len()
        && turn[place[k]] == first[k] by {
        lemma_holds_all(turn, under.len(), first[k]);
    }
    let rows = place.map_values(|p: int| result[p]);
    assert(takes(place, result.len(), |j: int| true, no_better(), limit)) by {
        assert forall|x: int, y: int| 0 <= x < y < place.len() implies #[trigger] place[x]
            != #[trigger] place[y] by {
            assert(turn[place[x]] == first[x] && turn[place[y]] == first[y]);
        }
        assert forall|j: int| 0 <= j < result.len() && !place.contains(j) implies place.len()
            == limit by {
            if under.len() < limit {
                let x = turn[j];
                lemma_holds_all(first, under.len(), x);
                let k = first.index_of(x);
                assert(place[k] == j) by {
                    assert(turn[place[k]] == turn[j]);
                }
                assert(place.contains(place[k]));
            }
        }
    }
    assert(within_limit(result, limit, rows)) by {
        assert(rows =~= place.map_values(|j: int| result[j]));
    }
    assert forall|k: int| 0 <= k < first.len() implies alike(
        #[trigger] rows[k],
        event_of(g, t.query, t.cols, under[first[k]].row),
    ) by {
        assert(turn[place[k]] == first[k]);
        assert(read[place[k]] == events(g, t, under)[first[k]]);
        assert(alike(result[place[k]], read[place[k]]));
        assert(rows[k] == result[place[k]]);
    }
    (source, result, rows)
}

/// An order has each number below its length.
pub(in crate::cql) proof fn lemma_holds_all(of: Seq<int>, n: nat, x: int)
    requires
        of.no_duplicates(),
        of.len() == n,
        forall|i: int| 0 <= i < of.len() ==> 0 <= #[trigger] of[i] < n,
        0 <= x < n,
    ensures
        of.contains(x),
{
    let numbers = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    of.unique_seq_to_set();
    assert(of.to_set().subset_of(numbers)) by {
        assert forall|y: int| of.to_set().contains(y) implies #[trigger] numbers.contains(y) by {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == y;
        }
    }
    vstd::set_lib::lemma_subset_equality(of.to_set(), numbers);
    assert(numbers.contains(x));
    assert(of.to_set().contains(x));
}

// ---- One row of the query and the rows it meets
/// What is known of the rows on both sides: the rows of the right side are those kept of
/// the subquery's, and `rows` are the events of the first of them.
pub open spec fn sides(
    g: Ground,
    t: Shape,
    a: Joining,
    under: Table,
    first: Seq<int>,
    kat: Seq<int>,
    right: Table,
    rows: Events,
) -> bool {
    &&& kept_rows(g, t, a, under, first, kat, right)
    &&& forall|i: int| 0 <= i < under.len() ==> sound(g, t.query, t.cols, #[trigger] under[i].row)
    &&& rows.len() == first.len()
    &&& forall|k: int|
        0 <= k < first.len() ==> alike(
            #[trigger] rows[k],
            event_of(g, t.query, t.cols, under[first[k]].row),
        )
}

/// Whether the row of the right side at `r` is a pair with the row `x` of the query.
pub open spec fn pairs_with(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    left: bool,
    x: Record,
    right: Table,
    r: int,
) -> bool {
    is_pair(unmatched(left), main_values(g, s, fields)(x), right_values(fields.len())(right[r].row))
}

/// Whether the event of the row `x` meets the row of the subquery number `k`.
pub open spec fn meets(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    by: Seq<Text>,
    x: Record,
    rows: Events,
    k: int,
) -> bool {
    joins::keys_meet(event_of(g, s.query, s.cols, x), fields, rows[k], by)
}

/// The column of a key of a row of the right side holds the key's text.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_cell(
    g: Ground,
    t: Shape,
    a: Joining,
    u: Record,
    r: Record,
    i: int,
)
    requires
        carries(g, t, a, u, r),
        sound(g, t.query, t.cols, u),
        joinable(a),
        0 <= i < a.by.len(),
    ensures
        cell_of(r, keyed(i)) == key_of(g, t, a.by[i], u),
{
    hide(sound);
    lemma_plain_right(g, t, a, u, r);
    lemma_keyed(i);
    lemma_reads(g, t.query, t.cols, r, keyed(i));
    assert(value_at(r, keyed(i)) == key_of(g, t, a.by[i], u));
    assert(a.by[i].len() > 0);
    lemma_field_settled(g, t.query, t.cols, u, a.by[i]);
    lemma_key_text(field(asked(g, t.query, t.cols, u), a.by[i]));
}

/// A text of a field is one string or nothing.
pub(in crate::cql) proof fn lemma_key_text(v: Value)
    requires
        one_string(v),
    ensures
        cast(v, Kind::Str, None, Fraction::Cut) is Str || cast(
            v,
            Kind::Str,
            None,
            Fraction::Cut,
        ) is Missing,
        one(cast(v, Kind::Str, None, Fraction::Cut)) == cast(v, Kind::Str, None, Fraction::Cut),
{
}

/// No column of a row of the right side that is not the module's own holds an array.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_plain_right(g: Ground, t: Shape, a: Joining, u: Record, r: Record)
    requires
        carries(g, t, a, u, r),
        sound(g, t.query, t.cols, u),
        joinable(a),
    ensures
        forall|c: Text| !own(c) ==> super::flat(#[trigger] value_at(r, c)),
{
    hide(sound);
    assert forall|c: Text| !own(c) implies super::flat(#[trigger] value_at(r, c)) by {
        assert forall|i: int| 0 <= i < a.by.len() implies c != #[trigger] keyed(i) by {
            lemma_keyed(i);
        }
        assert(c != mark()) by {
            lemma_mark();
        }
        if exists|i: int| 0 <= i < a.inc.len() && c == column_of(#[trigger] a.inc[i]) {
            let i = choose|i: int| 0 <= i < a.inc.len() && c == column_of(#[trigger] a.inc[i]);
            lemma_included(g, t, a.inc[i], u);
        } else {
            assert(value_at(r, c) is Missing);
        }
    }
}

/// What an included field is given as can be set as a field.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_included(g: Ground, t: Shape, name: Text, u: Record)
    requires
        sound(g, t.query, t.cols, u),
        name.len() > 0,
    ensures
        ({
            let v = or_empty(field(asked(g, t.query, t.cols, u), name));
            super::columns::settled(v) && one_string(v) && super::flat(v) && !(v is Missing)
        }),
{
    hide(sound);
    lemma_field_settled(g, t.query, t.cols, u, name);
}

/// A row of the right side is a pair with a row of the query where, and only where, the
/// event meets the row of the subquery that it was made of.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_meets_row(
    g: Ground,
    s: Shape,
    t: Shape,
    a: Joining,
    fields: Seq<Text>,
    left: bool,
    x: Record,
    under: Table,
    first: Seq<int>,
    kat: Seq<int>,
    right: Table,
    rows: Events,
    r: int,
)
    requires
        sound(g, s.query, s.cols, x),
        sides(g, t, a, under, first, kat, right, rows),
        joinable(a),
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        0 <= r < right.len(),
    ensures
        0 <= kat[r] < first.len(),
        pairs_with(g, s, fields, left, x, right, r) == meets(g, s, fields, a.by, x, rows, kat[r]),
{
    hide(sound);
    hide(carries);
    hide(key_of);
    hide(cell_of);
    let k = kat[r];
    let u = under[first[k]].row;
    assert(carries(g, t, a, u, right[r].row) && has_keys(g, t, a.by, u));
    let lv = main_values(g, s, fields)(x);
    let rv = right_values(fields.len())(right[r].row);
    assert forall|i: int| 0 <= i < fields.len() implies #[trigger] rv[i] == key_of(g, t, a.by[i], u)
        && !(rv[i] is Missing) && (key(lv[i]) == key(rv[i])) == (lv[i] == rv[i]) && one(lv[i])
        == lv[i] && one(rv[i]) == rv[i] && (joins::both_have(
        event_of(g, s.query, s.cols, x)(fields[i]),
        rows[k](a.by[i]),
    ) == (!(lv[i] is Missing) && lv[i] == rv[i])) by {
        lemma_cell(g, t, a, u, right[r].row, i);
        assert(there(key_of(g, t, a.by[i], u)));
        assert(alike(rows[k], event_of(g, t.query, t.cols, u)));
        lemma_one_key_of(g, s, t, fields[i], a.by[i], x, u, rows[k]);
    }
    assert(lv.len() == fields.len() && rv.len() == fields.len());
    if pairs_with(g, s, fields, left, x, right, r) {
        assert forall|i: int| 0 <= i < fields.len() implies joins::both_have(
            event_of(g, s.query, s.cols, x)(#[trigger] fields[i]),
            rows[k](a.by[i]),
        ) by {
            assert(as_keys(lv)[i] == key(lv[i]) && as_keys(rv)[i] == key(rv[i]));
            assert(rv[i] == key_of(g, t, a.by[i], u));
        }
    }
    if meets(g, s, fields, a.by, x, rows, k) {
        assert forall|i: int| 0 <= i < fields.len() implies #[trigger] lv[i] == rv[i] && !(
        lv[i] is Missing) by {
            assert(rv[i] == key_of(g, t, a.by[i], u));
            assert(joins::both_have(event_of(g, s.query, s.cols, x)(fields[i]), rows[k](a.by[i])));
        }
        assert(lv =~= rv);
        assert(!lacks_key(lv)) by {
            assert forall|i: int| 0 <= i < lv.len() implies !(one(#[trigger] lv[i]) is Missing) by {
                assert(rv[i] == key_of(g, t, a.by[i], u));
            }
        }
    }
}

/// One field of the key: both have it, with one value, exactly when the key's texts are
/// there and equal.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_one_key_of(
    g: Ground,
    s: Shape,
    t: Shape,
    field_: Text,
    by: Text,
    x: Record,
    u: Record,
    row: Event,
)
    requires
        sound(g, s.query, s.cols, x),
        sound(g, t.query, t.cols, u),
        field_.len() > 0,
        by.len() > 0,
        alike(row, event_of(g, t.query, t.cols, u)),
    ensures
        ({
            let (l, r) = (key_of(g, s, field_, x), key_of(g, t, by, u));
            &&& (key(l) == key(r)) == (l == r)
            &&& one(l) == l
            &&& one(r) == r
            &&& joins::both_have(event_of(g, s.query, s.cols, x)(field_), row(by)) == (!(
            l is Missing) && !(r is Missing) && l == r)
        }),
{
    hide(sound);
    lemma_field_settled(g, s.query, s.cols, x, field_);
    lemma_field_settled(g, t.query, t.cols, u, by);
    let v = event_of(g, s.query, s.cols, x)(field_);
    let w = row(by);
    assert(v == field(asked(g, s.query, s.cols, x), field_));
    assert(w == event_of(g, t.query, t.cols, u)(by));
    assert(w == field(asked(g, t.query, t.cols, u), by));
    lemma_keys_of_texts(v, w);
    lemma_key_text(v);
    lemma_key_text(w);
}

/// A row of the subquery that the event meets has its keys, and the rows of the right
/// side that are pairs are those made of a row of the same key.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_meets_place(
    g: Ground,
    s: Shape,
    t: Shape,
    a: Joining,
    fields: Seq<Text>,
    left: bool,
    x: Record,
    under: Table,
    first: Seq<int>,
    kat: Seq<int>,
    right: Table,
    rows: Events,
    k: int,
)
    requires
        sound(g, s.query, s.cols, x),
        sides(g, t, a, under, first, kat, right, rows),
        joinable(a),
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        0 <= k < first.len(),
        meets(g, s, fields, a.by, x, rows, k),
    ensures
        has_keys(g, t, a.by, under[first[k]].row),
        forall|r: int|
            0 <= r < right.len() ==> #[trigger] pairs_with(g, s, fields, left, x, right, r)
                == one_key(g, t, a.by, under[first[k]].row, under[first[kat[r]]].row),
{
    hide(sound);
    hide(carries);
    hide(key_of);
    hide(cell_of);
    let u = under[first[k]].row;
    assert(alike(rows[k], event_of(g, t.query, t.cols, u)));
    let e = event_of(g, s.query, s.cols, x);
    assert forall|i: int| 0 <= i < a.by.len() implies there(key_of(g, t, #[trigger] a.by[i], u))
        && key_of(g, s, fields[i], x) == key_of(g, t, a.by[i], u) by {
        assert(joins::both_have(e(fields[i]), rows[k](a.by[i])));
        lemma_one_key_of(g, s, t, fields[i], a.by[i], x, u, rows[k]);
    }
    assert forall|r: int| 0 <= r < right.len() implies #[trigger] pairs_with(
        g,
        s,
        fields,
        left,
        x,
        right,
        r,
    ) == one_key(g, t, a.by, u, under[first[kat[r]]].row) by {
        lemma_meets_row(g, s, t, a, fields, left, x, under, first, kat, right, rows, r);
        let v = under[first[kat[r]]].row;
        let other = rows[kat[r]];
        assert(alike(other, event_of(g, t.query, t.cols, v)));
        assert forall|i: int| 0 <= i < a.by.len() implies joins::both_have(
            e(#[trigger] fields[i]),
            other(a.by[i]),
        ) == (key_of(g, t, a.by[i], u) == key_of(g, t, a.by[i], v)) by {
            assert(there(key_of(g, t, a.by[i], u)));
            assert(key_of(g, s, fields[i], x) == key_of(g, t, a.by[i], u));
            lemma_one_key_of(g, s, t, fields[i], a.by[i], x, v, other);
        }
        if meets(g, s, fields, a.by, x, rows, kat[r]) {
            assert forall|i: int| 0 <= i < a.by.len() implies key_of(g, t, #[trigger] a.by[i], u)
                == key_of(g, t, a.by[i], v) by {
                assert(joins::both_have(e(fields[i]), other(a.by[i])));
            }
        }
        if one_key(g, t, a.by, u, v) {
            assert forall|i: int| 0 <= i < fields.len() implies joins::both_have(
                e(#[trigger] fields[i]),
                other(a.by[i]),
            ) by {
                assert(key_of(g, t, a.by[i], u) == key_of(g, t, a.by[i], v));
            }
        }
    }
}

/// Where the event meets a row of the subquery, some row of the right side is a pair;
/// and the other way about.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_some_pair(
    g: Ground,
    s: Shape,
    t: Shape,
    a: Joining,
    fields: Seq<Text>,
    left: bool,
    x: Record,
    under: Table,
    first: Seq<int>,
    kat: Seq<int>,
    right: Table,
    rows: Events,
)
    requires
        sound(g, s.query, s.cols, x),
        sides(g, t, a, under, first, kat, right, rows),
        joinable(a),
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
    ensures
        (exists|r: int|
            0 <= r < right.len() && #[trigger] pairs_with(g, s, fields, left, x, right, r)) == (
        exists|k: int| 0 <= k < rows.len() && #[trigger] meets(g, s, fields, a.by, x, rows, k)),
{
    hide(sides);
    hide(pairs_with);
    hide(meets);
    if exists|r: int|
        0 <= r < right.len() && #[trigger] pairs_with(g, s, fields, left, x, right, r) {
        let r = choose|r: int|
            0 <= r < right.len() && #[trigger] pairs_with(g, s, fields, left, x, right, r);
        lemma_meets_row(g, s, t, a, fields, left, x, under, first, kat, right, rows, r);
        assert(meets(g, s, fields, a.by, x, rows, kat[r]));
        assert(0 <= kat[r] < rows.len()) by {
            reveal(sides);
        }
    }
    if exists|k: int| 0 <= k < rows.len() && #[trigger] meets(g, s, fields, a.by, x, rows, k) {
        let k = choose|k: int|
            0 <= k < rows.len() && #[trigger] meets(g, s, fields, a.by, x, rows, k);
        let r = lemma_pair_of_met(g, s, t, a, fields, left, x, under, first, kat, right, rows, k);
        assert(pairs_with(g, s, fields, left, x, right, r));
    }
}

/// Where the event meets a row of the subquery, some row of the right side is a pair.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_pair_of_met(
    g: Ground,
    s: Shape,
    t: Shape,
    a: Joining,
    fields: Seq<Text>,
    left: bool,
    x: Record,
    under: Table,
    first: Seq<int>,
    kat: Seq<int>,
    right: Table,
    rows: Events,
    k: int,
) -> (r: int)
    requires
        sound(g, s.query, s.cols, x),
        sides(g, t, a, under, first, kat, right, rows),
        joinable(a),
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        0 <= k < rows.len(),
        meets(g, s, fields, a.by, x, rows, k),
    ensures
        0 <= r < right.len(),
        pairs_with(g, s, fields, left, x, right, r),
{
    hide(sound);
    hide(carries);
    hide(key_of);
    hide(cell_of);
    hide(pairs_with);
    hide(meets);
    let y = lemma_kept_of_key(g, s, t, a, fields, left, x, under, first, kat, right, rows, k);
    lemma_meets_place(g, s, t, a, fields, left, x, under, first, kat, right, rows, k);
    let r = kat.index_of(y);
    assert(kat[r] == y);
    assert(one_key(g, t, a.by, under[first[k]].row, under[first[kat[r]]].row));
    r
}

/// Of a row of the subquery that the event meets, some row of the same key is kept.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_kept_of_key(
    g: Ground,
    s: Shape,
    t: Shape,
    a: Joining,
    fields: Seq<Text>,
    left: bool,
    x: Record,
    under: Table,
    first: Seq<int>,
    kat: Seq<int>,
    right: Table,
    rows: Events,
    k: int,
) -> (y: int)
    requires
        sound(g, s.query, s.cols, x),
        sides(g, t, a, under, first, kat, right, rows),
        joinable(a),
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        0 <= k < rows.len(),
        meets(g, s, fields, a.by, x, rows, k),
    ensures
        kat.contains(y),
        one_key(g, t, a.by, under[first[k]].row, under[first[y]].row),
{
    hide(sound);
    hide(carries);
    hide(key_of);
    hide(cell_of);
    hide(meets);
    lemma_meets_place(g, s, t, a, fields, left, x, under, first, kat, right, rows, k);
    let u = under[first[k]].row;
    let same = |y: int| one_key(g, t, a.by, u, under[first[y]].row);
    let these = kat.filter(same);
    assert(these.len() <= a.max && (!kat.contains(k) ==> these.len() == a.max));
    if kat.contains(k) {
        k
    } else {
        kat.lemma_filter_pred(same, 0);
        kat.lemma_filter_contains_rev(same, these[0]);
        these[0]
    }
}

/// The places in the events of the subquery of the rows that are pairs are a pick that
/// `join()` allows: each meets, at most `max` of them, and all where no more meet.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_picked(
    g: Ground,
    s: Shape,
    t: Shape,
    a: Joining,
    fields: Seq<Text>,
    left: bool,
    x: Record,
    under: Table,
    first: Seq<int>,
    kat: Seq<int>,
    right: Table,
    rows: Events,
    has: spec_fn(int) -> bool,
) -> (at: Seq<int>)
    requires
        sound(g, s.query, s.cols, x),
        sides(g, t, a, under, first, kat, right, rows),
        joinable(a),
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        forall|r: int|
            0 <= r < right.len() ==> #[trigger] has(r) == pairs_with(
                g,
                s,
                fields,
                left,
                x,
                right,
                r,
            ),
    ensures
        at == places(right.len(), has).map_values(|r: int| kat[r]),
        takes(at, rows.len(), |k: int| meets(g, s, fields, a.by, x, rows, k), no_better(), a.max),
{
    hide(sound);
    hide(pairs_with);
    hide(meets);
    hide(carries);
    let hits = places(right.len(), has);
    let at = hits.map_values(|r: int| kat[r]);
    let met = |k: int| meets(g, s, fields, a.by, x, rows, k);
    lemma_places(right.len(), has);
    assert(at.len() == hits.len());
    assert forall|m: int| 0 <= m < at.len() implies 0 <= #[trigger] at[m] < rows.len() && met(
        at[m],
    ) by {
        let r = hits[m];
        assert(has(r));
        lemma_meets_row(g, s, t, a, fields, left, x, under, first, kat, right, rows, r);
    }
    assert forall|i: int, j: int| 0 <= i < j < at.len() implies #[trigger] at[i]
        != #[trigger] at[j] by {
        assert(hits[i] != hits[j]);
        assert(0 <= hits[i] < right.len() && 0 <= hits[j] < right.len());
    }
    if exists|k: int| 0 <= k < rows.len() && #[trigger] met(k) {
        let k0 = choose|k: int| 0 <= k < rows.len() && #[trigger] met(k);
        lemma_meets_place(g, s, t, a, fields, left, x, under, first, kat, right, rows, k0);
        let u = under[first[k0]].row;
        let same = |y: int| one_key(g, t, a.by, u, under[first[y]].row);
        let passes = |r: int| same(kat[r]);
        assert forall|r: int| 0 <= r < right.len() implies #[trigger] has(r) == same(kat[r]) by {
            assert(has(r) == pairs_with(g, s, fields, left, x, right, r));
        }
        lemma_filter_places(kat, same, has);
        assert(kat.filter(same) == at);
        assert(at.len() <= a.max);
        assert forall|k: int|
            0 <= k < rows.len() && #[trigger] met(k) && !at.contains(k) implies at.len()
            == a.max by {
            lemma_meets_place(g, s, t, a, fields, left, x, under, first, kat, right, rows, k);
            assert(!kat.contains(k)) by {
                if kat.contains(k) {
                    let r = kat.index_of(k);
                    lemma_meets_row(g, s, t, a, fields, left, x, under, first, kat, right, rows, r);
                    assert(has(r));
                    assert(hits.contains(r));
                    let m = hits.index_of(r);
                    assert(at[m] == k);
                }
            }
            lemma_same_filter(g, s, t, a, fields, left, x, under, first, kat, right, rows, k0, k);
        }
    } else {
        if at.len() > 0 {
            assert(met(at[0]));
        }
    }
    assert(takes(at, rows.len(), met, no_better(), a.max));
    at
}

/// Two rows of the subquery that the event meets have one key, so as many are kept of
/// either.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_same_filter(
    g: Ground,
    s: Shape,
    t: Shape,
    a: Joining,
    fields: Seq<Text>,
    left: bool,
    x: Record,
    under: Table,
    first: Seq<int>,
    kat: Seq<int>,
    right: Table,
    rows: Events,
    k0: int,
    k: int,
)
    requires
        sound(g, s.query, s.cols, x),
        sides(g, t, a, under, first, kat, right, rows),
        joinable(a),
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        0 <= k0 < rows.len(),
        0 <= k < rows.len(),
        meets(g, s, fields, a.by, x, rows, k0),
        meets(g, s, fields, a.by, x, rows, k),
        !kat.contains(k),
    ensures
        kat.filter(|y: int| one_key(g, t, a.by, under[first[k0]].row, under[first[y]].row)).len()
            == a.max,
{
    hide(sound);
    hide(carries);
    hide(meets);
    lemma_meets_place(g, s, t, a, fields, left, x, under, first, kat, right, rows, k0);
    lemma_meets_place(g, s, t, a, fields, left, x, under, first, kat, right, rows, k);
    let (u, v) = (under[first[k0]].row, under[first[k]].row);
    let first_same = |y: int| one_key(g, t, a.by, u, under[first[y]].row);
    let then_same = |y: int| one_key(g, t, a.by, v, under[first[y]].row);
    assert(kat.filter(then_same).len() == a.max);
    assert(first_same =~= then_same) by {
        lemma_equal_keys(g, s, t, a, fields, x, under, first, rows, k0, k);
    }
}

/// Two rows of the subquery that the event meets have the same texts in the key.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_equal_keys(
    g: Ground,
    s: Shape,
    t: Shape,
    a: Joining,
    fields: Seq<Text>,
    x: Record,
    under: Table,
    first: Seq<int>,
    rows: Events,
    k0: int,
    k: int,
)
    requires
        sound(g, s.query, s.cols, x),
        sound(g, t.query, t.cols, under[first[k0]].row),
        sound(g, t.query, t.cols, under[first[k]].row),
        alike(rows[k0], event_of(g, t.query, t.cols, under[first[k0]].row)),
        alike(rows[k], event_of(g, t.query, t.cols, under[first[k]].row)),
        joinable(a),
        fields.len() == a.by.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        meets(g, s, fields, a.by, x, rows, k0),
        meets(g, s, fields, a.by, x, rows, k),
    ensures
        forall|i: int|
            0 <= i < a.by.len() ==> key_of(g, t, #[trigger] a.by[i], under[first[k0]].row)
                == key_of(g, t, a.by[i], under[first[k]].row),
{
    hide(sound);
    hide(key_of);
    let e = event_of(g, s.query, s.cols, x);
    assert forall|i: int| 0 <= i < a.by.len() implies key_of(
        g,
        t,
        #[trigger] a.by[i],
        under[first[k0]].row,
    ) == key_of(g, t, a.by[i], under[first[k]].row) by {
        assert(joins::both_have(e(fields[i]), rows[k0](a.by[i])));
        assert(joins::both_have(e(fields[i]), rows[k](a.by[i])));
        lemma_one_key_of(g, s, t, fields[i], a.by[i], x, under[first[k0]].row, rows[k0]);
        lemma_one_key_of(g, s, t, fields[i], a.by[i], x, under[first[k]].row, rows[k]);
    }
}

} // verus!
