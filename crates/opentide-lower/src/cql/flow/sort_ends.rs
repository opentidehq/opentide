//! A `keep` of the first rows by the key of the time is behind what `head()` and
//! `tail()` give.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Text, Value, key, keys, then, turned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::orders::{all_dated, dated, headed, tailed};
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::{self, sorted_before, stand};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events, there};
#[cfg(verus_keep_ghost)]
use super::sort_page::{
    keyed, keyed_by_time, lemma_numbers, missing_first, page_order, profiled, texts_first,
};
#[cfg(verus_keep_ghost)]
use super::sort_rows::sorts_said_as;
#[cfg(verus_keep_ghost)]
use super::sorts::{by_sources, seen};
#[cfg(verus_keep_ghost)]
use super::ways::{
    Way, all_of, all_parts, all_values, by_keys, in_columns, in_letters, number_key, parts,
    values_of,
};
#[cfg(verus_keep_ghost)]
use super::{
    By, May, Says, Shape, all_alike, arranged, asked, behind, event_of, events, firsts, fit, flows,
    in_turn, sits,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_sorted_order, lemma_stands_order, stands};

verus! {

/// The key of the time, `ascending` or not.
pub(in crate::cql) open spec fn time_key(field: Text, ascending: bool) -> Seq<rows::By> {
    seq![rows::By { field, ascending, read: rows::ReadAs::Number }]
}

/// The same way, the other way round.
pub(in crate::cql) open spec fn other_way(ways: Seq<Way>) -> Seq<Way> {
    seq![(ways[0].0, !ways[0].1, ways[0].2, ways[0].3)]
}

/// Of two dated events that have a time, the one that the key of the time puts
/// first is not the newer one, or not the older one.
pub(in crate::cql) proof fn lemma_newer(
    g: Ground,
    field: Text,
    ascending: bool,
    ways: Seq<Way>,
    a: Event,
    b: Event,
)
    requires
        dated(field, a),
        dated(field, b),
        there(rows::time_of(a)),
        there(rows::time_of(b)),
        field == "@timestamp"@ || field == "@ingesttimestamp"@,
        page_order(time_key(field, ascending), ways)(g, a, b),
    ensures
        ascending ==> rows::not_newer(a, b),
        !ascending ==> rows::not_newer(b, a),
{
    reveal_strlit("@timestamp");
    reveal_strlit("@ingesttimestamp");
    let by = time_key(field, ascending);
    assert(rows::time_of(a) == super::super::stages::number_of(a(field)));
    assert(rows::time_of(b) == super::super::stages::number_of(b(field)));
    assert(super::super::stages::read::orders::compared_by(by, a));
    assert(super::super::stages::read::orders::compared_by(by, b));
    let q = profiled(g.env);
    let (mf, tf) = (missing_first(g.env, ways), texts_first(g.env, ways));
    assert(sorted_before(q, by, mf, tf, a, b));
    reveal_with_fuel(rows::by_fields, 2);
    let here = rows::by_field(q, by, mf, tf, a, b, 0);
    assert(rows::by_fields(q, by, mf, tf, a, b, 0) == then(here, Order::Tied));
    assert(!(here is After));
    let (x, y) = (rows::time_of(a), rows::time_of(b));
    let (kx, ky) = (key(x), key(y));
    lemma_stands_order(seq![(Dir::Asc, Place::Last)], seq![kx], seq![ky], seq![ky]);
    reveal_with_fuel(stands, 2);
    if !ascending {
        assert(keys(ky, kx) == turned(keys(kx, ky)));
    }
}

/// The first of dated events by the key of the time are the newest of them, the
/// newest first.
pub(in crate::cql) proof fn lemma_newest(
    g: Ground,
    field: Text,
    ways: Seq<Way>,
    limit: nat,
    before: Events,
    made: Events,
)
    requires
        field == "@timestamp"@ || field == "@ingesttimestamp"@,
        firsts(page_order(time_key(field, false), ways), limit)(g, before, made),
        all_dated(field, before),
        rows::all_timed(before),
    ensures
        rows::newest_of(before, limit, made),
{
    lemma_ends_first(g, field, false, ways, limit, before, made);
}

/// The first by the key of the time are the first by `not_newer`, one way or the
/// other.
pub(in crate::cql) proof fn lemma_ends_first(
    g: Ground,
    field: Text,
    ascending: bool,
    ways: Seq<Way>,
    limit: nat,
    before: Events,
    made: Events,
)
    requires
        field == "@timestamp"@ || field == "@ingesttimestamp"@,
        firsts(page_order(time_key(field, ascending), ways), limit)(g, before, made),
        all_dated(field, before),
        rows::all_timed(before),
    ensures
        ascending ==> rows::first_of(
            before,
            |a: Event, b: Event| rows::not_newer(a, b),
            limit,
            made,
        ),
        !ascending ==> rows::first_of(
            before,
            |a: Event, b: Event| rows::not_newer(b, a),
            limit,
            made,
        ),
{
    let is = page_order(time_key(field, ascending), ways);
    let one = |a: Event, b: Event| is(g, a, b);
    let older = |a: Event, b: Event| rows::not_newer(a, b);
    let newer = |a: Event, b: Event| rows::not_newer(b, a);
    assert(rows::first_of(before, one, limit, made));
    let order = choose|order: Seq<int>|
        #![trigger is_order(order, before.len())]
        {
            &&& is_order(order, before.len())
            &&& forall|i: int, j: int|
                0 <= i < j < order.len() ==> one(
                    before[#[trigger] order[i]],
                    before[#[trigger] order[j]],
                )
            &&& made =~= Seq::new(rows::fewer(limit, before.len()), |i: int| before[order[i]])
        };
    assert forall|i: int, j: int| 0 <= i < j < order.len() implies {
        &&& ascending ==> older(before[#[trigger] order[i]], before[#[trigger] order[j]])
        &&& !ascending ==> newer(before[order[i]], before[order[j]])
    } by {
        let (x, y) = (order[i], order[j]);
        assert(0 <= x < before.len() && 0 <= y < before.len());
        assert(one(before[x], before[y]));
        assert(dated(field, before[x]) && dated(field, before[y]));
        assert(there(rows::time_of(before[x])) && there(rows::time_of(before[y])));
        lemma_newer(g, field, ascending, ways, before[x], before[y]);
    }
    assert(is_order(order, before.len()));
}

/// The first by the key of the time, the oldest first, are what `head()` gives.
pub(in crate::cql) proof fn lemma_headed(
    g: Ground,
    field: Text,
    ways: Seq<Way>,
    limit: nat,
    before: Events,
    made: Events,
)
    requires
        field == "@timestamp"@ || field == "@ingesttimestamp"@,
        firsts(page_order(time_key(field, true), ways), limit)(g, before, made),
    ensures
        headed(field, limit)(g, before, made),
{
    if all_dated(field, before) && rows::all_timed(before) {
        lemma_ends_first(g, field, true, ways, limit, before, made);
    }
}

/// The first by it, the newest first, are what `tail()` gives.
pub(in crate::cql) proof fn lemma_tailed(
    g: Ground,
    field: Text,
    ways: Seq<Way>,
    limit: nat,
    before: Events,
    made: Events,
)
    requires
        field == "@timestamp"@ || field == "@ingesttimestamp"@,
        firsts(page_order(time_key(field, false), ways), limit)(g, before, made),
    ensures
        tailed(field, limit)(g, before, made),
{
    if all_dated(field, before) && rows::all_timed(before) {
        lemma_newest(g, field, ways, limit, before, made);
        assert(rows::tail(rows_asked(g), before, limit, made));
    }
}

/// What the keys say of rows one way round, they say the other way round too.
pub(in crate::cql) proof fn lemma_said_other_way(
    s: Shape,
    field: Text,
    ways: Seq<Way>,
    sources: Seq<Says>,
    timed: bool,
    view: spec_fn(Event) -> Event,
)
    requires
        ways.len() == 1,
        sources.len() == 1,
        sorts_said_as(s, time_key(field, true), ways, sources, timed, view),
    ensures
        sorts_said_as(s, time_key(field, false), other_way(ways), sources, timed, view),
{
    let (up, down) = (time_key(field, true), time_key(field, false));
    let turn = other_way(ways);
    assert forall|g: Ground, row: Record, k: int|
        #![trigger sources[k](asked(g, s.query, s.cols, row)), fit(g, s, row), down[k]]
        fit(g, s, row) && 0 <= k < down.len() && super::super::stages::read::orders::compared_by(
            down,
            view(event_of(g, s.query, s.cols, row)),
        ) implies ({
        let has = sources[k](asked(g, s.query, s.cols, row));
        let x = view(event_of(g, s.query, s.cols, row))(down[k].field);
        if timed && k == down.len() - 1 {
            keyed_by_time(down[k], turn[k], has, x)
        } else {
            keyed(down[k], turn[k], has, x)
        }
    }) by {
        let e = view(event_of(g, s.query, s.cols, row));
        assert forall|i: int| 0 <= i < up.len() implies super::super::stages::read::orders::plain(
            e((#[trigger] up[i]).field),
        ) by {
            assert(down[i].field == up[i].field);
        }
        assert(super::super::stages::read::orders::compared_by(up, e));
        assert(up[k].field == down[k].field);
    }
}

/// The order of the keys the other way round is that of the ways turned.
pub(in crate::cql) proof fn lemma_back_is_turned(s: Shape, ways: Seq<Way>, sources: Seq<Says>)
    requires
        ways.len() == 1,
    ensures
        by_sources(s.query, s.cols, ways, true, sources) == by_sources(
            s.query,
            s.cols,
            other_way(ways),
            false,
            sources,
        ),
{
    let turn = other_way(ways);
    assert forall|e: Env, seen: Seq<Value>| #[trigger]
        all_of(e, ways, seen) == all_of(e, turn, seen) && all_parts(e, ways, true) == all_parts(
            e,
            turn,
            false,
        ) by {
        lemma_one_way(e, ways, seen, true);
        lemma_one_way(e, turn, seen, false);
        assert(values_of(e, ways[0], seen.last()) == values_of(e, turn[0], seen.last()));
        assert(parts(e, ways[0], true) =~= parts(e, turn[0], false));
    }
    assert(by_sources(s.query, s.cols, ways, true, sources) =~= by_sources(
        s.query,
        s.cols,
        turn,
        false,
        sources,
    ));
}

/// The values and parts of a single way.
pub(in crate::cql) proof fn lemma_one_way(e: Env, ways: Seq<Way>, seen: Seq<Value>, back: bool)
    requires
        ways.len() == 1,
    ensures
        all_of(e, ways, seen) == values_of(e, ways[0], seen.last()),
        all_parts(e, ways, back) == parts(e, ways[0], back),
{
    hide(values_of);
    hide(parts);
    reveal_with_fuel(all_of, 2);
    reveal_with_fuel(all_parts, 2);
    assert(ways.drop_last().len() == 0);
    assert(all_of(e, ways, seen) =~= values_of(e, ways[0], seen.last()));
    assert(all_parts(e, ways, back) =~= parts(e, ways[0], back));
}

} // verus!
