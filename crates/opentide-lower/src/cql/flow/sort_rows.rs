//! The order of the keys is the order that the page of `sort()` says
//! (`stages::rows::sort`), field after field.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::held::{laid_out, numeral};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Layout, column_of, field, is_number, last_open, millis, read};
#[cfg(verus_keep_ghost)]
use super::super::stages::Asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::orders::{all_compared, compared_by, plain};
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::{self, by_field, by_fields, sorted_before, stand};
#[cfg(verus_keep_ghost)]
use super::super::stages::there;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::super::steps::sorts::keys_said;
#[cfg(verus_keep_ghost)]
use super::super::transform::By as Named;
#[cfg(verus_keep_ghost)]
use super::Says;
#[cfg(verus_keep_ghost)]
use super::columns::lemma_reads;
#[cfg(verus_keep_ghost)]
use super::sort_keys::{key_of, keys_of, timed, timed_key};
#[cfg(verus_keep_ghost)]
use super::sort_page::*;
#[cfg(verus_keep_ghost)]
use super::sorts::{by_sources, seen};
#[cfg(verus_keep_ghost)]
use super::ways::{Way, all_of, all_parts, lemma_as_many, parts, values_of};
#[cfg(verus_keep_ghost)]
use super::{Before, Shape, asked, event_of, firsts, fit, stands_as};
#[cfg(verus_keep_ghost)]
use super::{a_time, sound};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use crate::told::rows::stands;
#[cfg(verus_keep_ghost)]
use crate::told::second;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Text, Value, keys, then};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

verus! {

/// Keys after others decide only where those tie.
proof fn lemma_stands_split(
    p: Seq<(Dir, Place)>,
    r: Seq<(Dir, Place)>,
    a: Seq<Key>,
    x: Seq<Key>,
    b: Seq<Key>,
    y: Seq<Key>,
    n: nat,
)
    requires
        a.len() == p.len(),
        b.len() == p.len(),
        x.len() == r.len(),
        y.len() == r.len(),
        n <= r.len(),
    ensures
        stands(p + r, a + x, b + y, p.len() + n) == then(
            stands(p, a, b, p.len()),
            stands(r, x, y, n),
        ),
    decreases n,
{
    hide(keys);
    if n == 0 {
        lemma_stands_prefix(p, r, a, x, b, y, p.len());
    } else {
        lemma_stands_split(p, r, a, x, b, y, (n - 1) as nat);
        let i = p.len() + n - 1;
        assert((p + r)[i] == r[n - 1]);
        assert((a + x)[i] == x[n - 1]);
        assert((b + y)[i] == y[n - 1]);
    }
}

/// What comes after some keys has no say in how they stand.
proof fn lemma_stands_prefix(
    p: Seq<(Dir, Place)>,
    r: Seq<(Dir, Place)>,
    a: Seq<Key>,
    x: Seq<Key>,
    b: Seq<Key>,
    y: Seq<Key>,
    n: nat,
)
    requires
        a.len() == p.len(),
        b.len() == p.len(),
        n <= p.len(),
    ensures
        stands(p + r, a + x, b + y, n) == stands(p, a, b, n),
    decreases n,
{
    hide(keys);
    if n > 0 {
        lemma_stands_prefix(p, r, a, x, b, y, (n - 1) as nat);
        assert((p + r)[n - 1] == p[n - 1]);
        assert((a + x)[n - 1] == a[n - 1]);
        assert((b + y)[n - 1] == b[n - 1]);
    }
}

// ---- All fields
/// The keys of the first `n` fields, and the fields themselves.
spec fn upto(e: Env, by: Seq<rows::By>, ways: Seq<Way>, a: Event, b: Event, n: nat) -> Order
    decreases n,
{
    if n == 0 {
        Order::Tied
    } else {
        then(
            upto(e, by, ways, a, b, (n - 1) as nat),
            by_field(profiled(e), by, missing_first(e, ways), texts_first(e, ways), a, b, n - 1),
        )
    }
}

/// The first fields and then the rest are all the fields.
proof fn lemma_upto(e: Env, by: Seq<rows::By>, ways: Seq<Way>, a: Event, b: Event, n: nat)
    requires
        n <= by.len(),
    ensures
        by_fields(profiled(e), by, missing_first(e, ways), texts_first(e, ways), a, b, 0) == then(
            upto(e, by, ways, a, b, n),
            by_fields(profiled(e), by, missing_first(e, ways), texts_first(e, ways), a, b, n),
        ),
    decreases n,
{
    hide(stand);
    if n > 0 {
        lemma_upto(e, by, ways, a, b, (n - 1) as nat);
    }
}

/// The keys of one field more stand two rows by those before and then by that field.
proof fn lemma_one_more(e: Env, ways: Seq<Way>, left: Seq<Value>, right: Seq<Value>, n: nat)
    requires
        0 < n <= ways.len(),
        left.len() == ways.len(),
        right.len() == ways.len(),
    ensures
        keyed_upto(e, ways, left, right, n) == then(
            keyed_upto(e, ways, left, right, (n - 1) as nat),
            coded(e, ways[n - 1], left[n - 1], right[n - 1]),
        ),
{
    hide(values_of);
    hide(parts);
    let m = (n - 1) as nat;
    let (some, less) = (ways.take(n as int), ways.take(m as int));
    assert(some.drop_last() =~= less);
    assert(left.take(n as int).drop_last() =~= left.take(m as int));
    assert(right.take(n as int).drop_last() =~= right.take(m as int));
    let way = ways[m as int];
    let (x, y) = (left[m as int], right[m as int]);
    lemma_one_length(e, way, x);
    lemma_one_length(e, way, y);
    lemma_as_many(e, less, false, left.take(m as int));
    lemma_as_many(e, less, false, right.take(m as int));
    let p = all_parts(e, less, false);
    let l = all_of(e, less, left.take(m as int));
    let r = all_of(e, less, right.take(m as int));
    lemma_stands_split(
        p,
        parts(e, way, false),
        as_keys(l),
        as_keys(values_of(e, way, x)),
        as_keys(r),
        as_keys(values_of(e, way, y)),
        parts(e, way, false).len(),
    );
    assert(as_keys(l + values_of(e, way, x)) =~= as_keys(l) + as_keys(values_of(e, way, x)));
    assert(as_keys(r + values_of(e, way, y)) =~= as_keys(r) + as_keys(values_of(e, way, y)));
}

/// How the keys of the first `n` fields stand two rows.
spec fn keyed_upto(e: Env, ways: Seq<Way>, left: Seq<Value>, right: Seq<Value>, n: nat) -> Order {
    let p = all_parts(e, ways.take(n as int), false);
    stands(
        p,
        as_keys(all_of(e, ways.take(n as int), left.take(n as int))),
        as_keys(all_of(e, ways.take(n as int), right.take(n as int))),
        p.len(),
    )
}

/// Where each of the first `n` fields stands as the page has it, so do all of them.
proof fn lemma_keys_upto(
    e: Env,
    by: Seq<rows::By>,
    ways: Seq<Way>,
    left: Seq<Value>,
    right: Seq<Value>,
    a: Event,
    b: Event,
    n: nat,
)
    requires
        ways.len() == by.len(),
        left.len() == by.len(),
        right.len() == by.len(),
        n <= by.len(),
        forall|k: int|
            0 <= k < n ==> #[trigger] coded(e, ways[k], left[k], right[k]) == by_field(
                profiled(e),
                by,
                missing_first(e, ways),
                texts_first(e, ways),
                a,
                b,
                k,
            ),
    ensures
        keyed_upto(e, ways, left, right, n) == upto(e, by, ways, a, b, n),
    decreases n,
{
    hide(stand);
    hide(coded);
    if n == 0 {
        assert(ways.take(0) =~= Seq::empty());
    } else {
        lemma_keys_upto(e, by, ways, left, right, a, b, (n - 1) as nat);
        lemma_one_more(e, ways, left, right, n);
        assert(coded(e, ways[n - 1], left[n - 1], right[n - 1]) == by_field(
            profiled(e),
            by,
            missing_first(e, ways),
            texts_first(e, ways),
            a,
            b,
            n - 1,
        ));
    }
}

/// Whether what the keys are made from is what the events of a flow have in the fields
/// sorted by, and is taken as the page takes it. `timed` says that the last key goes
/// by the time itself.
pub(in crate::cql) open spec fn sorts_said(
    s: Shape,
    by: Seq<rows::By>,
    ways: Seq<Way>,
    sources: Seq<Says>,
    timed: bool,
) -> bool {
    sorts_said_as(s, by, ways, sources, timed, plain_view())
}

/// How an order sees an event.
pub type SeenAs = spec_fn(Event) -> Event;

/// An event as it is.
pub(in crate::cql) open spec fn plain_view() -> spec_fn(Event) -> Event {
    |e: Event| e
}

/// The order of two events as a view of them has it: what `head()` and `tail()` go by is
/// the first of two times that is there, which is no field of the event.
pub(in crate::cql) open spec fn viewed(is: Before, view: spec_fn(Event) -> Event) -> Before {
    |g: Ground, a: Event, b: Event| is(g, view(a), view(b))
}

/// The same of the events as `view` has them.
pub(in crate::cql) open spec fn sorts_said_as(
    s: Shape,
    by: Seq<rows::By>,
    ways: Seq<Way>,
    sources: Seq<Says>,
    timed: bool,
    view: spec_fn(Event) -> Event,
) -> bool {
    &&& timed ==> by.len() > 0 && by.last().field == "@timestamp"@
    &&& forall|g: Ground, row: Record, k: int|
        #![trigger sources[k](asked(g, s.query, s.cols, row)), fit(g, s, row), by[k]]
        fit(g, s, row) && 0 <= k < by.len() && compared_by(
            by,
            view(event_of(g, s.query, s.cols, row)),
        ) ==> {
            let has = sources[k](asked(g, s.query, s.cols, row));
            let x = view(event_of(g, s.query, s.cols, row))(by[k].field);
            if timed && k == by.len() - 1 {
                keyed_by_time(by[k], ways[k], has, x)
            } else {
                keyed(by[k], ways[k], has, x)
            }
        }
}

/// Rows that stand by the keys stand as `sort()` has their events.
pub(in crate::cql) proof fn lemma_keys_stand_as(
    s: Shape,
    by: Seq<rows::By>,
    ways: Seq<Way>,
    sources: Seq<Says>,
    timed: bool,
)
    requires
        ways.len() == by.len(),
        sources.len() == by.len(),
        sorts_said(s, by, ways, sources, timed),
    ensures
        stands_as(s, by_sources(s.query, s.cols, ways, false, sources), page_order(by, ways)),
{
    lemma_keys_stand_as_viewed(s, by, ways, sources, timed, plain_view());
    assert(viewed(page_order(by, ways), plain_view()) =~= page_order(by, ways));
}

/// The same of the events as `view` has them.
pub(in crate::cql) proof fn lemma_keys_stand_as_viewed(
    s: Shape,
    by: Seq<rows::By>,
    ways: Seq<Way>,
    sources: Seq<Says>,
    timed: bool,
    view: spec_fn(Event) -> Event,
)
    requires
        ways.len() == by.len(),
        sources.len() == by.len(),
        sorts_said_as(s, by, ways, sources, timed, view),
    ensures
        stands_as(
            s,
            by_sources(s.query, s.cols, ways, false, sources),
            viewed(page_order(by, ways), view),
        ),
{
    let rows_by = by_sources(s.query, s.cols, ways, false, sources);
    let is = viewed(page_order(by, ways), view);
    assert forall|g: Ground, a: Record, b: Record| #[trigger]
        rows_by(g, a, b) && fit(g, s, a) && fit(g, s, b) implies is(
        g,
        event_of(g, s.query, s.cols, a),
        event_of(g, s.query, s.cols, b),
    ) by {
        if compared_by(by, view(event_of(g, s.query, s.cols, a))) && compared_by(
            by,
            view(event_of(g, s.query, s.cols, b)),
        ) {
            lemma_two_rows(g, s, by, ways, sources, timed, view, a, b);
        }
    }
}

/// The same for two rows.
proof fn lemma_two_rows(
    g: Ground,
    s: Shape,
    by: Seq<rows::By>,
    ways: Seq<Way>,
    sources: Seq<Says>,
    timed: bool,
    view: spec_fn(Event) -> Event,
    a: Record,
    b: Record,
)
    requires
        ways.len() == by.len(),
        sources.len() == by.len(),
        sorts_said_as(s, by, ways, sources, timed, view),
        by_sources(s.query, s.cols, ways, false, sources)(g, a, b),
        fit(g, s, a),
        fit(g, s, b),
        compared_by(by, view(event_of(g, s.query, s.cols, a))),
        compared_by(by, view(event_of(g, s.query, s.cols, b))),
    ensures
        sorted_before(
            profiled(g.env),
            by,
            missing_first(g.env, ways),
            texts_first(g.env, ways),
            view(event_of(g, s.query, s.cols, a)),
            view(event_of(g, s.query, s.cols, b)),
        ),
{
    hide(stand);
    hide(values_of);
    hide(parts);
    hide(event_of);
    hide(fit);
    hide(compared_by);
    let e = g.env;
    let left = seen(sources, asked(g, s.query, s.cols, a));
    let right = seen(sources, asked(g, s.query, s.cols, b));
    let (x, y) = (view(event_of(g, s.query, s.cols, a)), view(event_of(g, s.query, s.cols, b)));
    let n = by.len();
    // The fields before the last, or all of them, stand exactly.
    let exact: nat = if timed {
        (n - 1) as nat
    } else {
        n
    };
    assert forall|k: int| 0 <= k < exact implies #[trigger] coded(e, ways[k], left[k], right[k])
        == by_field(profiled(e), by, missing_first(e, ways), texts_first(e, ways), x, y, k) by {
        assert(left[k] == sources[k](asked(g, s.query, s.cols, a)));
        assert(right[k] == sources[k](asked(g, s.query, s.cols, b)));
        assert(keyed(by[k], ways[k], left[k], x(by[k].field)));
        assert(keyed(by[k], ways[k], right[k], y(by[k].field)));
        lemma_one_field(e, by[k], ways[k], left[k], right[k]);
        reveal(paged);
    }
    lemma_keys_upto(e, by, ways, left, right, x, y, exact);
    lemma_upto(e, by, ways, x, y, exact);
    assert(ways.take(n as int) =~= ways);
    assert(left.take(n as int) =~= left);
    assert(right.take(n as int) =~= right);
    lemma_as_many(e, ways, false, left);
    assert(!(keyed_upto(e, ways, left, right, n) is After));
    if timed {
        let k = n - 1;
        assert(left[k] == sources[k](asked(g, s.query, s.cols, a)));
        assert(right[k] == sources[k](asked(g, s.query, s.cols, b)));
        assert(keyed_by_time(by[k], ways[k], left[k], x(by[k].field)));
        assert(keyed_by_time(by[k], ways[k], right[k], y(by[k].field)));
        lemma_time_field(e, by[k], ways[k], left[k], right[k], x(by[k].field), y(by[k].field));
        lemma_one_more(e, ways, left, right, n);
        assert(by_fields(profiled(e), by, missing_first(e, ways), texts_first(e, ways), x, y, n)
            == Order::Tied);
        assert(by_fields(profiled(e), by, missing_first(e, ways), texts_first(e, ways), x, y, exact)
            == then(
            by_field(profiled(e), by, missing_first(e, ways), texts_first(e, ways), x, y, k),
            Order::Tied,
        ));
        reveal(paged);
    } else {
        assert(by_fields(profiled(e), by, missing_first(e, ways), texts_first(e, ways), x, y, n)
            == Order::Tied);
    }
}

/// Which of two values stands first says nothing of the query but what its profile
/// leaves open.
proof fn lemma_asked_alike(
    q: Asked,
    r: Asked,
    by: Seq<rows::By>,
    mf: Seq<bool>,
    tf: Seq<bool>,
    a: Event,
    b: Event,
    k: nat,
)
    requires
        q.env == r.env,
    ensures
        by_fields(q, by, mf, tf, a, b, k) == by_fields(r, by, mf, tf, a, b, k),
    decreases by.len() - k,
{
    if k < by.len() {
        lemma_asked_alike(q, r, by, mf, tf, a, b, k + 1);
        assert(by_field(q, by, mf, tf, a, b, k as int) == by_field(r, by, mf, tf, a, b, k as int));
    }
}

/// The first rows in the order of the keys are what `sort()` gives, of events that
/// have what it compares.
pub(in crate::cql) proof fn lemma_sorts(
    g: Ground,
    by: Seq<rows::By>,
    ways: Seq<Way>,
    limit: nat,
    before: Events,
    after: Events,
)
    requires
        ways.len() == by.len(),
        all_compared(by, before),
        firsts(page_order(by, ways), limit)(g, before, after),
    ensures
        rows::sort(rows_asked(g), before, by, limit, after),
{
    hide(sorted_before);
    hide(compared_by);
    let (mf, tf) = (missing_first(g.env, ways), texts_first(g.env, ways));
    let is = page_order(by, ways);
    let one = |a: Event, b: Event| is(g, a, b);
    let other = |a: Event, b: Event| sorted_before(rows_asked(g), by, mf, tf, a, b);
    assert(rows::first_of(before, one, limit, after));
    let order = choose|order: Seq<int>|
        #![trigger is_order(order, before.len())]
        {
            &&& is_order(order, before.len())
            &&& forall|i: int, j: int|
                0 <= i < j < order.len() ==> one(
                    before[#[trigger] order[i]],
                    before[#[trigger] order[j]],
                )
            &&& after =~= Seq::new(rows::fewer(limit, before.len()), |i: int| before[order[i]])
        };
    assert forall|i: int, j: int| 0 <= i < j < order.len() implies other(
        before[#[trigger] order[i]],
        before[#[trigger] order[j]],
    ) by {
        assert(0 <= order[i] < before.len() && 0 <= order[j] < before.len());
        assert(one(before[order[i]], before[order[j]]));
        lemma_asked_alike(
            profiled(g.env),
            rows_asked(g),
            by,
            mf,
            tf,
            before[order[i]],
            before[order[j]],
            0,
        );
        reveal(sorted_before);
    }
    assert(rows::first_of(before, other, limit, after));
    assert(rows::placed(rows_asked(g), by, mf, tf));
}

} // verus!
