//! Where every field is sorted as text, the order of the keys is the order that the
//! page of `sort()` says (`stages::rows::sort`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Value, keys, then};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::Asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::{self, ReadAs, by_field, by_fields, sorted_before, stand};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::super::transform::Compared;
#[cfg(verus_keep_ghost)]
use super::Says;
#[cfg(verus_keep_ghost)]
use super::sorts::{by_sources, seen};
#[cfg(verus_keep_ghost)]
use super::ways::{Way, all_of, all_parts, lemma_as_many, missing_at, parts, values_of};
#[cfg(verus_keep_ghost)]
use super::{Before, Shape, asked, event_of, firsts, fit, stands_as};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use crate::told::rows::stands;
#[cfg(verus_keep_ghost)]
use crate::told::second;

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

/// A value that a sort as text takes as the page does: none, or one that has a text.
pub(in crate::cql) open spec fn said(v: Value) -> bool {
    v is Missing || (!(v is List) && !(v is Map) && as_text(v) is Some)
}

/// What is asked where only the profile counts.
pub(in crate::cql) open spec fn profiled(e: Env) -> Asked {
    Asked { env: e, ..arbitrary() }
}

/// Where the rows without the field stand, for each key.
pub(in crate::cql) open spec fn missing_first(e: Env, ways: Seq<Way>) -> Seq<bool> {
    ways.map_values(|way: Way| missing_at(e, way) is First)
}

/// Where the values that are no numbers stand, which a sort as text never asks.
pub(in crate::cql) open spec fn texts_first(e: Env, ways: Seq<Way>) -> Seq<bool> {
    ways.map_values(|way: Way| !second(e, "cql:sort_text"@))
}

/// The order of `sort()` with these fields, the rows without one where the keys put
/// them.
pub(in crate::cql) open spec fn page_order(by: Seq<rows::By>, ways: Seq<Way>) -> Before {
    |g: Ground, a: Event, b: Event|
        sorted_before(
            profiled(g.env),
            by,
            missing_first(g.env, ways),
            texts_first(g.env, ways),
            a,
            b,
        )
}

/// Whether a key sorts the field of `by` as text, the same way round.
pub(in crate::cql) open spec fn text_key(by: rows::By, way: Way) -> bool {
    way.2 == Compared::Texts && by.read == ReadAs::Text && by.ascending == !way.1
}

/// The keys of one field stand two values as the page does.
proof fn lemma_one_field(e: Env, field: rows::By, way: Way, x: Value, y: Value)
    requires
        text_key(field, way),
        said(x),
        said(y),
    ensures
        parts(e, way, false).len() == 1,
        values_of(e, way, x).len() == 1,
        values_of(e, way, y).len() == 1,
        stands(
            parts(e, way, false),
            as_keys(values_of(e, way, x)),
            as_keys(values_of(e, way, y)),
            1,
        ) == stand(
            profiled(e),
            ReadAs::Text,
            field.ascending,
            missing_at(e, way) is First,
            !second(e, "cql:sort_text"@),
            x,
            y,
        ),
{
    hide(keys);
    reveal_with_fuel(stands, 2);
    lemma_letters(e, x);
    lemma_letters(e, y);
}

/// The key of a value said is the key of the text the page compares.
proof fn lemma_letters(e: Env, v: Value)
    requires
        said(v),
    ensures
        v is Missing ==> super::ways::in_letters(e, v) is Missing,
        !(v is Missing) ==> super::ways::in_letters(e, v) == Value::Str(
            rows::folded(profiled(e), v),
        ),
{
}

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

/// The keys of the first `n` fields stand two rows as those fields stand their
/// events.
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
        forall|k: int| 0 <= k < by.len() ==> text_key(#[trigger] by[k], ways[k]),
        forall|k: int| 0 <= k < by.len() ==> said(#[trigger] left[k]) && left[k] == a(by[k].field),
        forall|k: int|
            0 <= k < by.len() ==> said(#[trigger] right[k]) && right[k] == b(by[k].field),
    ensures
        ({
            let some = ways.take(n as int);
            let p = all_parts(e, some, false);
            stands(
                p,
                as_keys(all_of(e, some, left.take(n as int))),
                as_keys(all_of(e, some, right.take(n as int))),
                p.len(),
            ) == upto(e, by, ways, a, b, n)
        }),
    decreases n,
{
    hide(stand);
    hide(values_of);
    hide(parts);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_keys_upto(e, by, ways, left, right, a, b, m);
        let (some, less) = (ways.take(n as int), ways.take(m as int));
        assert(some.drop_last() =~= less);
        assert(left.take(n as int).drop_last() =~= left.take(m as int));
        assert(right.take(n as int).drop_last() =~= right.take(m as int));
        let way = ways[m as int];
        let (x, y) = (left[m as int], right[m as int]);
        assert(text_key(by[m as int], way));
        lemma_one_field(e, by[m as int], way, x, y);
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
            1,
        );
        assert(as_keys(l + values_of(e, way, x)) =~= as_keys(l) + as_keys(values_of(e, way, x)));
        assert(as_keys(r + values_of(e, way, y)) =~= as_keys(r) + as_keys(values_of(e, way, y)));
    }
}

/// Whether what the keys are made from is what the events of a flow have in the fields
/// sorted by, and is taken as the page takes it.
pub(in crate::cql) open spec fn sorts_said(
    s: Shape,
    by: Seq<rows::By>,
    sources: Seq<Says>,
) -> bool {
    forall|g: Ground, row: Record, k: int|
        #![trigger sources[k](asked(g, s.query, s.cols, row)), fit(g, s, row), by[k]]
        fit(g, s, row) && 0 <= k < by.len() ==> {
            let has = sources[k](asked(g, s.query, s.cols, row));
            said(has) && has == event_of(g, s.query, s.cols, row)(by[k].field)
        }
}

/// Rows that stand by the keys stand as `sort()` has their events, where each field is
/// sorted as text.
pub(in crate::cql) proof fn lemma_texts_stand_as(
    s: Shape,
    by: Seq<rows::By>,
    ways: Seq<Way>,
    sources: Seq<Says>,
)
    requires
        ways.len() == by.len(),
        sources.len() == by.len(),
        forall|k: int| 0 <= k < by.len() ==> text_key(#[trigger] by[k], ways[k]),
        sorts_said(s, by, sources),
    ensures
        stands_as(s, by_sources(s.query, s.cols, ways, false, sources), page_order(by, ways)),
{
    let rows_by = by_sources(s.query, s.cols, ways, false, sources);
    let is = page_order(by, ways);
    assert forall|g: Ground, a: Record, b: Record| #[trigger]
        rows_by(g, a, b) && fit(g, s, a) && fit(g, s, b) implies is(
        g,
        event_of(g, s.query, s.cols, a),
        event_of(g, s.query, s.cols, b),
    ) by {
        lemma_two_rows(g, s, by, ways, sources, a, b);
    }
}

/// The same for two rows.
proof fn lemma_two_rows(
    g: Ground,
    s: Shape,
    by: Seq<rows::By>,
    ways: Seq<Way>,
    sources: Seq<Says>,
    a: Record,
    b: Record,
)
    requires
        ways.len() == by.len(),
        sources.len() == by.len(),
        forall|k: int| 0 <= k < by.len() ==> text_key(#[trigger] by[k], ways[k]),
        sorts_said(s, by, sources),
        by_sources(s.query, s.cols, ways, false, sources)(g, a, b),
        fit(g, s, a),
        fit(g, s, b),
    ensures
        page_order(by, ways)(g, event_of(g, s.query, s.cols, a), event_of(g, s.query, s.cols, b)),
{
    hide(stand);
    hide(values_of);
    hide(parts);
    hide(event_of);
    hide(fit);
    let e = g.env;
    let left = seen(sources, asked(g, s.query, s.cols, a));
    let right = seen(sources, asked(g, s.query, s.cols, b));
    let (x, y) = (event_of(g, s.query, s.cols, a), event_of(g, s.query, s.cols, b));
    let n = by.len();
    assert forall|k: int| 0 <= k < n implies said(#[trigger] left[k]) && left[k] == x(
        by[k].field,
    ) by {
        assert(left[k] == sources[k](asked(g, s.query, s.cols, a)));
    }
    assert forall|k: int| 0 <= k < n implies said(#[trigger] right[k]) && right[k] == y(
        by[k].field,
    ) by {
        assert(right[k] == sources[k](asked(g, s.query, s.cols, b)));
    }
    lemma_keys_upto(e, by, ways, left, right, x, y, n);
    assert(ways.take(n as int) =~= ways);
    assert(left.take(n as int) =~= left);
    assert(right.take(n as int) =~= right);
    lemma_as_many(e, ways, false, left);
    lemma_upto(e, by, ways, x, y, n);
    assert(by_fields(profiled(e), by, missing_first(e, ways), texts_first(e, ways), x, y, n)
        == Order::Tied);
}

/// The first rows in the order of the keys are what `sort()` gives.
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
        forall|k: int| 0 <= k < by.len() ==> text_key(#[trigger] by[k], ways[k]),
        firsts(page_order(by, ways), limit)(g, before, after),
    ensures
        rows::sort(profiled(g.env), before, by, limit, after),
{
    hide(rows::first_of);
    let (mf, tf) = (missing_first(g.env, ways), texts_first(g.env, ways));
    let is = page_order(by, ways);
    let one = |a: Event, b: Event| is(g, a, b);
    let other = |a: Event, b: Event| sorted_before(profiled(g.env), by, mf, tf, a, b);
    assert(one =~= other);
    assert(rows::placed(profiled(g.env), by, mf, tf));
}

} // verus!
