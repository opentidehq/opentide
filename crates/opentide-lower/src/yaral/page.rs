//! The rows that `dedup`, and `limit` with `order`, leave: those that the meaning of the
//! query says (`meaning::stages::after`), where each row of the plan below is one of the
//! meaning's (`rows_fit`).
//!
//! Only ghost code: a normal build has none of it.

use opentide_core::ByteSpan;
use opentide_semantics::env::{Env, Scope, Stop, Table, is_order, taken};
use opentide_semantics::equation::keep_is;
use opentide_semantics::json as formal;
use opentide_semantics::keys::{Group, as_keys, those};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{
    Key, Order as Way, Record, Text, Value, key, keys, one, then, turned,
};
use opentide_yaral::reading::{Kind, Limited, Part, Query, Sorted};
use vstd::prelude::*;

use super::boxes::lemma_grows_on;
use super::expr::{covered, gives_value, lemma_same_ready, ready};
use super::fits::{fits, grows, input_grows, lemma_fits_fewer, located, proved_in};
use super::meaning::asked::Asked;
use super::meaning::stages::after::{
    Found, has_picked, is_deduped, is_in_order, is_list_of_event, is_sorted_by, key_on, limited,
    listed_of, listed_value, one_of_each, sorts, stands, unique_on, unique_value,
};
use super::meaning::stages::events::Ctx as Meant;
use super::meaning::{value, value_in};
use super::spelled::Said;
use super::steps::{is_over, keys_read, lemma_keep_read, same_keys};
use super::tail::After;
use super::{Ctx, Lowering};
use crate::form::{Choice, Keys, Order, Term, Unknown, Value as _};
use crate::made::nodes::{lemma_order_key, lemma_set};
use crate::made::{Reads as _, open_json, says_plan, says_term};
use crate::told::fields::lemma_open_option;
use crate::told::groups::one::lemma_ones;
use crate::told::groups::{
    in_a_group, is_grouped, is_some_of, keys_by, lemma_keep_each_on, lemma_one_key_in,
};
use crate::told::rows::{directions, is_sorted, lemma_keep_sorted_on, within};
use crate::told::windowed::ones;
use crate::told::{alike, first_in, gives, second, worth};
use crate::words::{Dir, Place};

verus! {

/// Whether each row of a plan fits what the meaning asks of the row in its place: wherever a
/// node reads it, the columns of the lowering have the meaning's values.
pub(super) open spec fn rows_fit(
    l: Lowering,
    ctx: Ctx,
    w: World,
    at: Scope,
    rows: Table,
    found: Seq<Found>,
) -> bool {
    &&& rows.len() == found.len()
    &&& forall|i: int, here: Scope|
        #![trigger fits(l, ctx, found[i].asked, w, here)]
        0 <= i < rows.len() && within(here, at) && here.row == rows[i].row ==> fits(
            l,
            ctx,
            found[i].asked,
            w,
            here,
        )
}

/// Whether some rows of a plan and some of the meaning are the same ones of these.
pub(super) open spec fn same_picked(
    rows: Table,
    found: Seq<Found>,
    out: Table,
    after: Seq<Found>,
) -> bool {
    exists|which: Seq<int>| #[trigger]
        all_in(which, rows.len()) && out == those(rows, which) && after == which.map_values(
            |i: int| found[i],
        )
}

/// Whether these are places among so many.
pub(super) open spec fn all_in(which: Seq<int>, n: nat) -> bool {
    forall|i: int| 0 <= i < which.len() ==> 0 <= #[trigger] which[i] < n
}

/// Rows that are picked alike fit as they did.
pub(super) proof fn lemma_picked_fit(
    l: Lowering,
    ctx: Ctx,
    w: World,
    at: Scope,
    rows: Table,
    found: Seq<Found>,
    out: Table,
    after: Seq<Found>,
)
    requires
        rows_fit(l, ctx, w, at, rows, found),
        same_picked(rows, found, out, after),
    ensures
        rows_fit(l, ctx, w, at, out, after),
{
    let which = choose|which: Seq<int>| #[trigger]
        all_in(which, rows.len()) && out == those(rows, which) && after == which.map_values(
            |i: int| found[i],
        );
    assert forall|i: int, here: Scope|
        #![trigger fits(l, ctx, after[i].asked, w, here)]
        0 <= i < out.len() && within(here, at) && here.row == out[i].row implies fits(
        l,
        ctx,
        after[i].asked,
        w,
        here,
    ) by {
        let k = which[i];
        assert(after[i] == found[k]);
        assert(out[i] == rows[k]);
        assert(fits(l, ctx, found[k].asked, w, here));
    }
}

/// Whether the environment has a search keep the letters of its keys, or this is no search:
/// a search may group its rows by the text in lower case, which no page settles.
pub(super) open spec fn keeps_case(l: Lowering, w: World) -> bool {
    !l.search || !second(w.env, "yaral:search_case"@)
}

/// Whether each of some terms is worth its part of the query on every row that fits, where
/// the part is ready in the lowering that read it first; of keys (`cased`), where their
/// letters are kept.
pub(super) open spec fn terms_worth(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    terms: Seq<Term>,
    parts: Seq<Part>,
    cased: bool,
) -> bool {
    &&& terms.len() == parts.len()
    &&& forall|k: int, q: Asked, w: World, s: Scope|
        #![trigger worth(w, terms[k], s, value(q, parts[k], 0))]
        0 <= k < terms.len() && fits(l, ctx, q, w, s) && ready(first, ctx, q, parts[k], 0) && (cased
            ==> keeps_case(l, w)) ==> worth(w, terms[k], s, value(q, parts[k], 0))
}

/// Whether the lowering can read each part on a row.
pub(super) open spec fn parts_ready(l: Lowering, ctx: Ctx, f: Found, parts: Seq<Part>) -> bool {
    forall|k: int| 0 <= k < parts.len() ==> ready(l, ctx, f.asked, #[trigger] parts[k], 0)
}

/// Whether the lowering reads each part on a row as `select` shows it: it is ready, and what
/// is shown is its value, which it is but for a map or a repeated field, whose whole is
/// shown where a copy has one element.
pub(super) open spec fn listed_ready(l: Lowering, ctx: Ctx, f: Found, parts: Seq<Part>) -> bool {
    forall|k: int|
        0 <= k < parts.len() ==> ready(l, ctx, f.asked, #[trigger] parts[k], 0) && listed_value(
            f,
            parts[k],
        ) == value(f.asked, parts[k], 0)
}

/// Whether none of the parts is a repeated field of an event, of which `dedup` is a box.
pub(super) open spec fn no_list_listed(f: Found, parts: Seq<Part>) -> bool {
    forall|k: int| 0 <= k < parts.len() ==> !is_list_of_event(f, #[trigger] parts[k])
}

/// The values of some parts on a row.
pub(super) open spec fn listed(f: Found, parts: Seq<Part>) -> Seq<Value> {
    parts.map_values(|p: Part| value(f.asked, p, 0))
}

/// Whether a record is that of one of some rows.
pub(super) open spec fn is_a_row(rows: Table, row: Record) -> bool {
    exists|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).row == row
}

/// The place of the first row with a record, whichever it is.
pub(super) open spec fn row_at(rows: Table, row: Record) -> int {
    choose|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).row == row
}

/// What is listed of the row with a record.
pub(super) open spec fn listed_on(rows: Table, found: Seq<Found>, parts: Seq<Part>) -> spec_fn(
    Record,
) -> Seq<Value> {
    |row: Record| listed(found[row_at(rows, row)], parts)
}

/// A term has one value at a place.
pub(super) proof fn lemma_one_worth(w: World, x: means::Term, s: Scope, a: Value, b: Value)
    requires
        gives(w, x, s, a),
        gives(w, x, s, b),
    ensures
        a == b,
{
    reveal(gives);
    assert(alike(s, s));
}

/// What the terms of a node give on each row that it reads: what is listed of that row.
pub(super) proof fn lemma_terms_give(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    w: World,
    at: Scope,
    rows: Table,
    found: Seq<Found>,
    terms: Seq<Term>,
    parts: Seq<Part>,
    xs: Seq<means::Term>,
    cased: bool,
)
    requires
        rows_fit(l, ctx, w, at, rows, found),
        terms_worth(first, l, ctx, terms, parts, cased),
        cased ==> keeps_case(l, w),
        keys_read(terms, xs),
        forall|i: int| 0 <= i < found.len() ==> parts_ready(first, ctx, #[trigger] found[i], parts),
    ensures
        forall|here: Scope, k: int|
            within(here, at) && is_a_row(rows, here.row) && 0 <= k < xs.len() ==> #[trigger] gives(
                w,
                xs[k],
                here,
                listed_on(rows, found, parts)(here.row)[k],
            ),
        forall|i: int|
            0 <= i < rows.len() ==> listed_on(rows, found, parts)((#[trigger] rows[i]).row)
                == listed(found[i], parts),
{
    let values = listed_on(rows, found, parts);
    assert forall|i: int, here: Scope, k: int|
        #![trigger gives(w, xs[k], here, listed(found[i], parts)[k])]
        0 <= i < rows.len() && within(here, at) && here.row == rows[i].row && 0 <= k
            < xs.len() implies gives(w, xs[k], here, listed(found[i], parts)[k]) by {
        let f = found[i];
        assert(fits(l, ctx, f.asked, w, here));
        assert(parts_ready(first, ctx, f, parts));
        assert(worth(w, terms[k], here, value(f.asked, parts[k], 0)));
        assert(says_term(terms[k].formal(), xs[k]));
    }
    assert forall|here: Scope, k: int|
        within(here, at) && is_a_row(rows, here.row) && 0 <= k < xs.len() implies #[trigger] gives(
        w,
        xs[k],
        here,
        values(here.row)[k],
    ) by {
        let i = row_at(rows, here.row);
        assert(gives(w, xs[k], here, listed(found[i], parts)[k]));
    }
    assert forall|i: int| 0 <= i < rows.len() implies values((#[trigger] rows[i]).row) == listed(
        found[i],
        parts,
    ) by {
        let here = Scope { row: rows[i].row, ..at };
        assert(is_a_row(rows, here.row));
        let j = row_at(rows, here.row);
        assert forall|k: int| 0 <= k < parts.len() implies #[trigger] listed(found[j], parts)[k]
            == listed(found[i], parts)[k] by {
            assert(gives(w, xs[k], here, listed(found[i], parts)[k]));
            assert(gives(w, xs[k], here, listed(found[j], parts)[k]));
            lemma_one_worth(w, xs[k], here, listed(found[j], parts)[k], listed(found[i], parts)[k]);
        }
        assert(listed(found[j], parts) =~= listed(found[i], parts));
    }
}

// ---- `order` and `limit`
/// How two keys stand in one part of an `order`.
pub(super) open spec fn one_stands(env: Env, a: Key, b: Key, down: bool) -> Way {
    if down || ((a is Missing || b is Missing) && second(env, "yaral:missing_order"@)) {
        turned(keys(a, b))
    } else {
        keys(a, b)
    }
}

/// The last part of an `order` decides where the others do not.
proof fn lemma_stands_push(
    env: Env,
    a: Seq<Key>,
    b: Seq<Key>,
    down: Seq<bool>,
    x: Key,
    y: Key,
    d: bool,
)
    requires
        a.len() == down.len(),
        b.len() == down.len(),
    ensures
        stands(env, a.push(x), b.push(y), down.push(d)) == then(
            stands(env, a, b, down),
            one_stands(env, x, y, d),
        ),
    decreases down.len(),
{
    reveal_with_fuel(stands, 2);
    if down.len() > 0 {
        lemma_stands_push(env, a.skip(1), b.skip(1), down.skip(1), x, y, d);
        assert(a.push(x).skip(1) =~= a.skip(1).push(x));
        assert(b.push(y).skip(1) =~= b.skip(1).push(y));
        assert(down.push(d).skip(1) =~= down.skip(1).push(d));
        assert(a.push(x)[0] == a[0] && b.push(y)[0] == b[0] && down.push(d)[0] == down[0]);
    } else {
        assert(a.push(x)[0] == x && b.push(y)[0] == y && down.push(d)[0] == d);
    }
}

/// The direction of each part of an `order`, and the place of what is missing: behind the
/// others where the greatest comes first, and else before them, or behind them where the
/// environment takes that (`later`).
pub(super) open spec fn ways(down: Seq<bool>, later: bool) -> Seq<(Dir, Place)> {
    down.map_values(
        |d: bool|
            (
                if d {
                    Dir::Desc
                } else {
                    Dir::Asc
                },
                if d || later {
                    Place::Last
                } else {
                    Place::First
                },
            ),
    )
}

/// Two rows stand in the node's order as in the meaning's.
proof fn lemma_same_stand(env: Env, a: Seq<Key>, b: Seq<Key>, down: Seq<bool>, n: nat)
    requires
        n <= down.len(),
        a.len() == down.len(),
        b.len() == down.len(),
    ensures
        crate::told::rows::stands(ways(down, second(env, "yaral:missing_order"@)), a, b, n)
            == stands(env, a.take(n as int), b.take(n as int), down.take(n as int)),
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        lemma_same_stand(env, a, b, down, i as nat);
        lemma_stands_push(env, a.take(i), b.take(i), down.take(i), a[i], b[i], down[i]);
        assert(a.take(i).push(a[i]) =~= a.take(n as int));
        assert(b.take(i).push(b[i]) =~= b.take(n as int));
        assert(down.take(i).push(down[i]) =~= down.take(n as int));
    }
}

/// The parts that an `order` sorts by.
pub(super) open spec fn sorted_parts(by: Seq<(Part, bool)>) -> Seq<Part> {
    by.map_values(|s: (Part, bool)| s.0)
}

/// Which of them have the greatest first.
pub(super) open spec fn sorted_down(by: Seq<(Part, bool)>) -> Seq<bool> {
    by.map_values(|s: (Part, bool)| s.1)
}

/// The terms of an order.
pub(super) open spec fn order_terms(order: Order) -> Seq<Term> {
    order.0@.map_values(|k: (Term, Choice<Dir>, Choice<Place>)| k.0)
}

/// What a place of what is missing that no page settles writes: first, or last.
pub(super) open spec fn first_or_last(why: Unknown) -> formal::Json {
    open_json(why, formal::Json::List(seq![Place::First.formal(), Place::Last.formal()]))
}

/// Whether a place of what is missing is that of a key: last where the greatest comes first,
/// and else open between first and last (`missing_order` of the profile's language).
pub(super) open spec fn is_missing_place(language: Text, j: formal::Json, down: bool) -> bool {
    if down {
        j == Place::Last.formal()
    } else {
        exists|why: Unknown|
            why.name() == language + seq![':'] + "missing_order"@ && #[trigger] first_or_last(why)
                == j
    }
}

/// Whether each key of an order goes the way that the query says, with what is missing where
/// [`is_missing_place`] says.
pub(super) open spec fn goes(language: Text, order: Order, down: Seq<bool>) -> bool {
    &&& order.0@.len() == down.len()
    &&& forall|k: int|
        0 <= k < down.len() ==> (#[trigger] order.0@[k]).1.formal() == ways(
            down,
            false,
        )[k].0.formal() && is_missing_place(language, order.0@[k].2.formal(), down[k])
}

/// Whether an order is that of a query: each key is worth its part and goes its way.
pub(super) open spec fn is_the_order(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    order: Order,
    by: Seq<(Part, bool)>,
) -> bool {
    &&& terms_worth(first, l, ctx, order_terms(order), sorted_parts(by), false)
    &&& goes(l.profile.says().language, order, sorted_down(by))
}

/// The first rows of a table and of the meaning, in one order of them.
proof fn lemma_first_picked(
    rows: Table,
    found: Seq<Found>,
    at: Seq<int>,
    n: u32,
    limits: Seq<Limited>,
)
    requires
        is_order(at, rows.len()),
        rows.len() == found.len(),
        limits.len() == 1,
        limits[0].most == n,
    ensures
        same_picked(
            rows,
            found,
            first_in(rows, at, n as nat),
            limited(at.map_values(|i: int| found[i]), limits),
        ),
{
    reveal_with_fuel(limited, 2);
    let all = at.map_values(|i: int| found[i]);
    let most = if n < rows.len() {
        n as int
    } else {
        rows.len() as int
    };
    let which = at.take(most);
    assert(limits.drop_last() =~= Seq::<Limited>::empty());
    assert(limits.last() == limits[0]);
    assert(all_in(which, rows.len())) by {
        assert forall|i: int| 0 <= i < which.len() implies 0 <= #[trigger] which[i]
            < rows.len() by {
            assert(which[i] == at[i]);
        }
    }
    assert(first_in(rows, at, n as nat) =~= those(rows, which));
    assert(limited(all, limits) =~= which.map_values(|i: int| found[i]));
}

/// The `keep` of a `limit` gives the rows that the meaning says: the first `n` of them in the
/// order of the query, or in any where it has none.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_limited_rows(
    meant: Meant,
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    n: u32,
    per: Keys<Term>,
    order: Order,
    from: formal::Json,
    j: formal::Json,
    w: World,
    p: means::Plan,
    at: Scope,
    found: Seq<Found>,
)
    requires
        is_over(j, After::Keep(n, per, order), from),
        per is None,
        says_plan(j, p),
        is_the_order(first, l, ctx, order, sorts(meant.query)),
        meant.query.limit@.len() == 1,
        meant.query.limit@[0].most == n,
        meant.base.env == w.env,
        l.profile.says().language == "yaral"@,
        forall|i: int|
            0 <= i < found.len() ==> parts_ready(
                first,
                ctx,
                #[trigger] found[i],
                sorted_parts(sorts(meant.query)),
            ),
        table(w, *p->Keep_input, at.part(0)) matches Ok(rows) ==> rows_fit(
            l,
            ctx,
            w,
            at,
            rows,
            found,
        ),
    ensures
        p matches means::Plan::Keep { input, .. } && says_plan(from, *input) && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|ordered: Seq<Found>| #[trigger]
                is_in_order(meant, found, ordered) && same_picked(
                    rows,
                    found,
                    out,
                    limited(ordered, meant.query.limit@),
                ),
        },
{
    let by = sorts(meant.query);
    let (parts, down) = (sorted_parts(by), sorted_down(by));
    let later = second(w.env, "yaral:missing_order"@);
    lemma_keep_read(j, from, n, per, order, p);
    let input = *p->Keep_input;
    let of = p->Keep_order->Set_0;
    let xs = of.map_values(|k: means::OrderKey| k.by);
    let terms = order_terms(order);
    reveal_strlit("yaral");
    reveal_strlit("missing_order");
    reveal_strlit("yaral:missing_order");
    assert("yaral"@ + seq![':'] + "missing_order"@ =~= "yaral:missing_order"@);
    assert forall|k: int| 0 <= k < of.len() implies says_term((#[trigger] terms[k]).formal(), xs[k])
        && taken(w.env, of[k].dir) == ways(down, later)[k].0 && taken(w.env, of[k].missing) == ways(
        down,
        later,
    )[k].1 by {
        lemma_order_key(order.0@[k], of[k]);
        lemma_set(ways(down, false)[k].0, of[k].dir);
        assert(is_missing_place(l.profile.says().language, order.0@[k].2.formal(), down[k]));
        if down[k] {
            lemma_set(Place::Last, of[k].missing);
        } else {
            let why = choose|why: Unknown|
                why.name() == "yaral"@ + seq![':'] + "missing_order"@ && #[trigger] first_or_last(
                    why,
                ) == order.0@[k].2.formal();
            Place::First.lemma_reads();
            Place::Last.lemma_reads();
            lemma_open_option(why, Place::First, Place::Last, of[k].missing);
        }
    }
    assert(keys_read(terms, xs));
    keep_is(w, p, at);
    if let Ok(rows) = table(w, input, at.part(0)) {
        lemma_terms_give(first, l, ctx, w, at, rows, found, terms, parts, xs, false);
        let values = listed_on(rows, found, parts);
        let good = |row: Record| is_a_row(rows, row);
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < of.len() implies #[trigger] gives(
            w,
            of[k].by,
            here,
            values(here.row)[k],
        ) by {
            assert(xs[k] == of[k].by);
            assert(gives(w, xs[k], here, values(here.row)[k]));
        }
        assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {}
        lemma_keep_sorted_on(w, p, at, values, good);
        let out = table(w, p, at)->Ok_0;
        let picked = choose|picked: Seq<int>| #[trigger]
            is_order(picked, rows.len()) && is_sorted(rows, picked, directions(w.env, of), values)
                && out == first_in(rows, picked, n as nat);
        assert forall|k: int| 0 <= k < of.len() implies #[trigger] directions(w.env, of)[k] == ways(
            down,
            later,
        )[k] by {
            assert(says_term(terms[k].formal(), xs[k]));
        }
        assert(directions(w.env, of) =~= ways(down, later));
        lemma_in_order(meant, rows, found, picked, values);
        lemma_first_picked(rows, found, picked, n, meant.query.limit@);
    }
}

/// Rows that a node has sorted are in the order of the meaning.
proof fn lemma_in_order(
    meant: Meant,
    rows: Table,
    found: Seq<Found>,
    picked: Seq<int>,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        rows.len() == found.len(),
        is_order(picked, rows.len()),
        is_sorted(
            rows,
            picked,
            ways(sorted_down(sorts(meant.query)), second(meant.base.env, "yaral:missing_order"@)),
            values,
        ),
        forall|i: int|
            0 <= i < rows.len() ==> values((#[trigger] rows[i]).row) == listed(
                found[i],
                sorted_parts(sorts(meant.query)),
            ),
    ensures
        is_in_order(meant, found, picked.map_values(|i: int| found[i])),
{
    let by = sorts(meant.query);
    let parts = by.map_values(|s: (Part, bool)| s.0);
    let down = by.map_values(|s: (Part, bool)| s.1);
    assert(parts == sorted_parts(by) && down == sorted_down(by));
    let of = found.map_values(|f: Found| key_on(f, parts));
    assert(is_sorted_by(meant.base.env, of, down, picked)) by {
        assert forall|i: int, k: int| 0 <= i < k < picked.len() implies !(stands(
            meant.base.env,
            of[#[trigger] picked[i]],
            of[#[trigger] picked[k]],
            down,
        ) is After) by {
            let (a, b) = (picked[i], picked[k]);
            let (x, y) = (of[a], of[b]);
            assert(x == key_on(found[a], parts) && y == key_on(found[b], parts));
            assert(x == as_keys(values(rows[a].row)));
            assert(y == as_keys(values(rows[b].row)));
            lemma_same_stand(meant.base.env, x, y, down, down.len());
            assert(x.take(down.len() as int) =~= x);
            assert(y.take(down.len() as int) =~= y);
            assert(down.take(down.len() as int) =~= down);
        }
    }
}

// ---- `dedup`
/// A list of one value is that value as a key.
proof fn lemma_key_of_one(v: Value)
    ensures
        key(one(v)) == key(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_key_of_one(items[0]);
        }
    }
}

/// So are the values of a key.
proof fn lemma_keys_of_ones(values: Seq<Value>)
    ensures
        as_keys(ones(values)) == as_keys(values),
{
    assert forall|i: int| 0 <= i < values.len() implies as_keys(ones(values))[i]
        == #[trigger] as_keys(values)[i] by {
        lemma_key_of_one(values[i]);
    }
    assert(as_keys(ones(values)) =~= as_keys(values));
}

/// One row picked of each group is one of each key.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_one_of_each(
    rows: Table,
    by_keys: spec_fn(Record) -> Seq<Seq<Value>>,
    values: spec_fn(Record) -> Seq<Value>,
    of: Seq<Seq<Key>>,
    groups: Seq<Group>,
    picked: Seq<Seq<int>>,
)
    requires
        is_grouped(rows, by_keys, groups),
        of.len() == rows.len(),
        forall|i: int|
            #![trigger rows[i]]
            0 <= i < rows.len() ==> by_keys(rows[i].row) == seq![ones(values(rows[i].row))] && of[i]
                == as_keys(values(rows[i].row)),
        picked.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_some_of(#[trigger] picked[g], groups[g].rows, 1),
    ensures
        one_of_each(of, picked.flatten()),
{
    let at = picked.flatten();
    assert forall|g: int| 0 <= g < picked.len() implies (#[trigger] picked[g]).len() == 1 by {
        assert(groups[g].rows.len() > 0);
    }
    lemma_ones(picked);
    assert forall|g: int| 0 <= g < groups.len() implies 0 <= #[trigger] at[g] < rows.len()
        && of[at[g]] == as_keys((#[trigger] groups[g]).values) by {
        let i = picked[g][0];
        assert(at[g] == i);
        assert(groups[g].rows.contains(i));
        let ks = by_keys(rows[i].row);
        let k = choose|k: int|
            0 <= k < ks.len() && as_keys(#[trigger] ks[k]) == as_keys(groups[g].values);
        assert(ks[k] == ones(values(rows[i].row)));
        lemma_keys_of_ones(values(rows[i].row));
    }
    assert forall|i: int| 0 <= i < at.len() implies 0 <= #[trigger] at[i] < of.len() by {
        assert(groups[i].rows.len() > 0);
    }
    assert forall|a: int, b: int| 0 <= a < b < at.len() implies of[#[trigger] at[a]]
        != of[#[trigger] at[b]] by {
        assert(as_keys(groups[a].values) != as_keys(groups[b].values));
    }
    assert forall|k: int| 0 <= k < of.len() implies has_picked(of, at, #[trigger] of[k]) by {
        let ks = by_keys(rows[k].row);
        assert(ks[0] == ones(values(rows[k].row)));
        assert(in_a_group(groups, ks[0]));
        let g = choose|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(ks[0]);
        lemma_keys_of_ones(values(rows[k].row));
        assert(of[at[g]] == of[k]);
    }
}

/// The `keep` of a `dedup` gives the rows that the meaning says: one of each key, which the
/// engine picks.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_deduped_rows(
    meant: Meant,
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    per: Keys<Term>,
    order: Order,
    from: formal::Json,
    j: formal::Json,
    w: World,
    p: means::Plan,
    at: Scope,
    found: Seq<Found>,
)
    requires
        is_over(j, After::Keep(1, per, order), from),
        order.0@.len() == 0,
        same_keys(per),
        says_plan(j, p),
        listed_of(meant.query.dedup@).len() > 0,
        terms_worth(first, l, ctx, per.of(), listed_of(meant.query.dedup@), true),
        keeps_case(l, w),
        forall|i: int|
            0 <= i < found.len() ==> parts_ready(
                first,
                ctx,
                #[trigger] found[i],
                listed_of(meant.query.dedup@),
            ),
        forall|i: int|
            0 <= i < found.len() ==> no_list_listed(
                #[trigger] found[i],
                listed_of(meant.query.dedup@),
            ),
        table(w, *p->Keep_input, at.part(0)) matches Ok(rows) ==> rows_fit(
            l,
            ctx,
            w,
            at,
            rows,
            found,
        ),
    ensures
        p matches means::Plan::Keep { input, .. } && says_plan(from, *input) && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|after: Seq<Found>| #[trigger]
                is_deduped(meant, found, after) && same_picked(rows, found, out, after),
        },
{
    let parts = listed_of(meant.query.dedup@);
    lemma_keep_read(j, from, 1, per, order, p);
    let by = p->Keep_per;
    assert(p->Keep_order->Set_0 =~= Seq::<means::OrderKey>::empty());
    keep_is(w, p, at);
    if let Ok(rows) = table(w, *p->Keep_input, at.part(0)) {
        lemma_terms_give(first, l, ctx, w, at, rows, found, per.of(), parts, by.terms, true);
        let values = listed_on(rows, found, parts);
        let good = |row: Record| is_a_row(rows, row);
        assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {}
        lemma_keep_each_on(w, p, at, values, good);
        let out = table(w, p, at)->Ok_0;
        let by_keys = keys_by(w.env, by, values);
        let (groups, picked) = choose|groups: Seq<Group>, picked: Seq<Seq<int>>|
            #![trigger groups.len(), picked.len()]
            {
                &&& is_grouped(rows, by_keys, groups)
                &&& picked.len() == groups.len()
                &&& forall|g: int|
                    0 <= g < groups.len() ==> is_some_of(
                        #[trigger] picked[g],
                        groups[g].rows,
                        taken(w.env, p->Keep_n),
                    )
                &&& out == those(rows, picked.flatten())
            };
        let of = found.map_values(|f: Found| unique_on(f, parts));
        assert forall|i: int| 0 <= i < found.len() implies #[trigger] of[i] == key_on(
            found[i],
            parts,
        ) by {
            let f = found[i];
            let here = Scope { row: rows[i].row, ..at };
            assert(fits(l, ctx, f.asked, w, here));
            assert(no_list_listed(f, parts));
            assert forall|k: int| 0 <= k < parts.len() implies unique_value(f, #[trigger] parts[k])
                == value(f.asked, parts[k], 0) by {
                assert(!is_list_of_event(f, parts[k]));
            }
            assert(parts.map_values(|p: Part| unique_value(found[i], p)) =~= listed(
                found[i],
                parts,
            ));
        }
        assert forall|i: int| #![trigger rows[i]] 0 <= i < rows.len() implies by_keys(rows[i].row)
            == seq![ones(values(rows[i].row))] && of[i] == as_keys(values(rows[i].row)) by {
            lemma_one_key_in(values(rows[i].row));
        }
        lemma_one_of_each(rows, by_keys, values, of, groups, picked);
        let which = picked.flatten();
        let after = which.map_values(|i: int| found[i]);
        assert(all_in(which, rows.len()));
        assert(is_deduped(meant, found, after));
        assert(same_picked(rows, found, out, after));
    }
}

// ---- What the lowering builds
/// A lowering that has said where a stage is has grown.
pub(super) proof fn lemma_grows_aside(was: Lowering, is: Lowering)
    requires
        is.session.source() == was.session.source(),
        is.session.large() == was.session.large(),
        is == (Lowering { session: is.session, ..was }),
    ensures
        grows(was, is),
{
    assert forall|i: int| 0 <= i < was.inputs@.len() implies input_grows(
        was.inputs@[i],
        #[trigger] is.inputs@[i],
    ) by {}
}

/// No term is worth no part.
pub(super) proof fn lemma_no_terms(first: Lowering, l: Lowering, ctx: Ctx, cased: bool)
    ensures
        terms_worth(first, l, ctx, Seq::empty(), Seq::empty(), cased),
{
}

/// Terms that are worth their parts, where those are ready in a lowering that has grown, are where
/// they are ready in the one before it.
pub(super) proof fn lemma_worth_before(
    before: Lowering,
    first: Lowering,
    l: Lowering,
    terms: Seq<Term>,
    parts: Seq<Part>,
)
    requires
        grows(before, first),
        terms_worth(first, l, Ctx::Above, terms, parts, true),
    ensures
        terms_worth(before, l, Ctx::Above, terms, parts, true),
{
    assert forall|k: int, q: Asked, w: World, s: Scope|
        #![trigger worth(w, terms[k], s, value(q, parts[k], 0))]
        0 <= k < terms.len() && fits(l, Ctx::Above, q, w, s) && ready(
            before,
            Ctx::Above,
            q,
            parts[k],
            0,
        ) && keeps_case(l, w) implies worth(w, terms[k], s, value(q, parts[k], 0)) by {
        lemma_same_ready(before, first, Ctx::Above, q, parts[k], 0);
    }
}

/// Terms that are worth their parts for a lowering that has grown are for the one before it.
pub(super) proof fn lemma_worth_from(
    first: Lowering,
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    terms: Seq<Term>,
    parts: Seq<Part>,
    cased: bool,
)
    requires
        grows(first, was),
        terms_worth(was, is, ctx, terms, parts, cased),
    ensures
        terms_worth(first, is, ctx, terms, parts, cased),
{
    assert forall|k: int, q: Asked, w: World, s: Scope|
        #![trigger worth(w, terms[k], s, value(q, parts[k], 0))]
        0 <= k < terms.len() && fits(is, ctx, q, w, s) && ready(first, ctx, q, parts[k], 0) && (
        cased ==> keeps_case(is, w)) implies worth(w, terms[k], s, value(q, parts[k], 0)) by {
        lemma_same_ready(first, was, ctx, q, parts[k], 0);
    }
}

/// Terms go on being worth their parts in a lowering that has grown, and one more is.
pub(super) proof fn lemma_one_more(
    first: Lowering,
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    terms: Seq<Term>,
    parts: Seq<Part>,
    term: Term,
    key: Term,
    part: Part,
    cased: bool,
)
    requires
        grows(first, was),
        proved_in(was),
        terms_worth(first, was, ctx, terms, parts, cased),
        gives_value(was, is, term, part, ctx, 0),
        forall|w: World, s: Scope, v: Value|
            #![trigger worth(w, key, s, v)]
            is.profile.says().language == "yaral"@ && worth(w, term, s, v) && (cased ==> keeps_case(
                is,
                w,
            )) ==> worth(w, key, s, v),
    ensures
        grows(first, is),
        proved_in(is),
        terms_worth(first, is, ctx, terms.push(key), parts.push(part), cased),
{
    lemma_grows_on(first, was, is);
    let (all, of) = (terms.push(key), parts.push(part));
    assert forall|k: int, q: Asked, w: World, s: Scope|
        #![trigger worth(w, all[k], s, value(q, of[k], 0))]
        0 <= k < all.len() && fits(is, ctx, q, w, s) && ready(first, ctx, q, of[k], 0) && (cased
            ==> keeps_case(is, w)) implies worth(w, all[k], s, value(q, of[k], 0)) by {
        if k < terms.len() {
            lemma_fits_fewer(was, is, ctx, q, w, s);
            assert(all[k] == terms[k] && of[k] == parts[k]);
            assert(worth(w, terms[k], s, value(q, parts[k], 0)));
        } else {
            lemma_same_ready(first, was, ctx, q, part, 0);
            assert(value(q, part, 0) == value_in(q, part, 0, None));
            assert(worth(w, term, s, value(q, part, 0)));
        }
    }
}

/// Terms go on being worth their parts in a lowering that has grown.
pub(super) proof fn lemma_worth_on(
    first: Lowering,
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    terms: Seq<Term>,
    parts: Seq<Part>,
    cased: bool,
)
    requires
        grows(first, was),
        grows(was, is),
        terms_worth(first, was, ctx, terms, parts, cased),
    ensures
        grows(first, is),
        terms_worth(first, is, ctx, terms, parts, cased),
{
    lemma_grows_on(first, was, is);
    assert forall|k: int, q: Asked, w: World, s: Scope|
        #![trigger worth(w, terms[k], s, value(q, parts[k], 0))]
        0 <= k < terms.len() && fits(is, ctx, q, w, s) && ready(first, ctx, q, parts[k], 0) && (
        cased ==> keeps_case(is, w)) implies worth(w, terms[k], s, value(q, parts[k], 0)) by {
        lemma_fits_fewer(was, is, ctx, q, w, s);
    }
}

/// One key more of an order.
pub(super) proof fn lemma_one_key_more(
    first: Lowering,
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    before: Order,
    after: Order,
    by: Seq<(Part, bool)>,
    one: (Part, bool),
    term: Term,
    dir: Choice<Dir>,
    missing: Choice<Place>,
)
    requires
        grows(first, was),
        proved_in(was),
        is_the_order(first, was, ctx, before, by),
        gives_value(was, is, term, one.0, ctx, 0),
        after.0@.len() == before.0@.len() + 1,
        forall|k: int| 0 <= k < before.0@.len() ==> #[trigger] after.0@[k] == before.0@[k],
        after.0@.last().0.formal() == term.formal(),
        after.0@.last().1 == dir,
        after.0@.last().2 == missing,
        dir.formal() == if one.1 {
            Dir::Desc.formal()
        } else {
            Dir::Asc.formal()
        },
        is_missing_place(is.profile.says().language, missing.formal(), one.1),
    ensures
        grows(first, is),
        proved_in(is),
        is_the_order(first, is, ctx, after, by.push(one)),
{
    let key = after.0@.last().0;
    lemma_one_more(
        first,
        was,
        is,
        ctx,
        order_terms(before),
        sorted_parts(by),
        term,
        key,
        one.0,
        false,
    );
    assert(order_terms(after) =~= order_terms(before).push(key));
    assert(sorted_parts(by.push(one)) =~= sorted_parts(by).push(one.0));
    let down = sorted_down(by.push(one));
    assert(down =~= sorted_down(by).push(one.1));
    assert forall|k: int| 0 <= k < down.len() implies (#[trigger] after.0@[k]).1.formal() == ways(
        down,
        false,
    )[k].0.formal() && is_missing_place(
        is.profile.says().language,
        after.0@[k].2.formal(),
        down[k],
    ) by {
        if k < before.0@.len() {
            assert(after.0@[k] == before.0@[k]);
            assert(down[k] == sorted_down(by)[k]);
        }
    }
}

/// Whether each part that an `order` sorts by is one whose value is proved.
pub(super) open spec fn order_covered(query: Query) -> bool {
    forall|k: int, i: int|
        0 <= k < query.order@.len() && 0 <= i < query.order@[k].by@.len() ==> covered(
            (#[trigger] query.order@[k].by@[i]).0,
            0,
        )
}

/// What the first sections of `order` sort by.
pub(super) open spec fn sorts_to(query: Query, n: int) -> Seq<(Part, bool)> {
    query.order@.map_values(|s: Sorted| s.by@).take(n).flatten()
}

/// One section of `order` more.
pub(super) proof fn lemma_sorts_to(query: Query, n: int)
    requires
        0 <= n < query.order@.len(),
    ensures
        sorts_to(query, n + 1) == sorts_to(query, n) + query.order@[n].by@,
        sorts_to(query, query.order@.len() as int) == sorts(query),
        sorts_to(query, 0) == Seq::<(Part, bool)>::empty(),
{
    let all = query.order@.map_values(|s: Sorted| s.by@);
    all.take(n).lemma_flatten_push(all[n]);
    assert(all.take(n).push(all[n]) =~= all.take(n + 1));
    assert(all.take(all.len() as int) =~= all);
    assert(all.take(0) =~= Seq::<Seq<(Part, bool)>>::empty());
}

/// Whether some steps are those that were there and one `keep` for each `limit`, the first
/// of them in the order of the query.
pub(super) open spec fn limits_steps(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    query: Query,
    was: Seq<(After, ByteSpan)>,
    is: Seq<(After, ByteSpan)>,
    n: int,
) -> bool {
    &&& is.len() == was.len() + n
    &&& is.take(was.len() as int) == was
    &&& forall|k: int|
        0 <= k < n ==> ((#[trigger] is[was.len() + k]).0 matches After::Keep(most, per, order)
            && most == query.limit@[k].most && per is None && if k == 0 {
            is_the_order(first, l, ctx, order, sorts(query))
        } else {
            order.0@.len() == 0
        })
}

/// They are so in a lowering that has grown.
pub(super) proof fn lemma_limits_on(
    first: Lowering,
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    query: Query,
    before: Seq<(After, ByteSpan)>,
    steps: Seq<(After, ByteSpan)>,
    n: int,
)
    requires
        grows(first, was),
        grows(was, is),
        limits_steps(first, was, ctx, query, before, steps, n),
    ensures
        limits_steps(first, is, ctx, query, before, steps, n),
{
    if n > 0 {
        let zero: int = 0;
        let step = steps[before.len() + zero];
        if let After::Keep(_, _, order) = step.0 {
            lemma_worth_on(
                first,
                was,
                is,
                ctx,
                order_terms(order),
                sorted_parts(sorts(query)),
                false,
            );
        }
    }
}

/// Whether a step keeps one row of each key that a section of `dedup` lists.
pub(super) open spec fn dedup_step(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    parts: Seq<Part>,
    step: After,
) -> bool {
    step matches After::Keep(most, per, order) && most == 1 && order.0@.len() == 0 && same_keys(per)
        && terms_worth(first, l, ctx, per.of(), parts, true)
}

/// Whether a part is a repeated field of an event here, which `dedup` asks a box of.
pub(super) open spec fn repeated_key(l: Lowering, ctx: Ctx, part: Part) -> bool {
    !(ctx is Grouped) && (part.is matches Kind::Field(path) && (located(l, path) matches Some(
        (_, steps),
    ) && exists|k: int|
        0 <= k < steps.len() && ((#[trigger] steps[k]) matches Said::Field(_, repeated)
            && repeated)))
}

/// Whether none of the parts is a repeated field of an event.
pub(super) open spec fn no_repeated_key(l: Lowering, ctx: Ctx, parts: Seq<Part>) -> bool {
    forall|k: int| 0 <= k < parts.len() ==> !#[trigger] repeated_key(l, ctx, parts[k])
}

/// Whether each part that a section of `dedup` lists is one whose value is proved.
pub(super) open spec fn list_covered(parts: Seq<Part>) -> bool {
    forall|i: int| 0 <= i < parts.len() ==> covered(#[trigger] parts[i], 0)
}

} // verus!
