//! A `keep` of the first rows in the order of the keys is behind the stage that says
//! what `sort()` gives, and columns kept after it behind that of `table()`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::Asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::{rows_asked, selects};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::orders::{
    all_compared, compared_by, in_any_order, sorted_by, tabled_by,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::rows;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::sort_keep::kept_may;
#[cfg(verus_keep_ghost)]
use super::sort_nodes::{by_fields, shuffled};
#[cfg(verus_keep_ghost)]
use super::sort_page::{missing_first, page_order, profiled, texts_first};
#[cfg(verus_keep_ghost)]
use super::sort_rows::lemma_sorts;
#[cfg(verus_keep_ghost)]
use super::ways::Way;
#[cfg(verus_keep_ghost)]
use super::{Before, May, Stage, alike, all_alike, arranged, behind, firsts};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

verus! {

/// Events that are alike stand as each other by the fields of a sort.
proof fn lemma_alike_stand(
    q: Asked,
    by: Seq<rows::By>,
    mf: Seq<bool>,
    tf: Seq<bool>,
    a: Event,
    b: Event,
    x: Event,
    y: Event,
    k: nat,
)
    requires
        forall|i: int| 0 <= i < by.len() ==> (#[trigger] by[i]).field.len() > 0,
        alike(a, x),
        alike(b, y),
    ensures
        rows::by_fields(q, by, mf, tf, a, b, k) == rows::by_fields(q, by, mf, tf, x, y, k),
    decreases by.len() - k,
{
    hide(rows::stand);
    if k < by.len() {
        let field = by[k as int].field;
        assert(a(field) == x(field));
        assert(b(field) == y(field));
        lemma_alike_stand(q, by, mf, tf, a, b, x, y, k + 1);
    }
}

/// An event that a sort compares is alike only to such events.
proof fn lemma_alike_compared(by: Seq<rows::By>, a: Event, x: Event)
    requires
        forall|i: int| 0 <= i < by.len() ==> (#[trigger] by[i]).field.len() > 0,
        alike(a, x),
    ensures
        compared_by(by, a) == compared_by(by, x),
{
    reveal_strlit("@timestamp");
    assert(a("@timestamp"@) == x("@timestamp"@));
    assert forall|i: int| 0 <= i < by.len() implies a((#[trigger] by[i]).field) == x(
        by[i].field,
    ) by {
        assert(by[i].field.len() > 0);
    }
}

/// The order of `sort()` reads the fields of events and no more.
pub(in crate::cql) proof fn lemma_by_fields(by: Seq<rows::By>, ways: Seq<Way>)
    requires
        forall|i: int| 0 <= i < by.len() ==> (#[trigger] by[i]).field.len() > 0,
    ensures
        by_fields(page_order(by, ways)),
{
    let is = page_order(by, ways);
    assert forall|g: Ground, a: Event, b: Event, x: Event, y: Event|
        #![trigger is(g, a, b), is(g, x, y)]
        alike(a, x) && alike(b, y) implies is(g, a, b) == is(g, x, y) by {
        lemma_alike_compared(by, a, x);
        lemma_alike_compared(by, b, y);
        lemma_alike_stand(
            profiled(g.env),
            by,
            missing_first(g.env, ways),
            texts_first(g.env, ways),
            a,
            b,
            x,
            y,
            0,
        );
    }
}

/// The first rows in an order, in any order where that is lost, are among what a
/// stage gives that has all of those.
pub(in crate::cql) proof fn lemma_first_behind(
    may: May,
    is: Before,
    limit: nat,
    stage: Stage,
    lost: bool,
    g: Ground,
    after: Events,
)
    requires
        kept_may(may, is, limit, lost)(g, after),
        forall|before: Events, made: Events| #[trigger]
            firsts(is, limit)(g, before, made) ==> stage(g, before, made),
    ensures
        behind(may, in_any_order(lost, stage))(g, after),
{
    let first = behind(may, firsts(is, limit));
    let out = if lost {
        let (some, order) = choose|some: Events, order: Seq<int>|
            {
                &&& #[trigger] first(g, some)
                &&& #[trigger] is_order(order, some.len())
                &&& after == arranged(some, order)
            };
        (some, Some(order))
    } else {
        (after, None::<Seq<int>>)
    };
    let (before, made) = choose|before: Events, made: Events| #[trigger]
        may(g, before) && #[trigger] firsts(is, limit)(g, before, made) && all_alike(made, out.0);
    assert(stage(g, before, made));
    let gives = match out.1 {
        Some(order) => arranged(made, order),
        None => made,
    };
    assert(in_any_order(lost, stage)(g, before, gives)) by {
        if let Some(order) = out.1 {
            assert(is_order(order, made.len()));
        }
    }
    assert(all_alike(gives, after)) by {
        if let Some(order) = out.1 {
            assert forall|i: int| 0 <= i < gives.len() implies alike(
                #[trigger] gives[i],
                #[trigger] after[i],
            ) by {
                assert(after[i] == out.0[order[i]]);
                assert(gives[i] == made[order[i]]);
                assert(alike(made[order[i]], out.0[order[i]]));
            }
        }
    }
}

/// The first rows in the order of the keys of a sort are what the stage of `sort()`
/// gives.
pub(in crate::cql) proof fn lemma_sorted_behind(
    may: May,
    by: Seq<rows::By>,
    ways: Seq<Way>,
    limit: nat,
    lost: bool,
    g: Ground,
    after: Events,
)
    requires
        ways.len() == by.len(),
        kept_may(may, page_order(by, ways), limit, lost)(g, after),
    ensures
        behind(may, in_any_order(lost, sorted_by(by, limit)))(g, after),
{
    let (is, stage) = (page_order(by, ways), sorted_by(by, limit));
    assert forall|before: Events, made: Events| #[trigger]
        firsts(is, limit)(g, before, made) implies stage(g, before, made) by {
        if all_compared(by, before) {
            lemma_sorts(g, by, ways, limit, before, made);
        }
    }
    lemma_first_behind(may, is, limit, stage, lost, g, after);
}

/// Columns kept from what the stage of `sort()` gives are among what the stage of
/// `table()` gives.
pub(in crate::cql) proof fn lemma_table_behind(
    may: May,
    fields: Seq<Text>,
    by: Seq<rows::By>,
    limit: nat,
    lost: bool,
    g: Ground,
    after: Events,
)
    requires
        behind(behind(may, in_any_order(lost, sorted_by(by, limit))), selects(fields))(g, after),
    ensures
        behind(may, in_any_order(lost, tabled_by(fields, by, limit)))(g, after),
{
    let first = behind(may, in_any_order(lost, sorted_by(by, limit)));
    let (mid, shown) = choose|mid: Events, shown: Events| #[trigger]
        first(g, mid) && #[trigger] selects(fields)(g, mid, shown) && all_alike(shown, after);
    let (before, out) = choose|before: Events, out: Events| #[trigger]
        may(g, before) && #[trigger] in_any_order(lost, sorted_by(by, limit))(g, before, out)
            && all_alike(out, mid);
    let pick = |e: Event| rows::select(rows_asked(g), e, fields);
    let (made, order) = if lost {
        let (made, order) = choose|made: Events, order: Seq<int>|
            {
                &&& #[trigger] sorted_by(by, limit)(g, before, made)
                &&& #[trigger] is_order(order, made.len())
                &&& out == arranged(made, order)
            };
        (made, Some(order))
    } else {
        (out, None::<Seq<int>>)
    };
    let table = made.map_values(pick);
    assert(tabled_by(fields, by, limit)(g, before, table)) by {
        if all_compared(by, before) {
            assert(rows::sort(rows_asked(g), before, by, limit, made));
            assert(rows::table(rows_asked(g), before, fields, by, limit, table));
        }
    }
    let gives = match order {
        Some(order) => arranged(table, order),
        None => table,
    };
    assert(in_any_order(lost, tabled_by(fields, by, limit))(g, before, gives)) by {
        if let Some(order) = order {
            assert(is_order(order, table.len()));
        }
    }
    assert(all_alike(gives, after)) by {
        assert(shown.len() == mid.len());
        assert(gives.len() == after.len());
        assert forall|i: int| 0 <= i < gives.len() implies alike(
            #[trigger] gives[i],
            #[trigger] after[i],
        ) by {
            let x = match order {
                Some(order) => made[order[i]],
                None => made[i],
            };
            assert(gives[i] == pick(x));
            assert(x == out[i]);
            assert(alike(out[i], mid[i]));
            assert(shown[i] == pick(mid[i]));
            assert forall|name: Text| name.len() > 0 implies #[trigger] gives[i](name)
                == #[trigger] after[i](name) by {
                assert(out[i](name) == mid[i](name));
                assert(shown[i](name) == after[i](name));
            }
        }
    }
}

} // verus!
