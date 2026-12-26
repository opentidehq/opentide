//! The `keep` behind the keys of `order_by`: the first rows in that order, which stand
//! in the order that the columns say, or in any where the order is lost.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::{Order, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names};

#[cfg(verus_keep_ghost)]
use super::super::all_there;
#[cfg(verus_keep_ghost)]
use super::super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::sort_nodes::{any_order, by_fields, lemma_forget, lemma_taken, lemma_weaker, shuffled};
#[cfg(verus_keep_ghost)]
use super::sort_ready::{ready, ready_also};
#[cfg(verus_keep_ghost)]
use super::sorts::{by_sources, counts, lemma_ordered_keep, seen};
#[cfg(verus_keep_ghost)]
use super::ways::{Way, all_values, by_keys, in_columns};
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// What there may be behind a `keep` of `n` rows: the first of the events in the
/// order `is`; in any order, where the rows no longer stand in one that a column has.
pub(in crate::cql) open spec fn kept_may(may: May, is: Before, n: nat, lost: bool) -> May {
    if lost {
        shuffled(behind(may, firsts(is, n)))
    } else {
        behind(may, firsts(is, n))
    }
}

/// A `keep` of the first rows in the order that `order_by` made gives the first
/// events in the order of the stage, where its sources put rows as the stage does.
pub(in crate::cql) proof fn lemma_kept(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    query: Text,
    cols: Layout,
    present: Set<Text>,
    may: May,
    order: Order,
    n_of: formal::Json,
    n: nat,
    found: Seq<Way>,
    sources: Seq<Says>,
    kept: Seq<Way>,
    lost: bool,
    is: Before,
    back: bool,
)
    requires
        ready(input, names, query, cols, present, may, order.0@, back, found, sources, lost),
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, n_of),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order.formal()),
            ],
        ),
        counts(n_of, n),
        by_fields(is),
        stands_as(
            Shape {
                query,
                cols,
                by: any_order(),
                also: ready_also(query, cols, present, found, sources, lost),
            },
            by_sources(query, cols, found, back, sources),
            is,
        ),
        !lost ==> kept == found,
        lost ==> kept.len() == 0,
    ensures
        flows(
            j,
            names,
            Shape {
                query,
                cols,
                by: by_keys(kept, back),
                also: |g: Ground, row: Record| all_there(present, row),
            },
            kept_may(may, is, n, lost),
        ),
{
    lemma_kept_ready(
        j,
        input,
        names,
        query,
        cols,
        present,
        may,
        order,
        n_of,
        n,
        found,
        sources,
        kept,
        lost,
        is,
        back,
    );
    let s = Shape {
        query,
        cols,
        by: by_keys(kept, back),
        also: ready_also(query, cols, present, found, sources, lost),
    };
    let there = |g: Ground, row: Record| all_there(present, row);
    let made = kept_may(may, is, n, lost);
    lemma_weaker(j, names, s, there, made, made);
}

/// The same, with what the columns of the keys hold still known of the rows.
pub(in crate::cql) proof fn lemma_kept_ready(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    query: Text,
    cols: Layout,
    present: Set<Text>,
    may: May,
    order: Order,
    n_of: formal::Json,
    n: nat,
    found: Seq<Way>,
    sources: Seq<Says>,
    kept: Seq<Way>,
    lost: bool,
    is: Before,
    back: bool,
)
    requires
        ready(input, names, query, cols, present, may, order.0@, back, found, sources, lost),
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, n_of),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order.formal()),
            ],
        ),
        counts(n_of, n),
        by_fields(is),
        stands_as(
            Shape {
                query,
                cols,
                by: any_order(),
                also: ready_also(query, cols, present, found, sources, lost),
            },
            by_sources(query, cols, found, back, sources),
            is,
        ),
        !lost ==> kept == found,
        lost ==> kept.len() == 0,
    ensures
        flows(
            j,
            names,
            Shape {
                query,
                cols,
                by: by_keys(kept, back),
                also: ready_also(query, cols, present, found, sources, lost),
            },
            kept_may(may, is, n, lost),
        ),
{
    let also = ready_also(query, cols, present, found, sources, lost);
    let s = Shape { query, cols, by: any_order(), also };
    let before = behind(shuffled(may), each_by(super::sort_nodes::unchanged()));
    let sourced = by_sources(query, cols, found, back, sources);
    let by = if lost {
        sourced
    } else {
        by_keys(found, back)
    };
    assert forall|g: Ground, a: Record, b: Record|
        !lost && fit(g, s, a) && fit(g, s, b) implies #[trigger] by_keys(found, back)(g, a, b)
        == sourced(g, a, b) by {
        assert(all_there(present, a) && all_there(present, b));
        assert(in_columns(found, a) == seen(sources, asked(g, query, cols, a)));
        assert(in_columns(found, b) == seen(sources, asked(g, query, cols, b)));
    }
    assert(stands_as(s, by, is)) by {
        assert forall|g: Ground, a: Record, b: Record| #[trigger]
            by(g, a, b) && fit(g, s, a) && fit(g, s, b) implies is(
            g,
            event_of(g, s.query, s.cols, a),
            event_of(g, s.query, s.cols, b),
        ) by {
            if !lost {
                assert(by_keys(found, back)(g, a, b) == sourced(g, a, b));
            }
            assert(sourced(g, a, b));
        }
    }
    assert forall|g: Ground, a: Record, b: Record|
        fit(g, s, a) && fit(g, s, b) && #[trigger] sourced(g, a, b) implies by(g, a, b) by {
        if !lost {
            assert(by_keys(found, back)(g, a, b) == sourced(g, a, b));
        }
    }
    lemma_ordered_keep(j, input, names, s, before, order, n_of, n, found, back, sources, by, is);
    lemma_taken(may, is, n);
    let taken = behind(may, firsts(is, n));
    lemma_weaker(j, names, Shape { by, ..s }, also, behind(before, firsts(is, n)), taken);
    if lost {
        let t = Shape { by, ..s };
        lemma_forget(j, names, t, taken);
        assert(by_keys(kept, back) =~= any_order()) by {
            assert(kept =~= Seq::<Way>::empty());
        }
    } else {
        assert(by_keys(kept, back) == by);
    }
}

} // verus!
