//! A plan that several places read and that is evaluated once: each of them has the one
//! table that its name stands for (`staged::stands_still`).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #5242
use opentide_semantics::env::{Scope, Table};
use opentide_semantics::json::Json;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::evaluated_proof::lemma_reads_ref;
use super::meaning::Columns;
use super::staged::{
    How, gives, gives_so, is_read, is_table, lemma_named_read, lemma_read_deeper, lemma_read_less,
    once_of, once_place, with_left,
};
use super::stages::Flow;
use crate::made::says_plan;
use crate::session::refers;

verus! {

/// One table with its columns, if it is one of those that there may be.
pub(super) open spec fn only_table(
    cols: Columns,
    rows: Table,
    series: bool,
    may: spec_fn(Flow) -> bool,
) -> spec_fn(Flow) -> bool {
    |f: Flow| f == (Flow { cols, rows, series }) && may(f)
}

/// What is read at a name whose plan is evaluated once is the table that the name stands for,
/// also where the session has more plans since: two places that read it read one table.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_once(
    j: Json,
    r: Json,
    name: Text,
    h: How,
    more: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        refers(r, name),
        gives(j, h, cols, series, may),
        more.t == h.t,
        h.named.push((name, j)).is_prefix_of(more.named),
        once_of(h.t, name) is Some,
    ensures
        gives(r, more, cols, series, only_table(cols, once_of(h.t, name)->Some_0, series, may)),
{
    reveal(gives);
    let rows = once_of(h.t, name)->Some_0;
    let named = h.named.push((name, j));
    let last = h.named.len() as int;
    let mid = How { t: h.t, named };
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(r, p) && is_read(more, w) implies #[trigger] gives_so(
        p,
        more,
        w,
        at,
        cols,
        series,
        only_table(cols, rows, series, may),
    ) by {
        lemma_reads_ref(r, name, p);
        lemma_read_less(mid, more, w);
        assert(named[last] == (name, j));
        assert(w.module.plans.contains_key(name) && says_plan(j, w.module.plans[name]));
        lemma_read_deeper(h, (name, j), w);
        let below = lemma_named_read(w, p, name, at);
        assert(is_table(mid, w, last));
        let left = (w.left - 1) as nat;
        assert(w.deeper() == with_left(w, left));
        assert(below == once_place(at.site.run, name));
        assert(table(w.deeper(), w.module.plans[name], below) is Ok);
        assert(table(w, p, at)->Ok_0 == rows);
        assert(gives_so(w.module.plans[name], h, w.deeper(), below, cols, series, may));
    }
}

} // verus!
