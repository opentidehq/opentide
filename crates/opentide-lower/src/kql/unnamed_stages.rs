//! Stages over two tables that differ in columns no name says (#5243): the outcomes of one pair
//! up with outcomes of the other, and what they make is again alike for the names written
//! ([`super::unnamed`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, each_row};
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::meaning::tables::rows::{Rows, picks, row_by_row, then};
use super::meaning::tables::{after, at_row, count_of, kept_row, where_at, where_rows};
use super::meaning::{Asked, Tabled, found, test};
use super::staged::{after_stage, after_stages};
use super::tree::{Does, Expr, Stage};
use super::unnamed::{lemma_test, like_for, rows_alike, valued, writes};

verus! {

/// The same stop, or as many rows, alike one by one under the names of `n`.
pub(in crate::kql) open spec fn paired(
    stored: Map<Text, Text>,
    n: vstd::set::Set<Text>,
    f: Fate<Seq<Record>>,
    g: Fate<Seq<Record>>,
) -> bool {
    match (f, g) {
        (Err(a), Err(b)) => a == b,
        (Ok(x), Ok(y)) => x.len() == y.len() && forall|i: int|
            0 <= i < x.len() ==> rows_alike(#[trigger] x[i], y[i], stored, n),
        _ => false,
    }
}

/// Every outcome of `a` has one of `b` that pairs with it.
pub(in crate::kql) open spec fn rows_pair(
    stored: Map<Text, Text>,
    n: vstd::set::Set<Text>,
    a: Rows,
    b: Rows,
) -> bool {
    forall|f: Fate<Seq<Record>>| #[trigger]
        a(f) ==> exists|g: Fate<Seq<Record>>| #[trigger] b(g) && paired(stored, n, f, g)
}

/// Two tables that a stage cannot tell apart by the names of `n`.
pub(in crate::kql) open spec fn tables_alike(
    a: Tabled,
    b: Tabled,
    n: vstd::set::Set<Text>,
) -> bool {
    &&& a.stored == b.stored
    &&& a.open == b.open
    &&& a.given == b.given
    &&& forall|name: Text|
        #![trigger n.contains(name)]
        n.contains(name) ==> found(a.columns, name) == found(b.columns, name)
    &&& rows_pair(a.stored, n, a.may, b.may)
    &&& rows_pair(a.stored, n, b.may, a.may)
}

/// The stages that are shown to keep two such tables alike: `where`, `take` of a written count,
/// and `count`.
pub(in crate::kql) open spec fn plain_stage(
    q: Asked,
    t: Tabled,
    s: Stage,
    n: vstd::set::Set<Text>,
) -> bool {
    match s.is {
        Does::Where(Some(e)) => writes(e, n) && valued(e),
        Does::Take(word, c) => word@ != "sample"@ && count_of(after(q, t), c) is Some,
        Does::Count(_) => true,
        _ => false,
    }
}

proof fn lemma_each_paired(
    stored: Map<Text, Text>,
    n: vstd::set::Set<Text>,
    k: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        forall|i: int| 0 <= i < k ==> paired(stored, n, #[trigger] f(i), g(i)),
    ensures
        paired(stored, n, each_row(k, f), each_row(k, g)),
{
    assume(false);
}

proof fn lemma_row_by_row(
    stored: Map<Text, Text>,
    n: vstd::set::Set<Text>,
    k: nat,
    a: spec_fn(int, Fate<Seq<Record>>) -> bool,
    b: spec_fn(int, Fate<Seq<Record>>) -> bool,
)
    requires
        forall|i: int, f: Fate<Seq<Record>>|
            0 <= i < k && #[trigger] a(i, f) ==> exists|g: Fate<Seq<Record>>| #[trigger]
                b(i, g) && paired(stored, n, f, g),
    ensures
        rows_pair(stored, n, row_by_row(k, a), row_by_row(k, b)),
{
    assume(false);
}

proof fn lemma_then(
    stored: Map<Text, Text>,
    after: Map<Text, Text>,
    n: vstd::set::Set<Text>,
    a: Rows,
    b: Rows,
    s: spec_fn(Seq<Record>) -> Rows,
    t: spec_fn(Seq<Record>) -> Rows,
)
    requires
        rows_pair(stored, n, a, b),
        forall|x: Seq<Record>, y: Seq<Record>|
            paired(stored, n, Ok(x), Ok(y)) ==> #[trigger] rows_pair(after, n, s(x), t(y)),
    ensures
        rows_pair(after, n, then(a, s), then(b, t)),
{
    assume(false);
}

proof fn lemma_where(
    q: Asked,
    a: Tabled,
    b: Tabled,
    e: Expr,
    n: vstd::set::Set<Text>,
    x: Seq<Record>,
    y: Seq<Record>,
)
    requires
        tables_alike(a, b, n),
        writes(e, n),
        valued(e),
        paired(a.stored, n, Ok(x), Ok(y)),
    ensures
        rows_pair(a.stored, n, where_rows(q, a, e)(x), where_rows(q, b, e)(y)),
{
    assume(false);
}

pub(in crate::kql) proof fn lemma_stage(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    n: vstd::set::Set<Text>,
)
    requires
        tables_alike(a, b, n),
        plain_stage(q, a, s, n),
    ensures
        tables_alike(after_stage(q, a, s), after_stage(q, b, s), n),
        plain_stage(q, b, s, n),
{
    assume(false);
}

/// The same after each of a list of such stages.
pub(in crate::kql) proof fn lemma_stages(
    q: Asked,
    a: Tabled,
    b: Tabled,
    of: Seq<Stage>,
    k: nat,
    n: vstd::set::Set<Text>,
)
    requires
        tables_alike(a, b, n),
        k <= of.len(),
        forall|i: int|
            0 <= i < k ==> plain_stage(q, after_stages(q, a, of, i as nat), #[trigger] of[i], n),
    ensures
        tables_alike(after_stages(q, a, of, k), after_stages(q, b, of, k), n),
{
    assume(false);
}

} // verus!
