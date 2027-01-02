//! After a stage that makes its rows anew (#5243): the table of the columns that a pipeline
//! names and the one of all columns then have the same columns, and are alike under every name.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::value::Text;
use vstd::iset::ISet;
use vstd::prelude::*;

use super::super::grouped::lemma_after_is;
use super::super::meaning::tables::grouped;
use super::super::meaning::tables::named::{items_of, made_names};
use super::super::meaning::{Asked, Tabled};
use super::super::staged::{after_stage, after_stages};
use super::super::tree::{Does, Stage};
use super::super::unnamed_stages::{
    grown_after, lemma_item_types, lemma_names, lemma_same_columns, plain_item, plain_stage,
    shapes_alike,
};
use super::parted::lemma_shapes_after;

verus! {

/// Whether the rows after a stage have only the columns that it gives.
pub(in crate::kql) open spec fn makes_anew(s: Stage) -> bool {
    s.is is Count || s.is is Project || s.is is Summarize
}

/// Whether one of the first `k` stages is such.
pub(in crate::kql) open spec fn is_anew(of: Seq<Stage>, k: nat) -> bool {
    exists|i: int| 0 <= i < k && i < of.len() && makes_anew(#[trigger] of[i])
}

/// A stage that is shown gives two alike tables the same columns where it makes them, or
/// where the tables had the same.
#[verifier::spinoff_prover]
proof fn lemma_same_after(q: Asked, a: Tabled, b: Tabled, s: Stage, n: ISet<Text>)
    requires
        shapes_alike(a, b, n),
        plain_stage(q, a, s, n),
        makes_anew(s) || a.columns == b.columns,
    ensures
        after_stage(q, a, s).columns == after_stage(q, b, s).columns,
{
    hide(grouped::summary_columns);
    hide(grouped::summary_names);
    match s.is {
        Does::Summarize(..) => {
            let keys = grouped::keys_of(s);
            assert(grouped::keyed_plainly(s)) by {
                assert forall|j: int| 0 <= j < keys.len() implies !((
                #[trigger] keys[j]).gives is Several) by {
                    assert(plain_item(keys[j], n));
                }
            }
            lemma_same_columns(q, a, b, s, n);
            lemma_after_is(q, a, s);
            lemma_after_is(q, b, s);
        },
        Does::Project(_) | Does::Extend(_) => {
            let len = items_of(s).len();
            lemma_names(s, n, a.columns, b.columns, a.columns, b.columns, len);
            lemma_names(s, n, a.columns, b.columns, Seq::empty(), Seq::empty(), len);
            assert(made_names(a.columns, s) == made_names(b.columns, s));
            lemma_item_types(q, a, b, s, n, len);
        },
        _ => {},
    }
}

/// After such a stage and any others the two have the same columns, and every name is alike.
pub(in crate::kql) proof fn lemma_full(
    q: Asked,
    a: Tabled,
    b: Tabled,
    of: Seq<Stage>,
    n: ISet<Text>,
    k: nat,
)
    requires
        shapes_alike(a, b, n),
        k <= of.len(),
        forall|i: int|
            0 <= i < k ==> plain_stage(
                q,
                after_stages(q, a, of, i as nat),
                #[trigger] of[i],
                grown_after(q, a, of, n, i as nat),
            ),
        is_anew(of, k),
    ensures
        after_stages(q, a, of, k).columns == after_stages(q, b, of, k).columns,
        forall|name: Text| #[trigger] grown_after(q, a, of, n, k).contains(name),
    decreases k,
{
    hide(after_stage);
    hide(plain_stage);
    hide(shapes_alike);
    if k > 0 {
        let m = (k - 1) as nat;
        let s = of[m as int];
        let (x, y) = (after_stages(q, a, of, m), after_stages(q, b, of, m));
        let some = grown_after(q, a, of, n, m);
        lemma_shapes_after(q, a, b, of, m, n);
        assert(plain_stage(q, x, s, some));
        if !makes_anew(s) {
            let i = choose|i: int| 0 <= i < k && i < of.len() && makes_anew(#[trigger] of[i]);
            assert(i < m);
            assert(is_anew(of, m));
            lemma_full(q, a, b, of, n, m);
        }
        lemma_same_after(q, x, y, s, some);
    }
}

} // verus!
