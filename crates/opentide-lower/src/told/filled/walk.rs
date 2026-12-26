//! The induction over a tidy template: the row filled with any arguments is read
//! wherever it is read filled with their names, and has the same value.

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
use opentide_semantics::form::readers;
use opentide_semantics::formed::admits;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, pred, term};
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::{Spot, elsewhere, filled_with, may_bind, reference, references, tidy_at};
use crate::made::plainly;

verus! {

/// A draft's row and the row alone, with what both are asked about.
pub ghost struct Case {
    /// The world of the draft.
    pub w: World,
    /// The world of the row alone.
    pub row: World,
    /// The arguments as they are written.
    pub of: Seq<formal::Json>,
    /// Where the draft has its arguments.
    pub at: Scope,
    /// The elements that the arguments read, by name.
    pub keep: Set<Text>,
    /// The values of the arguments.
    pub args: Seq<Value>,
}

/// Whether a scope differs from the one of the arguments in elements that none
/// of them reads.
pub open spec fn kept(here: Scope, at: Scope, keep: Set<Text>) -> bool {
    &&& elsewhere(here, at)
    &&& forall|name: Text| #[trigger]
        keep.contains(name) ==> here.elements.contains_key(name) && at.elements.contains_key(name)
            && here.elements[name] == at.elements[name]
}

/// Whether every reading of a value as a term has this value in every such
/// scope.
pub open spec fn answers(
    w: World,
    j: formal::Json,
    at: Scope,
    keep: Set<Text>,
    v: Value,
) -> bool {
    forall|deep: nat|
        (#[trigger] (readers(deep).term)(j)) matches Some(x) ==> forall|here: Scope| #[trigger]
            kept(here, at, keep) ==> term(w, x, here) == Ok::<Value, opentide_semantics::env::Stop>(
                v,
            )
}

/// What the two worlds and the arguments are to each other.
pub open spec fn held(h: Case) -> bool {
    &&& admits(h.w.module, h.w.env)
    &&& h.row.env == h.w.env
    &&& h.row.module.tokenizers == h.w.module.tokenizers
    &&& h.row.run.now == h.w.run.now
    &&& h.of.len() == h.args.len()
    &&& forall|i: int|
        0 <= i < h.of.len() ==> plainly(#[trigger] h.of[i]) && answers(
            h.w,
            h.of[i],
            h.at,
            h.keep,
            h.args[i],
        )
    &&& forall|name: Text| #[trigger] h.keep.contains(name) ==> name == "it"@
}

/// A scope of the row alone and one of the draft, inside the elements `bound`:
/// the first names each argument's value, and both have the same under each
/// element the row binds.
pub open spec fn paired(h: Case, a: Scope, b: Scope, bound: Seq<Seq<char>>) -> bool {
    &&& kept(b, h.at, h.keep)
    &&& forall|i: int|
        0 <= i < h.args.len() ==> a.elements.contains_key(#[trigger] reference(i))
            && a.elements[reference(i)] == h.args[i]
    &&& forall|name: Seq<char>| #[trigger]
        bound.contains(name) ==> may_bind(name) && a.elements.contains_key(name)
            && b.elements.contains_key(name) && a.elements[name] == b.elements[name]
}

/// A tidy term filled with the arguments, read by the readers of some depth: the
/// same readers read it filled with their names, it stops nothing, and every
/// reading of the second has its value.
// TODO
pub proof fn lemma_term_filled(
    h: Case,
    t: formal::Json,
    deep: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    y: means::Term,
)
    requires
        held(h),
        tidy_at(t, Spot::Term, bound),
        paired(h, a, b, bound),
        (readers(deep).term)(filled_with(t, h.of)) == Some(y),
    ensures
        (readers(deep).term)(filled_with(t, references(h.args.len()))) is Some,
        term(h.w, y, b) is Ok,
        forall|d: nat|
            (#[trigger] (readers(d).term)(filled_with(t, references(h.args.len())))) matches Some(x)
                ==> term(h.row, x, a) == term(h.w, y, b),
{
    assume(false);  // TODO
}

/// The same of a predicate.
// TODO
pub proof fn lemma_pred_filled(
    h: Case,
    t: formal::Json,
    deep: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    q: means::Predicate,
)
    requires
        held(h),
        tidy_at(t, Spot::Pred, bound),
        paired(h, a, b, bound),
        (readers(deep).predicate)(filled_with(t, h.of)) == Some(q),
    ensures
        (readers(deep).predicate)(filled_with(t, references(h.args.len()))) is Some,
        pred(h.w, q, b) is Ok,
        forall|d: nat|
            (#[trigger] (readers(d).predicate)(
                filled_with(t, references(h.args.len())),
            )) matches Some(p) ==> pred(h.row, p, a) == pred(h.w, q, b),
{
    assume(false);  // TODO
}

} // verus!
