//! Whether the filters of a module can be taken apart: their tests give the same
//! wherever they stand, and stop nothing (`opentide_semantics::quiet`).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, Way, part_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::quiet::{self, never_fails, quiet_itself};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_semantics::words::{Depends, OnFail, OnFailure, OnUrlFail, Repeats};

use crate::checked::Checked;
use crate::module::{Choice, Function, Opaque, Plan, Predicate, Reach, Term};
use crate::part::Part;
#[cfg(verus_keep_ghost)]
use crate::part::part_of;
#[cfg(verus_keep_ghost)]
use crate::view::{
    chosen, first_at, function_of, lemma_first_at, module_of, named, named_plans_of, opaque_of,
    plan_of, predicate_of, reach_of, term_of,
};
use crate::walk::all_parts;
#[cfg(verus_keep_ghost)]
use crate::walk::{all_there, has_all, way_of};

verus! {

/// Something is under a name where the name first stands.
proof fn lemma_named_at<T>(of: Seq<(Text, T)>, name: Text)
    ensures
        named(of).dom().contains(name) ==> 0 <= first_at(of, name) < of.len(),
{
    lemma_first_at(of, name);
    if named(of).dom().contains(name) {
        let names = Seq::new(of.len(), |i: int| of[i].0);
        assert(names.contains(name));
        let k = choose|k: int| 0 <= k < of.len() && names[k] == name;
        assert(of[k].0 == name);
    }
}

} // verus!

/// Whether a failure surely gives no value.
#[verus_spec(r => ensures r == (chosen(*of) == means::Choice::Set(OnFail::Missing)))]
fn is_missing(of: &Choice<OnFail>) -> bool {
    matches!(of, Choice::Set(OnFail::Missing))
}

/// Whether a function never fails the run.
#[verus_spec(r => ensures r == never_fails(function_of(*of)))]
fn gives(of: &Function) -> bool {
    match of {
        Function::Cast { on_fail, .. }
        | Function::ParseTime { on_fail, .. }
        | Function::ParseJson { on_fail }
        | Function::Base64Decode { on_fail, .. }
        | Function::HexDecode { on_fail, .. } => is_missing(on_fail),
        Function::UrlDecode { on_fail, .. } => {
            matches!(on_fail, Choice::Set(OnUrlFail::Missing | OnUrlFail::Keep))
        }
        _ => true,
    }
}

/// Whether a box is asked by its arguments alone, and gives nothing where it fails.
#[verus_spec(r =>
    ensures
        r == quiet_itself(formal::Part::Term(means::Term::Opaque(opaque_of(*of)))),
)]
fn answers(of: &Opaque) -> bool {
    matches!(of.reads, Depends::Args)
        && matches!(of.repeats, Repeats::Always)
        && matches!(of.on_failure, Some(OnFailure::Missing))
}

/// Whether a term, those in it aside, gives the same everywhere and stops nothing.
#[verus_verify(spinoff_prover)]
#[verus_spec(r => ensures r == quiet_itself(formal::Part::Term(term_of(*of))))]
fn term(of: &Term) -> bool {
    match of {
        Term::Scalar(..) => false,
        Term::Call(f, _, _) => gives(f),
        Term::Opaque(ask) => answers(ask),
        _ => true,
    }
}

/// The same of any part.
#[verus_spec(r => ensures r == quiet_itself(part_of(of)))]
fn is_quiet(of: Part<'_>) -> bool {
    match of {
        Part::Predicate(_) => true,
        Part::Term(of) => term(of),
        Part::Plan(_) | Part::Step(_) => false,
    }
}

/// Whether a predicate does, with all that is in it.
#[verus_spec(r => ensures r == quiet::quiet(formal::Part::Predicate(predicate_of(*of))))]
fn predicate(of: &Predicate) -> bool {
    let all = all_parts(Part::Predicate(of));
    proof_decl! { let ghost root = formal::Part::Predicate(predicate_of(*of)); }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            root == formal::Part::Predicate(predicate_of(*of)),
            all_there(root, all@),
            has_all(root, all@),
            forall|k: int| 0 <= k < i ==> quiet_itself(part_of((#[trigger] all@[k]).part)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if !is_quiet(all[i].part) {
            proof! {
                reveal(quiet::quiet);
                assert(all@[i as int].is_at(root));
                assert(part_at(root, way_of(all@[i as int].way@)) is Some);
            }
            return false;
        }
        i += 1;
    }
    proof! {
        reveal(quiet::quiet);
        assert forall|way: Way| #[trigger] part_at(root, way) is Some implies quiet_itself(part_at(root, way)->0) by {
            let k = choose|k: int| 0 <= k < all@.len() && way_of((#[trigger] all@[k]).way@) == way;
            assert(all@[k].is_at(root));
        }
    }
    true
}

/// Whether a source reads the run's window, or everything.
#[verus_spec(r => ensures r == !(reach_of(*of) is Between))]
fn is_fixed(of: &Reach) -> bool {
    match of {
        Reach::Run | Reach::All => true,
        Reach::Between(..) => false,
    }
}

/// Whether a plan is a chain of filters whose predicates do.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        r == quiet::comes_apart(plan_of(*of)),
    decreases of,
)]
fn plan(of: &Plan) -> bool {
    match of {
        Plan::Source { window, .. } => is_fixed(window),
        Plan::Reference { .. } => true,
        Plan::Filter { input, condition } => predicate(condition) && plan(input),
        _ => false,
    }
}

/// Whether every plan of a module is a chain of filters over what it reads, whose
/// tests give the same wherever they stand and stop nothing. Then it gives the same
/// rows when such a filter is made into two.
#[must_use]
#[verus_spec(r =>
    ensures
        r ==> forall|name: Text| #[trigger]
            of@.plans.dom().contains(name) ==> quiet::comes_apart(of@.plans[name]),
)]
pub fn comes_apart(of: &Checked) -> bool {
    let m = of.module();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= m.plans@.len(),
            forall|k: int| 0 <= k < i ==> quiet::comes_apart(plan_of((#[trigger] m.plans@[k]).1)),
        decreases m.plans@.len() - i,
    ))]
    while i < m.plans.len() {
        if !plan(&m.plans[i].1) {
            return false;
        }
        i += 1;
    }
    proof! {
        assert forall|name: Text| #[trigger] of@.plans.dom().contains(name) implies quiet::comes_apart(of@.plans[name]) by {
            lemma_named_at(named_plans_of(m.plans), name);
            let k = first_at(named_plans_of(m.plans), name);
            assert(quiet::comes_apart(plan_of(m.plans@[k].1)));
        }
    }
    true
}
