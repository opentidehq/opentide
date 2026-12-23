//! What the rules across a module go through: every part of it, and every open
//! value.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{self, part_holds, speaks_of_the_answer, tells_of_the_answer};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, Opens, part_at};

use crate::module::*;
use crate::open::opens;
use crate::opened::Opened;
#[cfg(verus_keep_ghost)]
use crate::opened::opened;
use crate::part::Part;
#[cfg(verus_keep_ghost)]
use crate::part::part_of;
#[cfg(verus_keep_ghost)]
use crate::view::*;
use crate::walk::{Found, all_parts};
#[cfg(verus_keep_ghost)]
use crate::walk::{all_there, has, has_all, way_of};
use crate::well::{self, Verdict};

/// Whether a part can be judged with a box's answer alone.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        r == tells_of_the_answer(part_of(of)),
)]
fn tells(of: Part<'_>) -> bool {
    let mut own = Vec::new();
    opens(&mut own, of);
    proof! {
        assert(opened(Seq::<Opened<'_>>::empty()) + formal::opens(part_of(of)) =~= formal::opens(part_of(of)));
        assert(opened(own@).len() == own@.len());
    }
    if !own.is_empty() {
        return false;
    }
    match of {
        Part::Plan(_) | Part::Step(_) => false,
        Part::Predicate(p) => !matches!(p, Predicate::Open(_)),
        Part::Term(x) => match x {
            Term::Param(name) => name.as_str() == "answer",
            Term::Field(..)
            | Term::Scalar(..)
            | Term::Now
            | Term::Start
            | Term::End
            | Term::Row
            | Term::Opaque(_)
            | Term::Open(_) => false,
            _ => true,
        },
    }
}

/// Whether what always holds of a box's answer can be said of the answer
/// alone.
#[verus_spec(r =>
    ensures
        r == speaks_of_the_answer(predicate_of(*of)),
)]
fn speaks(of: &Predicate) -> bool {
    let all = all_parts(Part::Predicate(of));
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all_there(formal::Part::Predicate(predicate_of(*of)), all@),
            forall|k: int| 0 <= k < i ==> tells_of_the_answer(part_of((#[trigger] all@[k]).part)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if !tells(all[i].part) {
            proof! {
                reveal(speaks_of_the_answer);
                assert(all@[i as int].is_at(formal::Part::Predicate(predicate_of(*of))));
            }
            return false;
        }
        i += 1;
    }
    proof! {
        reveal(speaks_of_the_answer);
        let root = formal::Part::Predicate(predicate_of(*of));
        assert forall|way: formal::Way| #[trigger] part_at(root, way) is Some implies tells_of_the_answer(part_at(root, way)->0) by {
            if part_at(root, way) is Some {
                assert(has(all@, way));
                let k = choose|k: int| 0 <= k < all@.len() && way_of((#[trigger] all@[k]).way@) == way;
                assert(all@[k].is_at(root));
            }
        }
    }
    true
}

/// The box a part calls.
#[verus_spec(r =>
    ensures
        match r {
            Some(call) => formed::call_of(part_of(of)) == Some(opaque_of(*call)),
            None => formed::call_of(part_of(of)) is None,
        },
)]
fn call_of(of: Part<'_>) -> Option<&Opaque> {
    match of {
        Part::Plan(Plan::Opaque { call, .. }) => Some(call),
        Part::Term(Term::Opaque(call)) => Some(call),
        _ => None,
    }
}

/// What is wrong with a part, or with what it says of its box's answer.
#[verus_spec(r =>
    ensures
        r is Ok <==> part_holds(module_of(*m), part_of(of)),
)]
fn rules(m: &Module, of: Part<'_>) -> Verdict {
    well::part(m, of)?;
    if let Some(call) = call_of(of) {
        proof! { assert(opaque_of(*call).name == call.name@); }
        if let Some(p) = &call.holds {
            if !speaks(p) {
                return Err("what always holds of an answer speaks of something else");
            }
        }
    }
    Ok(())
}

/// The first part of some with which something is wrong, and what.
#[verus_spec(r =>
    ensures
        r is Ok <==> forall|k: int| 0 <= k < all@.len() ==> part_holds(module_of(*m), part_of((#[trigger] all@[k]).part)),
        r matches Err((i, _)) ==> i < all@.len(),
)]
pub(crate) fn all_well(m: &Module, all: &Vec<Found<'_>>) -> Result<(), (usize, &'static str)> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> part_holds(module_of(*m), part_of((#[trigger] all@[k]).part)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if let Err(says) = rules(m, all[i].part) {
            return Err((i, says));
        }
        i += 1;
    }
    Ok(())
}

verus! {

/// Whether some part of these holds an open value.
pub open spec fn some_holds(all: Seq<Found<'_>>, o: (Seq<char>, Option<nat>)) -> bool {
    exists|k: int|
        0 <= k < all.len() && formal::opens(part_of((#[trigger] all[k]).part)).contains(o)
}

/// What is in one list or the other is in both together.
pub(crate) proof fn lemma_in_either(a: Opens, b: Opens)
    ensures
        forall|o: (Seq<char>, Option<nat>)| #[trigger]
            (a + b).contains(o) <==> a.contains(o) || b.contains(o),
{
    assert forall|o: (Seq<char>, Option<nat>)| #[trigger]
        (a + b).contains(o) <==> a.contains(o) || b.contains(o) by {
        if a.contains(o) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == o;
            assert((a + b)[i] == o);
        }
        if b.contains(o) {
            let i = choose|i: int| 0 <= i < b.len() && b[i] == o;
            assert((a + b)[a.len() + i] == o);
        }
    }
}

} // verus!

/// Adds the open values of some parts.
#[verus_spec(
    ensures
        forall|o: (Seq<char>, Option<nat>)| #[trigger] opened(final(to)@).contains(o)
            <==> opened(old(to)@).contains(o) || some_holds(all@, o),
)]
pub(crate) fn add_opens<'a>(to: &mut Vec<Opened<'a>>, all: &Vec<Found<'a>>) {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|o: (Seq<char>, Option<nat>)| #[trigger] opened(to@).contains(o)
                <==> opened(old(to)@).contains(o) || some_holds(all@.take(i as int), o),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof_decl! { let ghost was = opened(to@); }
        opens(to, all[i].part);
        proof! {
            let own = formal::opens(part_of(all@[i as int].part));
            lemma_in_either(was, own);
            let (less, more) = (all@.take(i as int), all@.take(i + 1));
            assert forall|o: (Seq<char>, Option<nat>)| some_holds(more, o) <==> some_holds(less, o) || own.contains(o) by {
                if some_holds(less, o) {
                    let k = choose|k: int| 0 <= k < less.len() && formal::opens(part_of((#[trigger] less[k]).part)).contains(o);
                    assert(more[k] == less[k]);
                }
                if own.contains(o) {
                    assert(more[i as int] == all@[i as int]);
                }
                if some_holds(more, o) {
                    let k = choose|k: int| 0 <= k < more.len() && formal::opens(part_of((#[trigger] more[k]).part)).contains(o);
                    if k < i {
                        assert(less[k] == more[k]);
                    }
                }
            }
        }
        i += 1;
    }
    proof! { assert(all@.take(all@.len() as int) =~= all@); }
}

verus! {

/// Whether open values with one `id` have as many candidates, two or more.
pub open spec fn agree(of: Opens) -> bool {
    &&& forall|a: (Seq<char>, Option<nat>), b: (Seq<char>, Option<nat>)| #[trigger]
        of.contains(a) && #[trigger] of.contains(b) && a.0 == b.0 ==> a.1 == b.1
    &&& forall|a: (Seq<char>, Option<nat>)| #[trigger]
        of.contains(a) ==> (a.1 matches Some(n) ==> n >= 2)
}

} // verus!

/// The open value that doesn't agree with those before it, and why.
#[verus_spec(r =>
    ensures
        r is None <==> agree(opened(of@)),
)]
pub(crate) fn disagrees<'a>(of: &Vec<Opened<'a>>) -> Option<(&'a String, &'static str)> {
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= of@.len(),
            opened(of@).len() == of@.len(),
            forall|k: int| 0 <= k < j ==> ((#[trigger] opened(of@)[k]).1 matches Some(n) ==> n >= 2),
            forall|a: int, b: int| 0 <= a < b < j && (#[trigger] opened(of@)[a]).0 == (#[trigger] opened(of@)[b]).0
                ==> opened(of@)[a].1 == opened(of@)[b].1,
        decreases of@.len() - j,
    ))]
    while j < of.len() {
        let one = &of[j];
        proof_decl! { let ghost all = opened(of@); }
        proof! { assert(all.contains(all[j as int])); }
        if let Some(n) = one.many {
            if n < 2 {
                return Some((one.id, "an open value has fewer than two candidates"));
            }
        }
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= j < of@.len(),
                *one == of@[j as int],
                all == opened(of@),
                all.len() == of@.len(),
                all.contains(all[j as int]),
                forall|a: int| 0 <= a < i && (#[trigger] all[a]).0 == all[j as int].0 ==> all[a].1 == all[j as int].1,
            decreases j - i,
        ))]
        while i < j {
            if of[i].id.as_str() == one.id.as_str() {
                let same = match (of[i].many, one.many) {
                    (Some(a), Some(b)) => a == b,
                    (None, None) => true,
                    _ => false,
                };
                if !same {
                    proof! { assert(all.contains(all[i as int])); }
                    return Some((
                        one.id,
                        "open values with one `id` have lists of different lengths",
                    ));
                }
            }
            i += 1;
        }
        j += 1;
    }
    None
}
