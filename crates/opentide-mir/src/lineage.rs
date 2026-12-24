//! What a module reads of the events of its sources: through each plan once,
//! with all that is asked of it, from those that refer to others down.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

use crate::asked::Asked;
#[cfg(verus_keep_ghost)]
use crate::asked::asked_of;
#[cfg(verus_keep_ghost)]
use crate::gathered::plan_roots;
use crate::going::*;
use crate::module::*;
use crate::part::Part;
#[cfg(verus_keep_ghost)]
use crate::part::{owns, part_of};
use crate::steps::*;
#[cfg(verus_keep_ghost)]
use crate::tall::tall;

/// Goes through a part, of which some columns are asked: what it names itself
/// is read, and what it asks of a plan waits there.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    with Ghost(m): Ghost<means::Module>
    requires
        are_its(m, *plans),
        all_good(m, part_of(of)),
        old(to).waiting@.len() == plans@.len(),
    ensures
        final(to).waiting@.len() == plans@.len(),
        gone_on(m, *plans, part_of(of), *old(to), *final(to)),
        forall|source: Seq<char>, column: Option<Seq<char>>|
            #[trigger] in_all(m, plan_roots(*plans), *final(to), source, column)
            == (in_all(m, plan_roots(*plans), *old(to), source, column)
                || asks_it(m, part_of(of), asked_of(*columns), source, column)),
    decreases tall(part_of(of)), 1nat,
)]
pub(crate) fn walk(plans: &Vec<(String, Plan)>, of: Part<'_>, columns: &Asked, to: &mut Going) {
    proof_with! { Ghost(m) }
    let named = plan_here(of);
    if let Some(name) = named {
        proof_with! { Ghost(m) }
        wait_there(plans, name, columns, to);
    } else {
        proof_with! { Ghost(m) }
        walk_parts(plans, of, columns, to);
    }
}

/// The same for one that is no `ref`: reads what it names, and goes through
/// its own parts.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    with Ghost(m): Ghost<means::Module>
    requires
        no_ref(part_of(of)),
        are_its(m, *plans),
        all_good(m, part_of(of)),
        old(to).waiting@.len() == plans@.len(),
    ensures
        final(to).waiting@.len() == plans@.len(),
        gone_on(m, *plans, part_of(of), *old(to), *final(to)),
        forall|source: Seq<char>, column: Option<Seq<char>>|
            #[trigger] in_all(m, plan_roots(*plans), *final(to), source, column)
            == (in_all(m, plan_roots(*plans), *old(to), source, column)
                || asks_it(m, part_of(of), asked_of(*columns), source, column)),
    decreases tall(part_of(of)), 0nat,
)]
fn walk_parts(plans: &Vec<(String, Plan)>, of: Part<'_>, columns: &Asked, to: &mut Going) {
    proof_decl! {
        let ghost roots = plan_roots(*plans);
        let ghost it = part_of(of);
        let ghost these = asked_of(*columns);
    }
    proof! {
        lemma_good(m, it);
        lemma_by_parts(m, it, these);
        lemma_before(m, it, these, 0);
    }
    proof_with! { Ghost(m), Ghost(*plans) }
    read_here(of, columns, to);
    let own = those_of(of);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= own@.len(),
            it == part_of(of),
            these == asked_of(*columns),
            roots == plan_roots(*plans),
            owns(own@) == own_parts(it),
            all_good(m, it),
            forall|j: int| #![trigger own_parts(it)[j]] 0 <= j < own_parts(it).len()
                ==> all_good(m, own_parts(it)[j].0) && tall(own_parts(it)[j].0) < tall(it),
            are_its(m, *plans),
            to.waiting@.len() == plans@.len(),
            gone_on(m, *plans, it, *old(to), *to),
            forall|source: Seq<char>, column: Option<Seq<char>>|
                #[trigger] in_all(m, roots, *to, source, column)
                == (in_all(m, roots, *old(to), source, column)
                    || names_it(it, these, source, column)
                    || asked_before(m, it, these, i as int, source, column)),
        decreases own@.len() - i,
    ))]
    while i < own.len() {
        proof! { assert(owns(own@)[i as int].0 == part_of(own@[i as int].part)); }
        proof_decl! { let ghost was = *to; }
        proof_with! { Ghost(m) }
        let more = ask(of, i, columns);
        proof_with! { Ghost(m) }
        walk(plans, own[i].part, &more, to);
        proof! {
            lemma_before(m, it, these, i as int);
            lemma_gone_on(m, *plans, it, i as int, *old(to), was, *to);
        }
        i += 1;
    }
}
