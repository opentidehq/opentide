//! One value for each of several parts, computed one by one, against what the
//! definition gives for all of them in every world and scope that these are.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;

#[cfg(verus_keep_ghost)]
use crate::called::lemma_each_stops;
#[cfg(verus_keep_ghost)]
use crate::given::{Ended, ends, lacking};
#[cfg(verus_keep_ghost)]
use crate::scope::{Here, Scope, scope_is, suits};

verus! {

/// What each part gives, by its number, in a world and a scope.
#[cfg(verus_keep_ghost)]
pub(crate) type Family<X> = spec_fn(World, Sees) -> spec_fn(int) -> Fate<X>;

/// Whether a world and a scope are the ones at hand.
pub open(crate) spec fn is_here(w: Here, at: Scope, f: World, s: Sees) -> bool {
    suits(w, f) && scope_is(at, s)
}

/// Whether what was found is what the definition gives.
pub open(crate) spec fn agrees<X>(w: Here, r: Result<X, Ended>, f: Fate<X>) -> bool {
    match (r, f) {
        (Ok(v), Ok(x)) => v == x,
        (Err(Ended::Lacks(what)), _) => lacking(*w.env, what),
        (Err(why), Err(stop)) => ends(*w.env, why, stop),
        _ => false,
    }
}

/// Whether the part with this number gives this.
pub open(crate) spec fn gives<X>(
    w: Here,
    at: Scope,
    of: Family<X>,
    i: int,
    r: Result<X, Ended>,
) -> bool {
    forall|f: World, s: Sees| is_here(w, at, f, s) ==> agrees(w, r, #[trigger] of(f, s)(i))
}

/// Whether this is what the first `n` parts give together.
pub open(crate) spec fn all_give<X>(
    w: Here,
    at: Scope,
    of: Family<X>,
    n: nat,
    r: Result<Seq<X>, Ended>,
) -> bool {
    forall|f: World, s: Sees| is_here(w, at, f, s) ==> agrees(w, r, #[trigger] each(n, of(f, s)))
}

/// No part gives nothing.
pub(crate) proof fn lemma_none<X>(w: Here, at: Scope, of: Family<X>)
    ensures
        all_give(w, at, of, 0, Ok(Seq::empty())),
{
}

/// One part more gives one value more.
pub(crate) proof fn lemma_next<X>(w: Here, at: Scope, of: Family<X>, i: nat, found: Seq<X>, x: X)
    requires
        all_give(w, at, of, i, Ok(found)),
        gives(w, at, of, i as int, Ok(x)),
    ensures
        all_give(w, at, of, i + 1, Ok(found.push(x))),
{
    assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
        w,
        Ok(found.push(x)),
        #[trigger] each(i + 1, of(f, s)),
    ) by {
        assert(agrees(w, Ok(found), each(i, of(f, s))));
        assert(agrees(w, Ok(x), of(f, s)(i as int)));
    }
}

/// Where a part stops, all of them do.
pub(crate) proof fn lemma_stops<X>(
    w: Here,
    at: Scope,
    of: Family<X>,
    i: nat,
    n: nat,
    found: Seq<X>,
    why: Ended,
)
    requires
        i < n,
        all_give(w, at, of, i, Ok(found)),
        gives(w, at, of, i as int, Err(why)),
    ensures
        all_give(w, at, of, n, Err(why)),
{
    assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
        w,
        Err(why),
        #[trigger] each(n, of(f, s)),
    ) by {
        assert(agrees(w, Ok(found), each(i, of(f, s))));
        assert(agrees(w, Err(why), of(f, s)(i as int)));
        if !(why is Lacks) {
            assert(each(i + 1, of(f, s)) is Err);
            lemma_each_stops(n, of(f, s), i + 1);
        }
    }
}

} // verus!
