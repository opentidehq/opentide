//! The order an engine picks for rows whose order nothing says (specs/mir.md,
//! "Traces, rows and environments"): the environment's, which is always one of
//! all the rows.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Site, is_order, picked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;

use crate::given::{Ended, Given, Lacks, Picks};
#[cfg(verus_keep_ghost)]
use crate::given::{given_by, lacking, order_of, shuffled_by};

verus! {

/// Some numbers of rows, to the definition.
pub open(crate) spec fn numbers_of(of: Seq<usize>) -> Seq<int> {
    of.map_values(|i: usize| i as int)
}

/// A shuffle has each item it is given, once.
proof fn lemma_shuffled(seed: nat, of: Seq<int>)
    requires
        of.no_duplicates(),
    ensures
        shuffled_by(seed, of).len() == of.len(),
        shuffled_by(seed, of).no_duplicates(),
        forall|x: int| #[trigger] shuffled_by(seed, of).contains(x) ==> of.contains(x),
    decreases of.len(),
{
    if of.len() > 0 {
        let k = seed as int % of.len() as int;
        let rest = of.remove(k);
        assert forall|i: int, j: int| 0 <= i < j < rest.len() implies rest[i] != rest[j] by {}
        lemma_shuffled(seed / of.len(), rest);
        let after = shuffled_by(seed / of.len(), rest);
        let all = seq![of[k]] + after;
        assert(all == shuffled_by(seed, of));
        assert forall|x: int| #[trigger] rest.contains(x) implies of.contains(x) && x != of[k] by {
            let i = choose|i: int| 0 <= i < rest.len() && rest[i] == x;
            assert(rest[i] == of[if i < k {
                i
            } else {
                i + 1
            }]);
        }
        assert forall|x: int| #[trigger] all.contains(x) implies of.contains(x) by {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == x;
            if i > 0 {
                assert(after[i - 1] == x);
                assert(after.contains(x));
            } else {
                assert(of[k] == x);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < all.len() implies all[i] != all[j] by {
            assert(all[j] == after[j - 1]);
            if i == 0 {
                assert(after.contains(after[j - 1]));
            } else {
                assert(all[i] == after[i - 1]);
            }
        }
    }
}

/// Once the seed is spent, the rest stays in its order.
proof fn lemma_spent(of: Seq<int>)
    ensures
        shuffled_by(0, of) == of,
    decreases of.len(),
{
    if of.len() > 0 {
        assert(0int % of.len() as int == 0) by (nonlinear_arith)
            requires
                of.len() > 0,
        ;
        assert(0nat / of.len() == 0) by (nonlinear_arith)
            requires
                of.len() > 0,
        ;
        lemma_spent(of.remove(0));
        assert(seq![of[0]] + of.remove(0) =~= of);
    }
}

/// Whichever way an engine picks, it is an order of all the rows.
pub(crate) proof fn lemma_is_order(of: Picks, n: nat)
    ensures
        is_order(order_of(of, n), n),
{
    if let Picks::Shuffled(seed) = of {
        let all = Seq::new(n, |i: int| i);
        lemma_shuffled(seed as nat, all);
        let s = order_of(of, n);
        assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] s[i] < n by {
            assert(s.contains(s[i]));
        }
    }
}

} // verus!
/// The numbers below `n`, in order.
#[verus_spec(r =>
    ensures
        numbers_of(r@) == Seq::new(n as nat, |i: int| i),
)]
pub(crate) fn numbers(n: usize) -> Vec<usize> {
    let mut all: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] all@[k] == k,
        decreases n - i,
    ))]
    while i < n {
        all.push(i);
        i += 1;
    }
    proof! { assert(numbers_of(all@) =~= Seq::new(n as nat, |i: int| i)); }
    all
}

/// The items in the order with this number.
#[verus_spec(r =>
    ensures
        numbers_of(r@) == shuffled_by(seed as nat, numbers_of(of@)),
)]
fn shuffle(seed: u64, of: Vec<usize>) -> Vec<usize> {
    let mut seed = seed;
    let mut rest = of;
    let mut out: Vec<usize> = Vec::with_capacity(rest.len());
    proof_decl! { let ghost all = shuffled_by(seed as nat, numbers_of(rest@)); }
    proof! { assert(numbers_of(out@) + all =~= all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all == numbers_of(out@) + shuffled_by(seed as nat, numbers_of(rest@)),
        decreases rest@.len(),
    ))]
    while seed > 0 && !rest.is_empty() {
        let many = rest.len() as u64;
        #[expect(clippy::cast_possible_truncation, reason = "it is below the length")]
        let k = (seed % many) as usize;
        proof_decl! {
            let ghost was = rest@;
            let ghost before = out@;
        }
        let one = rest.remove(k);
        out.push(one);
        proof! {
            let of = numbers_of(was);
            assert(numbers_of(rest@) =~= of.remove(k as int));
            assert(numbers_of(out@) =~= numbers_of(before) + seq![of[k as int]]);
            let after = shuffled_by(seed as nat / of.len(), of.remove(k as int));
            assert(numbers_of(before) + (seq![of[k as int]] + after) =~= numbers_of(out@) + after);
        }
        seed /= many;
    }
    proof! {
        if seed == 0 {
            lemma_spent(numbers_of(rest@));
        } else {
            assert(numbers_of(rest@) =~= Seq::empty());
        }
        assert(numbers_of(out@ + rest@) =~= numbers_of(out@) + numbers_of(rest@));
    }
    out.append(&mut rest);
    out
}

/// The numbers below `n`, the last first.
#[verus_spec(r =>
    ensures
        numbers_of(r@) == Seq::new(n as nat, |i: int| n - 1 - i),
)]
fn backwards(n: usize) -> Vec<usize> {
    let mut all: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            all@.len() == n - i,
            forall|k: int| 0 <= k < all@.len() ==> #[trigger] all@[k] == n - 1 - k,
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        all.push(i);
    }
    proof! { assert(numbers_of(all@) =~= Seq::new(n as nat, |i: int| n - 1 - i)); }
    all
}

/// The order the engine picks of so many rows, at any site.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => r@.len() == n && (forall|i: int| 0 <= i < n ==> #[trigger] r@[i] < n) && is_order(numbers_of(r@), n as nat) && forall|e: Env, site: Site|
                #[trigger] picked(e, site, n as nat) == numbers_of(r@) || !extends(e, given_by(*g)),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
        r is Ok && n > 1 ==> g.env.pick is Some,
)]
pub(crate) fn order(g: &Given<'_>, n: usize) -> Result<Vec<usize>, Ended> {
    let Some(picks) = g.env.pick else {
        // One row, or none, has one order.
        if n > 1 {
            return Err(Ended::Lacks(Lacks::Pick));
        }
        let all = numbers(n);
        proof! {
            assert(all@.len() == numbers_of(all@).len());
            assert forall|e: Env, site: Site| #[trigger] picked(e, site, n as nat) == numbers_of(all@) by {
                let s = (e.order)(site, n as nat);
                if is_order(s, n as nat) {
                    assert(s =~= numbers_of(all@));
                }
            }
            assert forall|i: int| 0 <= i < n implies #[trigger] all@[i] < n by {
                assert(numbers_of(all@)[i] == i);
                assert(numbers_of(all@)[i] == all@[i] as int);
            }
        }
        return Ok(all);
    };
    let r = match picks {
        Picks::First => numbers(n),
        Picks::Last => backwards(n),
        Picks::Shuffled(seed) => shuffle(seed, numbers(n)),
    };
    proof! {
        assert(numbers_of(r@) == order_of(picks, n as nat));
        lemma_is_order(picks, n as nat);
        assert forall|i: int| 0 <= i < n implies #[trigger] r@[i] < n by {
            assert(numbers_of(r@)[i] == r@[i]);
        }
        assert forall|e: Env, site: Site| extends(e, given_by(*g)) implies #[trigger] picked(
            e,
            site,
            n as nat,
        ) == numbers_of(r@) by {
            assert(e.order == given_by(*g).order->Some_0);
            assert((e.order)(site, n as nat) == order_of(picks, n as nat));
        }
    }
    Ok(r)
}
