//! The chains of a `path`: "each row's `to` equals the next row's `from`, no
//! row is used twice and, where `time` is given, it does not decrease"
//! (specs/mir.md, "Plans"). They are found with a list of those still to go
//! on from, not by recursion: a chain is as long as its table.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{Link, chains, longer};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, keys};

use crate::budget::Budget;
use crate::given::Ended;
#[cfg(verus_keep_ghost)]
use crate::given::Lacks;
#[cfg(verus_keep_ghost)]
use crate::grouping::{are_rows, ints_of};
#[cfg(verus_keep_ghost)]
use crate::sides::all_matches;
#[cfg(verus_keep_ghost)]
use crate::stand::key_of;
use crate::stand::{same_key, stand};
use crate::value::Value;
use crate::work::compare_value;

/// What a `path` knows of a link row.
#[verus_verify]
pub(crate) struct Linked {
    /// The number of its row.
    pub(crate) row: usize,
    /// Its `from`.
    pub(crate) from: Value,
    /// Its `to`.
    pub(crate) to: Value,
    /// Its `time`, where one is given.
    pub(crate) time: Option<Value>,
    /// Whether a chain may start with it.
    pub(crate) starts: bool,
    /// Whether one may end with it.
    pub(crate) ends: bool,
}

verus! {

/// The same, to the definition.
pub open(crate) spec fn link_of(of: Linked) -> Link {
    Link {
        row: of.row as int,
        from: key_of(of.from),
        to: key_of(of.to),
        time: match of.time {
            Some(time) => Some(key_of(time)),
            None => None,
        },
        starts: of.starts,
        ends: of.ends,
    }
}

/// All of them.
pub open(crate) spec fn links_of(of: Seq<Linked>) -> Seq<Link> {
    of.map_values(|x: Linked| link_of(x))
}

/// A limit, to the definition.
pub open(crate) spec fn most_of(max: Option<u64>) -> Option<nat> {
    match max {
        Some(max) => Some(max as nat),
        None => None,
    }
}

/// Which links a chain may start with.
pub open(crate) spec fn may_start(links: Seq<Link>, max: Option<nat>) -> spec_fn(int) -> bool {
    |i: int| links[i].starts && max != Some(0nat)
}

/// The chains that start with this link.
pub open(crate) spec fn started(links: Seq<Link>, max: Option<nat>) -> spec_fn(int) -> Seq<
    Seq<int>,
> {
    |i: int| chains(links, seq![i], max, links.len())
}

/// Those that start with one of the first `n`.
pub open(crate) spec fn first_chains(links: Seq<Link>, max: Option<nat>, n: nat) -> Seq<Seq<int>> {
    Seq::new(n, |i: int| i).filter(may_start(links, max)).map_values(started(links, max)).flatten()
}

/// Whether a chain goes on with this link.
spec fn goes_on(links: Seq<Link>, chain: Seq<int>, j: int) -> bool {
    let (here, next) = (links[chain.last()], links[j]);
    !chain.contains(j) && !(next.from is Missing) && next.from == here.to && match (
        here.time,
        next.time,
    ) {
        (Some(a), Some(b)) => !(keys(b, a) is Before),
        _ => true,
    }
}

/// How many more links a chain could have.
spec fn left(links: Seq<Link>, chain: Seq<int>) -> nat {
    (links.len() + 1 - chain.len()) as nat
}

/// The chains that go on from these, the last first.
spec fn to_do(links: Seq<Link>, max: Option<nat>, open: Seq<Seq<int>>) -> Seq<Seq<int>>
    decreases open.len(),
{
    if open.len() == 0 {
        Seq::empty()
    } else {
        chains(links, open.last(), max, left(links, open.last())) + to_do(
            links,
            max,
            open.drop_last(),
        )
    }
}

/// With one more to go on from.
proof fn lemma_to_do(links: Seq<Link>, max: Option<nat>, open: Seq<Seq<int>>, one: Seq<int>)
    ensures
        to_do(links, max, open.push(one)) == chains(links, one, max, left(links, one)) + to_do(
            links,
            max,
            open,
        ),
{
    assert(open.push(one).drop_last() =~= open);
}

/// Whether these are chains of links there are.
pub open(crate) spec fn are_chains(of: Seq<Vec<usize>>, n: int) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> are_rows((#[trigger] of[i])@, n) && 0 < of[i]@.len() <= n + 1
}

/// The chains from one link more.
proof fn lemma_first(links: Seq<Link>, max: Option<nat>, i: nat)
    ensures
        first_chains(links, max, i + 1) == if may_start(links, max)(i as int) {
            first_chains(links, max, i) + started(links, max)(i as int)
        } else {
            first_chains(links, max, i)
        },
{
    reveal(Seq::filter);
    let upto = Seq::new(i + 1, |i: int| i);
    let before = Seq::new(i, |i: int| i);
    assert(upto.drop_last() =~= before);
    let some = before.filter(may_start(links, max));
    let each = started(links, max);
    assert(some.push(i as int).map_values(each) =~= some.map_values(each).push(each(i as int)));
    some.map_values(each).lemma_flatten_push(each(i as int));
}

} // verus!

/// Whether a chain has this link.
#[verus_spec(r =>
    ensures
        r == ints_of(chain@).contains(j as int),
)]
fn has_link(chain: &Vec<usize>, j: usize) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= chain@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] ints_of(chain@)[k] != j,
        decreases chain@.len() - i,
    ))]
    while i < chain.len() {
        proof! { assert(ints_of(chain@)[i as int] == chain@[i as int]); }
        if chain[i] == j {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a chain goes on with this link.
#[verus_spec(r =>
    requires
        j < links@.len(),
        chain@.len() > 0,
        are_rows(chain@, links@.len() as int),
    ensures
        r == goes_on(links_of(links@), ints_of(chain@), j as int),
)]
fn follows(links: &Vec<Linked>, chain: &Vec<usize>, j: usize) -> bool {
    let last = chain[chain.len() - 1];
    let (here, next) = (&links[last], &links[j]);
    proof! {
        assert(ints_of(chain@).last() == last as int);
        assert(links_of(links@)[last as int] == link_of(*here));
        assert(links_of(links@)[j as int] == link_of(*next));
        assert(key_of(Value::Missing) == Key::Missing);
    }
    if has_link(chain, j)
        || same_key(&next.from, &Value::Missing)
        || !same_key(&next.from, &here.to)
    {
        return false;
    }
    match (&here.time, &next.time) {
        (Some(a), Some(b)) => !matches!(stand(b, a), Ordering::Less),
        _ => true,
    }
}

/// Puts the chains that are one link longer with those still to go on from.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(max): Ghost<Option<nat>>,
    requires
        chain@.len() > 0,
        chain@.len() <= links@.len(),
        are_rows(chain@, links@.len() as int),
        are_chains(old(open)@, links@.len() as int),
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
        r is Ok ==> are_chains(final(open)@, links@.len() as int),
        r is Ok ==> to_do(links_of(links@), max, all_matches(final(open)@)) == longer(
            links_of(links@),
            ints_of(chain@),
            max,
            left(links_of(links@), ints_of(chain@)),
            links@.len(),
        ) + to_do(links_of(links@), max, all_matches(old(open)@)),
)]
fn go_on(
    open: &mut Vec<Vec<usize>>,
    links: &Vec<Linked>,
    chain: &Vec<usize>,
    budget: &Budget,
) -> Result<(), Ended> {
    compare_value(budget, &links[chain[chain.len() - 1]].to, links.len())?;
    let mut j = links.len();
    proof_decl! {
        let ghost all = links_of(links@);
        let ghost own = ints_of(chain@);
        let ghost most = left(all, own);
        let ghost before = to_do(all, max, all_matches(open@));
        let ghost whole = longer(all, own, max, most, links@.len()) + before;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= links@.len(),
            0 < chain@.len() <= links@.len(),
            are_rows(chain@, links@.len() as int),
            are_chains(open@, links@.len() as int),
            all == links_of(links@),
            all.len() == links@.len(),
            own == ints_of(chain@),
            own.len() == chain@.len(),
            most == left(all, own),
            longer(all, own, max, most, j as nat) + to_do(all, max, all_matches(open@)) == whole,
        decreases j,
    ))]
    while j > 0 {
        j -= 1;
        proof_decl! {
            let ghost was = all_matches(open@);
            let ghost rest = to_do(all, max, was);
            let ghost low = longer(all, own, max, most, j as nat);
        }
        let on = follows(links, chain, j);
        proof! {
            assert(longer(all, own, max, most, j as nat + 1) == low + if goes_on(
                all, own, j as int) {
                chains(all, own.push(j as int), max, (most - 1) as nat)
            } else {
                Seq::empty()
            });
            assert(low + Seq::<Seq<int>>::empty() =~= low);
        }
        if on {
            budget.spend(chain.len() as u64)?;
            let mut one = chain.clone();
            one.push(j);
            proof! { assert(ints_of(one@) =~= own.push(j as int)); }
            open.push(one);
            proof! {
                let more = chains(all, own.push(j as int), max, (most - 1) as nat);
                assert(all_matches(open@) =~= was.push(own.push(j as int)));
                lemma_to_do(all, max, was, own.push(j as int));
                assert((low + more) + rest =~= low + (more + rest));
            }
        }
    }
    proof! {
        assert(Seq::<Seq<int>>::empty() + to_do(all, max, all_matches(open@)) =~= to_do(
            all, max, all_matches(open@)));
    }
    Ok(())
}

/// The links a chain starts with, the last first.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        are_chains(r@, links@.len() as int),
        to_do(links_of(links@), most_of(max), all_matches(r@)) == first_chains(
            links_of(links@),
            most_of(max),
            links@.len(),
        ),
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
fn firsts(links: &Vec<Linked>, max: Option<u64>) -> Vec<Vec<usize>> {
    let mut open: Vec<Vec<usize>> = Vec::new();
    let mut i = links.len();
    let none = matches!(max, Some(0));
    proof_decl! {
        let ghost all = links_of(links@);
        let ghost most = most_of(max);
        let ghost whole = first_chains(all, most, links@.len());
    }
    proof! {
        assert(whole + to_do(all, most, all_matches(open@)) =~= whole);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= links@.len(),
            all == links_of(links@),
            all.len() == links@.len(),
            most == most_of(max),
            none == (most == Some(0nat)),
            are_chains(open@, links@.len() as int),
            first_chains(all, most, i as nat) + to_do(all, most, all_matches(open@)) == whole,
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        proof_decl! {
            let ghost was = all_matches(open@);
            let ghost rest = to_do(all, most, was);
            let ghost low = first_chains(all, most, i as nat);
        }
        proof! {
            lemma_first(all, most, i as nat);
            assert(all[i as int] == link_of(links@[i as int]));
        }
        if links[i].starts && !none {
            let mut one: Vec<usize> = Vec::new();
            one.push(i);
            proof! { assert(ints_of(one@) =~= seq![i as int]); }
            open.push(one);
            proof! {
                let more = started(all, most)(i as int);
                assert(all_matches(open@) =~= was.push(seq![i as int]));
                lemma_to_do(all, most, was, seq![i as int]);
                assert((low + more) + rest =~= low + (more + rest));
            }
        }
    }
    proof! {
        reveal(Seq::filter);
        let none = Seq::new(0, |i: int| i);
        assert(none.filter(may_start(all, most)).map_values(started(all, most)) =~= Seq::empty());
        assert(first_chains(all, most, 0) =~= Seq::empty());
        assert(first_chains(all, most, 0) + to_do(all, most, all_matches(open@)) =~= to_do(
            all, most, all_matches(open@)));
    }
    open
}

/// Every chain, those from the first link first.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => are_chains(r@, links@.len() as int) && all_matches(r@) == first_chains(
                links_of(links@), most_of(max), links@.len()),
            Err(why) => why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(
                Lacks::Depth,
            ),
        },
)]
pub(crate) fn all_chains(
    links: &Vec<Linked>,
    max: Option<u64>,
    budget: &Budget,
) -> Result<Vec<Vec<usize>>, Ended> {
    let mut open = firsts(links, max);
    let mut out: Vec<Vec<usize>> = Vec::new();
    proof_decl! {
        let ghost all = links_of(links@);
        let ghost most = most_of(max);
        let ghost whole = first_chains(all, most, links@.len());
    }
    proof! {
        assert(all_matches(out@) + to_do(all, most, all_matches(open@)) =~= whole);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all == links_of(links@),
            all.len() == links@.len(),
            most == most_of(max),
            are_chains(open@, links@.len() as int),
            are_chains(out@, links@.len() as int),
            all_matches(out@) + to_do(all, most, all_matches(open@)) == whole,
        ensures
            open@.len() == 0,
        decreases whole.len() - out@.len(),
    ))]
    while !open.is_empty() {
        proof_decl! { let ghost was = all_matches(open@); }
        let Some(chain) = open.pop() else {
            break;
        };
        proof_decl! {
            let ghost done = all_matches(out@);
            let ghost own = ints_of(chain@);
            let ghost rest = to_do(all, most, all_matches(open@));
            let ghost more = longer(all, own, most, left(all, own), links@.len());
        }
        proof! {
            assert(was =~= all_matches(open@).push(own));
            lemma_to_do(all, most, all_matches(open@), own);
        }
        let ended = chain.len() > links.len()
            || match max {
                Some(max) => chain.len() as u64 == max,
                None => false,
            };
        if !ended {
            proof_with! { Ghost(most) }
            go_on(&mut open, links, &chain, budget)?;
        }
        out.push(chain);
        proof! {
            assert(all_matches(out@) =~= done.push(own));
            if ended {
                assert(done + (seq![own] + rest) =~= done.push(own) + rest);
            } else {
                assert(done + ((seq![own] + more) + rest) =~= done.push(own) + (more + rest));
            }
        }
    }
    proof! { assert(all_matches(out@) + Seq::<Seq<int>>::empty() =~= all_matches(out@)); }
    Ok(out)
}
