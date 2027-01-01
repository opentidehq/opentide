//! The order of the rows behind a `FORK` whose branches have one, or behind a `FROM` whose
//! subqueries do.
//!
//! Verus: proved in #5242
//!
//! Elasticsearch runs the branches at once. "Row order is preserved within each branch, but rows
//! from different branches may be interleaved" (its page on `FORK`), and which branch gives its
//! rows first changes from run to run. The subqueries of a `FROM` do the same, of which its
//! pages say nothing (both measured, Elasticsearch 9.5.6). A module's rows have no order of
//! their own, so each branch's rows get columns to order by: the place of the branch, which is
//! open, and a copy of the keys of its last `SORT`, which the rows of the other branches do not
//! have. So no key of one branch orders the rows of another.
//!
//! Of the orders that keep each branch's own (`stages::mixed`) the columns give those where no
//! branch has rows between two of another's, and some where they are mixed. No columns say every
//! order where the rows are interleaved.
//!
//! What is proved is that rows of branches without an order are left as they are. The claim
//! of `FORK` (`forked`) and that of several subqueries (`several_proof`) speak of no other.

use opentide_core::ByteSpan;
use opentide_esql::reading::{Pipeline, Step};
use vstd::prelude::*;

use super::expr::{Env, Lower};
use super::sorted::{Pipe, left_out, most_behind};
use crate::eql::value::decimal;
use crate::form::{Constant, Plan, Term};
use crate::words::{Dir, Place};

/// The most branches that Elasticsearch takes.
#[verus_verify]
const MOST_BRANCHES: u32 = 8;

/// Whether a branch ends with an order.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < pipes@.len() && (#[trigger] pipes@[i]).turns().len() > 0,
)]
fn is_ordered(pipes: &[Pipe]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pipes@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] pipes@[k]).turns().len() == 0,
        decreases pipes@.len() - i,
    ))]
    while i < pipes.len() {
        if !pipes[i].order.is_empty() {
            proof! { assert(pipes@[i as int].turns().len() > 0); }
            return true;
        }
        i += 1;
    }
    false
}

/// The most rows that branches can have together, where each starts with at most `most`.
#[verus_verify]
#[verus_spec]
fn most_of(branches: &[Pipeline], most: Option<u32>) -> Option<u32> {
    let mut all: u32 = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= branches@.len(),
        decreases branches@.len() - i,
    ))]
    while i < branches.len() {
        all = all.checked_add(most_behind(&branches[i].steps, most)?)?;
        i += 1;
    }
    Some(all)
}

/// The name of an open place: where the command starts, and the number of the branch from 1.
/// A query may have more than one `FORK`, each in a query of its own after `IN`.
#[verus_spec]
fn place_name(at: ByteSpan, n: usize) -> String {
    let mut name = String::new();
    decimal(at.start as u64, &mut name);
    name.push(':');
    decimal((n as u64).saturating_add(1), &mut name);
    name
}

/// The places that branch `n` of `all` may have, of which the first is 0. Every order of the
/// branches is there. Where two have one place their rows are mixed, and still in the order of
/// each. Elasticsearch takes no more than eight branches; of more, each can be the first.
#[verus_spec]
fn places(n: u32, all: u32) -> Vec<Term> {
    let of = i64::from(n);
    let mut made = vec![
        Term::constant(Constant::Int(of)),
        Term::constant(Constant::Int(-of)),
    ];
    if all > MOST_BRANCHES {
        return made;
    }
    let mut i: u32 = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all <= MOST_BRANCHES,
            1 <= i,
        decreases MOST_BRANCHES + 1 - i,
    ))]
    while i < all {
        if i != n {
            let other = i64::from(i);
            made.push(Term::constant(Constant::Int(other)));
            made.push(Term::constant(Constant::Int(-other)));
        }
        i += 1;
    }
    made
}

#[verus_verify]
impl Lower<'_> {
    /// Whether something in `rest`, or the end of the query, reads the order of the rows that
    /// these branches give together, each of which starts with at most `most`.
    #[verus_spec]
    pub(super) fn reads_branches(
        &self,
        branches: &[Pipeline],
        most: Option<u32>,
        rest: &[Step],
    ) -> bool {
        left_out(rest, most_of(branches, most), self.last_cut).is_none()
    }

    /// The place of branch `n` of `all` among the others, which is open of every one but the
    /// first.
    #[verus_spec]
    fn place_of(&self, of: &str, at: ByteSpan, n: usize, all: usize) -> Term {
        let (Ok(place), Ok(all)) = (u32::try_from(n), u32::try_from(all)) else {
            return Term::constant(Constant::Int(0));
        };
        if place == 0 {
            return Term::constant(Constant::Int(0));
        }
        let why = self.unknown(of, Some(&place_name(at, n)));
        Term::one_of(&why, places(place, all))
    }

    /// The branches of a `FORK` or the parts of a `FROM`, as `of` says, which starts at `at`,
    /// with the columns that order the rows behind it. `pipe` has that order then.
    #[verus_spec(r =>
        ensures
            final(pipe).most == old(pipe).most,
            *final(self) == (Lower {
                named: final(self).named,
                carried: final(self).carried,
                ..*old(self)
            }),
            (forall|i: int| 0 <= i < pipes@.len() ==> (#[trigger] pipes@[i]).turns().len() == 0) ==> {
                &&& r@ == branches@
                &&& *final(pipe) == *old(pipe)
                &&& final(self).carried == old(self).carried
            },
    )]
    pub(super) fn in_order(
        &mut self,
        branches: Vec<(Plan, Env)>,
        pipes: &[Pipe],
        of: &str,
        at: ByteSpan,
        pipe: &mut Pipe,
    ) -> Vec<(Plan, Env)> {
        if !is_ordered(pipes) {
            return branches;
        }
        let (turn, _) = self.sort_names(&[]);
        self.carried.push(turn.clone());
        pipe.order.push((turn.clone(), Dir::Asc, Place::Last));
        let all = branches.len();
        let mut branches = branches;
        let mut back: Vec<(Plan, Env)> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                pipe.most == old(pipe).most,
                *self == (Lower { named: self.named, carried: self.carried, ..*old(self) }),
            decreases branches@.len(),
        ))]
        while let Some((plan, env)) = branches.pop() {
            let n = branches.len();
            let mut set = vec![(turn.clone(), self.place_of(of, at, n, all))];
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    pipe.most == old(pipe).most,
                    *self == (Lower { named: self.named, carried: self.carried, ..*old(self) }),
                    i <= if n < pipes@.len() { pipes@[n as int].order@.len() } else { 0 },
                decreases (if n < pipes@.len() { pipes@[n as int].order@.len() } else { 0 }) - i,
            ))]
            while n < pipes.len() && i < pipes[n].order.len() {
                let (key, dir, place) = &pipes[n].order[i];
                let (name, _) = self.sort_names(&[]);
                set.push((name.clone(), Term::field(key, None)));
                self.carried.push(name.clone());
                pipe.order.push((name, *dir, *place));
                i += 1;
            }
            back.push((plan.map(set), env));
        }
        let mut made: Vec<(Plan, Env)> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(decreases back@.len()))]
        while let Some(one) = back.pop() {
            made.push(one);
        }
        made
    }
}
