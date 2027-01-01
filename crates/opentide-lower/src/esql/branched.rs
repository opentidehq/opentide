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
//! branch has rows between two of another's. An order where they are interleaved has no columns
//! that say it. Of the others, each branch can be the first.
//!
//! What is proved is that rows of branches without an order are left as they are. The claim
//! of `FORK` (`forked`) and that of several subqueries (`several_proof`) speak of no other.

use opentide_esql::reading::Step;
use vstd::prelude::*;

use super::expr::{Env, Lower};
use super::sorted::{Pipe, left_out};
use crate::eql::value::decimal;
use crate::form::{Constant, Plan, Term};
use crate::words::{Dir, Place};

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

/// The most rows that branches can have together.
#[verus_verify]
#[verus_spec]
fn most_of(pipes: &[Pipe]) -> Option<u32> {
    let mut most: u32 = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pipes@.len(),
        decreases pipes@.len() - i,
    ))]
    while i < pipes.len() {
        most = most.checked_add(pipes[i].most?)?;
        i += 1;
    }
    Some(most)
}

#[verus_verify]
impl Lower<'_> {
    /// The place of a branch among the others: the first one's is 0, and every other one's is
    /// before or behind it. So each of them can be the first.
    #[verus_spec]
    fn place_of(&self, of: &str, n: usize) -> Term {
        #[expect(
            clippy::cast_possible_truncation,
            reason = "a place is less than 1,000 here"
        )]
        let place: u32 = if n < 1_000 { n as u32 } else { 1_000 };
        let behind = Term::constant(Constant::Int(i64::from(place)));
        if place == 0 {
            return behind;
        }
        let mut number = String::new();
        decimal(u64::from(place) + 1, &mut number);
        let why = self.unknown(of, Some(&number));
        Term::open(
            &why,
            behind,
            Term::constant(Constant::Int(-i64::from(place))),
        )
    }

    /// The branches of a `FORK` or the parts of a `FROM`, as `of` says, with the columns that
    /// order the rows behind it, where a command in `rest` or the end of the query reads that
    /// order. `pipe` has it then.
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
        rest: &[Step],
        pipe: &mut Pipe,
    ) -> Vec<(Plan, Env)> {
        if !is_ordered(pipes) || left_out(rest, most_of(pipes), self.last_cut).is_some() {
            return branches;
        }
        let (turn, _) = self.sort_names(&[]);
        self.carried.push(turn.clone());
        pipe.order.push((turn.clone(), Dir::Asc, Place::Last));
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
            let mut set = vec![(turn.clone(), self.place_of(of, n))];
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
