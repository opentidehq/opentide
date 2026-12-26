//! A filter as a step: one node on top of the plan there is.
use opentide_core::ByteSpan;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Predicate};

#[cfg(verus_keep_ghost)]
use super::super::asks::true_there;
#[cfg(verus_keep_ghost)]
use super::super::flow::filters::lemma_filtered;
#[cfg(verus_keep_ghost)]
use super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::flow::ways::lemma_by_keys;
#[cfg(verus_keep_ghost)]
use super::super::flow::{self};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::filters::{Test, passing};
use super::super::{Flow, Lowerer};

#[verus_verify]
impl Lowerer<'_> {
    /// Keeps the rows that a predicate is true of: `says` is what it asks of an event.
    #[verus_spec(
        with Ghost(says): Ghost<Test>
        requires
            old(flow).told(self.query@, self.plans()),
            true_there(self.plans(), self.query@, old(flow).cols.layout(), test, says),
        ensures
            final(flow).told(self.query@, self.plans()),
            final(flow).may() == flow::behind(old(flow).may(), passing(self.query@, old(flow).cols.layout(), says)),
            final(flow).cols == old(flow).cols,
            final(flow).aggregated == old(flow).aggregated,
    )]
    pub(in crate::cql) fn filter(&self, flow: &mut Flow, at: ByteSpan, test: Predicate) {
        proof_decl! { let ghost was = *flow; }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        let node = input.filter(test);
        flow.plan = self.placed(node, at);
        proof! {
            lemma_by_keys(was.cols.kept().1, false);
            let (query, cols) = (self.query@, was.cols.layout());
            lemma_filtered(node.formal(), input.formal(), self.plans(), was.shape(query), was.said@, test, says);
            let made = flow::behind(was.said@, passing(query, cols, says));
            flow.said@ = made;
            lemma_as_flows(flow.plan.formal(), node.formal(), self.plans(), flow.shape(query), made);
        }
    }
}
