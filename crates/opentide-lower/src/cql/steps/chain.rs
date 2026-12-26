//! The stages of a pipeline, one after another.
use vstd::prelude::*;

use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::told::plans::has_all;

#[cfg(verus_keep_ghost)]
use super::super::flow::boxes::lemma_no_keys;
#[cfg(verus_keep_ghost)]
use super::super::flow::chain::{first_layout, lemma_named_flow, lemma_source_flows};
#[cfg(verus_keep_ghost)]
use super::super::flow::{self};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::chain::searched;
use super::super::{Flow, Lowerer, SOURCE, deep};

#[verus_verify]
impl Lowerer<'_> {
    /// The flow a search starts with: the events of its source, in any order.
    #[verus_spec(r =>
        ensures
            r.told(self.query@, self.plans()),
            r.may() == searched(self.query@, first_layout()),
            r.cols.layout() == first_layout(),
            r.cols.kept() == (Set::<Seq<char>>::empty(), Seq::<flow::ways::Way>::empty(), false),
            !r.aggregated,
    )]
    pub(in crate::cql) fn first_flow(&self) -> Flow {
        let names = [SOURCE.to_owned()];
        let plan = Plan::source(&names);
        proof_decl! {
            let ghost query = self.query@;
            let ghost said = searched(query, first_layout());
            let ghost formal = plan.formal();
        }
        proof! { assert(names@.map_values(|n: String| n@) =~= seq!["events"@]); }
        proof_with! { Ghost(said) }
        let flow = Flow::new(plan);
        proof! {
            lemma_no_keys();
            lemma_source_flows(formal, self.plans(), flow.shape(query));
        }
        flow
    }

    /// Gives a deep plan a name, after each stage. The session does this too,
    /// but later, where a debug build no longer checks it on 1 MiB.
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            final(flow).may() == old(flow).may(),
            final(flow).cols == old(flow).cols,
            final(flow).aggregated == old(flow).aggregated,
    )]
    pub(in crate::cql) fn eased(&mut self, flow: &mut Flow) {
        proof_decl! {
            let ghost was = *flow;
            let ghost before = self.plans();
            let ghost (query, named) = (self.query@, self.s.named());
        }
        let plan = std::mem::replace(&mut flow.plan, Plan::named(""));
        let name = if nests_deep(&plan) {
            Some(self.name("stage"))
        } else {
            None
        };
        flow.plan = match name {
            Some(name) => {
                let made = self.s.plan(&name, plan, false);
                proof! {
                    let after = self.plans();
                    assert(after.plans =~= before.plans.push((name@, was.plan.formal())));
                    lemma_named_flow(
                        was.plan.formal(),
                        made.formal(),
                        name@,
                        before,
                        after,
                        was.shape(query),
                        was.said@,
                    );
                }
                made
            }
            None => {
                let made = self.s.eased(plan);
                proof! {
                    let after = self.plans();
                    if self.s.named() == named {
                        assert(after == before);
                    } else {
                        let other = choose|name: Seq<char>|
                            !crate::session::is_named(named, name) && self.s.named() == named.push(
                                (name, was.plan.formal()),
                            ) && #[trigger] crate::session::refers(made.formal(), name);
                        assert(after.plans =~= before.plans.push((other, was.plan.formal())));
                        lemma_named_flow(
                            was.plan.formal(),
                            made.formal(),
                            other,
                            before,
                            after,
                            was.shape(query),
                            was.said@,
                        );
                    }
                }
                made
            }
        };
    }

    /// A name no query can write.
    #[verus_spec(
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
    )]
    pub(in crate::cql) fn name(&mut self, what: &str) -> String {
        self.names = self.names.saturating_add(1);
        numbered(what, self.names)
    }
}

/// Whether a plan nests too deep.
#[verus_verify(external_body)]
fn nests_deep(plan: &Plan) -> bool {
    deep(plan.draft())
}

#[verus_verify(external_body)]
fn numbered(what: &str, number: usize) -> String {
    format!("{what}::{number}")
}
