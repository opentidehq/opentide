//! `INLINE STATS` of which no key is a list, as two nodes: a `window` with the query's keys
//! and aggregates over all the rows of a partition, then a `map` that sets the computed keys
//! and the outputs, and drops the columns of the aggregates.

use opentide_core::ByteSpan;
use opentide_esql::reading::Stats;
use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json as Written;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::columns_proof::tidy;
use super::super::expr::{Aggs, Lower};
#[cfg(verus_keep_ghost)]
use super::super::fits::{cols_of, column_in, extends};
use super::super::forked::env_again;
#[cfg(verus_keep_ghost)]
use super::super::inline_proof::{inline_step, window_ready};
#[cfg(verus_keep_ghost)]
use super::super::sorted_proof::{Turns, turned};
#[cfg(verus_keep_ghost)]
use super::super::staged::{How, gives, then};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Flow, single_keys};
#[cfg(verus_keep_ghost)]
use super::super::stats_made::name_in;
#[cfg(verus_keep_ghost)]
use super::super::steps::is_steady;
use super::super::value::stored;
use super::no_columns;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Aggregate, Frame, Keys, Order, Plan, Term, under};
use crate::words::MissingKey;

/// The names that some aggregates are written under.
#[expect(clippy::collapsible_if, reason = "the form the proof reads")]
#[verus_verify]
#[verus_spec(r =>
    ensures
        forall|i: int| 0 <= i < aggs@.len() && (#[trigger] name_in(aggs@[i].formal())) is Some
            ==> exists|k: int| 0 <= k < r@.len() && Some((#[trigger] r@[k])@) == name_in(aggs@[i].formal()),
)]
fn made_names(aggs: &[Aggregate]) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= aggs@.len(),
            forall|n: int| 0 <= n < i && (#[trigger] name_in(aggs@[n].formal())) is Some
                ==> exists|k: int| 0 <= k < names@.len() && Some((#[trigger] names@[k])@) == name_in(aggs@[n].formal()),
        decreases aggs@.len() - i,
    ))]
    while i < aggs.len() {
        proof_decl! { let ghost held = names@; }
        if let Some(of) = under(aggs[i].draft(), "name") {
            if let Is::Str(name) = &of.kind {
                names.push(name.clone());
                proof! { assert(Some(names@[names@.len() - 1]@) == name_in(aggs@[i as int].formal())); }
            }
        }
        proof! {
            assert forall|n: int| 0 <= n < i && (#[trigger] name_in(aggs@[n].formal())) is Some
                implies exists|k: int| 0 <= k < names@.len() && Some((#[trigger] names@[k])@) == name_in(aggs@[n].formal()) by {
                let k = choose|k: int| 0 <= k < held.len() && Some((#[trigger] held[k])@) == name_in(aggs@[n].formal());
                assert(names@[k] == held[k]);
            }
        }
        i += 1;
    }
    names
}

/// Whether a term is the column of this name.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == (column_in(*term) == Some(name@)),
)]
fn is_column(term: &Term, name: &str) -> bool {
    match under(term.draft(), "field") {
        Some(of) => match &of.kind {
            Is::Str(column) => column.as_str() == name,
            _ => false,
        },
        None => false,
    }
}

#[verus_verify]
impl Lower<'_> {
    /// An `INLINE STATS` that is one node: its keys and aggregates read the rows as they
    /// came. Its contract is `inline_window`'s; trusted until it is proved.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            old(self).aggs is None,
            !old(self).env.series,
        ensures
            single_keys(cols_of(old(self).env), stats.by@) ==> {
                &&& final(self).text@ == old(self).text@
                &&& extends(*old(self), *final(self))
                &&& final(self).aggs is None
                &&& final(self).carried == old(self).carried
                &&& r is Some ==> forall|h: How, turns: Turns, may: spec_fn(Flow) -> bool|
                    #![trigger gives(plan.formal(), h, cols_of(old(self).env), false, turned(turns, may))]
                    is_steady(*old(self), turns) && gives(
                        plan.formal(),
                        h,
                        cols_of(old(self).env),
                        false,
                        turned(turns, may),
                    ) && tidy(plan.formal(), h, cols_of(old(self).env)) && window_ready(
                        h,
                        *old(self),
                        plan.formal(),
                        *stats,
                    ) ==> {
                        let more = How { t: h.t, named: final(self).s.named() };
                        &&& gives(
                            r->0.formal(),
                            more,
                            cols_of(final(self).env),
                            false,
                            turned(turns, then(turned(turns, may), inline_step(h.t, *stats))),
                        )
                        &&& tidy(r->0.formal(), more, cols_of(final(self).env))
                    }
            },
    )]
    pub(in crate::esql) fn one_window(
        &mut self,
        plan: Plan,
        stats: &Stats,
        at: ByteSpan,
    ) -> Option<Plan> {
        if stats.gives.is_empty() {
            return None;
        }
        let env = env_again(&self.env);
        let keys = self.keys_of(&stats.by, env);
        let mut env = no_columns();
        std::mem::swap(&mut self.env, &mut env);
        self.aggs = Some(Box::new(Aggs {
            made: Vec::new(),
            env,
            only: None,
            keys: Vec::new(),
        }));
        let given = self.aggregates_of(&stats.gives, keys.env);
        let aggs = self.aggs.take()?;
        self.env = given.env;
        let aggs = aggs.made;
        let place = self.s.place(at);
        let mut partition = Vec::new();
        let mut set = Vec::new();
        let mut k = 0;
        while k < keys.keys.len() {
            let (name, key) = &keys.keys[k];
            partition.push(key.again());
            // A key that is its own column is there already.
            if !is_column(key, name) {
                set.push((name.clone(), key.again()));
            }
            k += 1;
        }
        for (name, value) in given.outputs {
            set.push((stored(&name), value.term));
        }
        let drop = made_names(&aggs);
        let partition = Keys::by(partition, MissingKey::Same);
        let window = plan.window(partition, Order::default(), Frame::All, aggs);
        let read = window.at(place, self.s.via());
        let map = read.replace(set, drop);
        Some(map.at(place, self.s.via()))
    }
}
