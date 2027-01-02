//! `INLINE STATS` of which no key is a list, as two nodes: a `window` with the query's keys
//! and aggregates over all the rows of a partition, then a `map` that sets the computed keys
//! and the outputs, and drops the columns of the aggregates.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::Field;
use opentide_esql::reading::Stats;
use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json as Written;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::columns_proof::tidy;
use super::super::expr::{Aggs, Lower};
#[cfg(verus_keep_ghost)]
use super::super::fits::{cols_of, column_in, extends, lemma_extends_refl};
use super::super::forked::env_again;
#[cfg(verus_keep_ghost)]
use super::super::inline_proof::{inline_step, lemma_window_columns, window_ready, window_said};
#[cfg(verus_keep_ghost)]
use super::super::sorted_proof::{Turns, turned};
#[cfg(verus_keep_ghost)]
use super::super::staged::{How, gives, then};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Flow, is_aggregate_call, single_keys};
#[cfg(verus_keep_ghost)]
use super::super::stats_made::name_in;
#[cfg(verus_keep_ghost)]
use super::super::steps::is_steady;
#[cfg(verus_keep_ghost)]
use super::super::value::doubled;
use super::super::value::stored;
#[cfg(verus_keep_ghost)]
use super::super::windowed_proof::gives::{
    are_names, is_own_column, lemma_window_gives, set_made, window_nodes,
};
#[cfg(verus_keep_ghost)]
use super::super::windowed_proof::inline_cols;
use super::no_columns;
#[cfg(verus_keep_ghost)]
use super::{all_ready, known_single, lemma_ready_of, made_ready, made_wide, terms_of, wide_so};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Aggregate, Frame, Keys, Order, Plan, Term, under};
use crate::words::MissingKey;

/// The names that some aggregates are written under.
#[expect(clippy::collapsible_if, reason = "the form the proof reads")]
#[verus_verify]
#[verus_spec(r =>
    ensures
        (forall|i: int| 0 <= i < aggs@.len() ==> (#[trigger] name_in(aggs@[i].formal())) is Some)
            ==> are_names(r@, aggs@),
)]
fn made_names(aggs: &[Aggregate]) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= aggs@.len(),
            (forall|n: int| 0 <= n < aggs@.len() ==> (#[trigger] name_in(aggs@[n].formal())) is Some)
                ==> names@.len() == i && forall|n: int| 0 <= n < i
                    ==> name_in(aggs@[n].formal()) == Some((#[trigger] names@[n])@),
        decreases aggs@.len() - i,
    ))]
    while i < aggs.len() {
        proof! { let _ = name_in(aggs@[i as int].formal()); }
        if let Some(of) = under(aggs[i].draft(), "name") {
            if let Is::Str(name) = &of.kind {
                names.push(name.clone());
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
        r == (column_in(*term) == Some(name@) && get(term.formal(), "of"@) is None),
)]
fn is_column(term: &Term, name: &str) -> bool {
    if under(term.draft(), "of").is_some() {
        return false;
    }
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
    /// came.
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        requires
            old(self).aggs is None,
            !old(self).env.series,
            forall|k: int| 0 <= k < stats.by@.len() ==> !((#[trigger] stats.by@[k]).name is Parameter),
            forall|i: int| 0 <= i < stats.gives@.len() ==> !((#[trigger] stats.gives@[i]).name is Parameter)
                && is_aggregate_call(stats.gives@[i].value),
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            old(self).aggs is None ==> final(self).aggs is None && final(self).carried == old(self).carried,
            old(self).aggs is None && !old(self).env.series && stats.gives@.len() > 0 ==> {
                &&& r is None && known_single(cols_of(old(self).env), stats.by@) ==> forall|h: How|
                    !#[trigger] window_ready(h, *old(self), plan.formal(), *stats)
                &&& r is Some && single_keys(cols_of(old(self).env), stats.by@) ==> window_said(
                    *old(self), *final(self), plan.formal(), *stats, r->0.formal(),
                )
            },
    )]
    pub(in crate::esql) fn one_window(
        &mut self,
        plan: Plan,
        stats: &Stats,
        at: ByteSpan,
    ) -> Option<Plan> {
        proof! { lemma_extends_refl(*self); }
        if stats.gives.is_empty() {
            return None;
        }
        proof_decl! {
            let ghost start = *self;
            let ghost input = plan.formal();
        }
        let env = env_again(&self.env);
        let keys = self.keys_of(&stats.by, env);
        proof_decl! { let ghost heads = keys; }
        // A key that may be a list puts a row in several groups, which a `window` does not.
        if keys.lists {
            return None;
        }
        let mut env = no_columns();
        std::mem::swap(&mut self.env, &mut env);
        let mut carried = Vec::new();
        std::mem::swap(&mut self.carried, &mut carried);
        self.aggs = Some(Box::new(Aggs {
            made: Vec::new(),
            env,
            only: None,
            keys: Vec::new(),
            is_grouped: !stats.by.is_empty(),
        }));
        proof_decl! { let ghost beside = *self; }
        let given = self.aggregates_of(&stats.gives, keys.env);
        std::mem::swap(&mut self.carried, &mut carried);
        let aggs = self.aggs.take()?;
        self.env = given.env;
        let aggs = aggs.made;
        let outputs = given.outputs;
        proof_decl! {
            let ghost (made, held) = (aggs@, keys.keys@);
            let ghost mut picks: Seq<int> = Seq::empty();
        }
        let place = self.s.place(at);
        let mut partition: Vec<Term> = Vec::new();
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= keys.keys@.len(),
                keys.keys@ == held,
                partition@.len() == k,
                forall|n: int| 0 <= n < k ==> (#[trigger] partition@[n]).formal() == held[n].1.formal(),
                set@.len() == picks.len(),
                forall|i: int, j: int| 0 <= i < j < picks.len() ==> #[trigger] picks[i] < #[trigger] picks[j],
                forall|j: int| 0 <= j < picks.len() ==> 0 <= #[trigger] picks[j] < k
                    && set@[j].0@ == held[picks[j]].0@ && set@[j].1.formal() == held[picks[j]].1.formal(),
                forall|b: int| 0 <= b < k ==> picks.contains(b) || is_own_column(#[trigger] held[b]),
            decreases keys.keys@.len() - k,
        ))]
        while k < keys.keys.len() {
            let (name, key) = &keys.keys[k];
            partition.push(key.again());
            // A key that is its own column is there already.
            if !is_column(key, name) {
                proof_decl! { let ghost past = picks; }
                set.push((name.clone(), key.again()));
                proof! {
                    picks = picks.push(k as int);
                    assert forall|b: int| past.contains(b) implies picks.contains(b) by {
                        assert(picks[past.index_of(b)] == b);
                    }
                    assert(picks[past.len() as int] == k);
                }
            }
            k += 1;
        }
        proof_decl! { let ghost first = set@; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= outputs@.len(),
                first.len() == picks.len(),
                set@.len() == first.len() + i,
                forall|n: int| 0 <= n < first.len() ==> set@[n] == #[trigger] first[n],
                forall|n: int| 0 <= n < i ==> set@[first.len() + n].0@ == doubled((#[trigger] outputs@[n]).0@)
                    && set@[first.len() + n].1.formal() == outputs@[n].1.term.formal(),
            decreases outputs@.len() - i,
        ))]
        while i < outputs.len() {
            set.push((stored(&outputs[i].0), outputs[i].1.term.again()));
            i += 1;
        }
        let drop = made_names(&aggs);
        proof_decl! { let ghost (sets, gone, parts) = (set@, drop@, partition@); }
        proof! {
            assert(set_made(sets, held, outputs@, picks)) by {
                assert forall|j: int| 0 <= j < picks.len() implies 0 <= #[trigger] picks[j] < held.len()
                    && sets[j].0@ == held[picks[j]].0@ && sets[j].1.formal() == held[picks[j]].1.formal() by {
                    assert(sets[j] == first[j]);
                }
            }
        }
        let partition = Keys::by(partition, MissingKey::Same);
        proof_decl! { let ghost options = partition.options(); }
        let order = Order(Vec::new());
        proof_decl! { let ghost by = order; }
        // A `window` has an aggregate. Where the engine is asked with constants only, there is
        // none, and the columns are all there is to add.
        let window = if aggs.is_empty() {
            plan
        } else {
            plan.window(partition, order, Frame::All, aggs)
        };
        proof_decl! { let ghost one = window.formal(); }
        let read = window.at(place, self.s.via());
        proof_decl! { let ghost two = read.formal(); }
        let map = read.replace(set, drop);
        proof_decl! { let ghost three = map.formal(); }
        let r = map.at(place, self.s.via());
        proof! {
            let cols = cols_of(start.env);
            if single_keys(cols, stats.by@) {
                assert forall|h: How, turns: Turns, may: spec_fn(Flow) -> bool|
                    #![trigger gives(input, h, cols, false, turned(turns, may))]
                    is_steady(start, turns) && gives(input, h, cols, false, turned(turns, may))
                        && tidy(input, h, cols) && window_ready(h, start, input, *stats) implies {
                    let more = How { t: h.t, named: self.s.named() };
                    &&& !self.env.series
                    &&& cols_of(self.env) == inline_cols(h.t, cols, *stats)
                    &&& gives(
                        r.formal(), more, cols_of(self.env), false,
                        turned(turns, then(may, inline_step(h.t, *stats))),
                    )
                    &&& tidy(r.formal(), more, cols_of(self.env))
                } by {
                    let more = How { t: h.t, named: self.s.named() };
                    assert forall|i: int| 0 <= i < stats.gives@.len() implies made_ready(
                        beside, #[trigger] stats.gives@[i],
                    ) by {
                        lemma_ready_of(h.t, cols, *stats, beside, i);
                    }
                    assert(all_ready(beside, stats.gives@));
                    lemma_window_columns(start, beside, *stats, heads.env, self.env, h.t);
                    lemma_made_named(beside, made, terms_of(outputs@), stats.gives@);
                    lemma_made_some(beside, made, terms_of(outputs@), stats.gives@);
                    assert(window_nodes(
                        one, two, three, r.formal(), input, parts, options, by, made, sets, gone,
                    ));
                    lemma_window_gives(
                        start, beside, *stats, held, made, outputs@, sets, gone, picks, parts,
                        options, by, one, two, three, r.formal(), input, h, more, turns, may,
                    );
                }
            }
        }
        Some(r)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// A field that is proved has an aggregate.
proof fn lemma_made_some(l: Lower<'_>, made: Seq<Aggregate>, terms: Seq<Written>, gives: Seq<Field>)
    requires
        made_wide(l, made, terms, gives),
        terms.len() > 0,
    ensures
        made.len() > 0,
{
    reveal(made_wide);
    let (place, owner) = choose|place: Seq<int>, owner: Seq<int>| #[trigger]
        wide_so(l, made, terms, gives, place, owner);
    assert(0 <= place[0] < made.len());
}

/// Each of the aggregates has a name.
proof fn lemma_made_named(
    l: Lower<'_>,
    made: Seq<Aggregate>,
    terms: Seq<Written>,
    gives: Seq<Field>,
)
    requires
        made_wide(l, made, terms, gives),
    ensures
        forall|i: int| 0 <= i < made.len() ==> (#[trigger] name_in(made[i].formal())) is Some,
{
    reveal(made_wide);
}

} // verus!
