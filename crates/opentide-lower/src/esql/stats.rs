//! `STATS` and `INLINE STATS`.
//!
//! Verus: pending #5242
//!
//! `asked`, `aggregated` and the small helpers are in `stats_made`, proved.

use opentide_core::ByteSpan;
use opentide_esql::reading::{Pipeline, Stats};
use vstd::prelude::*;

use super::expr::Lower;
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, extends};
#[cfg(verus_keep_ghost)]
use super::inline_proof::{window_ready, window_said};
#[cfg(verus_keep_ghost)]
use super::staged::How;
#[cfg(verus_keep_ghost)]
use super::stages::single_keys;
#[cfg(verus_keep_ghost)]
use super::stats_proof::stats_ready;
#[cfg(verus_keep_ghost)]
use super::stats_whole::{known_single, quiet_keys};
use super::value::Val;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Constant, Keys, Op, Plan, Predicate, Term, Why,
};
use crate::words::{Elements, OnEmpty, Truth};

/// Why a field of `STATS` whose name another one takes is left out.
pub(super) const REPLACED: &str = "another field of the same name is the column";

impl Lower<'_> {
    /// `x IN (FROM …)`: whether a value is in the one column of another query.
    // unproved(pending #5242)
    pub fn in_subquery(&mut self, left: Val, sub: &Pipeline) -> Predicate {
        let aggs = self.aggs.take();
        let env = std::mem::take(&mut self.env);
        let carried = std::mem::take(&mut self.carried);
        let (plan, _) = self.subquery(sub);
        let inner = std::mem::replace(&mut self.env, env);
        self.carried = carried;
        self.aggs = aggs;
        let ([(_, column)], false) = (inner.columns.list(), inner.open) else {
            let of = Boxed::new("IN", Why::Unsupported, vec![Argument::Of(left.term)]);
            let place = self.s.place(sub.at);
            return Predicate::truth(Term::boxed(of).at(place, self.s.via()));
        };
        let read = || Term::field(&column.stored, None);
        self.named += 1;
        let missing = Predicate::not(Predicate::present(read()));
        let found = plan.group(
            Keys::None,
            vec![
                Aggregate::new("rows", Agg::Rows),
                Aggregate::new("nulls", Agg::Rows).only(missing),
                Aggregate::new("values", Agg::Set(read())).with("elements", "each"),
            ],
            OnEmpty::Row,
        );
        let found = self.s.plan(&format!("in::{}", self.named), found, true);
        let more = |column: &str| {
            let zero = vec![Term::constant(Constant::Int(0))];
            let of = Term::scalar(found.again(), column);
            Predicate::test(of, Op::Gt, zero, Truth::False)
        };
        // A list equals nothing here, and its elements must not be asked for.
        let left = if left.one {
            left.term
        } else {
            let size = Term::call("size", vec![left.term.again()]);
            let one = vec![Term::constant(Constant::Int(1))];
            let one = Predicate::test(size, Op::Eq(None), one, Truth::False);
            Term::choose(vec![(one, left.term)], None)
        };
        let values = Term::scalar(found.again(), "values");
        let is = Predicate::test(left, Op::Eq(None), vec![values], Truth::Unknown)
            .elements(Elements::Any);
        let unknown = Predicate::all(vec![more("nulls"), Predicate::literal(Truth::Unknown)]);
        Predicate::all(vec![more("rows"), Predicate::some_of(vec![is, unknown])])
    }
}

#[verus_verify]
impl Lower<'_> {
    /// An `INLINE STATS` of which no key is a list: a row is in one group.
    ///
    /// Where the meaning says that each key is single: the rows of `inline_command`, each with
    /// what its groups give, in the order of the `SORT` before.
    #[verus_spec(r =>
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
    pub(super) fn inline_window(
        &mut self,
        plan: Plan,
        stats: &Stats,
        at: ByteSpan,
    ) -> Option<Plan> {
        if self.env.series || self.aggs.is_some() || !self.is_one_node(stats) {
            proof! {
                if self.aggs is None && !self.env.series {
                    assert forall|h: How| !#[trigger] window_ready(h, *self, plan.formal(), *stats) by {
                        if window_ready(h, *self, plan.formal(), *stats) {
                            assert(h.t.text == self.text@);
                            assert(stats_ready(h.t, cols_of(self.env), *stats));
                            assert(quiet_keys(h.t, cols_of(self.env), *stats));
                        }
                    }
                }
            }
            return None;
        }
        self.one_window(plan, stats, at)
    }
}
