//! `WHERE`: the rows for which the condition is true.
//!
//! Verus: proved in #5242
//!
//! [`Lower::where_stage`] is proved against `stages::where_command`, in the frame of
//! `staged`.
use opentide_esql::reading::Expr;
use vstd::prelude::*;

use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, keeps, proved};
#[cfg(verus_keep_ghost)]
use super::staged::{How, covers, gives, lemma_gives_filter, then, where_step};
#[cfg(verus_keep_ghost)]
use super::stages::Flow;
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;

#[verus_verify]
impl Lower<'_> {
    /// `WHERE`: the rows its input gives for which the condition is true.
    ///
    /// For every table that its input may give, it gives the rows of it that the
    /// condition is true of: [`stages::where_command`].
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            proved(*cond) ==> forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, may)]
                old(self).aggs is None && h.t.text == old(self).text@
                    && gives(plan.formal(), h, cols_of(old(self).env), series, may)
                    && covers(plan.formal(), h, cols_of(old(self).env), *cond)
                    ==> gives(
                        r.formal(),
                        h,
                        cols_of(old(self).env),
                        series,
                        then(may, where_step(h.t, *cond)),
                    ),
    )]
    pub(super) fn where_stage(&mut self, plan: Plan, cond: &Expr) -> Plan {
        proof_decl! {
            let ghost before = *self;
            let ghost input = plan.formal();
        }
        let chooses = Stands {
            choosing: true,
            several: false,
            under_not: false,
        };
        let meets = self.condition(cond, chooses);
        proof_decl! { let ghost predicate = meets; }
        let made = plan.filter(meets);
        proof! {
            if proved(*cond) {
                assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                    before.aggs is None && h.t.text == before.text@
                        && gives(input, h, cols_of(before.env), series, may)
                        && covers(input, h, cols_of(before.env), *cond)
                    implies gives(
                        made.formal(),
                        h,
                        cols_of(before.env),
                        series,
                        then(may, where_step(h.t, *cond)),
                    ) by {
                    lemma_gives_filter(before, *cond, input, made.formal(), predicate, h, series, may);
                }
            }
        }
        made
    }
}
