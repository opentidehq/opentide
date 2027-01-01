//! `WHERE`: the rows for which the condition is true.
//!
//! Verus: proved in #5242
//!
//! [`Lower::where_stage`] is proved against `stages::where_command`, in the frame of
//! `staged`.
use opentide_esql::reading::Expr;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::among_proof::tests_casing;
use super::expr::{Lower, Stands, pure_of};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, keeps, proved};
use super::sorted::Pipe;
#[cfg(verus_keep_ghost)]
use super::staged::{How, covers, gives, lemma_gives_filter, then, where_step};
#[cfg(verus_keep_ghost)]
use super::stages::Flow;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Plan, Predicate, Term};

#[verus_verify]
impl Lower<'_> {
    /// Whether Elasticsearch may run a `WHERE` on the index, where `_ignored` meets a test
    /// that one of its names meets, and `NOT` of it keeps a document that has none. After a
    /// `LIMIT` it computes the same test, and a list gives null (measured on 9.5.6).
    #[verus_spec(r =>
        ensures
            r ==> cols_of(self.env).known.contains_key("_ignored"@),
    )]
    pub(super) fn reads_index(&self, cond: &Expr, pipe: &Pipe) -> bool {
        self.env.columns.get("_ignored").is_some()
            && pipe.most.is_none()
            && self.names_ignored(cond)
    }

    /// Whether a condition is written with `_ignored`.
    // unproved(no-promise): what it finds decides only whether the engine is asked.
    #[verus_verify(external_body)]
    fn names_ignored(&self, cond: &Expr) -> bool {
        self.of(cond.at).contains("_ignored")
    }

    /// A `WHERE` that is asked of the engine, by its text and the row.
    // unproved(no-promise): the engine's answer is the command's.
    #[verus_verify(external_body)]
    pub(super) fn where_asked(&mut self, plan: Plan, cond: &Expr) -> Plan {
        let name = format!("WHERE {}", self.of(cond.at));
        let asked = Term::boxed(pure_of(&name, vec![Argument::Row]));
        plan.filter(Predicate::truth(
            asked.at(self.s.place(cond.at), self.s.via()),
        ))
    }

    /// `WHERE`: the rows its input gives for which the condition is true.
    ///
    /// For every table that its input may give, it gives the rows of it that the
    /// condition is true of: [`stages::where_command`].
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            proved(*cond) || tests_casing(*cond) ==> forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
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
            if proved(*cond) || tests_casing(*cond) {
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
