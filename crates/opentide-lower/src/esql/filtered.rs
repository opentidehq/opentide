//! `WHERE`: the rows for which the condition is true.
//!
//! Verus: proved in #5242
//!
//! [`Lower::where_stage`] is proved against `stages::where_command`, in the frame of
//! `staged`.
use opentide_esql::reading::{Expr, Stats};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::among_proof::tests_casing;
#[cfg(verus_keep_ghost)]
use super::evaluated_proof::lemma_gives_more;
use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, keeps, proved};
#[cfg(verus_keep_ghost)]
use super::queried_told::{found_told, lemma_looks_hold, lemma_looks_more, looks};
use super::sorted::Pipe;
#[cfg(verus_keep_ghost)]
use super::staged::{
    How, covers, gives, lemma_chooses_as, lemma_covers_cond_more, lemma_gives_filter, then,
    where_step,
};
#[cfg(verus_keep_ghost)]
use super::stages::Flow;
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;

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
        self.holds_ignored(pipe) && self.names_ignored(cond)
    }

    /// Whether the rows are still those of the index, with an `_ignored` that may hold a
    /// list: a `MV_EXPAND` or a `STATS` makes a column with one value of it.
    #[verus_spec(r =>
        ensures
            r ==> cols_of(self.env).known.contains_key("_ignored"@),
    )]
    fn holds_ignored(&self, pipe: &Pipe) -> bool {
        match self.env.columns.get("_ignored") {
            Some(column) => !column.one && pipe.most.is_none(),
            None => false,
        }
    }

    /// Whether Elasticsearch may run the `WHERE`s of the aggregates on the index, as
    /// [`Self::reads_index`] says: it does where there is no `BY` and each aggregate has
    /// one, for what they share (measured on 9.5.6, also of `INLINE STATS`).
    #[verus_spec(r =>
        ensures
            r ==> cols_of(self.env).known.contains_key("_ignored"@),
    )]
    pub(super) fn counts_index(&self, of: &Stats, pipe: &Pipe) -> bool {
        self.holds_ignored(pipe) && of.by.is_empty() && self.filters_ignored(of)
    }

    /// Whether each aggregate has a `WHERE`, and one is written with `_ignored`.
    // unproved(no-promise): what it finds decides only whether the engine is asked.
    #[verus_verify(external_body)]
    fn filters_ignored(&self, of: &Stats) -> bool {
        let mut names = false;
        for field in &of.gives {
            let Some(only) = &field.only else {
                return false;
            };
            names |= self.names_ignored(only);
        }
        names
    }

    /// Whether a condition is written with `_ignored`.
    // unproved(no-promise): what it finds decides only whether the engine is asked.
    #[verus_verify(external_body)]
    fn names_ignored(&self, cond: &Expr) -> bool {
        self.of(cond.at).contains("_ignored")
    }

    /// The command that a `WHERE` is asked of the engine as: its text.
    // unproved(no-promise): the engine's answer is the command's.
    #[verus_verify(external_body)]
    pub(super) fn where_name(&self, cond: &Expr) -> String {
        format!("WHERE {}", self.of(cond.at))
    }

    /// A `WHERE` that is asked of the engine, by its text and the row.
    #[verus_spec]
    pub(super) fn where_asked(&self, plan: Plan, cond: &Expr) -> Plan {
        plan.filter(self.where_question(cond))
    }

    /// `WHERE`: the rows its input gives for which the condition is true.
    ///
    /// For every table that its input may give, it gives the rows of it that the
    /// condition is true of: [`stages::where_command`].
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            old(self).aggs is None ==> final(self).last_cut == old(self).last_cut,
            looks(
                old(self).text@, old(self).names@, old(self).last_cut, final(self).s.named(), *cond,
            ),
            proved(*cond) || tests_casing(*cond) ==> forall|h: How, more: How, series: bool, may: spec_fn(Flow) -> bool|
                #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, may), found_told(more.t, *cond)]
                old(self).aggs is None && h.t.text == old(self).text@ && more.t == h.t
                    && h.named == old(self).s.named() && more.named == final(self).s.named()
                    && found_told(more.t, *cond) && gives(plan.formal(), h, cols_of(old(self).env), series, may)
                    && covers(plan.formal(), h, cols_of(old(self).env), *cond)
                    ==> gives(
                        r.formal(),
                        more,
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
        self.look(cond);
        proof_decl! { let ghost looked = *self; }
        let meets = self.condition(cond, chooses);
        proof! {
            lemma_looks_more(
                before.text@, before.names@, before.last_cut, looked.s.named(), self.s.named(), *cond,
            );
            lemma_looks_hold(before.text@, before.names@, before.last_cut, self.s.named(), *cond);
        }
        proof_decl! { let ghost (bare, same) = (meets, *self); }
        let meets = self.or_asked(cond, meets);
        proof_decl! { let ghost predicate = meets; }
        let made = plan.filter(meets);
        proof! {
            if proved(*cond) || tests_casing(*cond) {
                if before.aggs is None {
                    lemma_chooses_as(looked, before, same, predicate, bare, *cond);
                }
                assert forall|h: How, more: How, series: bool, may: spec_fn(Flow) -> bool|
                    #![trigger gives(input, h, cols_of(before.env), series, may), found_told(more.t, *cond)]
                    before.aggs is None && h.t.text == before.text@ && more.t == h.t
                        && h.named == before.s.named() && more.named == self.s.named()
                        && found_told(more.t, *cond) && gives(input, h, cols_of(before.env), series, may)
                        && covers(input, h, cols_of(before.env), *cond)
                    implies gives(
                        made.formal(),
                        more,
                        cols_of(before.env),
                        series,
                        then(may, where_step(h.t, *cond)),
                    ) by {
                    lemma_gives_more(input, h, more, cols_of(before.env), series, may);
                    lemma_covers_cond_more(input, h, more, cols_of(before.env), *cond);
                    lemma_gives_filter(before, *cond, input, made.formal(), predicate, more, series, may);
                }
            }
        }
        made
    }
}
