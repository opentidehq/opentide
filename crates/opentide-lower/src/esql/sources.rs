//! `FROM`, `ROW`, `TS` and the subqueries of `FROM`.
//!
//! Verus: proved in #5242
//!
//! A `FROM` or `TS` of indices and `ROW` are proved in the frame of `staged` against
//! `stages::from_command` and `stages::row_command`: see `sources_proof`.
//! So is a `FROM` with subqueries whose parts know the columns alike: see `several_proof`.

use opentide_core::ByteSpan;
use opentide_esql::reading::{Does, Field, Pipeline, Source, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::columns_proof::tidy;
#[cfg(verus_keep_ghost)]
use super::evaluated_proof::{chained, cols_at, covers_eval, eval_given, eval_ok, eval_static};
use super::expr::{Column, Columns, Env, Lower};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, extends, known_of, lemma_extends_refl, lemma_extends_trans};
#[cfg(verus_keep_ghost)]
use super::flags_proof::{inv_fit, says_flags};
#[cfg(verus_keep_ghost)]
use super::metadata_proof::{
    asks_row, lemma_metadata_push, lemma_others_push, others, writes_metadata,
};
#[cfg(verus_keep_ghost)]
use super::several_proof::{
    Run, all_led, are_parts, came_several, count_main, in_line, is_led, is_main, is_several,
    lemma_is_several, may_lead,
    named_before, ran, ran_part, starts_several,
};
use super::sorted::{Pipe, left_out};
#[cfg(verus_keep_ghost)]
use super::sorted_proof::turned;
#[cfg(verus_keep_ghost)]
use super::sources_proof::{
    columns_upto, from_columns, from_may, is_indexed, is_one_row, is_plain, lemma_columns_all,
    lemma_columns_plain, lemma_gives_from, lemma_gives_row, lemma_made_of_row, lemma_row_covers,
    made_of_row, metadata_of, one_row, reads_well, row_start, writes_rows,
};
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives};
#[cfg(verus_keep_ghost)]
use super::stages::{Flow, closed};
#[cfg(verus_keep_ghost)]
use super::steps::{Been, by_of, is_begun, leads_by, source_start, starts};
use super::value::{Ty, stored};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Plan, Term, Why};
use crate::words::BoxRows;

/// Whether a list has a name.
#[verus_spec(r =>
    ensures
        r == metadata_of(of@).contains(name@),
)]
fn names(of: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] of@[j])@ != name@,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i].as_str() == name {
            proof! { assert(metadata_of(of@)[i as int] == name@); }
            return true;
        }
        i += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < of@.len() implies metadata_of(of@)[j] != name@ by {
            assert(of@[j]@ != name@);
        }
    }
    false
}

/// Whether a source is of indices alone.
#[verus_spec(r =>
    ensures
        r == is_plain(*of),
)]
fn plain(of: &Source) -> bool {
    !of.indices.is_empty() && of.subqueries.is_empty()
}

/// The metadata that no event has, as columns, and what sets them: the engine is asked for each.
#[verus_spec(r =>
    requires
        known_of(old(columns).0@) == columns_upto(metadata_of(of@), 0),
    ensures
        known_of(final(columns).0@) == from_columns(metadata_of(of@), true).known,
        writes_metadata(r@, metadata_of(of@)),
)]
fn set_metadata(of: &[String], columns: &mut Columns) -> Vec<(String, Term)> {
    proof_decl! { let ghost asked = metadata_of(of@); }
    let mut set: Vec<(String, Term)> = Vec::new();
    proof! {
        assert(asked.take(0) =~= Seq::empty());
        reveal(Seq::filter);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                asked == metadata_of(of@),
                known_of(columns.0@) == columns_upto(asked, i as int),
                writes_metadata(set@, asked.take(i as int)),
            decreases of@.len() - i,
        ))]
    while i < of.len() {
        let field = &of[i];
        proof! {
            assert(asked.take((i + 1) as int) =~= asked.take(i as int).push(asked[i as int]));
            lemma_others_push(asked.take(i as int), asked[i as int]);
            lemma_metadata_push(others(asked.take(i as int)), asked[i as int]);
        }
        proof_decl! { let ghost (had, before) = (set@, columns.0@); }
        if field.as_str() != "_id" && field.as_str() != "_index" {
            // A document has one of each, but for the names of its ignored fields.
            let column = Column::made(field, Ty::Unknown, field.as_str() != "_ignored");
            let question = Boxed::new(field, Why::Closed, vec![Argument::Row]);
            let term = Term::boxed(question);
            proof! { assert(asks_row(term, asked[i as int])); }
            set.push((stored(field), term));
            columns.insert(field.clone(), column);
            proof! {
                assert(seq![asked[i as int]][0] == asked[i as int]);
                assert(seq![asked[i as int]].to_set().contains(asked[i as int]));
                assert(known_of(columns.0@) =~= columns_upto(asked, i + 1));
                assert forall|k: int| 0 <= k < had.len() implies set@[k] == #[trigger] had[k] by {}
            }
        }
        i += 1;
    }
    proof! {
        assert(asked.take(asked.len() as int) =~= asked);
        lemma_columns_all(asked);
    }
    set
}

#[verus_verify]
impl Lower<'_> {
    /// `FROM` and `TS`.
    ///
    /// Of several parts it is proved where each subquery starts with a `FROM` of indices and
    /// the parts know the columns alike: see `several_proof`.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            final(self).aggs == old(self).aggs,
            final(self).last_cut == old(self).last_cut,
            extends(*old(self), *final(self)),
            is_plain(*of) && old(self).env.columns.0@.len() == 0 ==> {
                &&& *final(pipe) == *old(pipe)
                &&& final(self).s == old(self).s
                &&& final(self).names == old(self).names
                &&& final(self).carried == old(self).carried
                &&& final(self).last_cut == old(self).last_cut
                &&& final(self).env.series == of.is_series
                &&& final(self).aggs == old(self).aggs
                &&& cols_of(final(self).env) == from_columns(metadata_of(of.metadata@), old(self).env.ecs)
                &&& forall|h: How| #![trigger reads_well(h.t, *of, old(self).env.ecs)]
                    reads_well(h.t, *of, old(self).env.ecs) ==> gives(
                        r.formal(),
                        h,
                        cols_of(final(self).env),
                        of.is_series,
                        turned(Seq::empty(), from_may(h.t, *of)),
                    ) && tidy(r.formal(), h, cols_of(final(self).env))
            },
            !is_plain(*of) && starts_several(*old(self), *of) ==> exists|runs: Seq<Run<'_>>|
                #[trigger] came_several(*old(self), *old(pipe), *of, runs, *final(self), *final(pipe), r.formal()),
    )]
    pub(super) fn from(
        &mut self,
        of: &Source,
        at: ByteSpan,
        rest: &[Step],
        pipe: &mut Pipe,
    ) -> Plan {
        if !plain(of) || !self.env.columns.0.is_empty() {
            return self.many_sources(of, at, rest, pipe);
        }
        proof! { lemma_extends_refl(*self); }
        self.of_indices(of, at)
    }

    /// The rows of the indices of a `FROM`. Each event has `_id` and `_index`; of other
    /// metadata, which no event has, the engine is asked.
    #[verus_spec(r =>
        requires
            is_indexed(*of),
        ensures
            *final(self) == (Lower { env: final(self).env, ..*old(self) }),
            final(self).env.series == of.is_series,
            cols_of(final(self).env) == from_columns(metadata_of(of.metadata@), old(self).env.ecs),
            forall|h: How| #![trigger reads_well(h.t, *of, old(self).env.ecs)]
                reads_well(h.t, *of, old(self).env.ecs) ==> gives(
                    r.formal(),
                    h,
                    cols_of(final(self).env),
                    of.is_series,
                    turned(Seq::empty(), from_may(h.t, *of)),
                ) && tidy(r.formal(), h, cols_of(final(self).env)),
    )]
    fn of_indices(&mut self, of: &Source, at: ByteSpan) -> Plan {
        let plan = Plan::source(&of.indices);
        proof_decl! {
            let ghost node = plan.formal();
            let ghost ecs = self.env.ecs;
            let ghost asked = metadata_of(of.metadata@);
        }
        let placed = plan.at(self.s.place(at), self.s.via());
        let mut columns = Columns(Vec::new());
        proof! {
            reveal_with_fuel(known_of, 1);
            assert(known_of(columns.0@) =~= Map::<Text, super::meaning::Column>::empty());
        }
        let time = Column {
            stored: "$time".to_owned(),
            ty: Ty::Time,
            one: true,
        };
        columns.insert("@timestamp".to_owned(), time);
        if names(&of.metadata, "_id") {
            let column = Column {
                stored: "$id".to_owned(),
                ty: Ty::Text,
                one: true,
            };
            columns.insert("_id".to_owned(), column);
        }
        if names(&of.metadata, "_index") {
            let column = Column {
                stored: "$source".to_owned(),
                ty: Ty::Text,
                one: true,
            };
            columns.insert("_index".to_owned(), column);
        }
        proof! {
            lemma_columns_plain(asked);
            assert(known_of(columns.0@) =~= columns_upto(asked, 0));
        }
        let set = set_metadata(&of.metadata, &mut columns);
        self.env = Env {
            columns,
            open: true,
            ecs: self.env.ecs,
            clock: false,
            series: of.is_series,
        };
        proof_decl! { let ghost (bare, written) = (placed.formal(), set@); }
        let r = if set.is_empty() {
            placed
        } else {
            placed.map(set)
        };
        proof! {
            assert(cols_of(self.env).known == from_columns(asked, ecs).known);
            assert(cols_of(self.env) == from_columns(asked, ecs));
            assert forall|h: How| #![trigger reads_well(h.t, *of, ecs)]
                reads_well(h.t, *of, ecs) implies gives(
                    r.formal(), h, cols_of(self.env), of.is_series,
                    turned(Seq::empty(), from_may(h.t, *of)),
                ) && tidy(r.formal(), h, cols_of(self.env)) by {
                lemma_gives_from(node, bare, written, r.formal(), h, *of, ecs);
            }
        }
        r
    }

    /// A `FROM` of several inputs. The rows of a subquery keep the order of its last `SORT`
    /// behind the union, for a command in `rest` that reads it.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            final(self).aggs == old(self).aggs,
            final(self).last_cut == old(self).last_cut,
            extends(*old(self), *final(self)),
            starts_several(*old(self), *of) ==> exists|runs: Seq<Run<'_>>|
                #[trigger] came_several(*old(self), *old(pipe), *of, runs, *final(self), *final(pipe), r.formal()),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    fn many_sources(&mut self, of: &Source, at: ByteSpan, rest: &[Step], pipe: &mut Pipe) -> Plan {
        proof_decl! {
            let ghost first = *self;
            let ghost mut runs: Seq<Run<'_>> = Seq::empty();
            let ghost is_mine = starts_several(*self, *of);
            let ghost had = *pipe;
        }
        proof! { broadcast use {lemma_extends_refl, lemma_extends_trans}; }
        let mut inputs: Vec<(Plan, Env)> = Vec::new();
        let mut pipes: Vec<Pipe> = Vec::new();
        if !of.indices.is_empty() {
            let plan = self.of_indices(of, at);
            inputs.push((plan, self.env_taken()));
            pipes.push(Pipe {
                order: Vec::new(),
                most: None,
            });
        }
        let last_cut = self.last_cut;
        let is_read = !of.indices.is_empty() && left_out(rest, None, last_cut).is_none()
            || of.indices.is_empty() && self.reads_branches(&of.subqueries, None, rest);
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= of.subqueries@.len(),
                self.text@ == first.text@,
                self.aggs == first.aggs,
                last_cut == first.last_cut,
                extends(first, *self),
                is_mine ==> forall|i: int| 0 <= i < pipes@.len() ==> (#[trigger] pipes@[i]).turns().len() == 0
                    || exists|k: int| 0 <= k < runs.len() && (#[trigger] runs[k]).pipe.turns().len() > 0,
                is_mine == starts_several(first, *of),
                is_mine ==> {
                    &&& self.aggs is None
                    &&& self.carried == first.carried
                    &&& last_cut == first.last_cut
                    &&& *pipe == had
                    &&& self.carried@.len() == 0
                    &&& runs.len() == n
                    &&& in_line(first, *of, runs)
                    &&& self.s.named() == named_before(first, runs, n as int)
                    &&& are_parts(first, *of, runs, inputs@)
                },
        ))]
        while n < of.subqueries.len() {
            proof_decl! { let ghost (before, earlier) = (*self, runs); }
            let sub = &of.subqueries[n];
            // As in a branch of a `FORK`.
            self.last_cut = if is_read { 0 } else { last_cut };
            proof_decl! { let ghost cut = self.last_cut; }
            let (plan, own) = self.subquery(sub);
            proof! {
                if is_mine {
                    assert(is_led(of.subqueries@[n as int]));
                    let run = choose|run: Run<'_>| #[trigger] ran(run, *sub) && is_begun(run.first, *sub)
                        && run.first.names == before.names && run.first.last_cut == cut
                        && run.first.text@ == before.text@ && run.first.s == before.s
                        && run.now.env == self.env && run.now.s == self.s && run.r == plan.formal()
                        && run.pipe == own;
                    runs = runs.push(run);
                    assert forall|i: int| 0 <= i < runs.len() implies ran_part(
                        #[trigger] runs[i], of.subqueries@[i]) && runs[i].first.text@ == first.text@
                        && runs[i].first.s.named() == named_before(first, runs, i)
                        && runs[i].first.names@ == first.names@ && runs[i].first.last_cut <= first.last_cut
                        && is_begun(runs[i].first, of.subqueries@[i]) by {
                        if i < n {
                            assert(runs[i] == earlier[i]);
                            assert(i > 0 ==> runs[i - 1] == earlier[i - 1]);
                        } else {
                            assert(i > 0 ==> runs[i - 1] == earlier[i - 1]);
                        }
                    }
                }
            }
            proof_decl! { let ghost given = inputs@; }
            inputs.push((plan, self.env_taken()));
            proof_decl! { let ghost before_it = pipes@; }
            pipes.push(own);
            proof! {
                if is_mine {
                    assert(runs[n as int].pipe == own);
                    assert forall|i: int| 0 <= i < pipes@.len() implies (#[trigger] pipes@[i]).turns().len() == 0
                        || exists|k: int| 0 <= k < runs.len() && (#[trigger] runs[k]).pipe.turns().len() > 0 by {
                        if i < before_it.len() {
                            assert(pipes@[i] == before_it[i]);
                            if before_it[i].turns().len() > 0 {
                                let k = choose|k: int| 0 <= k < earlier.len() && (#[trigger] earlier[k]).pipe.turns().len() > 0;
                                assert(runs[k] == earlier[k]);
                            }
                        }
                    }
                    let main = count_main(*of);
                    assert forall|i: int| main <= i < inputs@.len() implies (#[trigger] inputs@[i]).0.formal()
                        == runs[i - main].r && inputs@[i].1 == runs[i - main].now.env by {
                        if i < given.len() {
                            assert(inputs@[i] == given[i]);
                            assert(runs[i - main] == earlier[i - main]);
                        }
                    }
                    assert(main == 1 ==> inputs@[0] == given[0]);
                }
            }
            n += 1;
        }
        self.last_cut = last_cut;
        let inputs = if is_read {
            self.in_order(inputs, &pipes, "subquery", at, pipe)
        } else {
            inputs
        };
        proof_decl! { let ghost all = inputs@; }
        let r = self.united(inputs, false);
        proof! {
            if is_mine {
                if exists|k: int| 0 <= k < runs.len() && (#[trigger] runs[k]).pipe.turns().len() > 0 {
                    let k = choose|k: int| 0 <= k < runs.len() && (#[trigger] runs[k]).pipe.turns().len() > 0;
                    assert(runs[k].pipe.turns().len() > 0);
                    assert(is_several(first, *of, runs, *self, r.formal()));
                    assert(came_several(first, had, *of, runs, *self, *pipe, r.formal()));
                } else {
                    lemma_is_several(first, *of, runs, all, *self, r.formal());
                    assert(came_several(first, had, *of, runs, *self, *pipe, r.formal()));
                }
            }
        }
        r
    }

    /// The columns here, which are then none.
    #[verus_spec(r =>
        ensures
            r == old(self).env,
            *final(self) == (Lower { env: final(self).env, ..*old(self) }),
    )]
    pub(super) fn env_taken(&mut self) -> Env {
        let none = Env {
            columns: Columns(Vec::new()),
            open: false,
            ecs: false,
            clock: false,
            series: false,
        };
        std::mem::replace(&mut self.env, none)
    }

    /// `ROW`: one row, whose columns the fields set.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            (final(self).aggs is None) == (old(self).aggs is None),
            extends(*old(self), *final(self)),
            final(pipe).most == Some(1u32),
            final(pipe).order == old(pipe).order,
            cols_of(old(self).env) == closed(Map::empty()) ==> exists|flags: Seq<bool>|
                #![trigger flags.len()]
                flags.len() == fields@.len() && says_flags(*old(self), fields@, flags) && inv_fit(*old(self), fields@, flags, fields@.len()) && (forall|h: How| eval_given(h, *old(self), fields@)
                    && #[trigger] eval_static(h.t, closed(Map::empty()), fields@, flags) ==> cols_of(final(self).env)
                        == cols_at(h.t, closed(Map::empty()), fields@, flags, fields@.len())) && forall|h: How|
                    #![trigger eval_static(h.t, closed(Map::empty()), fields@, flags)]
                    eval_given(h, *old(self), fields@)
                        && eval_static(h.t, closed(Map::empty()), fields@, flags)
                        && eval_ok(h.t, closed(Map::empty()), fields@, flags, one_row())
                        ==> cols_of(final(self).env)
                            == cols_at(h.t, closed(Map::empty()), fields@, flags, fields@.len())
                        && gives(
                            r.formal(),
                            How { t: h.t, named: final(self).s.named() },
                            cols_of(final(self).env),
                            false,
                            chained(row_start(), h.t, fields@, flags, fields@.len() as nat),
                        ),
            old(self).aggs is None ==> final(self).carried == old(self).carried
                && final(self).last_cut == old(self).last_cut
                && final(self).env.series == old(self).env.series,
    )]
    pub(super) fn row(&mut self, at: ByteSpan, fields: &[Field], pipe: &mut Pipe) -> Plan {
        pipe.most = Some(1);
        let (columns, rows) = (Vec::new(), vec![Vec::new()]);
        proof_decl! { let ghost (named, set) = (columns@, rows@); }
        let row = Plan::values(columns, rows);
        proof! {
            assert(set[0]@.len() == 0);
            assert(writes_rows(row.formal(), named, set));
            assert(is_one_row(row.formal()));
            assert forall|h: How, flags: Seq<bool>| #[trigger]
                eval_ok(h.t, closed(Map::empty()), fields@, flags, one_row()) implies covers_eval(
                    row.formal(), h, closed(Map::empty()), fields@, flags,
                ) by {
                lemma_row_covers(row.formal(), h, fields@, flags);
            }
            assert forall|h: How| #[trigger]
                gives(row.formal(), h, closed(Map::empty()), false, row_start()) by {
                lemma_gives_row(row.formal(), h);
            }
        }
        proof_decl! {
            let ghost (start, node) = (*self, row.formal());
        }
        let r = self.eval(row, at, fields, "row");
        proof! {
            let cols = closed(Map::empty());
            if cols_of(start.env) == cols {
                let flags = choose|flags: Seq<bool>| #![trigger flags.len()]
                    flags.len() == fields@.len() && says_flags(start, fields@, flags) && inv_fit(start, fields@, flags, fields@.len()) && (forall|h: How| eval_given(h, start, fields@) && #[trigger] eval_static(h.t, cols, fields@, flags)
                        ==> cols_of(self.env) == cols_at(h.t, cols, fields@, flags, fields@.len())) && forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                        #![trigger gives(node, h, cols, series, may), eval_static(h.t, cols, fields@, flags)]
                        eval_given(h, start, fields@) && gives(node, h, cols, series, may)
                            && eval_static(h.t, cols, fields@, flags)
                            && covers_eval(node, h, cols, fields@, flags) ==> cols_of(self.env)
                                == cols_at(h.t, cols, fields@, flags, fields@.len()) && gives(
                                r.formal(), How { t: h.t, named: self.s.named() }, cols_of(self.env), series,
                                chained(may, h.t, fields@, flags, fields@.len() as nat),
                            );
                assert(flags.len() == fields@.len());
                assert forall|h: How| #![trigger eval_static(h.t, cols, fields@, flags)]
                    eval_given(h, start, fields@) && eval_static(h.t, cols, fields@, flags)
                        && eval_ok(h.t, cols, fields@, flags, one_row()) implies cols_of(self.env)
                            == cols_at(h.t, cols, fields@, flags, fields@.len()) && gives(
                            r.formal(), How { t: h.t, named: self.s.named() }, cols_of(self.env), false,
                            chained(row_start(), h.t, fields@, flags, fields@.len() as nat),
                        ) by {
                    assert(gives(node, h, cols, false, row_start()));
                }
            }
        }
        r
    }
}

#[verus_verify]
impl Lower<'_> {
    /// A query in parentheses, with columns of its own, and what is known of its rows. What
    /// the query around it carries is left as it was.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            final(self).aggs == old(self).aggs,
            final(self).carried == old(self).carried,
            extends(*old(self), *final(self)),
            may_lead(*sub) ==> exists|run: Run<'_>| #[trigger] ran(run, *sub) && is_begun(run.first, *sub)
                && run.first.names == old(self).names && run.first.last_cut == old(self).last_cut
                && run.first.text@ == old(self).text@ && run.first.s == old(self).s
                && run.first.names == old(self).names
                && run.first.last_cut == old(self).last_cut
                && run.now.env == final(self).env && run.now.s == final(self).s
                && run.r == r.0.formal() && run.pipe == r.1,
    )]
    pub(super) fn subquery(&mut self, sub: &Pipeline) -> (Plan, Pipe) {
        let ecs = match sub.steps.first() {
            Some(step) => match &step.does {
                Does::From(from) => holds_ecs(&from.indices),
                _ => false,
            },
            None => false,
        };
        let text = self.text;
        let aggs = self.aggs.take();
        let none = Vec::new();
        let carried = std::mem::replace(&mut self.carried, none);
        self.env = Env {
            columns: Columns(Vec::new()),
            open: false,
            ecs,
            clock: false,
            series: false,
        };
        let mut pipe = Pipe {
            order: Vec::new(),
            most: None,
        };
        proof_decl! { let ghost (first, begun) = (*self, pipe); }
        let r = self.pipeline(sub, None, &mut pipe);
        proof! {
            if may_lead(*sub) {
                assert(begun.turns() =~= Seq::empty());
                assert(starts(first, begun, *sub));
                let been = choose|been: Seq<Been<'_>>| #[trigger] leads_by(
                    first, source_start(first, None, *sub, by_of(been)), sub.steps@, been, sub.steps@.len(), *self, pipe, r.formal(),
                );
                let run = Run { first, been, now: *self, pipe, r: r.formal() };
                assert(ran(run, *sub));
            }
        }
        // The text is that of the whole query, in every part of it.
        self.text = text;
        self.aggs = aggs;
        self.carried = carried;
        (r, pipe)
    }
}

/// Whether the documents of these indices are of ECS.
// unproved(library): the patterns of ECS's indices are data of another crate
#[verus_verify(external_body)]
pub(super) fn holds_ecs(indices: &[String]) -> bool {
    !indices.is_empty() && opentide_ecs::indices_are_ecs(indices)
}

#[verus_verify]
impl Lower<'_> {
    /// The first command of a query.
    #[verus_spec(r =>
        ensures
            extends(*old(self), *final(self)),
            final(self).text@ == old(self).text@,
            old(self).aggs is None ==> final(self).aggs is None && final(self).last_cut == old(self).last_cut,
            step.does matches Does::From(of) ==> {
                &&& final(self).text@ == old(self).text@
                &&& is_plain(of) && old(self).env.columns.0@.len() == 0 ==> {
                    &&& *final(pipe) == *old(pipe)
                    &&& final(self).s == old(self).s
                    &&& final(self).names == old(self).names
                    &&& final(self).carried == old(self).carried
                    &&& final(self).last_cut == old(self).last_cut
                    &&& final(self).env.series == of.is_series
                    &&& final(self).aggs == old(self).aggs
                    &&& cols_of(final(self).env) == from_columns(metadata_of(of.metadata@), old(self).env.ecs)
                    &&& forall|h: How| #![trigger reads_well(h.t, of, old(self).env.ecs)]
                        reads_well(h.t, of, old(self).env.ecs) ==> gives(
                            r.formal(),
                            h,
                            cols_of(final(self).env),
                            of.is_series,
                            turned(Seq::empty(), from_may(h.t, of)),
                        ) && tidy(r.formal(), h, cols_of(final(self).env))
                }
                &&& !is_plain(of) && starts_several(*old(self), of) ==> exists|runs: Seq<Run<'_>>|
                    #[trigger] came_several(*old(self), *old(pipe), of, runs, *final(self), *final(pipe), r.formal())
            },
            step.does matches Does::Row(fields) ==> {
                &&& final(pipe).most == Some(1u32)
                &&& final(pipe).order == old(pipe).order
                &&& final(self).text@ == old(self).text@
                &&& extends(*old(self), *final(self))
                &&& old(self).aggs is None ==> {
                    &&& final(self).aggs is None
                    &&& final(self).carried == old(self).carried
                    &&& final(self).last_cut == old(self).last_cut
                    &&& final(self).env.series == old(self).env.series
                }
                &&& cols_of(old(self).env) == closed(Map::empty()) ==> exists|flags: Seq<bool>|
                    #[trigger] made_of_row(*old(self), *final(self), fields@, flags, r.formal())
            },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(super) fn source(&mut self, step: &Step, rest: &[Step], pipe: &mut Pipe) -> Plan {
        match &step.does {
            Does::From(of) => self.from(of, step.at, rest, pipe),
            Does::Row(fields) => {
                proof_decl! { let ghost start = *self; }
                let r = self.row(step.at, fields, pipe);
                proof! {
                    let none = closed(Map::empty());
                    if cols_of(start.env) == none {
                        let flags = choose|flags: Seq<bool>| #![trigger flags.len()]
                            flags.len() == fields@.len() && says_flags(start, fields@, flags) && inv_fit(start, fields@, flags, fields@.len()) && (forall|h: How| eval_given(h, start, fields@) && #[trigger] eval_static(h.t, none, fields@, flags)
                        ==> cols_of(self.env) == cols_at(h.t, none, fields@, flags, fields@.len())) && forall|h: How|
                                #![trigger eval_static(h.t, none, fields@, flags)]
                                eval_given(h, start, fields@) && eval_static(h.t, none, fields@, flags)
                                    && eval_ok(h.t, none, fields@, flags, one_row()) ==> cols_of(self.env)
                                    == cols_at(h.t, none, fields@, flags, fields@.len()) && gives(
                                        r.formal(), How { t: h.t, named: self.s.named() }, cols_of(self.env),
                                        false, chained(row_start(), h.t, fields@, flags, fields@.len() as nat),
                                    );
                        assert(flags.len() == fields@.len());
                        assert(start.s.named().is_prefix_of(self.s.named()));
                        lemma_made_of_row(start, *self, fields@, flags, r.formal());
                    }
                }
                r
            }
            Does::Other(of) => {
                self.env.open = true;
                let args = self.given(&of.parts);
                self.boxed_stage(step.at, &of.name, args, BoxRows::Any, Vec::new(), None)
            }
            // What is too deep to read; no other command starts a query.
            _ => {
                self.env.open = true;
                self.unread(step.at, Vec::new())
            }
        }
    }
}
