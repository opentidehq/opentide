//! `FROM`, `ROW`, `TS`, the subqueries of `FROM`, `FORK` and `LOOKUP JOIN`.
//!
//! Verus: pending #5242
//!
//! A `FROM` or `TS` of indices and `ROW` are proved in the frame of `staged` against
//! `stages::from_command` and `stages::row_command`: see `sources_proof`.
//! So is a `FROM` with subqueries whose parts know the columns alike: see `several_proof`.
//! `FORK` and `LOOKUP JOIN` are not.

use opentide_core::ByteSpan;
use opentide_esql::reading::{Does, Field, Join, Pipeline, Source, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::columns_proof::tidy;
#[cfg(verus_keep_ghost)]
use super::evaluated_proof::{chained, cols_at, covers_eval, eval_given, eval_ok, eval_static};
use super::expr::{Column, Columns, Env, Lower};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, extends, known_of};
#[cfg(verus_keep_ghost)]
use super::flags_proof::{inv_fit, says_flags};
#[cfg(verus_keep_ghost)]
use super::metadata_proof::{
    asks_row, lemma_metadata_push, lemma_others_push, others, writes_metadata,
};
#[cfg(verus_keep_ghost)]
use super::several_proof::{
    Run, are_parts, count_main, in_line, is_led, is_main, is_several, lemma_is_several,
    named_before, ran, starts_several,
};
use super::sorted::Pipe;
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
use super::steps::{Been, leads_by, starts};
use super::value::{Ty, stored};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Keys, Plan, Term, Why};
use crate::words::{BoxRows, Clash, JoinKind, ListKey, MissingKey};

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
                assert forall|k: int| 0 <= k < had.len() implies set@[k] == had[k] by {}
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
            is_plain(*of) && old(self).env.columns.0@.len() == 0 ==> {
                &&& final(self).s == old(self).s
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
                #[trigger] is_several(*old(self), *of, runs, *final(self), r.formal()),
    )]
    pub(super) fn from(&mut self, of: &Source, at: ByteSpan) -> Plan {
        if !plain(of) || !self.env.columns.0.is_empty() {
            return self.many_sources(of, at);
        }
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

    /// A `FROM` of several inputs.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            starts_several(*old(self), *of) ==> exists|runs: Seq<Run<'_>>|
                #[trigger] is_several(*old(self), *of, runs, *final(self), r.formal()),
    )]
    fn many_sources(&mut self, of: &Source, at: ByteSpan) -> Plan {
        proof_decl! {
            let ghost first = *self;
            let ghost mut runs: Seq<Run<'_>> = Seq::empty();
            let ghost is_mine = starts_several(*self, *of);
        }
        let mut inputs: Vec<(Plan, Env)> = Vec::new();
        if !of.indices.is_empty() {
            let plan = self.of_indices(of, at);
            inputs.push((plan, self.env_taken()));
        }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= of.subqueries@.len(),
                self.text@ == first.text@,
                is_mine == starts_several(first, *of),
                is_mine ==> {
                    &&& self.aggs is None
                    &&& self.carried@.len() == 0
                    &&& runs.len() == n
                    &&& in_line(first, *of, runs)
                    &&& self.s.named() == named_before(first, runs, n as int)
                    &&& are_parts(first, *of, runs, inputs@)
                },
        ))]
        while n < of.subqueries.len() {
            proof_decl! { let ghost (before, had) = (*self, runs); }
            let sub = &of.subqueries[n];
            let plan = self.subquery(sub);
            proof! {
                if is_mine {
                    assert(is_led(of.subqueries@[n as int]));
                    let run = choose|run: Run<'_>| #[trigger] ran(run, *sub)
                        && run.first.text@ == before.text@ && run.first.s == before.s
                        && run.now.env == self.env && run.now.s == self.s && run.r == plan.formal();
                    runs = runs.push(run);
                    assert forall|i: int| 0 <= i < runs.len() implies ran(
                        #[trigger] runs[i], of.subqueries@[i]) && runs[i].first.text@ == first.text@
                        && runs[i].first.s.named() == named_before(first, runs, i) by {
                        if i < n {
                            assert(runs[i] == had[i]);
                            assert(i > 0 ==> runs[i - 1] == had[i - 1]);
                        } else {
                            assert(i > 0 ==> runs[i - 1] == had[i - 1]);
                        }
                    }
                }
            }
            proof_decl! { let ghost given = inputs@; }
            inputs.push((plan, self.env_taken()));
            proof! {
                if is_mine {
                    let main = count_main(*of);
                    assert forall|i: int| main <= i < inputs@.len() implies (#[trigger] inputs@[i]).0.formal()
                        == runs[i - main].r && inputs@[i].1 == runs[i - main].now.env by {
                        if i < given.len() {
                            assert(inputs@[i] == given[i]);
                            assert(runs[i - main] == had[i - main]);
                        }
                    }
                    assert(main == 1 ==> inputs@[0] == given[0]);
                }
            }
            n += 1;
        }
        proof_decl! { let ghost all = inputs@; }
        let r = self.united(inputs);
        proof! {
            if is_mine {
                lemma_is_several(first, *of, runs, all, *self, r.formal());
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
    fn env_taken(&mut self) -> Env {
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
    /// A query in parentheses, with columns of its own. What the query around it carries is
    /// left as it was.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            final(self).aggs == old(self).aggs,
            final(self).carried == old(self).carried,
            is_led(*sub) ==> exists|run: Run<'_>| #[trigger] ran(run, *sub)
                && run.first.text@ == old(self).text@ && run.first.s == old(self).s
                && run.now.env == final(self).env && run.now.s == final(self).s
                && run.r == r.formal(),
    )]
    pub(super) fn subquery(&mut self, sub: &Pipeline) -> Plan {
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
            if is_led(*sub) {
                assert(begun.turns() =~= Seq::empty());
                assert(starts(first, begun, *sub));
                let been = choose|been: Seq<Been<'_>>| #[trigger] leads_by(
                    first, None, *sub, been, sub.steps@.len(), *self, pipe, r.formal(),
                );
                let run = Run { first, been, now: *self, pipe, r: r.formal() };
                assert(ran(run, *sub));
            }
        }
        // The text is that of the whole query, in every part of it.
        self.text = text;
        self.aggs = aggs;
        self.carried = carried;
        r
    }
}

/// Whether the documents of these indices are of ECS.
// unproved(library): the patterns of ECS's indices are data of another crate
#[verus_verify(external_body)]
fn holds_ecs(indices: &[String]) -> bool {
    !indices.is_empty() && opentide_ecs::indices_are_ecs(indices)
}

#[verus_verify]
impl Lower<'_> {
    /// The first command of a query.
    #[verus_spec(r =>
        ensures
            step.does matches Does::From(of) ==> {
                &&& *final(pipe) == *old(pipe)
                &&& final(self).text@ == old(self).text@
                &&& is_plain(of) && old(self).env.columns.0@.len() == 0 ==> {
                    &&& final(self).s == old(self).s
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
                    #[trigger] is_several(*old(self), of, runs, *final(self), r.formal())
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
    pub(super) fn source(&mut self, step: &Step, pipe: &mut Pipe) -> Plan {
        match &step.does {
            Does::From(of) => self.from(of, step.at),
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

impl Lower<'_> {
    // unproved(pending #5242)
    pub(super) fn fork(&mut self, plan: Plan, of: &[Pipeline], pipe: &mut Pipe) -> Plan {
        self.carried.clear();
        pipe.order.clear();
        pipe.most = None;
        self.named += 1;
        let shared = self.s.plan(&format!("fork::{}", self.named), plan, true);
        let env = self.env.clone();
        let mut branches = Vec::new();
        for (n, branch) in of.iter().enumerate() {
            self.env = env.clone();
            self.carried.clear();
            let made = self.pipeline(branch, Some(shared.again()), &mut Pipe::default());
            let tag = Term::text(&format!("fork{}", n + 1));
            let made = made.map(vec![("_fork".to_owned(), tag)]);
            let mut after = std::mem::take(&mut self.env);
            after
                .columns
                .insert("_fork".to_owned(), Column::made("_fork", Ty::Text, true));
            branches.push((made, after));
        }
        self.carried.clear();
        self.united(branches)
    }

    /// `LOOKUP JOIN`.
    // unproved(pending #5242)
    pub(super) fn lookup(&mut self, plan: Plan, at: ByteSpan, join: &Join, rest: &[Step]) -> Plan {
        // The columns a result shows must be known: those the later commands
        // name, up to one that lists all it gives.
        let shown = rest.iter().any(|c| match &c.does {
            Does::Stats(of) => !of.is_inline,
            Does::Keep(of) => Self::patterns(of).is_some_and(|(_, patterns)| patterns.is_empty()),
            _ => false,
        });
        let (Some(lookup), true) = (&join.lookup, shown) else {
            self.env.open = true;
            self.env.ecs = false;
            self.env.columns.forget();
            let args = self.given(&join.parts);
            return self.boxed_stage(at, &join.name, args, BoxRows::Any, vec![plan], None);
        };
        let on = &lookup.on;
        let later = match (rest.first(), rest.last()) {
            (Some(first), Some(last)) => first.names.0..last.names.1,
            _ => 0..0,
        };
        let mut read: Vec<String> = self
            .names
            .get(later)
            .unwrap_or_default()
            .iter()
            .filter(|n| !n.contains('*') && !on.contains(n))
            .cloned()
            .collect();
        read.sort_unstable();
        read.dedup();
        let table = Plan::reference(
            &self.of(lookup.index),
            on.iter().chain(&read).map(|n| stored(n)).collect(),
        );
        self.named += 1;
        let own = |name: &str| format!("$lookup.{}.{name}", self.named);
        let set = on
            .iter()
            .chain(&read)
            .map(|name| (own(name), Term::field(&stored(name), None)))
            .collect();
        let table = table.project(set, Vec::new());
        let keys = on
            .iter()
            .map(|name| {
                let left = self.env.column(name).stored;
                (Term::field(&left, None), Term::field(&own(name), None))
            })
            .collect();
        let keys = Keys::By(
            keys,
            MissingKey::Alone.into(),
            Some(ListKey::Missing.into()),
        );
        let joined = Plan::join(JoinKind::Left, plan, table, keys)
            .clash(Clash::Left)
            .at(self.s.place(at), self.s.via());
        let mut set = Vec::new();
        for name in &read {
            let left = self.env.column(name);
            let right = Term::field(&own(name), None);
            let why = self.unknown("lookup", Some(name));
            set.push((
                stored(name),
                Term::open(&why, right, Term::field(&left.stored, None)),
            ));
        }
        for name in read {
            let column = Column::made(&name, Ty::Unknown, false);
            self.env.columns.insert(name, column);
        }
        joined.map(set)
    }
}
