//! `selfJoinFilter()` and `!selfJoinFilter()`.
//!
//! "Runs the query to determine a set of field values and filters events by that set":
//! `field`, `where`, the clauses in braces, and `prefilter`, false
//! (functions-selfjoinfilter). The events get a name. Each clause is the filters of its
//! steps over them, and the texts of the fields of its rows; the call keeps the events
//! that have a row of each such plan with their key, and, with `prefilter`, that meet
//! some clause. The negated call is the events that no row of that plan has the key of:
//! "implying the inverse of the result". With `prefilter` an event that meets no clause
//! has no key, so it stays. It is made as `!join()` is: a left join with one marked row
//! of each key, and a filter at the place of the `!` that keeps the events without the
//! mark. The marks of a stage before are taken away first.
//!
//! What is proved: the nodes keep exactly the rows that
//! [`self_join_filter_says`](super::super::super::stages::read::joins::self_join_filter_says)
//! says. A clause that is no pipeline of filters, more than 16 of them, and a name that is
//! empty or a parameter that is given twice or unknown are left to the vendor.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
use super::super::super::DEPTH;
use super::joined_all::all_named;
#[cfg(verus_keep_ghost)]
use super::joined_args::apart_from_join;
use super::joined_args::order_apart;
use super::tables::in_braces;
#[allow(clippy::wildcard_imports)]
use super::*;
use crate::cql::steps::written::{each_once, given, items_in, names_written, switched};
use crate::form::{Keys, Limit, Order, Plan, Predicate, Term};
use crate::placed;
use crate::words::{JoinKind, MissingKey};
use crate::worked::only_where;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Pipeline;

#[cfg(verus_keep_ghost)]
use super::super::super::asks::true_there;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::{lemma_behind_closed, lemma_named_flow};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::joins::key_says;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::joins_all::keyed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::lemma_projects;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sieves::{
    Keeps, Test, all_met, and_mate, and_test, any_of, joining, key_if, keys_plan, lemma_base,
    lemma_sieve_filter, lemma_sieve_mate, lemma_sieve_no_mate, mate_plan, no_mate, passed, says_of,
    sieved, sieves, unmet_plan,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::lemma_by_keys;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::{columns as way_columns, plain_column};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{May, Shape, Stage, asked, behind, flows, sound, worth_there};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{events, fit, in_turn, sits};
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_still_sure;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, Layout, args_of, argument, items_of};
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::{is_box, negates_join};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::chain::{reads_chain, step_means};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::items_given;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::joins::{
    braced, braced_given, inner, inners, join_means, join_not_means, keys_filtered, piped,
    self_join_filter_says,
};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
#[cfg(verus_keep_ghost)]
use super::branches::{filter_read, lemma_same_test};
#[cfg(verus_keep_ghost)]
use super::joined_nodes::lemma_each_node;
#[cfg(verus_keep_ghost)]
use super::self_filtered_lemmas::{
    clause_read, every_row, lemma_filtered_by_keys, lemma_items_once, lemma_mate_node,
    lemma_reads_push, lemma_true_more, met_all, passes, reads_base,
};
#[cfg(verus_keep_ghost)]
use super::unmatched::{hit, lemma_still_present, lemma_without_mark, unmarked};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::each;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::each_equal;
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::placed::each_when;
#[cfg(verus_keep_ghost)]
use crate::session::refers;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_all, has_plans, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::{true_when, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, own, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{KeepTies, ListKey, MissingKey as Missing, PastKeep};

verus! {

/// The most clauses that are lowered.
pub(super) const CLAUSES: usize = 16;

/// The most filters of one clause that have a node each: more of them nest too deep for a
/// module, and are one filter.
const STEPS: usize = 13;

/// The conditions of each clause, one after another.
#[cfg(verus_keep_ghost)]
pub(super) open spec fn clause_tests_of(clauses: Seq<Seq<Test>>) -> Seq<Test> {
    clauses.map_values(|of: Seq<Test>| met_all(of))
}

/// The stage of each clause with these conditions.
#[cfg(verus_keep_ghost)]
pub(super) open spec fn stages_of(query: Text, cols: Layout, says: Seq<Seq<Test>>) -> Seq<Stage> {
    Seq::new(says.len(), |i: int| piped(passes(query, cols, says[i])))
}

/// [`clauses_read`], of some tests and pipelines.
#[cfg(verus_keep_ghost)]
pub(super) open spec fn some_clauses_read(
    names: Names,
    query: Text,
    cols: Layout,
    depth: nat,
    written: Arg,
    clauses: Seq<Vec<(Predicate, ByteSpan)>>,
) -> bool {
    exists|says: Seq<Seq<Test>>, pipelines: Seq<Pipeline>| #[trigger]
        clauses_read(names, query, cols, depth, written, clauses, says, pipelines)
}

/// Whether these are the tests of the clauses that `where` writes: each is a pipeline of
/// filters, and there are no more than are lowered.
#[cfg(verus_keep_ghost)]
pub(super) open spec fn clauses_read(
    names: Names,
    query: Text,
    cols: Layout,
    depth: nat,
    written: Arg,
    clauses: Seq<Vec<(Predicate, ByteSpan)>>,
    says: Seq<Seq<Test>>,
    pipelines: Seq<Pipeline>,
) -> bool {
    &&& 0 < clauses.len() <= CLAUSES
    &&& items_of(written).len() == clauses.len()
    &&& says.len() == clauses.len()
    &&& pipelines.len() == clauses.len()
    &&& forall|i: int|
        0 <= i < clauses.len() ==> braced(items_of(written)[i]) == Some(#[trigger] pipelines[i])
    &&& forall|i: int|
        0 <= i < clauses.len() ==> clause_read(
            names,
            query,
            cols,
            (depth + 1) as nat,
            pipelines[i].steps@,
            clauses[i]@,
            #[trigger] says[i],
        )
}

} // verus!
#[verus_verify]
impl Lowerer<'_> {
    /// `selfJoinFilter()` or `!selfJoinFilter()` as a stage: the joins, or a box where it
    /// is not one that is lowered. Whether the call is a `selfJoinFilter()` at all.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> negates_join(call.name@) && final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    (match negated {
                        None => join_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()),
                        Some(_) => join_not_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()),
                    } || is_box(s))
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(in crate::cql) fn self_filtered_call(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
        negated: Option<ByteSpan>,
    ) -> bool {
        proof! {
            reveal_strlit("selfJoinFilter");
        }
        if call.name.as_str() != "selfJoinFilter" {
            return false;
        }
        proof! {
            lemma_filter_name(call.name@);
        }
        proof_decl! { let ghost was = flow.may(); }
        if !self.self_filtered(call, flow, at, negated) {
            self.boxed_call(call, flow, at);
            proof! {
                let s = choose|s: Stage| is_box(s) && flow.may() == #[trigger] behind(was, s);
                assert(is_box(s) && flow.may() == behind(was, s));
            }
        }
        true
    }

    /// The nodes of a call that is lowered. Where it is not, the flow and the plans are as
    /// they were.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "selfJoinFilter"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    match negated {
                        None => join_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()),
                        Some(_) => join_not_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()),
                    } && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn self_filtered(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
        negated: Option<ByteSpan>,
    ) -> bool {
        proof_decl! {
            let ghost (query, depth, cols) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost (was, had) = (flow.may(), self.plans());
            let ghost args = args_of(*call);
        }
        let parameters = ["field", "where", "prefilter"];
        // The negated call marks the keys that it finds, so that no column that keeps the
        // order of a sort may be one that a join writes.
        if call.stray
            || self.depth >= DEPTH - 1
            || !each_once(call, &parameters)
            || (negated.is_some() && !order_apart(&flow.cols))
        {
            return false;
        }
        proof! {
            assert(parameters@.map_values(|one: &str| one@) =~= seq!["field"@, "where"@, "prefilter"@]);
        }
        let Some(fields) = names_written(call, "field") else {
            return false;
        };
        if fields.is_empty() || fields.len() >= u32::MAX as usize || !all_named(&fields) {
            return false;
        }
        let Some(prefilter) = switched(call, "prefilter", false) else {
            return false;
        };
        let Some(written) = given(call, "where") else {
            return false;
        };
        let read = self.read_clauses(written, &flow.cols);
        let Some(clauses) = read else {
            return false;
        };
        proof_decl! {
            let ghost (says, pipelines) = choose|says: Seq<Seq<Test>>, pipelines: Seq<Pipeline>|
                #[trigger] clauses_read(had, query, cols, depth, *written, clauses@, says, pipelines);
        }
        proof! { lemma_items_once(args, "where"@, *written); }
        #[expect(clippy::manual_map, reason = "what Verus reads")]
        let marked = match negated {
            Some(written_not) => Some((call.at, written_not)),
            None => None,
        };
        proof_with! { Ghost(*written), Ghost(says), Ghost(pipelines) }
        self.by_clauses(&fields, &clauses, prefilter, marked, flow, at);
        proof! {
            let names = texts_of(fields@);
            let stages = stages_of(query, cols, says);
            let stage = keys_filtered(stages, names, prefilter, negated is Some);
            lemma_says_filtered(query, cols, *call, depth, negated is Some, names, prefilter, pipelines, stages);
            reveal_with_fuel(join_means, 2);
            reveal_with_fuel(join_not_means, 2);
            assert(flow.may() == behind(was, stage));
        }
        true
    }

    /// The tests of each clause that `where` writes; none where one is not read.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH - 1,
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            r matches Some(clauses) ==> some_clauses_read(old(self).plans(), old(self).query@,
                cols.layout(), old(self).depth as nat, *written, clauses@),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn read_clauses(
        &mut self,
        written: &Arg,
        cols: &Columns,
    ) -> Option<Vec<Vec<(Predicate, ByteSpan)>>> {
        proof_decl! {
            let ghost (query, depth, had) = (self.query@, self.depth as nat, self.plans());
            let ghost layout = cols.layout();
        }
        let items = items_in(written);
        let count = match items {
            Some(all) => all.len(),
            None => 1,
        };
        if count == 0 || count > CLAUSES {
            return None;
        }
        proof_decl! {
            let ghost all = items_of(*written);
            let ghost mut says: Seq<Seq<Test>> = Seq::empty();
            let ghost mut pipelines: Seq<opentide_cql::reading::Pipeline> = Seq::empty();
        }
        proof! { assert(all.len() == count); }
        let mut clauses: Vec<Vec<(Predicate, ByteSpan)>> = Vec::new();
        let mut c = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= count <= CLAUSES,
                count == all.len(),
                all == items_of(*written),
                items matches Some(of) ==> of@ == all,
                items is None ==> all == seq![*written],
                crate::cql::steps::pending_holds(),
                self.query == old(self).query,
                self.query@ == query,
                self.depth == old(self).depth,
                had == old(self).plans(),
                self.depth as nat == depth,
                depth + 1 < DEPTH,
                self.plans() == had,
                cols.layout() == layout,
                clauses@.len() == c,
                says.len() == c,
                pipelines.len() == c,
                forall|i: int| 0 <= i < c ==> braced(all[i]) == Some(#[trigger] pipelines[i]),
                forall|i: int| 0 <= i < c ==> clause_read(had, query, layout, (depth + 1) as nat,
                    pipelines[i].steps@, clauses@[i]@, #[trigger] says[i]),
            decreases count - c,
        ))]
        while c < count {
            let item = match items {
                Some(of) => &of[c],
                None => written,
            };
            proof! { assert(*item == all[c as int]); }
            let pipeline = in_braces(item)?;
            self.depth += 1;
            let tests = self.clause_tests(pipeline, cols);
            self.depth -= 1;
            let tests = tests?;
            proof! {
                let one = choose|one: Seq<Test>| #[trigger] clause_read(had, query, layout, (depth + 1) as nat,
                    pipeline.steps@, tests@, one);
                says = says.push(one);
                pipelines = pipelines.push(*pipeline);
            }
            clauses.push(tests);
            c += 1;
        }

        proof! {
            assert(clauses_read(had, query, layout, depth, *written, clauses@, says, pipelines));
            assert(some_clauses_read(had, query, layout, depth, *written, clauses@));
        }
        Some(clauses)
    }

    /// The nodes that keep the events of the keys that meet every clause, or with
    /// `marked`, the places of the call and of the `!`, all the others.
    #[verus_spec(
        with Ghost(written): Ghost<Arg>, Ghost(says): Ghost<Seq<Seq<Test>>>,
            Ghost(pipelines): Ghost<Seq<Pipeline>>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            old(self).depth < DEPTH - 1,
            0 < fields@.len() < u32::MAX,
            forall|i: int| 0 <= i < fields@.len() ==> (#[trigger] fields@[i])@.len() > 0,
            marked is Some ==> apart_from_join(way_columns(old(flow).cols.kept().1)),
            clauses_read(old(self).plans(), old(self).query@, old(flow).cols.layout(),
                old(self).depth as nat, written, clauses@, says, pipelines),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            final(flow).cols == old(flow).cols,
            inners(old(self).query@, old(flow).cols.layout(), pipelines, old(self).depth as nat,
                stages_of(old(self).query@, old(flow).cols.layout(), says)),
            final(flow).may() == behind(old(flow).may(), keys_filtered(
                stages_of(old(self).query@, old(flow).cols.layout(), says), texts_of(fields@),
                prefilter, marked is Some)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    pub(super) fn by_clauses(
        &mut self,
        fields: &[String],
        clauses: &[Vec<(Predicate, ByteSpan)>],
        prefilter: bool,
        marked: Option<(ByteSpan, ByteSpan)>,
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        proof_decl! {
            let ghost (query, depth, cols) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost (was, had) = (flow.may(), self.plans());
        }
        proof_decl! {
            let ghost names = texts_of(fields@);
            let ghost shape = flow.shape(query);
            let ghost main = flow.plan.formal();
            let ghost s = if marked is Some { unmarked(shape) } else { shape };
        }
        proof! {
            lemma_by_keys(flow.cols.kept().1, false);
            assert(names.len() == fields@.len());
            assert forall|i: int| 0 <= i < names.len() implies (#[trigger] names[i]).len() > 0 by {
                assert(fields@[i]@.len() > 0);
                assert(names[i] == fields@[i]@);
            }
        }
        // Every clause reads the events as they are before this stage.
        let name = self.name("events");
        let mut input = std::mem::replace(&mut flow.plan, Plan::named(""));
        // The marks of a stage before go before the events get their name, so that the
        // keys of this call are the only rows with one.
        if marked.is_some() {
            input = self.without_mark(input, at);
            proof! {
                let (present, ways) = (flow.cols.kept().0, flow.cols.kept().1);
                let marks = way_columns(ways);
                assert forall|i: int| 0 <= i < marks.len() implies own(#[trigger] marks[i]) by {
                    assert(plain_column(ways[i].0));
                }
                assert(!marks.contains(hit()));
                assert forall|g: Ground, x: Record, y: Record|
                    #![trigger (shape.also)(g, x), (shape.also)(g, y)]
                    (shape.also)(g, x) && (forall|c: Text|
                        c != hit() ==> value_at(y, c) == #[trigger] value_at(x, c)) implies (shape.also)(g, y) by {
                    lemma_still_present(present, x, y);
                }
                lemma_without_mark(input.formal(), main, had, shape, was, marks);
            }
        }
        proof_decl! { let ghost input_formal = input.formal(); }
        proof_decl! { let ghost first = *self; }
        let base = self.s.plan(&name, input, true);
        proof! {
            self.kept@ = first.sure();
            lemma_still_sure(first, *self);
        }
        proof_decl! {
            let ghost j_base = base.formal();
            let ghost now = self.plans();
        }
        proof! {
            assert(now.plans =~= had.plans.push((name@, input_formal)));
            assert(has_all(now, had));
            assert(now.once.last() == name@);
            assert(now.once[now.once.len() - 1] == name@);
            lemma_named_flow(input_formal, j_base, name@, had, now, s, was);
            lemma_base(j_base, name@, now, s, was);
            assert forall|i: int| 0 <= i < clauses@.len() implies #[trigger] read_by(now, query, cols, clauses@[i]@, says[i]) by {
                assert(clause_read(had, query, cols, (depth + 1) as nat, pipelines[i].steps@, clauses@[i]@, says[i]));
                assert forall|k: int| 0 <= k < says[i].len() implies true_there(now, query, cols, (#[trigger] clauses@[i]@[k]).0, says[i][k]) by {
                    lemma_true_more(had, now, query, cols, clauses@[i]@[k].0, says[i][k]);
                }
            }
        }
        proof_decl! { let ghost tests = clause_tests_of(says); }

        // The events that the call passes.
        let first = base.again();
        let mut plan = placed::plan(&self.s, first, at);
        proof_decl! {
            let ghost mut j_plan = j_base;
            let ghost every = every_row();
        }
        proof! {
            assert(tests.take(0) =~= Seq::empty());
            assert(all_met(s, names, tests.take(0)) =~= every);
            assert forall|p: means::Plan| #[trigger] says_plan(j_base, p) implies exists|q: means::Plan| #[trigger] says_plan(j_base, q) by {}
        }
        let mut any: Vec<Predicate> = Vec::new();
        let mut c = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= clauses@.len(),
                clauses@.len() == says.len(),
                tests == clause_tests_of(says),
                every == every_row(),
                query == self.query@,
                now == self.plans(),
                cols == flow.cols.layout(),
                s.query == query,
                s.cols == cols,
                names == texts_of(fields@),
                names.len() == fields@.len(),
                0 < fields@.len() < u32::MAX,
                forall|i: int| 0 <= i < names.len() ==> (#[trigger] names[i]).len() > 0,
                refers(j_base, name@),
                base.formal() == j_base,
                now.once.contains(name@),
                flows(j_base, now, s, was),
                sieves(j_base, j_base, now, every),
                forall|i: int| 0 <= i < clauses@.len() ==> #[trigger] read_by(now, query, cols, clauses@[i]@, says[i]),
                forall|p: means::Plan| #[trigger] says_plan(plan.formal(), p) ==> says_plan(j_plan, p),
                sieves(j_plan, j_base, now, all_met(s, names, tests.take(c as int))),
                reads_base(j_plan, j_base),
                any@.len() == c,
                forall|i: int| 0 <= i < c ==> true_there(now, query, cols, #[trigger] any@[i], tests[i]),
            decreases clauses@.len() - c,
        ))]
        while c < clauses.len() {
            let clause = &clauses[c];
            proof! {
                assert(read_by(now, query, cols, clauses@[c as int]@, says[c as int]));
                assert(tests[c as int] == met_all(says[c as int]));
            }
            proof_decl! { let ghost one = says[c as int]; }
            proof_with! { Ghost(one) }
            let met = self.met_test(clause, &flow.cols, at);
            any.push(met);
            proof_with! { Ghost(j_base), Ghost(s), Ghost(was), Ghost(one) }
            let side = self.side_of(&base, clause, &flow.cols, at);
            proof_decl! {
                let ghost j_side = choose|j_side: formal::Json| #[trigger] side_sieves(j_side, side.formal(), j_base, now,
                    and_test(every, s, met_all(one)));
            }
            proof_with! { Ghost(j_base), Ghost(j_plan), Ghost(j_side), Ghost(s), Ghost(was),
            Ghost(all_met(s, names, tests.take(c as int))), Ghost(and_test(every, s, met_all(one))) }
            let joined = self.kept_by_key(plan, side, fields, &flow.cols, at);
            proof! {
                let more = tests.take(c + 1);
                assert(more.drop_last() =~= tests.take(c as int));
                assert(more.last() == tests[c as int]);
                let mate = and_mate(all_met(s, names, tests.take(c as int)), s, names, and_test(every, s, met_all(one)));
                assert(all_met(s, names, more) =~= mate);
                j_plan = choose|j: formal::Json| #[trigger] grown(j, joined.formal(), j_base, now, mate);
            }
            plan = joined;
            c += 1;
        }
        proof! { assert(tests.take(c as int) =~= tests); }
        proof_decl! { let ghost each = any@; }
        let some = match any.len() {
            1 => any.remove(0),
            _ => placed::any(&self.s, any, at),
        };
        proof! { lemma_some_of(now, query, cols, each, some, tests); }
        if prefilter {
            let condition = some.again();
            proof! { lemma_same_test(now, query, cols, condition, some, any_of(tests)); }
            let node = plan.filter(condition);
            proof_decl! { let ghost b_node = node.formal(); }
            proof! {
                let keeps = all_met(s, names, tests);
                assert forall|p: means::Plan| #[trigger] says_plan(b_node, p) implies (p matches means::Plan::Filter { input, condition: found }
                    && says_plan(j_plan, *input) && crate::made::says(condition.formal(), found)) by {}
                lemma_sieve_filter(b_node, j_plan, j_base, now, s, was, keeps, condition, any_of(tests));
                assert forall|p: means::Plan| #[trigger] says_plan(b_node, p) implies exists|q: means::Plan| #[trigger] says_plan(j_base, q) by {
                    assert(says_plan(j_plan, *p->Filter_input));
                }
                j_plan = b_node;
            }
            plan = placed::plan(&self.s, node, at);
        }
        proof! {
            assert(sieves(j_plan, j_base, now, passed(s, names, tests, prefilter)));
        }

        // The negated call keeps the events whose key no event that passes has.
        if let Some((call_at, written_not)) = marked {
            let first = base.again();
            let left = placed::plan(&self.s, first, at);
            proof_decl! {
                let ghost side_keeps = passed(s, names, tests, prefilter);
                let ghost test = if prefilter { any_of(tests) } else { |q: Asked| true };
            }
            let condition = if prefilter { Some(&some) } else { None };
            proof_with! { Ghost(j_base), Ghost(j_plan), Ghost(s), Ghost(was), Ghost(side_keeps), Ghost(test) }
            let joined = self.dropped_by_key(
                left,
                plan,
                fields,
                condition,
                &flow.cols,
                at,
                (call_at, written_not),
            );
            proof! {
                let keeps = no_mate(s, names, side_keeps, test);
                j_plan = choose|j: formal::Json| #[trigger] grown(j, joined.formal(), j_base, now, keeps);
            }
            plan = joined;
        }
        proof_decl! { let ghost r = plan.formal(); }
        flow.plan = plan;
        let unknown = self.s.unknown("false_positives");
        self.s.bound(
            "selfJoinFilter",
            Limit::any(&unknown, None),
            "selfJoin() and selfJoinFilter() may take a key without a matching event for one that has it",
        );
        proof! {
            assert(self.plans() == now);
            let stages = stages_of(query, cols, says);
            assert(tests.len() == says.len());
            assert forall|i: int| 0 <= i < says.len() implies (#[trigger] tests[i]) == met_all(says[i])
                && stages[i] == piped(passes(s.query, s.cols, says[i])) by {}
            assert(sieves(j_plan, j_base, now, sieved(s, names, tests, prefilter, marked is Some)));
            lemma_filtered_by_keys(r, j_plan, j_base, now, s, was, stages, names, says, tests, prefilter, marked is Some);
            let stage = keys_filtered(stages, names, prefilter, marked is Some);
            flow.said@ = behind(was, stage);
            lemma_behind_closed(was, stage);
            if marked is Some {
                lemma_with_marks(r, now, shape, flow.said@);
            }
            assert forall|i: int| 0 <= i < pipelines.len() implies inner(query, cols, pipelines[i], depth, #[trigger] stages[i]) by {
                assert(clause_read(had, query, cols, (depth + 1) as nat, pipelines[i].steps@, clauses@[i]@, says[i]));
                lemma_inner(query, cols, pipelines[i], depth, says[i]);
            }
            assert(inners(query, cols, pipelines, depth, stages));
            assert(flow.may() == behind(was, stage));
        }
    }

    /// The test of each step of a clause that is a pipeline of filters, and its place;
    /// `None` for any other.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            r matches Some(tests) ==> read_as(old(self).plans(), old(self).query@, cols.layout(),
                old(self).depth as nat, pipeline.steps@, tests@),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn clause_tests(
        &mut self,
        pipeline: &Pipeline,
        cols: &Columns,
    ) -> Option<Vec<(Predicate, ByteSpan)>> {
        proof_decl! {
            let ghost (plans, query, depth) = (self.plans(), self.query@, self.depth as nat);
            let ghost layout = cols.layout();
            let ghost mut says: Seq<Test> = Seq::empty();
        }
        let steps = pipeline.steps.as_slice();
        let mut tests: Vec<(Predicate, ByteSpan)> = Vec::new();
        let mut i = 0;
        proof! {
            assert(steps@.take(0) =~= Seq::empty());
            assert(passes(query, layout, says) =~= Seq::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= steps@.len(),
                steps@ == pipeline.steps@,
                crate::cql::steps::pending_holds(),
                self.plans() == plans,
                plans == old(self).plans(),
                self.query == old(self).query,
                self.query@ == query,
                self.depth == old(self).depth,
                self.depth as nat == depth,
                depth < DEPTH,
                layout == cols.layout(),
                says.len() == i,
                tests@.len() == i,
                forall|k: int| 0 <= k < i ==> true_there(plans, query, layout, (#[trigger] tests@[k]).0, says[k]),
                reads_chain(step_means(query, depth), layout, steps@.take(i as int), passes(query, layout, says), layout),
            decreases steps@.len() - i,
        ))]
        while i < steps.len() {
            let step = &steps[i];
            let test = self.usual_filter(step, cols)?;
            let at = match &step.is {
                opentide_cql::reading::Stage::Filter(filter) => filter.at,
                _ => step.at,
            };
            proof_decl! {
                let ghost one = choose|one: Test| #[trigger] filter_read(plans, query, layout, depth, *step, test, one);
                let ghost some = tests@;
            }
            tests.push((test, at));
            proof! {
                lemma_reads_push(query, layout, depth, steps@, says, one, i as int);
                says = says.push(one);
                assert forall|k: int| 0 <= k < i + 1 implies true_there(plans, query, layout, (#[trigger] tests@[k]).0, says[k]) by {
                    if k < i {
                        assert(tests@[k] == some[k]);
                    }
                }
            }
            i += 1;
        }
        proof! {
            assert(steps@.take(i as int) =~= pipeline.steps@);
            assert(clause_read(plans, query, layout, depth, pipeline.steps@, tests@, says));
            assert(read_as(old(self).plans(), old(self).query@, cols.layout(), old(self).depth as nat,
                pipeline.steps@, tests@));
        }
        Some(tests)
    }

    /// One test that holds where each test of a clause does.
    #[verus_spec(r =>
        with Ghost(says): Ghost<Seq<Test>>
        requires
            read_by(self.plans(), self.query@, cols.layout(), tests@, says),
        ensures
            true_there(self.plans(), self.query@, cols.layout(), r, met_all(says)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the columns are what the proof speaks of")
    )]
    fn met_test(&self, tests: &[(Predicate, ByteSpan)], cols: &Columns, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost (plans, query, layout) = (self.plans(), self.query@, cols.layout()); }
        let mut all: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= tests@.len(),
                all@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] all@[k]).formal() == tests@[k].0.formal(),
            decreases tests@.len() - i,
        ))]
        while i < tests.len() {
            proof_decl! { let ghost some = all@; }
            let copy = tests[i].0.again();
            all.push(copy);
            proof! {
                assert forall|k: int| 0 <= k < i + 1 implies (#[trigger] all@[k]).formal() == tests@[k].0.formal() by {
                    if k < i {
                        assert(all@[k] == some[k]);
                    }
                }
            }
            i += 1;
        }
        proof! {
            assert forall|k: int| 0 <= k < all@.len() implies true_there(plans, query, layout, #[trigger] all@[k], says[k]) by {
                assert(true_there(plans, query, layout, tests@[k].0, says[k]));
                lemma_same_test(plans, query, layout, all@[k], tests@[k].0, says[k]);
            }
        }
        if all.len() == 1 {
            let one = all.remove(0);
            proof! {
                assert(met_all(says) =~= says[0]) by {
                    assert forall|q: Asked| #[trigger] met_all(says)(q) == says[0](q) by {
                        if says[0](q) {
                            assert forall|k: int| 0 <= k < says.len() implies (#[trigger] says[k])(q) by {}
                        }
                    }
                }
            }
            return one;
        }
        proof_decl! { let ghost given = all@; }
        let r = placed::all(&self.s, all, at);
        proof! {
            assert forall|w: World, here: Scope|
                has_plans(w, plans) && #[trigger] sound(ground(w), query, layout, here.row)
                implies #[trigger] true_when(w, r, here, met_all(says)(asked(ground(w), query, layout, here.row))) by {
                let q = asked(ground(w), query, layout, here.row);
                let hold = Seq::new(given.len(), |k: int| says[k](q));
                assert forall|k: int| 0 <= k < given.len() implies true_when(w, #[trigger] given[k], here, hold[k]) by {
                    assert(true_there(plans, query, layout, given[k], says[k]));
                }
                assert(each_when(w, given, here, hold));
                assert((forall|k: int| 0 <= k < hold.len() ==> hold[k]) == met_all(says)(q)) by {
                    if met_all(says)(q) {
                        assert forall|k: int| 0 <= k < hold.len() implies hold[k] by {
                            assert(says[k](q));
                        }
                    }
                    if forall|k: int| 0 <= k < hold.len() ==> hold[k] {
                        assert forall|k: int| 0 <= k < says.len() implies (#[trigger] says[k])(q) by {
                            assert(hold[k]);
                        }
                    }
                }
            }
        }
        r
    }

    /// The events that a clause meets: its filters over the events that have the name.
    #[verus_spec(r =>
        with Ghost(j_base): Ghost<formal::Json>, Ghost(s): Ghost<Shape>, Ghost(may): Ghost<May>,
            Ghost(says): Ghost<Seq<Test>>
        requires
            s.query == self.query@,
            s.cols == cols.layout(),
            base.formal() == j_base,
            flows(j_base, self.plans(), s, may),
            sieves(j_base, j_base, self.plans(), every_row()),
            read_by(self.plans(), self.query@, cols.layout(), tests@, says),
        ensures
            exists|j_side: formal::Json| #[trigger] side_sieves(j_side, r.formal(), j_base, self.plans(),
                and_test(every_row(), s, met_all(says))),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn side_of(
        &self,
        base: &Plan,
        tests: &[(Predicate, ByteSpan)],
        cols: &Columns,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost (plans, query, layout) = (self.plans(), self.query@, cols.layout());
            let ghost every = every_row();
        }
        let first = base.again();
        let mut side = placed::plan(&self.s, first, at);
        proof_decl! { let ghost mut j_side = j_base; }
        if tests.len() > STEPS {
            proof_with! { Ghost(says) }
            let test = self.met_test(tests, cols, at);
            proof_decl! { let ghost met = test; }
            let node = side.filter(test);
            proof_decl! { let ghost b_node = node.formal(); }
            proof! {
                lemma_sieve_filter(b_node, j_base, j_base, plans, s, may, every, met, met_all(says));
                j_side = b_node;
            }
            side = placed::plan(&self.s, node, at);
        } else {
            let mut i = 0;
            proof! {
                assert(says.take(0) =~= Seq::empty());
                lemma_none_met(s, says.take(0));
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= tests@.len(),
                    plans == self.plans(),
                    every == every_row(),
                    s.query == query,
                    s.cols == layout,
                    flows(j_base, plans, s, may),
                    read_by(plans, query, layout, tests@, says),
                    forall|p: means::Plan| #[trigger] says_plan(side.formal(), p) ==> says_plan(j_side, p),
                    sieves(j_side, j_base, plans, and_test(every, s, met_all(says.take(i as int)))),
                decreases tests@.len() - i,
            ))]
            while i < tests.len() {
                let test = tests[i].0.again();
                let step = tests[i].1;
                proof! {
                    assert(true_there(plans, query, layout, tests@[i as int].0, says[i as int]));
                    lemma_same_test(plans, query, layout, test, tests@[i as int].0, says[i as int]);
                }
                proof_decl! { let ghost one = test; }
                let node = side.filter(test);
                proof_decl! { let ghost b_node = node.formal(); }
                proof! {
                    let keeps = and_test(every, s, met_all(says.take(i as int)));
                    lemma_sieve_filter(b_node, j_side, j_base, plans, s, may, keeps, one, says[i as int]);
                    lemma_one_more(s, says, i as int);
                    j_side = b_node;
                }
                side = placed::plan(&self.s, node, step);
                i += 1;
            }
            proof! { assert(says.take(i as int) =~= says); }
        }
        proof! {
            assert(side_sieves(j_side, side.formal(), j_base, plans, and_test(every, s, met_all(says))));
        }
        side
    }

    /// The texts of the fields of each row of a side, and nothing else.
    #[verus_spec(r =>
        with Ghost(s): Ghost<Shape>, Ghost(j_side): Ghost<formal::Json>
        requires
            s.query == self.query@,
            s.cols == cols.layout(),
            0 < fields@.len() < u32::MAX,
            forall|p: means::Plan| #[trigger] says_plan(side.formal(), p) ==> says_plan(j_side, p),
        ensures
            exists|of: Seq<(String, Term)>| #[trigger] keys_of(r.formal(), j_side, self.plans(), s,
                texts_of(fields@), of, hit),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn keys_only(
        &self,
        side: Plan,
        fields: &[String],
        cols: &Columns,
        hit: bool,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost (plans, from) = (self.plans(), side.formal());
            let ghost a = joining(texts_of(fields@), hit);
        }
        let none: Vec<String> = Vec::new();
        proof! { assert(texts_of(none@) =~= a.inc); }
        proof_with! { Ghost(s), Ghost(a) }
        let set = self.set_on_right(cols, fields, &none, hit, at);
        proof_decl! { let ghost (of, kept) = (set@, none@); }
        let texts = side.project(set, none);
        proof_decl! { let ghost b_node = texts.formal(); }
        let r = placed::plan(&self.s, texts, at);
        proof! {
            assert(keys_of(r.formal(), j_side, plans, s, texts_of(fields@), of, hit)) by {
                assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies keys_plan(p, j_side, plans, s, texts_of(fields@), of, hit) by {
                    assert(says_plan(b_node, p));
                    lemma_projects(b_node, from, of, kept, p);
                    assert(kept.map_values(|n: String| n@) =~= Seq::<Text>::empty());
                }
            }
        }
        r
    }

    /// One row of each key of the keys of a side.
    #[verus_spec(r =>
        requires
            per@.len() > 0,
            forall|i: int, x: means::Term| 0 <= i < per@.len() && #[trigger] says_term(per@[i].formal(), x)
                ==> x == means::Term::Field(keyed(i), None),
        ensures
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> (p matches means::Plan::Keep {
                input, n, per: by, order, ties, past,
            } && {
                &&& says_plan(rows.formal(), *input)
                &&& n == means::Choice::Set(1nat)
                &&& by.terms == Seq::new(per@.len(), |i: int| means::Term::Field(keyed(i), None))
                &&& by.missing == Some(means::Choice::Set(Missing::Drop))
                &&& by.list == means::Choice::Set(ListKey::Whole)
                &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
                &&& ties == means::Choice::Set(KeepTies::Pick)
                &&& past == means::Choice::Set(PastKeep::Cut)
            }),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn first_of_each(&self, rows: Plan, per: Vec<Term>, at: ByteSpan) -> Plan {
        proof_decl! { let ghost (from, terms) = (rows.formal(), per@); }
        let order = Order(Vec::new());
        proof_decl! { let ghost no_keys = order; }
        let max = Limit::stated(1);
        proof_decl! { let ghost of_max = max.formal(); }
        let keys = Keys::by(per, MissingKey::Drop);
        proof! {
            assert(keys.of() =~= terms);
            assert(keys.options() =~= seq![("missing_key"@, MissingKey::Drop.formal())]);
        }
        let one = rows.keep(max, keys, order);
        proof_decl! { let ghost b_one = one.formal(); }
        proof! {
            assert(seq![("input"@, from), ("n"@, of_max), ("per"@, each(terms))]
                + seq![("missing_key"@, MissingKey::Drop.formal())] + seq![("order"@, no_keys.formal())] =~= seq![
                ("input"@, from),
                ("n"@, of_max),
                ("per"@, each(terms)),
                ("missing_key"@, MissingKey::Drop.formal()),
                ("order"@, no_keys.formal()),
            ]);
        }
        let one = placed::plan(&self.s, one, at);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(one.formal(), p) implies (p matches means::Plan::Keep {
                input, n, per: by, order, ties, past,
            } && {
                &&& says_plan(from, *input)
                &&& n == means::Choice::Set(1nat)
                &&& by.terms == Seq::new(terms.len(), |i: int| means::Term::Field(keyed(i), None))
                &&& by.missing == Some(means::Choice::Set(Missing::Drop))
                &&& by.list == means::Choice::Set(ListKey::Whole)
                &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
                &&& ties == means::Choice::Set(KeepTies::Pick)
                &&& past == means::Choice::Set(PastKeep::Cut)
            }) by {
                assert(says_plan(b_one, p));
                lemma_each_node(b_one, from, 1u32, of_max, terms, no_keys, p);
                assert(p->Keep_per.terms =~= Seq::new(terms.len(), |i: int| means::Term::Field(keyed(i), None))) by {
                    assert forall|i: int| 0 <= i < terms.len() implies #[trigger] p->Keep_per.terms[i]
                        == means::Term::Field(keyed(i), None) by {
                        assert(says_term(terms[i].formal(), p->Keep_per.terms[i]));
                    }
                }
            }
        }
        one
    }

    /// The rows that have a key in common with a row of a side.
    #[verus_spec(r =>
        with Ghost(j_base): Ghost<formal::Json>, Ghost(j_plan): Ghost<formal::Json>,
            Ghost(j_side): Ghost<formal::Json>, Ghost(s): Ghost<Shape>, Ghost(may): Ghost<May>,
            Ghost(keeps): Ghost<Keeps>, Ghost(side_keeps): Ghost<Keeps>
        requires
            s.query == self.query@,
            s.cols == cols.layout(),
            0 < fields@.len() < u32::MAX,
            forall|i: int| 0 <= i < fields@.len() ==> (#[trigger] texts_of(fields@)[i]).len() > 0,
            flows(j_base, self.plans(), s, may),
            forall|p: means::Plan| #[trigger] says_plan(plan.formal(), p) ==> says_plan(j_plan, p),
            sieves(j_plan, j_base, self.plans(), keeps),
            reads_base(j_plan, j_base),
            side_sieves(j_side, side.formal(), j_base, self.plans(), side_keeps),
        ensures
            exists|j: formal::Json| #[trigger] grown(j, r.formal(), j_base, self.plans(),
                and_mate(keeps, s, texts_of(fields@), side_keeps)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn kept_by_key(
        &self,
        plan: Plan,
        side: Plan,
        fields: &[String],
        cols: &Columns,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost (plans, from, names) = (self.plans(), plan.formal(), texts_of(fields@));
        }
        let (on, _per) = self.keys_paired(cols, fields, at);
        proof_decl! { let ghost said = on@; }
        proof_with! { Ghost(s), Ghost(j_side) }
        let right = self.keys_only(side, fields, cols, false, at);
        proof_decl! {
            let ghost with = right.formal();
            let ghost of = choose|of: Seq<(String, Term)>| #[trigger] keys_of(with, j_side, plans, s, names, of, false);
        }
        let keys = Keys::by(on, MissingKey::Drop);
        proof_decl! { let ghost given = keys; }
        let node = Plan::join(JoinKind::Semi, plan, right, keys);
        proof_decl! { let ghost b_node = node.formal(); }
        let r = placed::plan(&self.s, node, at);
        proof! {
            let terms = Seq::new(said.len(), |i: int| said[i].0);
            assert(given.of() =~= said);
            assert(given.options() =~= seq![("missing_key"@, MissingKey::Drop.formal())]);
            assert(seq![
                ("kind"@, JoinKind::Semi.formal()),
                ("left"@, from),
                ("right"@, with),
                ("on"@, each_equal(said)),
            ] + seq![("missing_key"@, MissingKey::Drop.formal())] =~= seq![
                ("kind"@, JoinKind::Semi.formal()),
                ("left"@, from),
                ("right"@, with),
                ("on"@, each_equal(said)),
                ("missing_key"@, MissingKey::Drop.formal()),
            ]);
            assert forall|p: means::Plan| #[trigger] says_plan(b_node, p) implies mate_plan(p, j_plan, j_side, plans, s, names, of, terms, None)
                && exists|q: means::Plan| #[trigger] says_plan(j_base, q) by {
                lemma_mate_node(b_node, JoinKind::Semi, from, with, said, MissingKey::Drop, p);
                let pairs = p->Join_on;
                let other = *p->Join_right;
                assert(keys_of(with, j_side, plans, s, names, of, false));
                assert(keys_plan(other, j_side, plans, s, names, of, false));
                assert(says_plan(j_plan, *p->Join_left));
                assert forall|i: int| 0 <= i < pairs.len() implies says_term(terms[i].formal(), (#[trigger] pairs[i]).0)
                    && pairs[i].1 == means::Term::Field(keyed(i), None) && worth_there(plans, s.query, s.cols, terms[i], key_if(names[i], None)) by {
                    assert(terms[i] == said[i].0);
                    assert(says_term(said[i].1.formal(), pairs[i].1));
                    assert(names[i] == fields@[i]@);
                    assert(key_if(names[i], None) =~= key_says(names[i]));
                }
            }
            lemma_sieve_mate(b_node, j_plan, j_side, j_base, plans, s, may, keeps, side_keeps, names, of, terms);
            assert(grown(b_node, r.formal(), j_base, plans, and_mate(keeps, s, names, side_keeps)));
        }
        r
    }

    /// The rows whose key no row of a side has: a left join with one marked row of each of
    /// its keys, and the filter of the rows without the mark. With a condition, a row that
    /// it does not hold of has no key, and stays.
    #[expect(clippy::too_many_arguments, reason = "the parts of one node")]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    #[verus_spec(r =>
        with Ghost(j_base): Ghost<formal::Json>, Ghost(j_side): Ghost<formal::Json>,
            Ghost(s): Ghost<Shape>, Ghost(may): Ghost<May>, Ghost(side_keeps): Ghost<Keeps>,
            Ghost(test): Ghost<Test>
        requires
            s.query == self.query@,
            s.cols == cols.layout(),
            0 < fields@.len() < u32::MAX,
            forall|i: int| 0 <= i < fields@.len() ==> (#[trigger] texts_of(fields@)[i]).len() > 0,
            flows(j_base, self.plans(), s, may),
            sieves(j_base, j_base, self.plans(), every_row()),
            forall|p: means::Plan| #[trigger] says_plan(left.formal(), p) ==> says_plan(j_base, p),
            side_sieves(j_side, side.formal(), j_base, self.plans(), side_keeps),
            forall|g: Ground, row: Record| #[trigger] (s.also)(g, row) ==> value_at(row, hit()) is Missing,
            condition matches Some(c) ==> true_there(self.plans(), self.query@, cols.layout(), *c, test),
            condition is None ==> forall|q: Asked| #[trigger] test(q),
        ensures
            exists|j: formal::Json| #[trigger] grown(j, r.formal(), j_base, self.plans(),
                no_mate(s, texts_of(fields@), side_keeps, test)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn dropped_by_key(
        &self,
        left: Plan,
        side: Plan,
        fields: &[String],
        condition: Option<&Predicate>,
        cols: &Columns,
        at: ByteSpan,
        written: (ByteSpan, ByteSpan),
    ) -> Plan {
        proof_decl! {
            let ghost (plans, query, layout) = (self.plans(), self.query@, cols.layout());
            let ghost (from, names) = (left.formal(), texts_of(fields@));
        }
        let (plain, per) = self.keys_paired(cols, fields, at);
        proof_decl! { let ghost per_said = per@; }
        let mut on: Vec<(Term, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= plain@.len() == fields@.len(),
                on@.len() == i,
                plans == self.plans(),
                query == self.query@,
                layout == cols.layout(),
                names == texts_of(fields@),
                names.len() == fields@.len(),
                condition matches Some(c) ==> true_there(plans, query, layout, *c, test),
                condition is None ==> forall|q: Asked| #[trigger] test(q),
                forall|k: int| 0 <= k < plain@.len() ==> worth_there(plans, query, layout,
                    (#[trigger] plain@[k]).0, key_says(names[k])),
                forall|k: int, x: means::Term| 0 <= k < plain@.len() && #[trigger] says_term(plain@[k].1.formal(), x)
                    ==> x == means::Term::Field(keyed(k), None),
                forall|k: int| 0 <= k < i ==> worth_there(plans, query, layout,
                    (#[trigger] on@[k]).0, key_if(names[k], Some(test))),
                forall|k: int, x: means::Term| 0 <= k < i && #[trigger] says_term(on@[k].1.formal(), x)
                    ==> x == means::Term::Field(keyed(k), None),
            decreases plain@.len() - i,
        ))]
        while i < plain.len() {
            let read = plain[i].0.again();
            let column = plain[i].1.again();
            proof_decl! {
                let ghost first = plain@[i as int].0;
                let ghost some = on@;
            }
            proof! {
                assert(worth_there(plans, query, layout, first, key_says(names[i as int])));
                lemma_same_worth(plans, query, layout, read, first, key_says(names[i as int]));
            }
            let key = match condition {
                Some(c) => {
                    let when = c.again();
                    proof! { lemma_same_test(plans, query, layout, when, *c, test); }
                    proof_decl! { let ghost (guard, then) = (when, read); }
                    let made = only_where(when, read);
                    proof_decl! { let ghost chosen = made; }
                    let key = placed::term(&self.s, made, at);
                    proof! {
                        lemma_chosen(plans, query, layout, guard, then, chosen, key, test, names[i as int]);
                    }
                    key
                }
                None => {
                    proof! {
                        assert(key_if(names[i as int], Some(test)) =~= key_says(names[i as int]));
                    }
                    read
                }
            };
            on.push((key, column));
            proof! {
                assert forall|k: int| 0 <= k < i + 1 implies worth_there(plans, query, layout, (#[trigger] on@[k]).0, key_if(names[k], Some(test))) by {
                    if k < i {
                        assert(on@[k] == some[k]);
                    }
                }
                assert forall|k: int, x: means::Term| 0 <= k < i + 1 && #[trigger] says_term(on@[k].1.formal(), x)
                    implies x == means::Term::Field(keyed(k), None) by {
                    if k < i {
                        assert(on@[k] == some[k]);
                    } else {
                        assert(says_term(plain@[k].1.formal(), x));
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost said = on@; }
        proof_with! { Ghost(s), Ghost(j_side) }
        let right = self.keys_only(side, fields, cols, true, at);
        proof_decl! {
            let ghost with = right.formal();
            let ghost of = choose|of: Seq<(String, Term)>| #[trigger] keys_of(with, j_side, plans, s, names, of, true);
        }
        // One row of each key, so that an event has one row, and the mark where a key is
        // its own.
        let right = self.first_of_each(right, per, at);
        proof_decl! { let ghost one_of = right.formal(); }
        let pairs = self.pairs_of_sides(left, right, on, true, false, at);
        proof_decl! { let ghost j_pairs = pairs.formal(); }
        // At the place of the `!` that the call wrote.
        let not = self.no_hit(written.0, written.1);
        proof_decl! { let ghost unmet = not; }
        let node = pairs.filter(not);
        proof_decl! { let ghost b_node = node.formal(); }
        let r = placed::plan(&self.s, node, at);
        proof! {
            let terms = Seq::new(said.len(), |i: int| said[i].0);
            assert forall|p: means::Plan| #[trigger] says_plan(b_node, p) implies unmet_plan(p, j_base, j_side, plans, s, names, of, terms, test, unmet)
                && exists|q: means::Plan| #[trigger] says_plan(j_base, q) by {
                let join = *p->Filter_input;
                assert(says_plan(j_pairs, join));
                let pairs = join->Join_on;
                let other = *join->Join_right;
                assert(says_plan(one_of, other));
                let rows = *other->Keep_input;
                assert(says_plan(with, rows));
                assert(keys_of(with, j_side, plans, s, names, of, true));
                assert(keys_plan(rows, j_side, plans, s, names, of, true));
                assert(per_said.len() == names.len());
                assert(says_plan(from, *join->Join_left));
                assert(says_plan(j_base, *join->Join_left));
                assert forall|i: int| 0 <= i < pairs.len() implies says_term(terms[i].formal(), (#[trigger] pairs[i]).0)
                    && pairs[i].1 == means::Term::Field(keyed(i), None) && worth_there(plans, s.query, s.cols, terms[i], key_if(names[i], Some(test))) by {
                    assert(terms[i] == said[i].0);
                    assert(says_term(said[i].1.formal(), pairs[i].1));
                }
            }
            lemma_sieve_no_mate(b_node, j_side, j_base, plans, s, may, side_keeps, names, of, terms, test, unmet);
            assert(grown(b_node, r.formal(), j_base, plans, no_mate(s, names, side_keeps, test)));
        }
        r
    }
}

verus! {

/// Whether some tests are what some stages of a pipeline say.
pub(super) open spec fn read_as(
    names: Names,
    query: Text,
    cols: Layout,
    depth: nat,
    steps: Seq<opentide_cql::reading::Step>,
    tests: Seq<(Predicate, ByteSpan)>,
) -> bool {
    exists|says: Seq<Test>| #[trigger] clause_read(names, query, cols, depth, steps, tests, says)
}

/// Whether each test of a clause is true where its condition holds.
pub(super) open spec fn read_by(
    names: Names,
    query: Text,
    cols: Layout,
    tests: Seq<(Predicate, ByteSpan)>,
    says: Seq<Test>,
) -> bool {
    &&& says.len() == tests.len()
    &&& forall|i: int|
        0 <= i < says.len() ==> true_there(names, query, cols, (#[trigger] tests[i]).0, says[i])
}

/// Whether a plan is read as one that keeps these rows of the events that have the name.
pub(super) open spec fn side_sieves(
    j_side: formal::Json,
    r: formal::Json,
    j_base: formal::Json,
    names: Names,
    keeps: Keeps,
) -> bool {
    &&& sieves(j_side, j_base, names, keeps)
    &&& forall|p: means::Plan| #[trigger] says_plan(r, p) ==> says_plan(j_side, p)
}

/// The same of a plan that joins have been put on.
pub(super) open spec fn grown(
    j: formal::Json,
    r: formal::Json,
    j_base: formal::Json,
    names: Names,
    keeps: Keeps,
) -> bool {
    &&& side_sieves(j, r, j_base, names, keeps)
    &&& reads_base(j, j_base)
}

/// Whether a plan is read as one of the keys of a side.
pub(super) open spec fn keys_of(
    r: formal::Json,
    j_side: formal::Json,
    names: Names,
    s: Shape,
    fields: Seq<Text>,
    of: Seq<(String, Term)>,
    hit: bool,
) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(r, p) ==> keys_plan(p, j_side, names, s, fields, of, hit)
}

/// A flow whose rows have no mark is a flow of rows of which nothing says so.
proof fn lemma_with_marks(j: formal::Json, names: Names, s: Shape, may: May)
    requires
        flows(j, names, unmarked(s), may),
    ensures
        flows(j, names, s, may),
{
    let t = unmarked(s);
    assert forall|g: Ground, rows: Table| #[trigger] sits(g, t, may, rows) implies sits(
        g,
        s,
        may,
        rows,
    ) by {
        assert forall|i: int| 0 <= i < rows.len() implies fit(g, s, (#[trigger] rows[i]).row) by {
            assert(fit(g, t, rows[i].row));
        }
        assert(events(g, s, rows) =~= events(g, t, rows));
        let was = choose|order: Seq<int>| #[trigger] in_turn(g, t.by, rows, order);
        assert(in_turn(g, s.by, rows, was));
    }
    reveal(table_of);
}

/// The test of one clause, and what [`placed::any`] gives of several, hold where some
/// clause is met.
#[verifier::spinoff_prover]
proof fn lemma_some_of(
    names: Names,
    query: Text,
    cols: Layout,
    each: Seq<Predicate>,
    some: Predicate,
    tests: Seq<Test>,
)
    requires
        each.len() == tests.len() > 0,
        forall|i: int|
            0 <= i < each.len() ==> true_there(names, query, cols, #[trigger] each[i], tests[i]),
        each.len() == 1 ==> some == each[0],
        each.len() != 1 ==> forall|w: World, here: Scope, hold: Seq<bool>| #[trigger]
            each_when(w, each, here, hold) ==> true_when(
                w,
                some,
                here,
                exists|i: int| 0 <= i < hold.len() && hold[i],
            ),
    ensures
        true_there(names, query, cols, some, any_of(tests)),
{
    if each.len() == 1 {
        assert(any_of(tests) =~= tests[0]) by {
            assert forall|q: Asked| #[trigger] any_of(tests)(q) == tests[0](q) by {
                if tests[0](q) {
                    assert(0 < tests.len() && tests[0](q));
                }
            }
        }
        assert(true_there(names, query, cols, each[0], tests[0]));
    } else {
        assert forall|w: World, here: Scope|
            has_plans(w, names) && #[trigger] sound(
                ground(w),
                query,
                cols,
                here.row,
            ) implies #[trigger] true_when(
            w,
            some,
            here,
            any_of(tests)(asked(ground(w), query, cols, here.row)),
        ) by {
            let q = asked(ground(w), query, cols, here.row);
            let hold = Seq::new(each.len(), |k: int| tests[k](q));
            assert forall|k: int| 0 <= k < each.len() implies true_when(
                w,
                #[trigger] each[k],
                here,
                hold[k],
            ) by {
                assert(true_there(names, query, cols, each[k], tests[k]));
            }
            assert(each_when(w, each, here, hold));
            assert((exists|k: int| 0 <= k < hold.len() && hold[k]) == any_of(tests)(q)) by {
                if any_of(tests)(q) {
                    let k = choose|k: int| 0 <= k < tests.len() && (#[trigger] tests[k])(q);
                    assert(hold[k]);
                }
                if exists|k: int| 0 <= k < hold.len() && hold[k] {
                    let k = choose|k: int| 0 <= k < hold.len() && hold[k];
                    assert(tests[k](q));
                }
            }
        }
    }
}

/// The name of the call is one of those that `!` may be written before.
proof fn lemma_filter_name(name: Text)
    requires
        name == "selfJoinFilter"@,
    ensures
        negates_join(name),
{
}

/// A term's copy has the value that the term has.
proof fn lemma_same_worth(
    names: Names,
    query: Text,
    cols: Layout,
    r: Term,
    of: Term,
    says: flow::Says,
)
    requires
        worth_there(names, query, cols, of, says),
        r.formal() == of.formal(),
    ensures
        worth_there(names, query, cols, r, says),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(w, r, here, says(asked(ground(w), query, cols, here.row))) by {
        assert(worth(w, of, here, says(asked(ground(w), query, cols, here.row))));
    }
}

/// A key where a condition holds, and nothing elsewhere.
proof fn lemma_chosen(
    names: Names,
    query: Text,
    cols: Layout,
    when: Predicate,
    then: Term,
    made: Term,
    r: Term,
    test: Test,
    field_: Text,
)
    requires
        true_there(names, query, cols, when, test),
        worth_there(names, query, cols, then, key_says(field_)),
        forall|w: World, at: Scope, holds: bool, v: Value| #[trigger]
            crate::worked::one_case(w, when, then, at, holds, v) ==> worth(
                w,
                made,
                at,
                if holds {
                    v
                } else {
                    Value::Missing
                },
            ),
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> says_term(made.formal(), x),
    ensures
        worth_there(names, query, cols, r, key_if(field_, Some(test))),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(
        w,
        r,
        here,
        key_if(field_, Some(test))(asked(ground(w), query, cols, here.row)),
    ) by {
        let q = asked(ground(w), query, cols, here.row);
        assert(true_when(w, when, here, test(q)));
        assert(worth(w, then, here, key_says(field_)(q)));
        assert(crate::worked::one_case(w, when, then, here, test(q), key_says(field_)(q)));
        assert(worth(
            w,
            made,
            here,
            if test(q) {
                key_says(field_)(q)
            } else {
                Value::Missing
            },
        ));
        assert forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) implies crate::told::gives(
            w,
            x,
            here,
            key_if(field_, Some(test))(q),
        ) by {
            assert(says_term(made.formal(), x));
        }
    }
}

/// No condition is met by every row.
proof fn lemma_none_met(s: Shape, says: Seq<Test>)
    requires
        says.len() == 0,
    ensures
        and_test(every_row(), s, met_all(says)) == every_row(),
{
    assert(and_test(every_row(), s, met_all(says)) =~= every_row()) by {
        assert forall|g: Ground, all: Table, row: Record| #[trigger]
            and_test(every_row(), s, met_all(says))(g, all, row) by {
            reveal(says_of);
        }
    }
}

/// One filter more keeps the rows that meet one condition more.
proof fn lemma_one_more(s: Shape, says: Seq<Test>, i: int)
    requires
        0 <= i < says.len(),
    ensures
        and_test(and_test(every_row(), s, met_all(says.take(i))), s, says[i]) == and_test(
            every_row(),
            s,
            met_all(says.take(i + 1)),
        ),
{
    let less = says.take(i);
    let more = says.take(i + 1);
    assert forall|q: Asked| #[trigger] met_all(more)(q) == (met_all(less)(q) && says[i](q)) by {
        if met_all(more)(q) {
            assert forall|k: int| 0 <= k < less.len() implies (#[trigger] less[k])(q) by {
                assert(less[k] == more[k]);
            }
            assert(more[i] == says[i]);
        }
        if met_all(less)(q) && says[i](q) {
            assert forall|k: int| 0 <= k < more.len() implies (#[trigger] more[k])(q) by {
                if k < i {
                    assert(less[k] == more[k]);
                }
            }
        }
    }
    let a = and_test(and_test(every_row(), s, met_all(less)), s, says[i]);
    let b = and_test(every_row(), s, met_all(more));
    assert(a =~= b) by {
        assert forall|g: Ground, all: Table, row: Record| #[trigger]
            a(g, all, row) == b(g, all, row) by {
            reveal(says_of);
        }
    }
}

/// A pipeline of filters means one of the stages that its tests say.
pub(super) proof fn lemma_inner(
    query: Text,
    cols: Layout,
    pipeline: opentide_cql::reading::Pipeline,
    depth: nat,
    says: Seq<Test>,
)
    requires
        depth < DEPTH,
        reads_chain(
            step_means(query, (depth + 1) as nat),
            cols,
            pipeline.steps@,
            passes(query, cols, says),
            cols,
        ),
    ensures
        inner(query, cols, pipeline, depth, piped(passes(query, cols, says))),
{
    let stages = passes(query, cols, says);
    assert(crate::cql::stages::read::branches::chain_tried(stages, cols));
    reveal_with_fuel(inner, 2);
}

/// The arguments of a call that is lowered are those its meaning reads.
proof fn lemma_says_filtered(
    query: Text,
    cols: Layout,
    call: Call,
    depth: nat,
    negated: bool,
    fields: Seq<Text>,
    prefilter: bool,
    pipelines: Seq<opentide_cql::reading::Pipeline>,
    stages: Seq<Stage>,
)
    requires
        call.name@ == "selfJoinFilter"@,
        !call.stray,
        crate::cql::stages::read::columns::once_each(args_of(call)),
        crate::cql::stages::read::columns::of_parameters(
            args_of(call),
            seq!["field"@, "where"@, "prefilter"@],
        ),
        crate::cql::stages::read::columns::names_given(args_of(call), "field"@) == Some(fields),
        crate::cql::stages::read::columns::switch(args_of(call), "prefilter"@, false) == Some(
            prefilter,
        ),
        fields.len() > 0,
        pipelines.len() > 0,
        items_given(args_of(call), "where"@).len() == pipelines.len(),
        forall|i: int|
            0 <= i < pipelines.len() ==> braced(items_given(args_of(call), "where"@)[i]) == Some(
                #[trigger] pipelines[i],
            ),
        inners(query, cols, pipelines, depth, stages),
    ensures
        join_means(query, cols, call, depth, keys_filtered(stages, fields, prefilter, false), cols)
            || negated,
        join_not_means(
            query,
            cols,
            call,
            depth,
            keys_filtered(stages, fields, prefilter, true),
            cols,
        ) || !negated,
{
    let args = args_of(call);
    let items = items_given(args, "where"@);
    assert forall|i: int| 0 <= i < items.len() implies braced(#[trigger] items[i]) is Some by {
        assert(braced(items[i]) == Some(pipelines[i]));
    }
    assert(Seq::new(items.len(), |i: int| braced(items[i])->0) =~= pipelines);
    assert(braced_given(args, "where"@) == Some(pipelines));
    assert(crate::cql::stages::read::columns::names_given(args, "field"@) == Some(fields));
    let stage = keys_filtered(stages, fields, prefilter, negated);
    assert(crate::cql::stages::read::branches::chain_tried(stages, cols) && inners(
        query,
        cols,
        pipelines,
        depth,
        stages,
    ));
    reveal_with_fuel(self_join_filter_says, 2);
    assert(self_join_filter_says(query, cols, call, depth, negated, stage));
    reveal_strlit("join");
    reveal_strlit("selfJoin");
    reveal_strlit("selfJoinFilter");
    assert("join"@.len() != "selfJoinFilter"@.len());
    assert("selfJoin"@.len() != "selfJoinFilter"@.len());
    reveal_with_fuel(join_means, 2);
    reveal_with_fuel(join_not_means, 2);
}

} // verus!
