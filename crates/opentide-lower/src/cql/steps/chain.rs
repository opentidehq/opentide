//! The stages of a pipeline, one after another.
use opentide_core::ByteSpan;
use opentide_cql::reading::{self, Pipeline, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Term, Why};
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, has_all};

#[cfg(verus_keep_ghost)]
use super::super::flow::boxes::lemma_no_keys;
#[cfg(verus_keep_ghost)]
use super::super::flow::chain::*;
#[cfg(verus_keep_ghost)]
use super::super::flow::drops::drop_all;
#[cfg(verus_keep_ghost)]
use super::super::flow::fields::{fields_of, may_put, nth, put_says};
#[cfg(verus_keep_ghost)]
use super::super::flow::layouts::{columns_of, sets_in, with_all};
#[cfg(verus_keep_ghost)]
use super::super::flow::puts::sets_as;
#[cfg(verus_keep_ghost)]
use super::super::flow::sets::lemma_as_worth;
#[cfg(verus_keep_ghost)]
use super::super::flow::ways::columns;
#[cfg(verus_keep_ghost)]
use super::super::flow::{self, Does, Each, alike, behind, changes, event_of, fit};
#[cfg(verus_keep_ghost)]
use super::super::lemma_still_sure;
#[cfg(verus_keep_ghost)]
use super::super::meaning::captures::named_groups;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{self, Asked, Layout};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::boxes::all_box;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::branches::{case_means, match_means};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::calls::{
    assign_means, bound_as, call_means, captured, is_box, negated_means, shorthand_means,
    stats_means, with_output, writable,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::chain::*;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::assign_stage;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::filters::{filtered, takes};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::kept_order::{
    assigned_keeps_order, call_keeps_order, called_keeps_order, chain_keeps_order, lost_tried,
    saved_keeps_order, step_keeps_order,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::saved::saved_means;
use super::super::{Event, Flow, KEPT, Lowerer, SOURCE, deep};
#[cfg(verus_keep_ghost)]
use super::Field;
#[cfg(verus_keep_ghost)]
use super::calls::lemma_behind_then;
use super::calls::makes_own;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, Assignment, Call, Called, Kind};

verus! {

/// What holds of a flow between two stages: no list function looks into a row, no
/// order reads the column that keeps the event, and what there may be does not depend
/// on how an event is written.
pub(in crate::cql) open spec fn staged(flow: Flow) -> bool {
    &&& flow.cols.layout().elements == Map::<Text, Text>::empty()
    &&& !columns(flow.cols.kept().1).contains("$event"@)
    &&& closed(flow.may())
}

/// What a stage leaves as it was, or takes away: the names that stand for elements, and
/// the columns that the rows are ordered by.
pub(in crate::cql) open spec fn between(was: Flow, is: Flow) -> bool {
    &&& is.cols.layout().elements == was.cols.layout().elements
    &&& (is.cols.kept().1 == was.cols.kept().1 || is.cols.kept().1.len() == 0)
}

/// A call that keeps an order keeps it where more may be forgotten behind it.
proof fn lemma_forgets_more(call: Call, stage: flow::Stage, was: bool, is: bool, more: bool)
    requires
        call_keeps_order(call, stage, was, is),
        is ==> more,
    ensures
        call_keeps_order(call, stage, was, more),
{
}

/// The same of `field =~ f()`.
proof fn lemma_into_forgets_more(
    query: Seq<char>,
    field: Arg,
    called: Called,
    stage: flow::Stage,
    was: bool,
    is: bool,
    more: bool,
)
    requires
        called matches Called::Plain(call) ==> called_keeps_order(
            query,
            call,
            Some(field),
            stage,
            was,
            is,
        ),
        is ==> more,
    ensures
        called matches Called::Plain(call) ==> called_keeps_order(
            query,
            call,
            Some(field),
            stage,
            was,
            more,
        ),
{
    if let Called::Plain(call) = called {
        let bound = choose|bound: Call| #[trigger]
            bound_as(query, call, Some(field), bound) && call_keeps_order(bound, stage, was, is);
        lemma_forgets_more(bound, stage, was, is, more);
        assert(bound_as(query, call, Some(field), bound) && call_keeps_order(
            bound,
            stage,
            was,
            more,
        ));
    }
}

/// The same of `field := f()`.
proof fn lemma_assigned_forgets_more(
    a: Assignment,
    depth: nat,
    stage: flow::Stage,
    was: bool,
    is: bool,
    more: bool,
)
    requires
        assigned_keeps_order(a, depth, stage, was, is),
        is ==> more,
    ensures
        assigned_keeps_order(a, depth, stage, was, more),
{
    if let Kind::Call(call) = a.value.is {
        if !is_box(stage) && assign_stage(a, depth) != Some(stage) {
            let bound = choose|bound: Call| #[trigger]
                with_output(call, *a.field, bound) && call_keeps_order(bound, stage, was, is);
            lemma_forgets_more(bound, stage, was, is, more);
        }
    }
}

/// Dropping columns leaves the names that stand for elements.
pub(super) proof fn lemma_drops_keep(cols: Layout, names: Seq<Text>)
    ensures
        drop_all(cols, names).elements == cols.elements,
    decreases names.len(),
{
    if names.len() > 0 {
        lemma_drops_keep(cols, names.drop_last());
    }
}

} // verus!
#[verus_verify]
impl Lowerer<'_> {
    /// The flow a search starts with: the events of its source, in any order.
    #[verus_spec(r =>
        ensures
            r.told(self.query@, self.plans()),
            staged(r),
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
            lemma_searched_closed(query, first_layout());
            assert(columns(flow.cols.kept().1) =~= Seq::empty());
        }
        flow
    }

    /// Gives a deep plan a name, after each stage. The session does this too,
    /// but later, where a debug build no longer checks it on 1 MiB.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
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
                proof_decl! { let ghost first = *self; }
                let made = self.s.plan(&name, plan, false);
                proof! {
                    self.kept@ = first.sure();
                    assert(self.raw_plans().plans =~= first.raw_plans().plans.push((name@, was.plan.formal())));
                    lemma_still_sure(first, *self);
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
                proof_decl! { let ghost first = *self; }
                let made = self.s.eased(plan);
                proof! {
                    self.kept@ = first.sure();
                    lemma_still_sure(first, *self);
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

    /// Keeps the event for a free-text search behind a stage that changes rows.
    #[verus_spec(
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).may() == old(flow).may(),
            final(flow).cols.layout() == (Layout { event: meaning::Event::Kept, ..old(flow).cols.layout() }),
            final(flow).cols.kept() == old(flow).cols.kept(),
    )]
    fn keep_event(&self, flow: &mut Flow, at: ByteSpan) {
        proof_decl! { let ghost was = *flow; }
        self.all_read(&flow.cols);
        let row = Term::row();
        proof_decl! { let ghost made = row; }
        let row = placed::term(&self.s, row, at);
        proof_decl! {
            let ghost values: Each = |q: Asked| seq![row_values(q.row)];
            let ghost does: Does = |g: Ground, x: super::super::stages::Event, y: super::super::stages::Event| y == x;
        }
        let own = vec![(KEPT.to_owned(), row)];
        proof! {
            let (query, names) = (self.query@, self.plans());
            let s = was.shape(query);
            reveal_strlit("$event");
            reveal_strlit("$time");
            reveal_strlit("$arrived");
            reveal_strlit("$id");
            assert("$event"@[1] == 'e' && "$time"@[1] == 't' && "$arrived"@[1] == 'a' && "$id"@[1] == 'i');
            lemma_row_worth(names, query, s.cols, made, values);
            lemma_as_worth(names, query, s.cols, row, made, nth(values, 0));
            assert(own@.len() == 1 && own@[0].0@ == "$event"@ && own@[0].1 == row);
            assert(fields_of(Seq::<Field>::empty()) =~= Seq::empty());
            assert(may_put(s, was.cols.kept(), Seq::empty(), own@));
            assert(sets_as(names, s, Seq::empty(), values, does)) by {
                assert forall|w: opentide_semantics::meaning::World, record: Record|
                    #![trigger fit(crate::told::plans::ground(w), s, record)]
                    crate::told::plans::has_plans(w, names) && fit(crate::told::plans::ground(w), s, record) implies {
                    let g = crate::told::plans::ground(w);
                    let before = event_of(g, s.query, s.cols, record);
                    changes(g, does, before, with_all(before, Seq::empty(), values(flow::asked(g, s.query, s.cols, record))))
                } by {
                    let g = crate::told::plans::ground(w);
                    let before = event_of(g, s.query, s.cols, record);
                    let after = with_all(before, Seq::empty(), values(flow::asked(g, s.query, s.cols, record)));
                    assert(columns_of(Seq::<(Text, bool)>::empty()) =~= Seq::empty());
                    assert forall|name: Text| #[trigger] after(name) == before(name) by {}
                    assert(does(g, before, before) && alike(before, after));
                }
            }
            assert(put_says(names, s, Seq::empty(), own@, values, does));
        }
        proof_with! { Ghost(values), Ghost(does) }
        self.put(flow, at, Vec::new(), own);
        proof_decl! { let ghost put = *flow; }
        flow.cols.event = Event::Kept;
        proof! {
            let (query, names) = (self.query@, self.plans());
            lemma_unchanged(was.may(), does);
            assert(sets_in(was.cols.layout(), Seq::empty()) == was.cols.layout());
            assert(flow.cols.kept().0 =~= was.cols.kept().0);
            lemma_event_moved(flow.plan.formal(), names, put.shape(query), flow.shape(query), put.may());
        }
    }

    /// Whether a later stage, or one around these, reads the order of the rows.
    #[verus_verify(external_body)]
    fn reads_ahead(&self, steps: &[Step], at: usize, around: bool) -> bool {
        let written = self.as_written();
        let after = steps.get(at + 1..).unwrap_or_default();
        around || after.iter().any(|s| written.reads_order(self.query, s))
    }

    /// Whether a stage makes rows that are not the events they were.
    #[verus_verify(external_body)]
    fn changes_rows(&self, step: &Step) -> bool {
        self.as_written().changes(step)
    }

    /// Whether a later stage searches the event as it was sent.
    #[verus_verify(external_body)]
    fn searched_later(&self, steps: &[Step], at: usize) -> bool {
        let written = self.as_written();
        let after = steps.get(at + 1..).unwrap_or_default();
        after.iter().any(|s| written.searches(s))
    }

    /// An order that was forgotten before a stage stays so.
    #[verus_spec(
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).may() == old(flow).may(),
            final(flow).cols.layout() == old(flow).cols.layout(),
            final(flow).cols.kept().2 == (old(flow).cols.kept().2 || lost),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::unused_self, reason = "the proof speaks of its plans")
    )]
    pub(in crate::cql) fn stays_lost(&self, flow: &mut Flow, lost: bool) {
        proof_decl! { let ghost was = *flow; }
        if lost {
            flow.cols.lost = true;
        }
        proof! {
            let (a, b) = (was.shape(self.query@), flow.shape(self.query@));
            assert(was.cols.kept().0 == flow.cols.kept().0 && was.cols.kept().1 == flow.cols.kept().1);
            assert(a.also =~= b.also);
            assert(a == b);
        }
    }

    /// One stage: what it may make of the events is what its kind means.
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: flow::Stage| {
                &&& #[trigger] means_at(step_means(old(self).query@, old(self).depth as nat), old(flow).cols.layout(), *step, s, final(flow).cols.layout())
                &&& final(flow).may() == behind(old(flow).may(), s)
                &&& step_keeps_order(old(self).query@, old(self).depth as nat, *step, s, old(flow).cols.kept().2, final(flow).cols.kept().2)
            },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    pub(in crate::cql) fn step(&mut self, step: &Step, flow: &mut Flow) {
        proof_decl! {
            let ghost (query, depth, was, before) = (self.query@, self.depth as nat, flow.may(), flow.cols.layout());
            let ghost had = flow.cols.kept().2;
        }
        let at = step.at;
        let lost = flow.cols.lost && !makes_own(step);
        match &step.is {
            reading::Stage::Filter(f) => {
                self.filter_step(f, flow);
                proof! {
                    let of = named_groups(*f, depth);
                    let kept = filtered(query, before, *f, depth);
                    let s = if forall|i: int| 0 <= i < of.len() ==> writable(before, (#[trigger] of[i]).0) {
                        captured(kept, query, before, of)
                    } else {
                        all_box("filter"@)
                    };
                    if of.len() > 0 {
                        lemma_behind_then(was, kept, flow::each_by(takes(query, before, of)));
                    }
                    lemma_behind_closed(was, s);
                    assert(means_at(step_means(query, depth), before, *step, s, flow.cols.layout()));
                }
                self.stays_lost(flow, lost);
            }
            reading::Stage::Call(c) => {
                self.call_step(c, None, flow, at);
                proof_decl! { let ghost then = flow.cols.kept().2; }
                self.stays_lost(flow, lost);
                proof! {
                    let s = choose|s: flow::Stage|
                        call_means(query, before, *c, None, depth, s, flow.cols.layout())
                            && flow.may() == #[trigger] behind(was, s)
                            && called_keeps_order(query, *c, None, s, had, then);
                    lemma_forgets_more(*c, s, had, then, flow.cols.kept().2);
                    assert(means_at(step_means(query, depth), before, *step, s, flow.cols.layout()));
                }
            }
            reading::Stage::Not(c) => {
                self.negated_step(c, at, None, flow, at);
                self.stays_lost(flow, lost);
                proof! {
                    let s = choose|s: flow::Stage|
                        negated_means(query, before, *c, None, depth, s, flow.cols.layout())
                            && flow.may() == #[trigger] behind(was, s);
                    assert(means_at(step_means(query, depth), before, *step, s, flow.cols.layout()));
                }
            }
            reading::Stage::Into(field, called) => {
                self.shorthand_step(field, called, flow, at);
                proof_decl! { let ghost then = flow.cols.kept().2; }
                self.stays_lost(flow, lost);
                proof! {
                    let s = choose|s: flow::Stage|
                        shorthand_means(query, before, *field, *called, depth, s, flow.cols.layout())
                            && flow.may() == #[trigger] behind(was, s)
                            && (*called matches Called::Plain(call) ==> called_keeps_order(query, call, Some(*field), s, had, then));
                    lemma_into_forgets_more(query, *field, *called, s, had, then, flow.cols.kept().2);
                    assert(means_at(step_means(query, depth), before, *step, s, flow.cols.layout()));
                }
            }
            reading::Stage::Stats(elements) => {
                self.list_entry(elements, flow, at);
                self.stays_lost(flow, lost);
                proof! {
                    let s = choose|s: flow::Stage|
                        (stats_means(query, before, elements@, depth, s, flow.cols.layout()) || is_box(s))
                            && flow.may() == #[trigger] behind(was, s);
                    assert(means_at(step_means(query, depth), before, *step, s, flow.cols.layout()));
                }
            }
            reading::Stage::Case(branches) => {
                self.case_entry(branches, flow, at);
                self.stays_lost(flow, lost);
                proof! {
                    let s = choose|s: flow::Stage|
                        (case_means(query, before, branches@, depth, s, flow.cols.layout()) || is_box(s))
                            && flow.may() == #[trigger] behind(was, s);
                    assert(means_at(step_means(query, depth), before, *step, s, flow.cols.layout()));
                }
            }
            reading::Stage::Match(field, branches) => {
                self.match_entry(field, branches, flow, at);
                self.stays_lost(flow, lost);
                proof! {
                    let s = choose|s: flow::Stage|
                        (match_means(query, before, *field, branches@, depth, s, flow.cols.layout()) || is_box(s))
                            && flow.may() == #[trigger] behind(was, s);
                    assert(means_at(step_means(query, depth), before, *step, s, flow.cols.layout()));
                }
            }
            reading::Stage::Assign(a) => {
                self.assignment_step(a, flow, at);
                proof_decl! { let ghost then = flow.cols.kept().2; }
                self.stays_lost(flow, lost);
                proof! {
                    let s = choose|s: flow::Stage|
                        assign_means(query, before, *a, depth, s, flow.cols.layout())
                            && flow.may() == #[trigger] behind(was, s)
                            && assigned_keeps_order(*a, depth, s, had, then);
                    lemma_assigned_forgets_more(*a, depth, s, had, then, flow.cols.kept().2);
                    assert(means_at(step_means(query, depth), before, *step, s, flow.cols.layout()));
                }
            }
            reading::Stage::Saved => {
                self.saved_entry(at, flow);
                proof_decl! { let ghost then = flow.cols.kept().2; }
                self.stays_lost(flow, lost);
                proof! {
                    let s = choose|s: flow::Stage|
                        (saved_means(query, before, step.at, depth, s, flow.cols.layout()) || is_box(s))
                            && flow.may() == #[trigger] behind(was, s)
                            && saved_keeps_order(query, depth, step.at, s, had, then);
                    assert(means_at(step_means(query, depth), before, *step, s, flow.cols.layout()));
                }
            }
            reading::Stage::Link(..) => {
                self.opaque(flow, at, "link", Why::Unsupported);
                proof! {
                    lemma_behind_closed(was, all_box("link"@));
                    assert(means_at(step_means(query, depth), before, *step, all_box("link"@), flow.cols.layout()));
                }
                self.stays_lost(flow, lost);
            }
            reading::Stage::Deep | reading::Stage::Broken => {
                self.opaque(flow, at, "stage", Why::Unsupported);
                proof! {
                    lemma_behind_closed(was, all_box("stage"@));
                    assert(means_at(step_means(query, depth), before, *step, all_box("stage"@), flow.cols.layout()));
                }
                self.stays_lost(flow, lost);
            }
        }
    }

    /// The stages of a pipeline, one after another: what is behind them is what is
    /// behind each in turn.
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|said: Seq<flow::Stage>| {
                &&& #[trigger] reads_chain(step_means(old(self).query@, old(self).depth as nat), old(flow).cols.layout(), steps@, said, final(flow).cols.layout())
                &&& final(flow).may() == one_after_another(old(flow).may(), said)
                &&& chain_keeps_order(old(self).query@, old(self).depth as nat, steps@, said, old(flow).cols.kept().2, final(flow).cols.kept().2)
            },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(in crate::cql) fn stages(&mut self, steps: &[Step], flow: &mut Flow) {
        proof_decl! {
            let ghost query = self.query@;
            let ghost means = step_means(query, self.depth as nat);
            let ghost depth = self.depth;
            let ghost first = self.plans();
            let ghost start = flow.cols.layout();
            let ghost before = flow.may();
            let ghost mut said: Seq<flow::Stage> = Seq::empty();
            let ghost had_lost = flow.cols.kept().2;
        }
        let ahead = self.ahead;
        let mut i = 0;
        proof! { assert(steps@.take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                i <= steps@.len(),
                self.query@ == query,
                self.query == old(self).query,
                self.depth == depth,
                means == step_means(query, depth as nat),
                has_all(self.plans(), first),
                flow.told(query, self.plans()),
                staged(*flow),
                reads_chain(means, start, steps@.take(i as int), said, flow.cols.layout()),
                flow.may() == one_after_another(before, said),
                chain_keeps_order(query, depth as nat, steps@.take(i as int), said, had_lost, flow.cols.kept().2),
            decreases steps@.len() - i,
        ))]
        while i < steps.len() {
            let step = &steps[i];
            self.ahead = self.reads_ahead(steps, i, ahead);
            let changes = self.changes_rows(step);
            if changes && matches!(flow.cols.event, Event::Row) && self.searched_later(steps, i) {
                proof_decl! { let ghost end = flow.cols.layout(); }
                self.keep_event(flow, step.at);
                proof! {
                    lemma_chain_moved(means, start, steps@.take(i as int), said, end, flow.cols.layout());
                }
            }
            proof_decl! {
                let ghost under = flow.cols.layout();
                let ghost lost = flow.cols.kept().2;
                let ghost had = self.plans();
            }
            self.step(step, flow);
            proof_decl! {
                let ghost made = flow.cols.layout();
                let ghost here = choose|s: flow::Stage| {
                    &&& #[trigger] means_at(means, under, *step, s, made)
                    &&& flow.may() == behind(one_after_another(before, said), s)
                    &&& step_keeps_order(query, depth as nat, *step, s, lost, flow.cols.kept().2)
                };
                let ghost stepped = *flow;
                let ghost between = self.plans();
            }
            if changes && matches!(flow.cols.event, Event::Row) {
                flow.cols.event = Event::Lost;
                proof! {
                    lemma_event_moved(
                        flow.plan.formal(),
                        self.plans(),
                        stepped.shape(query),
                        flow.shape(query),
                        stepped.may(),
                    );
                }
            }
            proof! {
                let more = said.push(here);
                assert(more.drop_last() =~= said);
                assert(steps@.take(i + 1).drop_last() =~= steps@.take(i as int));
                assert(steps@.take(i + 1).last() == *step);
                assert(means_at(means, under, steps@.take(i + 1).last(), more.last(), made));
                assert(same_columns(flow.cols.layout(), made));
                assert(reads_chain(means, start, steps@.take(i + 1), more, flow.cols.layout()));
                assert(chain_keeps_order(query, depth as nat, steps@.take(i + 1).drop_last(), more.drop_last(), had_lost, lost));
                assert(lost_tried(lost));
                assert(chain_keeps_order(query, depth as nat, steps@.take(i + 1), more, had_lost, flow.cols.kept().2));
                lemma_has_all_then(first, had, between);
                said = more;
            }
            self.eased(flow);
            proof! { lemma_has_all_then(first, between, self.plans()); }
            i += 1;
        }
        self.ahead = ahead;
        proof! { assert(steps@.take(steps@.len() as int) =~= steps@); }
    }

    /// The stages of a pipeline that is read by itself.
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|said: Seq<flow::Stage>| {
                &&& #[trigger] reads_chain(step_means(old(self).query@, old(self).depth as nat), old(flow).cols.layout(), of.steps@, said, final(flow).cols.layout())
                &&& final(flow).may() == one_after_another(old(flow).may(), said)
                &&& chain_keeps_order(old(self).query@, old(self).depth as nat, of.steps@, said, old(flow).cols.kept().2, final(flow).cols.kept().2)
            },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(in crate::cql) fn pipeline(&mut self, of: &Pipeline, flow: &mut Flow) {
        self.stages(&of.steps, flow);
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
