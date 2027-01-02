//! Which inputs are joined, in which order, and on what: the plan of each input, the keys and
//! the tests of each join.
//!
//! What is proved ([`Lowering::joined`]), where no event may be absent: each input is given to
//! `paired::join_on` once, in the order of [`Lowering::join_order`], which has every input once,
//! so the plan is the joins of `paired::spine`. The keys of the join that adds an input are the
//! columns of the placeholders that it shares with an input before it by conditions of their own,
//! the two sides of each equality between it and one of those, and the start of the window where
//! both have one; its tests are those that `Lowering::chains` gave it, that of a sliding window,
//! and the interval of an entity ([`link_of`]). [`super::linked`] has what those say of a row.
//!
//! The plan of an input of events or detections is over the rows of their own table
//! ([`is_source_of`]); of another source it is only named.
//!
//! Where some events may be absent, and the joins that are asked for are one chain of the others
//! and a join for each of those ([`stand_apart`]), the plan is a left join for each, with the
//! zeros of its input above it, over the joins of that chain, on keys and tests of the same kind
//! ([`joined_apart_as`]). Of a query whose events may all be absent, or of which one that may be
//! is joined in several orders, nothing is said.
use opentide_core::ByteSpan;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::{btree_map_inv, btree_set_inv};

use super::absent::Chain;
#[cfg(verus_keep_ghost)]
use super::absent::{all_worth, inputs_of as chain_inputs, rotation_keeps, there_terms};
#[cfg(verus_keep_ghost)]
use super::absent::{kept, meets_said};
#[cfg(verus_keep_ghost)]
use super::absent_all::left_spine;
use super::carried::carried;
#[cfg(verus_keep_ghost)]
use super::carried::{above, carries, is_listed};
use super::carried::{column_term, names_of, under};
use super::columns::begins_ph;
#[cfg(verus_keep_ghost)]
use super::columns::reads;
use super::exists::ROW;
#[cfg(verus_keep_ghost)]
use super::exists::counted_input;
use super::expr::has_input;
use super::fields::{Input, Source};
#[cfg(verus_keep_ghost)]
use super::fits::{has_own, read_term};
#[cfg(verus_keep_ghost)]
use super::meaning::fields::looked;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::events::applies_at;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::groups::instant_of;
#[cfg(verus_keep_ghost)]
use super::named::Names;
#[cfg(verus_keep_ghost)]
use super::overlapped::{is_time_value, part_of_time, said, said_of, three_worth};
#[cfg(verus_keep_ghost)]
use super::page::keeps_case;
use super::paired::join_on;
#[cfg(verus_keep_ghost)]
use super::paired::{Link, joins, spine};
#[cfg(verus_keep_ghost)]
use super::plans::either_said;
use super::plans::places;
#[cfg(verus_keep_ghost)]
use super::plans::zeros_set;
#[cfg(verus_keep_ghost)]
use super::query::Pair;
use super::query::{Blocks, Events, Window, WindowKind};
use super::read_rows::over_input;
#[cfg(verus_keep_ghost)]
use super::read_rows::reads_over;
#[cfg(verus_keep_ghost)]
use super::setup::{
    changes_of, columns_with, is_placed, listed_texts, operated_in_turn, views, written_in,
};
use super::sliding::slides;
#[cfg(verus_keep_ghost)]
use super::steps::{is_step, set_members};
use super::windows::{hopped, tumbled};
#[cfg(verus_keep_ghost)]
use super::windows::{hops_over, tumbles};
use super::{Ctx, Lowering, Placeholder};
#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Constant, Frame, Keys, Op, Order, Plan, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::aggregate_json;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{compares, each_says, put_in};
#[cfg(verus_keep_ghost)]
use crate::made::{constant_says, each, lemma_dressed_term};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed, lemma_dressed_plan, opens, says, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::lemma_open_tells;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_test_tells, meets};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_literal_tells, second, tells, there as there_is, true_when, worth};
use crate::words::{JoinKind, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::taken;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_open_pred;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::folded;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, key, listed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind};

// ---- The order
#[verus_verify]
impl Lowering<'_, '_> {
    /// The order in which the inputs are joined: what is connected, then the
    /// rest, with those that may be absent last. Every input is in it, once.
    #[verus_spec(r =>
        ensures
            (window matches Some(w) ==> (pivot_of(w.kind) matches Some(p) ==> p < self.inputs@.len()))
                ==> is_order(r@, self.inputs@.len() as int),
    )]
    pub(super) fn join_order(&self, events: &Events, window: Option<&Window>) -> Vec<usize> {
        let count = self.inputs.len();
        let mut order: Vec<usize> = Vec::new();
        if let Some(Window {
            kind: WindowKind::After(p) | WindowKind::Before(p),
            ..
        }) = window
        {
            order.push(*p);
        }
        proof_decl! { let ghost right = order@.len() == 1 ==> order@[0] < count; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                count == self.inputs@.len(),
                right ==> order@.no_duplicates() && forall|k: int| 0 <= k < order@.len() ==> order@[k] < count,
            ensures
                right ==> is_order(order@, count as int),
            decreases count + 1 - order@.len(),
        ))]
        loop {
            if order.len() >= count {
                proof! {
                    if right {
                        lemma_all_there(order@, count as int);
                    }
                }
                break;
            }
            match self.next_joined(events, order.as_slice()) {
                Some(next) => order.push(next),
                None => {
                    proof! {
                        if right {
                            lemma_few(order@, count as int);
                            lemma_many(order@, count);
                        }
                    }
                    break;
                }
            }
        }
        order
    }

    /// The next input to join: of those that wait and have to be there, or else of all that
    /// wait, the first that shares something with one before it, or else the first.
    #[verus_spec(r =>
        ensures
            match r {
                Some(next) => next < self.inputs@.len() && !order@.contains(next),
                None => forall|i: usize| i < self.inputs@.len() ==> order@.contains(i),
            },
    )]
    fn next_joined(&self, events: &Events, order: &[usize]) -> Option<usize> {
        // The first that has to be there, and the first of those that is connected.
        let mut there: (Option<usize>, Option<usize>) = (None, None);
        let mut any: (Option<usize>, Option<usize>) = (None, None);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.inputs@.len(),
                waits(there.0, order@, i as int),
                waits(there.1, order@, i as int),
                waits(any.0, order@, i as int),
                waits(any.1, order@, i as int),
                any.0 is None ==> forall|k: usize| k < i ==> order@.contains(k),
                any.0 is None ==> any.1 is None && there.0 is None,
                there.0 is None ==> there.1 is None,
            decreases self.inputs@.len() - i,
        ))]
        while i < self.inputs.len() {
            if !has_input(order, i) {
                let connected = self.connected(events, i, order);
                if any.0.is_none() {
                    any.0 = Some(i);
                }
                if any.1.is_none() && connected {
                    any.1 = Some(i);
                }
                if !self.optional.contains(&i) {
                    if there.0.is_none() {
                        there.0 = Some(i);
                    }
                    if there.1.is_none() && connected {
                        there.1 = Some(i);
                    }
                }
            }
            i += 1;
        }
        let (first, connected) = if there.0.is_some() { there } else { any };
        if connected.is_some() {
            connected
        } else {
            first
        }
    }

    /// Whether an input shares a variable or an equality with one of some others.
    // unproved(no-promise): it only orders the joins, and any order gives the same rows
    #[verus_spec]
    fn connected(&self, events: &Events, input: usize, order: &[usize]) -> bool {
        let all = self.placeholders.all();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= all@.len(),
            decreases all@.len() - n,
        ))]
        while n < all.len() {
            let inputs = all[n].1.inputs.as_slice();
            if has_input(inputs, input) && meets_one(inputs, order) {
                return true;
            }
            n += 1;
        }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= events.pairs@.len(),
            decreases events.pairs@.len() - n,
        ))]
        while n < events.pairs.len() {
            let pair = &events.pairs[n];
            if (pair.left == input && has_input(order, pair.right))
                || (pair.right == input && has_input(order, pair.left))
            {
                return true;
            }
            n += 1;
        }
        false
    }
}

/// Whether one of some inputs is one of others.
#[verus_spec(r =>
    ensures
        r == exists|k: int| 0 <= k < some@.len() && others@.contains(#[trigger] some@[k]),
)]
fn meets_one(some: &[usize], others: &[usize]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= some@.len(),
            forall|k: int| 0 <= k < i ==> !others@.contains(#[trigger] some@[k]),
        decreases some@.len() - i,
    ))]
    while i < some.len() {
        if has_input(others, some[i]) {
            return true;
        }
        i += 1;
    }
    false
}

// ---- What an input is
#[verus_verify]
impl Lowering<'_, '_> {
    /// Whether an input is an entity, which holds for an interval.
    #[verus_spec(r =>
        ensures
            r == entity_at(*self, input as int),
    )]
    fn is_entity(&self, input: usize) -> bool {
        input < self.inputs.len() && matches!(self.inputs[input].source, Source::Graph)
    }

    /// Of two inputs, the entity and the event, where one is each and the event
    /// has a time.
    #[verus_spec(r =>
        ensures
            r matches Some(of) ==> entity_at(*self, of.0 as int) && may_time(*self, of.1 as int)
                && (of == (one, other) || of == (other, one)),
            r is None ==> !(entity_at(*self, one as int) && events_at(*self, other as int))
                && !(entity_at(*self, other as int) && events_at(*self, one as int)),
    )]
    pub(super) fn timed_pair(&self, one: usize, other: usize) -> Option<(usize, usize)> {
        let (entity, event) = if self.is_entity(one) {
            (one, other)
        } else {
            (other, one)
        };
        if self.is_entity(entity) && self.has_time(event) {
            Some((entity, event))
        } else {
            None
        }
    }

    /// Whether the rows of an input have a time: those of events and detections do, those of
    /// the graph and of a table do not.
    #[verus_spec(r =>
        ensures
            r ==> may_time(*self, input as int),
            events_at(*self, input as int) ==> r,
            r == is_timed(*self, input as int),
    )]
    pub(super) fn has_time(&self, input: usize) -> bool {
        if input >= self.inputs.len() {
            return false;
        }
        let one = &self.inputs[input];
        matches!(one.source, Source::Events | Source::Detections)
            || matches!(self.stage_window(one), Some(Blocks::Apart(_)))
    }

    /// The window of the stage an input reads, as [`super::query::Stage`] has it.
    #[verus_spec(r =>
        ensures
            r is Some <==> (input.source matches Source::Stage(name) && self.stages.at(name@) matches Some(stage)
                && stage.window is Some),
            r == stage_blocks(*self, *input),
    )]
    pub(super) fn stage_window(&self, input: &Input) -> Option<Blocks> {
        match &input.source {
            Source::Stage(name) => self.stages.get(name.as_str())?.window,
            _ => None,
        }
    }
}

// ---- The plan of an input
#[verus_verify]
impl Lowering<'_, '_> {
    /// The window's bins or hops on an input that has events.
    #[verus_spec(r =>
        ensures
            in_windows(*self, input as int, *window, r.formal(), plan.formal()),
    )]
    pub(super) fn windowed(&self, plan: Plan, input: usize, window: &Window) -> Plan {
        if !self.has_time(input) {
            return plan;
        }
        let at = self.session.place(window.at);
        if matches!(self.inputs[input].source, Source::Detections) {
            return super::overlapped::overlapped(plan, window, self.profile, at);
        }
        // The rows of a stage are where its own windows start.
        let time = match self.inputs[input].source {
            Source::Stage(_) => "window_start",
            _ => "$time",
        };
        match window.kind {
            WindowKind::Tumbling => {
                let origin = self.profile.unknown("tumbling_origin");
                tumbled(plan, time, window.seconds, &origin, at)
            }
            WindowKind::Hop => {
                let step = super::windows::step_of(self.profile, window.seconds);
                let origin = self.profile.unknown("hop_origin");
                hopped(plan, time, window.seconds, &step, &origin, at)
            }
            WindowKind::After(_) | WindowKind::Before(_) => plan,
        }
    }

    /// Whether a search has several rows of one event or entity, one for each
    /// element of a repeated field, of which it gives one for each value that it
    /// shows. Known once all that the query reads is read.
    #[verus_spec(r =>
        ensures
            r == (self.search && self.rows && exists|i: int|
                0 <= i < self.inputs@.len() && #[trigger] self.inputs@[i].unnests_some()),
    )]
    pub(super) fn copies(&self) -> bool {
        if !self.search || !self.rows {
            return false;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.search && self.rows,
                i <= self.inputs@.len(),
                forall|k: int| 0 <= k < i ==> !#[trigger] self.inputs@[k].unnests_some(),
            decreases self.inputs@.len() - i,
        ))]
        while i < self.inputs.len() {
            if self.inputs[i].unnests() {
                proof! { assert(self.inputs@[i as int].unnests_some()); }
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether the rows of an input without ids get a number each: where they are copied, and
    /// those of a data table that the condition counts, `#table > 1` ([`is_numbered`]).
    #[verus_spec(r =>
        ensures
            r == is_numbered(*self, input as int),
    )]
    fn numbers(&self, input: usize) -> bool {
        if !self.has_no_id(input) {
            return false;
        }
        if self.copies() {
            return true;
        }
        if !matches!(self.inputs[input].source, Source::Table(_)) {
            return false;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.counts@.len(),
                input < self.inputs@.len(),
                self.inputs@[input as int].source is Table,
                !copies_rows(*self),
                forall|n: int| 0 <= n < i ==> counted_input(*self, (#[trigger] self.counts@[n]).0@) != Some(input as int),
            decreases self.counts@.len() - i,
        ))]
        while i < self.counts.len() {
            if matches!(self.input_counted(self.counts[i].0.as_str()), Some(k) if k == input) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// The rows of the source of an input, before anything is read of them: of events and
    /// detections those of their table, whose rows have ids of their own and so need no number.
    #[verus_spec(r =>
        requires
            input < self.inputs@.len(),
            *one == self.inputs@[input as int],
        ensures
            is_source_of(*self, input as int, r.formal()),
    )]
    fn source_plan(&self, input: usize, one: &Input, at: ByteSpan) -> Plan {
        match &one.source {
            Source::Events => rows_of("events", at),
            Source::Detections => rows_of("detection", at),
            _ => self.other_plan(input, one, at),
        }
    }

    /// The same of the entity graph, of a data table and of a stage ([`is_other_source`]).
    #[verus_spec(r =>
        requires
            *one == self.inputs@[input as int],
            input < self.inputs@.len(),
        ensures
            is_other_source(*self, input as int, r.formal()),
    )]
    fn other_plan(&self, input: usize, one: &Input, at: ByteSpan) -> Plan {
        proof_decl! { let ghost mut rows: formal::Json = arbitrary(); }
        let made = match &one.source {
            Source::Table(table) => {
                let columns = one.table.listed();
                proof_decl! { let ghost asked = columns@; }
                let made = Plan::reference(table, columns);
                proof! {
                    rows = made.formal();
                    assert(names_all(one.table, asked));
                    assert(is_table_rows(rows, table@, asked));
                    assert(is_source_rows(*self, input as int, rows));
                }
                made
            }
            Source::Stage(stage) => {
                let mut name = "stage::".to_owned();
                name.push_str(stage.as_str());
                let made = Plan::named(name.as_str());
                proof! {
                    rows = made.formal();
                    assert(name@ =~= "stage::"@ + stage@);
                    assert(is_source_rows(*self, input as int, rows));
                }
                made
            }
            _ => {
                let mut columns = one.table.listed();
                proof! { assert(names_all(one.table, columns@)); }
                proof_decl! { let ghost first = columns@; }
                add_once(&mut columns, "metadata.interval.start_time");
                add_once(&mut columns, "metadata.interval.end_time");
                proof_decl! { let ghost asked = views(columns@); }
                let made = self.graph(input, columns, at);
                proof! {
                    rows = made.formal();
                    let (start, end) = ("metadata.interval.start_time"@, "metadata.interval.end_time"@);
                    assert forall|name: Text| #[trigger] asked.contains(name) <==> one.table.has(name)
                        || name == start || name == end by {
                        assert(views(first).contains(name) <==> one.table.has(name)) by {
                            lemma_listed(one.table, first, name);
                        }
                    }
                    assert(graph_rows(*self, input, asked, rows));
                    assert((input as int) as usize == input);
                    assert(graph_rows(*self, (input as int) as usize, asked, rows));
                    let of = self.inputs@[input as int];
                    assert(of == *one);
                    assert(!(of.source is Table) && !(of.source is Stage));
                    assert(is_source_rows(*self, input as int, rows));
                }
                made
            }
        };
        proof! { assert(is_source_rows(*self, input as int, rows)); }
        let base = made.at(at, &[]);
        proof_decl! { let ghost below = base.formal(); }
        proof! { assert(dressed(below, rows)); }
        // Two rows of a table may be alike, so each has a number before it is
        // copied. Whichever the engine gives it, no other row has it.
        if self.numbers(input) {
            let number = Aggregate::new(ROW, Agg::RowNumber);
            proof_decl! { let ghost given = number.formal(); }
            let number = number.at(at, &[]);
            proof_decl! { let ghost placed = number; }
            let order = Order(Vec::new());
            proof_decl! { let ghost ordered = order; }
            let aggs = vec![number];
            proof_decl! { let ghost all = aggs@; }
            let windowed = base.window(Keys::None, order, Frame::All, aggs);
            proof_decl! { let ghost bare = windowed.formal(); }
            let r = windowed.at(at, &[]);
            proof! {
                assert(all =~= seq![placed]);
                assert(ordered.formal()->List_0 =~= Seq::<formal::Json>::empty());
                assert(each(Seq::<Term>::empty())->List_0 =~= Seq::<formal::Json>::empty());
                let members = seq![("input"@, below), ("partition"@, each(Seq::<Term>::empty()))]
                    + Seq::<(Text, formal::Json)>::empty() + seq![("order"@, ordered.formal())]
                    + seq![("frame"@, formal::Json::Str("all"@))] + seq![("aggs"@, each(all))];
                assert(is_node(bare, "window"@, members));
                assert(ordered.formal() == formal::Json::List(Seq::empty()));
                assert(members =~= numbered_members(below, placed));
                assert(dressed(r.formal(), bare));
                assert(is_numbering(r.formal(), below, placed));
                assert(is_other_over(*self, input as int, r.formal(), rows, below));
            }
            r
        } else {
            proof! { assert(is_other_over(*self, input as int, below, rows, below)); }
            base
        }
    }

    /// The plan of each input, below any join: its rows, with the placeholders and the filters
    /// of its own, and the windows that each is in.
    #[verus_spec(r =>
        ensures
            input < self.inputs@.len() && input < events.bound@.len() && input < events.filters@.len()
                ==> exists|base: formal::Json| #[trigger] input_over(*self, *events, window_of(window), input as int, r.formal(), base),
    )]
    pub(super) fn input_plan(
        &self,
        input: usize,
        events: &Events,
        window: Option<&Window>,
    ) -> Plan {
        if input >= self.inputs.len() {
            let at = self.session.place(ByteSpan { start: 0, end: 0 });
            return no_rows(at);
        }
        let one = &self.inputs[input];
        let at = self.session.place(one.at);
        let base = self.source_plan(input, one, at);
        let bound = self.bound_of(events, input);
        let filters = filters_of(events, input, at);
        proof_decl! {
            let ghost (from, columns, tests) = (base.formal(), bound@, filters@);
        }
        let plan = over_input(one, base, bound, filters, at);
        proof_decl! { let ghost below = plan.formal(); }
        let r = match window {
            Some(window) => self.windowed(plan, input, window),
            None => plan,
        };
        proof! {
            if input < events.bound@.len() && input < events.filters@.len() {
                assert(columns.map_values(|c: (String, Term, ByteSpan)| (c.0, c.1)) =~= columns_of(columns));
                assert(same_columns(columns_of(columns), columns_of(events.bound@[input as int]@)));
                assert(reads_as_told(*self, *events, input as int, below, from)) by {
                    let (c, t) = (columns_of(columns), tests.map_values(|f: (Predicate, ByteSpan)| f.0));
                    assert(reads_over(*one, below, from, c, t));
                }
                assert(input_over(*self, *events, window_of(window), input as int, r.formal(), from));
            }
        }
        r
    }

    /// The columns of the placeholders of an input, each where the query writes it.
    #[verus_spec(r =>
        ensures
            input < events.bound@.len() ==> same_columns(columns_of(r@), columns_of(events.bound@[input as int]@)),
    )]
    fn bound_of(&self, events: &Events, input: usize) -> Vec<(String, Term, ByteSpan)> {
        let mut out: Vec<(String, Term, ByteSpan)> = Vec::new();
        if input < events.bound.len() {
            let all = &events.bound[input];
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    out@.len() == i,
                    forall|k: int| 0 <= k < i ==> (#[trigger] out@[k]).0@ == all@[k].0@
                        && out@[k].1.formal() == all@[k].1.formal(),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                let (name, value, span) = &all[i];
                out.push((name.clone(), value.again(), self.session.place(*span)));
                i += 1;
            }
        }
        out
    }

    /// One row of one input, with its columns under the variable's name.
    #[verus_spec(r =>
        ensures
            input < self.inputs@.len() && input < events.bound@.len() ==> exists|mark: Option<(String, Term)>, names: Seq<String>|
                #[trigger] carries(self.inputs@[input as int], r.formal(), plan.formal(), mark, names)
                    && names_of_bound(names, events.bound@[input as int]@)
                    && (has_own(self.inputs@[input as int].source) ==> mark is None)
                    && (btree_set_inv(&self.optional) ==> is_mark_of(*self, input, mark)),
    )]
    pub(super) fn projected(
        &self,
        input: usize,
        plan: Plan,
        events: &Events,
        at: ByteSpan,
    ) -> Plan {
        if input >= self.inputs.len() {
            return plan;
        }
        let one = &self.inputs[input];
        let mark = self.mark_of(input, at);
        let mut bound: Vec<String> = Vec::new();
        if input < events.bound.len() {
            let all = &events.bound[input];
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    bound@.len() == i,
                    forall|k: int| 0 <= k < i ==> (#[trigger] bound@[k])@ == all@[k].0@,
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                bound.push(all[i].0.clone());
                i += 1;
            }
        }
        carried(one, plan, mark, bound, at)
    }

    /// The one input that is no data table, of a search of events beside data tables: its
    /// event keeps every field under its own name, as a search of one event alone does. A
    /// search after a named stage gives statistics, and one with `match` or an aggregate
    /// gives groups.
    #[verus_spec(r =>
        ensures
            r matches Some(n) ==> self.search && n < self.inputs@.len(),
    )]
    pub(super) fn beside_tables(&self) -> Option<usize> {
        if !self.search
            || !self.rows
            || self.staged
            || !self.stages.is_empty()
            || self.inputs.len() < 2
        {
            return None;
        }
        let mut only: Option<usize> = None;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.search,
                i <= self.inputs@.len(),
                only matches Some(n) ==> n < i,
            decreases self.inputs@.len() - i,
        ))]
        while i < self.inputs.len() {
            if !matches!(self.inputs[i].source, Source::Table(_)) {
                if only.is_some() {
                    return None;
                }
                only = Some(i);
            }
            i += 1;
        }
        match only {
            Some(n) if !matches!(self.inputs[n].source, Source::Stage(_)) => Some(n),
            _ => None,
        }
    }

    /// The column that tells the rows of an input apart, or says that one is there
    /// ([`is_mark_of`]).
    #[verus_spec(r =>
        ensures
            btree_set_inv(&self.optional) ==> is_mark_of(*self, input, r),
            input < self.inputs@.len() && has_own(self.inputs@[input as int].source) ==> r is None,
    )]
    fn mark_of(&self, input: usize, at: ByteSpan) -> Option<(String, Term)> {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        let marked = self.has_no_id(input);
        if marked && self.numbers(input) {
            Some((ROW.to_owned(), column_term(ROW, at)))
        } else if marked && self.optional.contains(&input) {
            Some((ROW.to_owned(), constant_true(at)))
        } else {
            None
        }
    }

    /// The columns of an input under its variable's name, each with its value, as
    /// `projected` has them ([`is_under`]): those that a join carries but the placeholders',
    /// which keep their own names, and the mark that `projected` gives.
    #[verus_spec(r =>
        requires
            input < self.inputs@.len(),
        ensures
            btree_set_inv(&self.optional) ==> is_under(*self, input, r@),
    )]
    pub(super) fn under_name(&self, input: usize, at: ByteSpan) -> Vec<(String, Term)> {
        let one = &self.inputs[input];
        let held = names_of(one);
        let names = held.listed();
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        proof! { assert(names@.take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                are_own_columns(*one, set@, names@.take(i as int)),
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            let name = names[i].as_str();
            proof_decl! { let ghost before = set@; }
            proof! {
                assert(names@.take(i + 1).drop_last() =~= names@.take(i as int));
                assert(names@.take(i + 1).last() == names@[i as int]);
            }
            if !begins_ph(name) {
                set.push((under(one, name), column_term(name, at)));
                proof! { assert(set@.drop_last() =~= before); }
            }
            i += 1;
        }
        proof! {
            assert(names@.take(i as int) =~= names@);
            assert(lists_carried(*one, names@)) by {
                assert forall|name: Text| #[trigger] is_listed(*one, name) <==> exists|k: int|
                    0 <= k < names@.len() && (#[trigger] names@[k])@ == name by {
                    assert(held.has(name) <==> is_listed(*one, name));
                }
            }
        }
        proof_decl! { let ghost own = set@; }
        let mark = self.mark_of(input, at);
        proof_decl! { let ghost marked = mark; }
        if let Some(mark) = mark {
            set.push((under(one, mark.0.as_str()), mark.1));
        }
        proof! {
            if btree_set_inv(&self.optional) {
                if marked is Some {
                    assert(set@.drop_last() =~= own);
                }
                assert(under_as(*self, input, set@, names@, marked));
            }
        }
        set
    }

    /// The rows of the input of `beside_tables` for a join: what `projected` gives
    /// them, beside every column that they have.
    #[verus_spec(r =>
        requires
            input < self.inputs@.len(),
        ensures
            btree_set_inv(&self.optional) ==> exists|set: Seq<(String, Term)>| #[trigger]
                is_under(*self, input, set) && is_step(r.formal(), "map"@, set_members(plan.formal(), set)),
    )]
    fn beside_own(&self, input: usize, plan: Plan, at: ByteSpan) -> Plan {
        proof_decl! { let ghost from = plan.formal(); }
        let set = self.under_name(input, at);
        proof_decl! { let ghost columns = set@; }
        let made = plan.map(set);
        proof_decl! { let ghost bare = made.formal(); }
        let r = made.at(at, &[]);
        proof! {
            assert(is_node(bare, "map"@, set_members(from, columns)));
            assert(dressed(r.formal(), bare));
        }
        r
    }
}

/// The constant `true`, where the query writes it.
#[verus_spec(r =>
    ensures
        says_true(r),
)]
fn constant_true(at: ByteSpan) -> Term {
    let bare = Term::constant(Constant::Bool(true));
    proof_decl! { let ghost given = bare.formal(); }
    let r = bare.at(at, &[]);
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Const(v)
            && constant_says(Constant::Bool(true).says(), v)) by {
            lemma_dressed_term(r.formal(), given, x);
        }
    }
    r
}

/// A name at the end of some, unless it is one of them.
#[verus_spec(
    ensures
        forall|other: Text| #[trigger] views(final(names)@).contains(other) <==> views(old(names)@).contains(other)
            || other == name@,
)]
fn add_once(names: &mut Vec<String>, name: &str) {
    proof_decl! { let ghost had = names@; }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            names@ == had,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].as_str() == name {
            proof! { assert(views(had)[i as int] == name@); }
            return;
        }
        i += 1;
    }
    names.push(name.to_owned());
    proof! {
        assert(views(names@) =~= views(had).push(name@));
        assert forall|other: Text| #[trigger] views(names@).contains(other) <==> views(had).contains(other)
            || other == name@ by {
            let all = views(had);
            assert(all.push(name@)[all.len() as int] == name@);
            if all.contains(other) {
                let k = choose|k: int| 0 <= k < all.len() && all[k] == other;
                assert(all.push(name@)[k] == other);
            }
        }
    }
}

/// The filters of an input, each where it says that it is written.
#[verus_spec(r =>
    ensures
        input < events.filters@.len() ==> same_tests(
            r@.map_values(|f: (Predicate, ByteSpan)| f.0),
            events.filters@[input as int]@,
        ),
)]
fn filters_of(events: &Events, input: usize, at: ByteSpan) -> Vec<(Predicate, ByteSpan)> {
    let mut out: Vec<(Predicate, ByteSpan)> = Vec::new();
    if input < events.filters.len() {
        let all = &events.filters[input];
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all@.len(),
                out@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] out@[k]).0.formal() == all@[k].formal(),
            decreases all@.len() - i,
        ))]
        while i < all.len() {
            out.push((all[i].again(), place_of(&all[i], at)));
            i += 1;
        }
    }
    out
}

/// Where a filter says that it is written.
#[verus_spec(r =>
    ensures
        r == at || get(filter.formal(), "at"@) == Some(
            formal::Json::List(seq![formal::Json::Int(r.start as int), formal::Json::Int(r.end as int)]),
        ),
)]
fn place_of(filter: &Predicate, at: ByteSpan) -> ByteSpan {
    let Some(said) = crate::form::under(filter.draft(), "at") else {
        return at;
    };
    match places(said) {
        Some(span) => span,
        None => at,
    }
}

/// The rows of the table that has this name.
#[verus_spec(r =>
    ensures
        reads_table(r.formal(), name@),
)]
fn rows_of(name: &str, at: ByteSpan) -> Plan {
    let names = vec![name.to_owned()];
    let made = Plan::source(&names);
    proof_decl! { let ghost bare = made.formal(); }
    let r = made.at(at, &[]);
    proof! {
        assert(names@[0]@ == name@);
        assert(is_node(bare, "source"@, seq![("name"@, formal::Json::Str(name@))]));
        assert(dressed(r.formal(), bare));
    }
    r
}

/// The plan of an input that there is not.
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> p is Source,
)]
fn no_rows(at: ByteSpan) -> Plan {
    let names = vec!["events".to_owned()];
    let made = Plan::source(&names);
    proof_decl! { let ghost bare = made.formal(); }
    let r = made.at(at, &[]);
    proof! {
        assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies p is Source by {
            lemma_dressed_plan(r.formal(), bare, p);
        }
    }
    r
}

// ---- The keys and tests of a join
/// The equalities between `input` and what is already joined.
#[verus_spec(r =>
    ensures
        forall|k: int| 0 <= k < r@.len() ==> of_pair(*events, input, taken@, #[trigger] r@[k]),
        forall|n: int| 0 <= n < events.pairs@.len() && ties(#[trigger] events.pairs@[n], input, taken@)
            ==> exists|k: int| 0 <= k < r@.len() && is_turned(events.pairs@[n], input, taken@, #[trigger] r@[k]),
)]
fn pair_keys(events: &Events, input: usize, taken: &[usize]) -> Vec<(Term, Term)> {
    let mut keys: Vec<(Term, Term)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= events.pairs@.len(),
            forall|k: int| 0 <= k < keys@.len() ==> of_pair(*events, input, taken@, #[trigger] keys@[k]),
            forall|n: int| 0 <= n < i && ties(#[trigger] events.pairs@[n], input, taken@)
                ==> exists|k: int| 0 <= k < keys@.len() && is_turned(events.pairs@[n], input, taken@, #[trigger] keys@[k]),
        decreases events.pairs@.len() - i,
    ))]
    while i < events.pairs.len() {
        let pair = &events.pairs[i];
        let found = if pair.right == input && has_input(taken, pair.left) {
            Some((pair.terms.0.again(), pair.terms.1.again()))
        } else if pair.left == input && has_input(taken, pair.right) {
            Some((pair.terms.1.again(), pair.terms.0.again()))
        } else {
            None
        };
        proof_decl! { let ghost (before, key) = (keys@, found); }
        if let Some(found) = found {
            keys.push(found);
        }
        proof! {
            assert forall|k: int| 0 <= k < before.len() implies keys@[k] == #[trigger] before[k] by {}
            if key is Some {
                assert(keys@[before.len() as int] == key->0);
                assert(is_turned(events.pairs@[i as int], input, taken@, key->0));
            }
            assert forall|n: int| 0 <= n < i + 1 && ties(#[trigger] events.pairs@[n], input, taken@)
                implies exists|k: int| 0 <= k < keys@.len() && is_turned(events.pairs@[n], input, taken@, #[trigger] keys@[k]) by {
                if n < i {
                    let k = choose|k: int| 0 <= k < before.len() && is_turned(events.pairs@[n], input, taken@, #[trigger] before[k]);
                    assert(keys@[k] == before[k]);
                } else {
                    assert(is_turned(events.pairs@[n], input, taken@, keys@[before.len() as int]));
                }
            }
        }
        i += 1;
    }
    keys
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// Whether a variable is one that `input` and one of `taken` have by conditions of their
    /// own.
    #[verus_spec(r =>
        ensures
            btree_map_inv(&found.by) ==> r == shares(*found, input, taken@),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::collapsible_if, reason = "Verus reads no let chains")
    )]
    pub(super) fn is_shared(found: &Placeholder, input: usize, taken: &[usize]) -> bool {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        let Some(by) = found.by.get(&input) else {
            return false;
        };
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= taken@.len(),
                btree_map_inv(&found.by) ==> found.by@.contains_key(input) && found.by@[input] == *by,
                btree_map_inv(&found.by) ==> forall|k: int| 0 <= k < i ==> !(found.by@.contains_key(#[trigger] taken@[k])
                    && found.by@[taken@[k]] != found.by@[input]),
            decreases taken@.len() - i,
        ))]
        while i < taken.len() {
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
            }
            if let Some(other) = found.by.get(&taken[i]) {
                if *other != *by {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// Whether every input that has a variable may be absent.
    #[verus_spec(r =>
        ensures
            btree_set_inv(&self.optional) ==> r == all_lack(*self, *found),
    )]
    pub(super) fn all_may_lack(&self, found: &Placeholder) -> bool {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= found.inputs@.len(),
                btree_set_inv(&self.optional) ==> forall|k: int| 0 <= k < i ==> self.optional@.contains(#[trigger] found.inputs@[k]),
            decreases found.inputs@.len() - i,
        ))]
        while i < found.inputs.len() {
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
            }
            if !self.optional.contains(&found.inputs[i]) {
                return false;
            }
            i += 1;
        }
        true
    }

    /// The variables `input` shares with what is already joined, but one that the
    /// same condition makes of others on each of them: it is equal where those
    /// are. One that only events have that may be absent is no key: see
    /// [`Self::chains`].
    #[verus_spec(r =>
        ensures
            none_alone(*self) ==> {
                &&& forall|k: int| 0 <= k < r@.len() ==> by_placeholder(*self, input, taken@, #[trigger] r@[k])
                &&& forall|n: int| 0 <= n < self.placeholders.entries().len()
                    && shares((#[trigger] self.placeholders.entries()[n]).1, input, taken@)
                    ==> exists|k: int| 0 <= k < r@.len() && is_column(*self, self.placeholders.entries()[n].0@, #[trigger] r@[k])
            },
    )]
    fn placeholder_keys(&self, input: usize, taken: &[usize], at: ByteSpan) -> Vec<(Term, Term)> {
        let mut keys: Vec<(Term, Term)> = Vec::new();
        let every = self.all_optional();
        let all = self.placeholders.all();
        proof_decl! {
            let ghost right = none_alone(*self);
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all@.len(),
                all@ == self.placeholders.entries(),
                right == none_alone(*self),
                right ==> forall|k: int| 0 <= k < keys@.len() ==> by_placeholder(*self, input, taken@, #[trigger] keys@[k]),
                right ==> forall|n: int| 0 <= n < i && shares((#[trigger] all@[n]).1, input, taken@)
                    ==> exists|k: int| 0 <= k < keys@.len() && is_column(*self, all@[n].0@, #[trigger] keys@[k]),
            decreases all@.len() - i,
        ))]
        while i < all.len() {
            let (name, found) = &all[i];
            proof_decl! { let ghost before = keys@; }
            proof! {
                if right {
                    assert(kept_well(self.placeholders.entries()[i as int].1));
                    lemma_shared_held(*self, i as int, input, taken@);
                }
            }
            if Self::is_shared(found, input, taken) && (every || !self.all_may_lack(found)) {
                let key = self.placeholder_column(name.as_str(), at);
                keys.push((key.again(), key));
            }
            proof! {
                if right {
                    assert forall|k: int| 0 <= k < before.len() implies keys@[k] == #[trigger] before[k] by {}
                    let last = before.len() as int;
                    if shares(all@[i as int].1, input, taken@) {
                        assert(is_column(*self, all@[i as int].0@, keys@[last]));
                    }
                    assert forall|k: int| 0 <= k < keys@.len() implies by_placeholder(*self, input, taken@, #[trigger] keys@[k]) by {
                        if k < last {
                            assert(keys@[k] == before[k]);
                        } else {
                            assert(is_column(*self, self.placeholders.entries()[i as int].0@, keys@[k]));
                        }
                    }
                    assert forall|n: int| 0 <= n < i + 1 && shares((#[trigger] all@[n]).1, input, taken@)
                        implies exists|k: int| 0 <= k < keys@.len() && is_column(*self, all@[n].0@, #[trigger] keys@[k]) by {
                        if n < i {
                            let k = choose|k: int| 0 <= k < before.len() && is_column(*self, all@[n].0@, #[trigger] before[k]);
                            assert(keys@[k] == before[k]);
                        } else {
                            assert(is_column(*self, all@[n].0@, keys@[last]));
                        }
                    }
                }
            }
            i += 1;
        }
        keys
    }

    /// The column of a placeholder, as a key of a join.
    #[verus_spec(r =>
        ensures
            has_column(*self, r, name@),
    )]
    fn placeholder_column(&self, name: &str, at: ByteSpan) -> Term {
        let mut column = "$ph.".to_owned();
        column.push_str(name);
        let key = super::carried::column_term(column.as_str(), at);
        proof_decl! { let ghost first = key; }
        let r = self.search_key(key, self.typed_placeholder(name), at);
        proof! {
            assert(column@ =~= "$ph."@ + name@);
            if self.profile.says().language == "yaral"@ {
                assert forall|w: World, s: Scope| keeps_case(*self, w) implies worth(w, r, s, #[trigger] held_in(w, s, name@)) by {
                    super::carried::lemma_field_gives(w, first, "$ph."@ + name@, s);
                    assert(worth(w, first, s, held_in(w, s, name@)));
                }
            }
        }
        r
    }

    /// The start of the window as a key of the join of `input` with some others, where both it
    /// and one of those have a time.
    #[verus_spec(r =>
        ensures
            match r {
                Some(key) => window matches Some(w) && in_blocks(*w) && of_window(*self, input, taken@, key),
                None => window matches Some(w) && in_blocks(*w) ==> !events_at(*self, input as int)
                    || forall|k: int| 0 <= k < taken@.len() ==> !events_at(*self, #[trigger] taken@[k] as int),
            },
    )]
    fn window_key(
        &self,
        window: Option<&Window>,
        input: usize,
        taken: &[usize],
        at: ByteSpan,
    ) -> Option<(Term, Term)> {
        let of = window?;
        if !matches!(of.kind, WindowKind::Tumbling | WindowKind::Hop) || !self.has_time(input) {
            return None;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= taken@.len(),
                window == Some(of),
                in_blocks(*of),
                may_time(*self, input as int),
                forall|k: int| 0 <= k < i ==> !events_at(*self, #[trigger] taken@[k] as int),
            decreases taken@.len() - i,
        ))]
        while i < taken.len() {
            let first = taken[i];
            if self.has_time(first) {
                let (l, r) = (
                    self.named(first, "$ws", Ctx::Above),
                    self.named(input, "$ws", Ctx::Above),
                );
                let (left, right) = (l.again().at(at, &[]), r.again().at(at, &[]));
                proof! {
                    super::columns::lemma_placed(left, l, read_term(*self, first as int, "$ws"@, Ctx::Above));
                    super::columns::lemma_placed(right, r, read_term(*self, input as int, "$ws"@, Ctx::Above));
                    assert(taken@[i as int] == first);
                    assert(of_window(*self, input, taken@, (left, right)));
                }
                return Some((left, right));
            }
            i += 1;
        }
        None
    }

    /// The time between an event and the pivot of a sliding window.
    #[verus_spec(r =>
        ensures
            slides_from(*self, *window, pivot, other, right, r),
    )]
    pub(super) fn sliding(
        &self,
        window: &Window,
        pivot: usize,
        other: usize,
        right: usize,
    ) -> Predicate {
        let at = self.session.place(window.at);
        let ctx = Ctx::Where { right };
        let (p, t) = (
            self.named(pivot, "$time", ctx),
            self.named(other, "$time", ctx),
        );
        let pivot_time = p.again().at(at, &[]);
        let time = t.again().at(at, &[]);
        proof! {
            super::columns::lemma_placed(pivot_time, p, read_term(*self, pivot as int, "$time"@, ctx));
            super::columns::lemma_placed(time, t, read_term(*self, other as int, "$time"@, ctx));
        }
        let after = matches!(window.kind, WindowKind::After(_));
        let why = self.profile.unknown("window_edges");
        if other < self.inputs.len() && matches!(self.inputs[other].source, Source::Detections) {
            let first = self.named(other, "$ws", ctx).at(at, &[]);
            let last = self.named(other, "$we", ctx).at(at, &[]);
            return super::overlapped::beside_pivot(&pivot_time, (&first, &last), window, &why, at);
        }
        let r = slides(&pivot_time, &time, window.seconds, after, &why, at);
        proof! {
            assert(why.name() =~= open_name(*self, "window_edges"@));
            assert(super::sliding::slid(
                r,
                pivot_time,
                time,
                window.seconds as int,
                window.kind is After,
                open_name(*self, "window_edges"@),
            ));
        }
        r
    }

    /// An entity applies at the time of an event: `stages::events::applies_at`, on a row whose
    /// columns hold the event's time and the ends of the entity's interval ([`interval_row`]).
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, t: int, entity: Record|
                #![trigger interval_row(*self, w, s, graph, event, right, t, entity)]
                interval_row(*self, w, s, graph, event, right, t, entity) ==> true_when(
                    w,
                    r,
                    s,
                    applies_at(entity, t),
                ),
    )]
    fn interval(&self, graph: usize, event: usize, right: usize) -> Predicate {
        let at = self.place_of_input(graph);
        let ctx = Ctx::Where { right };
        let time = self.read_placed(event, "$time", ctx, at);
        let from = self.read_placed(graph, "metadata.interval.start_time", ctx, at);
        let seconds = self.read_placed(graph, "metadata.interval.start_time.seconds", ctx, at);
        let nanos = self.read_placed(graph, "metadata.interval.start_time.nanos", ctx, at);
        proof_decl! { let ghost low = (from, seconds, nanos); }
        let start = super::overlapped::instant_of(from, seconds, nanos, at);
        let until = self.read_placed(graph, "metadata.interval.end_time", ctx, at);
        let seconds = self.read_placed(graph, "metadata.interval.end_time.seconds", ctx, at);
        let nanos = self.read_placed(graph, "metadata.interval.end_time.nanos", ctx, at);
        proof_decl! { let ghost high = (until, seconds, nanos); }
        let end = super::overlapped::instant_of(until, seconds, nanos, at);
        let r = in_interval(&time, &start, &end, at);
        proof! {
            assert forall|w: World, s: Scope, t: int, entity: Record|
                #![trigger interval_row(*self, w, s, graph, event, right, t, entity)]
                interval_row(*self, w, s, graph, event, right, t, entity) implies true_when(
                w,
                r,
                s,
                applies_at(entity, t),
            ) by {
                let a = end_of(entity, "start_time"@);
                let b = end_of(entity, "end_time"@);
                reveal_strlit("metadata.interval.");
                reveal_strlit("start_time");
                reveal_strlit("end_time");
                reveal_strlit("metadata.interval.start_time");
                reveal_strlit("metadata.interval.end_time");
                reveal_strlit("metadata.interval.start_time.seconds");
                reveal_strlit("metadata.interval.start_time.nanos");
                reveal_strlit("metadata.interval.end_time.seconds");
                reveal_strlit("metadata.interval.end_time.nanos");
                reveal_strlit(".seconds");
                reveal_strlit(".nanos");
                assert("metadata.interval."@ + "start_time"@ =~= "metadata.interval.start_time"@);
                assert("metadata.interval."@ + "end_time"@ =~= "metadata.interval.end_time"@);
                assert("metadata.interval.start_time"@ + ".seconds"@ =~= "metadata.interval.start_time.seconds"@);
                assert("metadata.interval.start_time"@ + ".nanos"@ =~= "metadata.interval.start_time.nanos"@);
                assert("metadata.interval.end_time"@ + ".seconds"@ =~= "metadata.interval.end_time.seconds"@);
                assert("metadata.interval.end_time"@ + ".nanos"@ =~= "metadata.interval.end_time.nanos"@);
                let (x, y) = (said_of(a), said_of(b));
                assert(three_worth(w, s, low.0, a, low.1, part_of_time(a, "seconds"@), low.2, part_of_time(a, "nanos"@)));
                assert(three_worth(w, s, high.0, b, high.1, part_of_time(b, "seconds"@), high.2, part_of_time(b, "nanos"@)));
                assert(worth(w, start, s, x));
                assert(worth(w, end, s, y));
                assert(interval_worth(w, s, time, t, start, x, end, y));
                assert(is_within(t, x, y) == applies_at(entity, t));
            }
        }
        r
    }

    /// The column of an input where a condition of a join reads it, and where the query writes
    /// the condition.
    #[verus_spec(r =>
        ensures
            reads(r, read_term(*self, input as int, name@, ctx)),
    )]
    fn read_placed(&self, input: usize, name: &str, ctx: Ctx, at: ByteSpan) -> Term {
        let made = self.named(input, name, ctx);
        let r = made.again().at(at, &[]);
        proof! { super::columns::lemma_placed(r, made, read_term(*self, input as int, name@, ctx)); }
        r
    }

    /// Where the query names an input.
    // unproved(no-promise): it says where the query writes a part, which no value depends on
    #[verus_spec]
    fn place_of_input(&self, input: usize) -> ByteSpan {
        let at = if input < self.inputs.len() {
            self.inputs[input].at
        } else {
            ByteSpan { start: 0, end: 0 }
        };
        self.session.place(at)
    }

    /// When an entity has to hold at the time of an event of the row. Where the
    /// two share nothing, and the entity shares something with another that has
    /// a time and has to be there, no page says whether it has to. An entity that
    /// shares nothing with any such event is held to each.
    #[verus_spec(r =>
        ensures
            kept(*self, *events) ==> exists|another: bool|
                #![trigger met_another(*self, *events, graph, another)]
                {
                    &&& met_another(*self, *events, graph, another)
                    &&& forall|w: World, s: Scope, t: int, entity: Record|
                        #![trigger interval_row(*self, w, s, graph, event, right, t, entity)]
                        interval_row(*self, w, s, graph, event, right, t, entity) ==> true_when(
                            w,
                            r,
                            s,
                            applies_at(entity, t) || (!meets_said(*self, *events, graph, event)
                                && another && second(w.env, open_name(*self, "interval_events"@))),
                        )
                },
    )]
    pub(super) fn held(
        &self,
        events: &Events,
        graph: usize,
        event: usize,
        right: usize,
    ) -> Predicate {
        let holds = self.interval(graph, event, right);
        let met = self.meets(events, graph, event);
        let another = !met && self.meets_another(events, graph);
        if !another {
            proof! {
                if kept(*self, *events) {
                    assert(met == meets_said(*self, *events, graph, event));
                    if met {
                        lemma_met_either(*self, *events, graph);
                        let b = choose|b: bool| met_another(*self, *events, graph, b);
                        assert(met_another(*self, *events, graph, b));
                    } else {
                        assert(met_another(*self, *events, graph, false));
                    }
                }
            }
            return holds;
        }
        let at = self.place_of_input(graph);
        let literal = Predicate::literal(Truth::True);
        proof_decl! { let ghost bare = literal.formal(); }
        let nothing = literal.at(at, &[]);
        let why = self.profile.unknown("interval_events");
        proof_decl! { let ghost (yes, no) = (holds, nothing); }
        let open = Predicate::open(&why, holds, nothing);
        proof_decl! { let ghost node = open.formal(); }
        let r = open.at(at, &[]);
        proof! {
            if kept(*self, *events) {
                assert(met_another(*self, *events, graph, true));
                assert(why.name() =~= open_name(*self, "interval_events"@));
                assert forall|w: World, s: Scope, t: int, entity: Record|
                    #![trigger interval_row(*self, w, s, graph, event, right, t, entity)]
                    interval_row(*self, w, s, graph, event, right, t, entity) implies true_when(
                    w,
                    r,
                    s,
                    applies_at(entity, t) || second(w.env, open_name(*self, "interval_events"@)),
                ) by {
                    let a = applies_at(entity, t);
                    let b = second(w.env, why.name());
                    assert(true_when(w, yes, s, a));
                    assert forall|q: means::Predicate| #[trigger] says(no.formal(), q) implies tells(w, q, s, true) by {
                        lemma_dressed(no.formal(), bare, q);
                        lemma_literal_tells(w, Truth::True, s);
                    }
                    assert forall|q: means::Predicate| #[trigger] says(r.formal(), q) implies tells(
                        w,
                        q,
                        s,
                        a || b,
                    ) by {
                        lemma_dressed(r.formal(), node, q);
                        lemma_open_tells(w, q->Open_0, s, a, true);
                    }
                }
            }
        }
        r
    }

    /// Whether an entity shares something with an event that has to be there.
    #[verus_spec(r =>
        ensures
            kept(*self, *events) ==> met_another(*self, *events, graph, r),
    )]
    fn meets_another(&self, events: &Events, graph: usize) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.inputs@.len(),
                kept(*self, *events) ==> forall|k: int|
                    0 <= k < i && #[trigger] events_at(*self, k) && !self.optional@.contains(
                        k as usize,
                    ) ==> !meets_said(*self, *events, graph, k as usize),
            decreases self.inputs@.len() - i,
        ))]
        while i < self.inputs.len() {
            proof! {
                broadcast use
                    vstd::std_specs::btree::group_btree_axioms,
                    vstd::laws_cmp::group_laws_cmp,
                ;
            }
            if self.has_time(i) && !self.optional.contains(&i) && self.meets(events, graph, i) {
                proof! {
                    assert(may_time(*self, i as int));
                    assert(btree_set_inv(&self.optional) ==> !self.optional@.contains(i)) by {
                        broadcast use
                            vstd::std_specs::btree::group_btree_axioms,
                            vstd::laws_cmp::group_laws_cmp,
                        ;
                    }
                }
                return true;
            }
            i += 1;
        }
        false
    }

    /// The times in which entities have to hold, as far as the join of `input`
    /// with those `taken` can test them. Two that may both be absent are tested
    /// with their group: see [`Self::chains`].
    #[verus_spec(r =>
        ensures
            r@.len() > 0 ==> exists|k: int| 0 <= k < taken@.len() && entity_with(*self, input, #[trigger] taken@[k]),
    )]
    fn intervals(&self, events: &Events, input: usize, taken: &[usize]) -> Vec<Predicate> {
        let mut out: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= taken@.len(),
                out@.len() > 0 ==> exists|k: int| 0 <= k < taken@.len() && entity_with(*self, input, #[trigger] taken@[k]),
            decreases taken@.len() - i,
        ))]
        while i < taken.len() {
            let other = taken[i];
            let both_absent = self.optional.contains(&input) && self.optional.contains(&other);
            if let Some((entity, event)) = self.timed_pair(input, other) {
                proof! { assert(entity_with(*self, input, taken@[i as int])); }
                if !both_absent {
                    out.push(self.held(events, entity, event, input));
                }
            }
            i += 1;
        }
        out
    }
}

/// Whether a time is in an interval: from its start and before its end. One that is not there
/// bounds nothing.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, t: int, a: Value, b: Value|
            #![trigger interval_worth(w, s, *time, t, *start, a, *end, b)]
            interval_worth(w, s, *time, t, *start, a, *end, b) ==> true_when(
                w,
                r,
                s,
                is_within(t, a, b),
            ),
)]
fn in_interval(time: &Term, start: &Term, end: &Term, at: ByteSpan) -> Predicate {
    let low_made = time_test(time, Op::Ge, start, at);
    let high_made = time_test(time, Op::Lt, end, at);
    let no_start = unset(start, at);
    let no_end = unset(end, at);
    let lows = vec![no_start, low_made];
    proof_decl! { let ghost first = lows@; }
    let low_some = Predicate::some_of(lows);
    proof_decl! { let ghost low_bare = low_some.formal(); }
    let low = low_some.at(at, &[]);
    let highs = vec![no_end, high_made];
    proof_decl! { let ghost second = highs@; }
    let high_some = Predicate::some_of(highs);
    proof_decl! { let ghost high_bare = high_some.formal(); }
    let high = high_some.at(at, &[]);
    let both = vec![low, high];
    proof_decl! { let ghost of = both@; }
    let bare = Predicate::all(both);
    proof_decl! { let ghost whole = bare.formal(); }
    let r = bare.at(at, &[]);
    proof! {
        assert(first =~= seq![no_start, low_made]);
        assert(second =~= seq![no_end, high_made]);
        assert(of =~= seq![low, high]);
        assert forall|w: World, s: Scope, t: int, a: Value, b: Value|
            #![trigger interval_worth(w, s, *time, t, *start, a, *end, b)]
            interval_worth(w, s, *time, t, *start, a, *end, b) implies true_when(w, r, s, is_within(t, a, b)) by {
            let from = a matches Value::Time(x) ==> x <= t;
            let to = b matches Value::Time(y) ==> t < y;
            lemma_unset_tells(w, no_start, *start, s, a);
            lemma_unset_tells(w, no_end, *end, s, b);
            assert(true_when(w, low_made, s, a matches Value::Time(x) && x <= t));
            assert(true_when(w, high_made, s, b matches Value::Time(y) && t < y));
            lemma_either_tells(w, low, low_bare, no_start, low_made, s, a is Missing, a matches Value::Time(x) && x <= t);
            lemma_either_tells(w, high, high_bare, no_end, high_made, s, b is Missing, b matches Value::Time(y) && t < y);
            let hold = seq![from, to];
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, is_within(t, a, b)) by {
                lemma_dressed(r.formal(), whole, p);
                let ps = p->All_0;
                assert(says(of[0].formal(), ps[0]) && says(of[1].formal(), ps[1]));
                assert(true_when(w, low, s, from));
                assert(true_when(w, high, s, to));
                crate::told::lemma_all_tells(w, ps, s, hold);
                assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (hold[0] && hold[1]));
            }
        }
    }
    r
}

/// Whether a time is from another, or before it, as `op` says.
#[verus_spec(r =>
    requires
        op is Ge || op is Lt,
    ensures
        forall|w: World, s: Scope, t: int, b: Value|
            #![trigger worth(w, *time, s, Value::Time(t)), worth(w, *bound, s, b)]
            worth(w, *time, s, Value::Time(t)) && worth(w, *bound, s, b) && (b is Missing || b is Time)
                ==> true_when(w, r, s, b matches Value::Time(x) && if op is Ge {
                    x <= t
                } else {
                    t < x
                }),
)]
fn time_test(time: &Term, op: Op, bound: &Term, at: ByteSpan) -> Predicate {
    proof_decl! { let ghost sign = op; }
    let values = vec![bound.again()];
    proof_decl! { let ghost of = values@; }
    let bare = Predicate::test(time.again(), op, values, Truth::False);
    proof_decl! { let ghost first = bare.formal(); }
    let converted = bare.converted(crate::words::As::Time);
    proof_decl! { let ghost second = converted.formal(); }
    let r = converted.at(at, &[]);
    proof! {
        assert forall|w: World, s: Scope, t: int, b: Value|
            #![trigger worth(w, *time, s, Value::Time(t)), worth(w, *bound, s, b)]
            worth(w, *time, s, Value::Time(t)) && worth(w, *bound, s, b) && (b is Missing || b is Time)
            implies true_when(w, r, s, b matches Value::Time(x) && if sign is Ge { x <= t } else { t < x }) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                w,
                p,
                s,
                b matches Value::Time(x) && if sign is Ge { x <= t } else { t < x },
            ) by {
                lemma_dressed(r.formal(), second, p);
                assert(of[0].formal() == bound.formal());
                lemma_time_tells(w, first, second, *time, sign, of, p, s, t, b);
            }
        }
    }
    r
}

verus! {

/// What the conversion to a time of a test of a time against one value tells.
proof fn lemma_time_tells(
    w: World,
    first: formal::Json,
    j: formal::Json,
    time: Term,
    op: Op,
    values: Seq<Term>,
    p: means::Predicate,
    s: Scope,
    t: int,
    b: Value,
)
    requires
        op is Ge || op is Lt,
        values.len() == 1,
        compares(first, time.formal(), op, each(values), Truth::False.formal()),
        put_in(first, "as"@, crate::words::As::Time.formal(), j),
        says(j, p),
        worth(w, time, s, Value::Time(t)),
        forall|x: means::Term| #[trigger]
            says_term(each(values)->List_0[0], x) ==> gives(w, x, s, b),
        b is Missing || b is Time,
    ensures
        tells(
            w,
            p,
            s,
            b matches Value::Time(x) && if op is Ge {
                x <= t
            } else {
                t < x
            },
        ),
{
    reveal_strlit("as");
    reveal_strlit("match");
    reveal_strlit("elements");
    reveal_strlit("negated");
    reveal_strlit("both_missing");
    assert(first is Object);
    crate::made::lemma_plain_options(first, time.formal(), op, each(values), Truth::False.formal());
    assert forall|k: Seq<char>| !crate::made::put_later(k) implies #[trigger] get(j, k) == get(
        first,
        k,
    ) by {
        assert(k != "as"@);
    }
    crate::made::lemma_test(first, j, time.formal(), op, each(values), Truth::False.formal(), p);
    Truth::False.lemma_reads();
    crate::words::As::Time.lemma_reads();
    let test = p->Test_0;
    assert(test.convert == Some(means::Choice::Set(crate::words::As::Time)));
    assert(says_term(each(values)->List_0[0], test.values[0]));
    assert(gives(w, test.test, s, Value::Time(t)));
    let given = seq![b];
    lemma_test_tells(w, test, s, Value::Time(t), given);
    let all = listed(one(Value::Time(t)));
    assert(all =~= seq![Value::Time(t)]);
    let holds = b matches Value::Time(x) && if op is Ge {
        x <= t
    } else {
        t < x
    };
    assert(meets(w, test, Value::Time(t), b) == holds) by {
        assert(one(Value::Time(t)) == Value::Time(t));
        assert(one(b) == b);
        assert(cast(Value::Time(t), Kind::Time, None, Fraction::Cut) == Value::Time(t));
        if b is Time {
            let x = b->Time_0;
            assert(cast(b, Kind::Time, None, Fraction::Cut) == b);
            assert(key(Value::Time(t)) == Key::Time(t));
            assert(key(b) == Key::Time(x));
            assert(folded(taken(w.env, test.case), Value::Time(t)) == Value::Time(t));
            assert(folded(taken(w.env, test.case), b) == b);
        }
    }
    assert((exists|i: int, j: int|
        0 <= i < all.len() && 0 <= j < given.len() && #[trigger] meets(w, test, all[i], given[j]))
        == holds) by {
        if holds {
            assert(meets(w, test, all[0], given[0]));
        }
    }
}

/// So a time with no end at that side is told by `unset`.
proof fn lemma_unset_tells(w: World, r: Predicate, value: Term, s: Scope, v: Value)
    requires
        is_unset(r, value),
        worth(w, value, s, v),
        v is Missing || v is Time,
    ensures
        true_when(w, r, s, v is Missing),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        s,
        v is Missing,
    ) by {
        let q = p->Not_0;
        let x = (*q)->Present_0;
        assert(gives(w, x, s, v));
        crate::told::lemma_not_present_tells(w, x, s, v);
        assert(there_is(v) == !(v is Missing));
    }
}

/// `some_of` two holds when one does.
proof fn lemma_either_tells(
    w: World,
    r: Predicate,
    bare: formal::Json,
    one: Predicate,
    other: Predicate,
    s: Scope,
    a: bool,
    b: bool,
)
    requires
        dressed(r.formal(), bare),
        forall|p: means::Predicate| #[trigger]
            says(bare, p) ==> (p matches means::Predicate::Any(ps) && each_says(
                seq![one, other],
                ps,
            )),
        true_when(w, one, s, a),
        true_when(w, other, s, b),
    ensures
        true_when(w, r, s, a || b),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        s,
        a || b,
    ) by {
        lemma_dressed(r.formal(), bare, p);
        let ps = p->Any_0;
        let of = seq![one, other];
        assert(says(of[0].formal(), ps[0]) && says(of[1].formal(), ps[1]));
        let hold = seq![a, b];
        crate::told::lemma_any_tells(w, ps, s, hold);
        assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (a || b)) by {
            if a {
                assert(hold[0]);
            }
            if b {
                assert(hold[1]);
            }
        }
    }
}

} // verus!
/// Whether a value is not there.
#[verus_spec(r =>
    ensures
        is_unset(r, *value),
)]
fn unset(value: &Term, at: ByteSpan) -> Predicate {
    let present = Predicate::present(value.again());
    let there = present.again().at(at, &[]);
    let not = Predicate::not(there.again());
    let r = not.again().at(at, &[]);
    proof! {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies (p matches means::Predicate::Not(q)
            && (*q matches means::Predicate::Present(x, empty) && says_term(value.formal(), x)
            && empty == means::Choice::Set(false))) by {
            lemma_dressed(r.formal(), not.formal(), p);
            match p {
                means::Predicate::Not(q) => {
                    lemma_dressed(there.formal(), present.formal(), *q);
                },
                _ => {},
            }
        }
    }
    r
}

// ---- The joins
#[verus_verify]
impl Lowering<'_, '_> {
    /// The inputs joined, in order, each with the conditions of its join. An
    /// input's columns are those that something read before this, and all that it
    /// has where `beside_tables` names it, which only a search's can be.
    #[verus_spec(r =>
        ensures
            !self.search && joins@.len() == 1 && joins@[0]@.len() == 1 && all_there(*self) && events_sized(*self, *events)
                && joins@[0]@[0]@.len() > 0
                && (forall|i: int| 0 <= i < joins@[0]@[0]@.len() ==> (#[trigger] joins@[0]@[0]@[i]).0 < self.inputs@.len())
                ==> exists|links: Seq<Link>| #[trigger]
                    joined_as(*self, *events, window_of(window), joins@[0]@[0]@, links)
                        && spine(r.formal(), links, links.len() as int),
            !self.search && stand_apart(*self, joins@) && none_alone(*self) && !is_full(*self)
                && events_sized(*self, *events)
                ==> exists|apart: Apart| #[trigger] joined_apart_as(*self, *events, window_of(window), joins@, r.formal(), apart),
    )]
    pub(super) fn joined(
        &self,
        events: &Events,
        window: Option<&Window>,
        order: &[usize],
        joins: Vec<Vec<Chain>>,
    ) -> Plan {
        let at = self.place_of_input(0);
        let mut plans: Vec<Plan> = Vec::new();
        let beside = self.beside_tables();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                plans@.len() <= self.inputs@.len(),
                beside is Some ==> self.search,
                !self.search && events_sized(*self, *events) ==> forall|i: int| 0 <= i < plans@.len() ==> plan_of(
                    *self, *events, window_of(window), i, (#[trigger] plans@[i]).formal()),
            decreases self.inputs@.len() - plans@.len(),
        ))]
        while plans.len() < self.inputs.len() {
            let input = plans.len();
            let plan = self.input_plan(input, events, window);
            proof_decl! { let ghost below = plan.formal(); }
            let whole = if beside == Some(input) {
                self.beside_own(input, plan, at)
            } else {
                self.projected(input, plan, events, at)
            };
            proof! {
                if !self.search && events_sized(*self, *events) {
                    let base = choose|base: formal::Json| #[trigger] input_over(*self, *events, window_of(window), input as int, below, base);
                    assert(plan_of(*self, *events, window_of(window), input as int, whole.formal()));
                }
            }
            plans.push(whole);
        }
        if joins.len() == 1 && joins[0].len() == 1 && !self.all_optional() {
            let none: Vec<usize> = Vec::new();
            let made = self.chained(
                None,
                &joins[0][0],
                none.as_slice(),
                plans.as_slice(),
                events,
                window,
            );
            proof! {
                if all_there(*self) {
                    lemma_there_none_alone(*self);
                    if joins@[0]@[0]@.len() > 0
                        && (forall|i: int| 0 <= i < joins@[0]@[0]@.len() ==> (#[trigger] joins@[0]@[0]@[i]).0 < self.inputs@.len()) {
                        assert(all_need(*self, joins@[0]@[0]@));
                    }
                }
                if !self.search && all_there(*self) && events_sized(*self, *events) && joins@[0]@[0]@.len() > 0
                    && (forall|i: int| 0 <= i < joins@[0]@[0]@.len() ==> (#[trigger] joins@[0]@[0]@[i]).0 < self.inputs@.len()) {
                    let chain = joins@[0]@[0]@;
                    let links = choose|links: Seq<Link>| #[trigger] chain_links(*self, *events, window_of(window), plans@, chain, links)
                        && spine(made->0.formal(), links, links.len() as int);
                    assert(joined_as(*self, *events, window_of(window), chain, links)) by {
                        assert forall|i: int| 0 <= i < links.len() implies plan_of(
                            *self, *events, window_of(window), chain[i].0 as int, (#[trigger] links[i]).plan) by {
                            assert(link_of(*self, *events, window_of(window), plans@, chain, i, links[i]));
                        }
                    }
                }
            }
            return match made {
                Some(made) => made,
                None => no_rows(at),
            };
        }
        self.joined_apart(events, window, order, joins, &plans, at)
    }

    /// The same where events may be absent: in several orders, all of whose rows together are
    /// what the next joins have.
    #[verus_spec(r =>
        ensures
            stand_apart(*self, joins@) && none_alone(*self) && !is_full(*self) && plans@.len() == self.inputs@.len()
                && (forall|i: int| 0 <= i < plans@.len() ==> plan_of(
                    *self, *events, window_of(window), i, (#[trigger] plans@[i]).formal()))
                ==> exists|apart: Apart| #[trigger] joined_apart_as(*self, *events, window_of(window), joins@, r.formal(), apart),
    )]
    fn joined_apart(
        &self,
        events: &Events,
        window: Option<&Window>,
        order: &[usize],
        joins: Vec<Vec<Chain>>,
        plans: &[Plan],
        at: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost of = window_of(window);
            let ghost right = stand_apart(*self, joins@) && none_alone(*self) && !is_full(*self)
                && plans@.len() == self.inputs@.len() && (forall|i: int| 0 <= i < plans@.len() ==> plan_of(
                    *self, *events, of, i, (#[trigger] plans@[i]).formal()));
            let ghost mut apart: Apart = Apart { first: arbitrary(), links: Seq::empty(), lasts: Seq::empty(), ones: Seq::empty() };
        }
        let mut taken: Vec<usize> = Vec::new();
        let mut result: Option<Plan> = None;
        let mut g = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                g <= joins@.len(),
                of == window_of(window),
                right ==> stand_apart(*self, joins@) && none_alone(*self) && !is_full(*self)
                    && plans@.len() == self.inputs@.len() && (forall|i: int| 0 <= i < plans@.len() ==> plan_of(
                        *self, *events, of, i, (#[trigger] plans@[i]).formal())),
                result is Some ==> taken@.len() > 0,
                right ==> taken@ == taken_at(joins@, g as int),
                right ==> (g == 0 ==> result is None) && (g > 0 ==> result is Some
                    && apart_upto(*self, *events, of, joins@, result->0.formal(), apart, g - 1)),
            decreases joins@.len() - g,
        ))]
        while g < joins.len() {
            let chains = &joins[g];
            proof_decl! { let ghost (start, had) = (result, apart); }
            let made = if chains.len() == 1 {
                self.chained(result, &chains[0], taken.as_slice(), plans, events, window)
            } else {
                self.joined_around(result, chains, taken.as_slice(), plans, events, window, at)
            };
            add_inputs(&mut taken, chains);
            proof! {
                if right {
                    if g == 0 {
                        let links = choose|links: Seq<Link>| #[trigger] chain_links(*self, *events, of, plans@, joins@[0]@[0]@, links)
                            && spine(made->0.formal(), links, links.len() as int);
                        apart = Apart { first: made->0.formal(), links: links, lasts: Seq::empty(), ones: Seq::empty() };
                        let chain = joins@[0]@[0]@;
                        assert(joined_as(*self, *events, of, chain, links)) by {
                            assert forall|i: int| 0 <= i < links.len() implies link_on(*self, *events, of, chain, i, #[trigger] links[i])
                                && plan_of(*self, *events, of, chain[i].0 as int, links[i].plan) by {
                                assert(link_of(*self, *events, of, plans@, chain, i, links[i]));
                            }
                        }
                    } else {
                        let one = joins@[g as int]@[0]@[0];
                        assert(is_lone(*self, joins@[g as int]));
                        let link = choose|link: Link| #[trigger] joined_by(
                            *self, *events, of, one.0, one.1@, taken_at(joins@, g as int),
                            (made->0.formal(), start->0.formal(), plans@[one.0 as int].formal()), link);
                        apart = Apart { lasts: had.lasts.push(link), ones: had.ones.push(self.inputs@[one.0 as int]), ..had };
                        lemma_apart_more(*self, *events, of, joins@, start->0.formal(), made->0.formal(), had, link, g as int);
                    }
                }
            }
            result = made;
            g += 1;
        }
        proof! {
            if right {
                assert(joined_apart_as(*self, *events, of, joins@, result->0.formal(), apart));
            }
        }
        if self.all_optional() {
            result = self.with_all_zeros(result, order, at);
        }
        match result {
            Some(made) => made,
            None => no_rows(at),
        }
    }

    /// The zeros of every input, where each may be absent: those of each input of `order`, in
    /// its order ([`zeroed_in_turn`]); nothing of no rows.
    #[verus_spec(r =>
        ensures
            match result {
                None => r is None,
                Some(joined) => r matches Some(made) && zeroed_in_turn(*self, made.formal(), joined.formal(), order@),
            },
    )]
    fn with_all_zeros(&self, result: Option<Plan>, order: &[usize], at: ByteSpan) -> Option<Plan> {
        let joined = result?;
        proof_decl! { let ghost from = joined.formal(); }
        let mut made = joined;
        let mut i = 0;
        proof! { assert(order@.take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= order@.len(),
                zeroed_in_turn(*self, made.formal(), from, order@.take(i as int)),
            decreases order@.len() - i,
        ))]
        while i < order.len() {
            proof_decl! { let ghost before = made.formal(); }
            made = self.zeros_above(made, order[i], at);
            proof! {
                assert(order@.take(i + 1).drop_last() =~= order@.take(i as int));
                assert(order@.take(i + 1).last() == order@[i as int]);
                assert(zeroed_in_turn(*self, before, from, order@.take(i as int)));
                assert(zeroed_in_turn(*self, before, from, order@.take(i + 1).drop_last()));
                assert(zeroed_one(*self, order@.take(i + 1).last(), made.formal(), before));
                assert(zeroed_in_turn(*self, made.formal(), from, order@.take(i + 1)));
            }
            i += 1;
        }
        proof! { assert(order@.take(i as int) =~= order@); }
        Some(made)
    }

    /// The rows so far with the inputs of several chains, which go around one circle: those that
    /// each chain keeps. Of the chains that give a plan ([`chain_ran`]), each one's under the
    /// filter of [`Self::keeps`] for its number ([`are_kept`], [`keeps_said`]); one alone as it
    /// is, several as a `union` in their order, and `result` where there is none.
    #[verus_spec(r =>
        requires
            result is Some ==> taken@.len() > 0,
        ensures
            r is Some ==> result is Some || exists|n: int| 0 <= n < chains@.len() && (#[trigger] chains@[n])@.len() > 0,
            exists|got: Seq<Option<formal::Json>>, tests: Seq<Predicate>, parts: Seq<Plan>|
                #![trigger are_kept(parts, got, tests)]
                {
                    &&& got.len() == chains@.len() && tests.len() == chains@.len()
                    &&& none_alone(*self) && !is_full(*self) && plans@.len() == self.inputs@.len()
                        ==> forall|n: int| 0 <= n < chains@.len() ==> chain_ran(
                            *self, *events, window_of(window), plans@, chains@[n]@, taken@,
                            rows_in(result), #[trigger] got[n])
                    &&& forall|n: int| 0 <= n < chains@.len() ==> keeps_said(*self, n, chains@[n]@, #[trigger] tests[n])
                    &&& are_kept(parts, got, tests)
                    &&& parts.len() > 1 ==> (r matches Some(made) && is_step(
                        made.formal(),
                        "union"@,
                        seq![("inputs"@, each(parts))],
                    ))
                    &&& parts.len() == 1 ==> r == Some(parts[0])
                    &&& parts.len() == 0 ==> r == result
                },
    )]
    #[expect(
        clippy::too_many_arguments,
        reason = "those of `chained`, for several chains"
    )]
    fn joined_around(
        &self,
        result: Option<Plan>,
        chains: &[Chain],
        taken: &[usize],
        plans: &[Plan],
        events: &Events,
        window: Option<&Window>,
        at: ByteSpan,
    ) -> Option<Plan> {
        let mut made: Vec<Plan> = Vec::new();
        proof_decl! {
            let ghost sized = none_alone(*self) && !is_full(*self) && plans@.len() == self.inputs@.len();
            let ghost of = window_of(window);
            let ghost mut got: Seq<Option<formal::Json>> = Seq::empty();
            let ghost mut tests: Seq<Predicate> = Seq::empty();
        }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= chains@.len(),
                got.len() == n,
                tests.len() == n,
                of == window_of(window),
                result is Some ==> taken@.len() > 0,
                made@.len() > 0 ==> result is Some || exists|m: int| 0 <= m < chains@.len() && (#[trigger] chains@[m])@.len() > 0,
                sized == (none_alone(*self) && !is_full(*self) && plans@.len() == self.inputs@.len()),
                sized ==> forall|m: int| 0 <= m < n ==> chain_ran(
                    *self, *events, of, plans@, chains@[m]@, taken@, rows_in(result), #[trigger] got[m]),
                forall|m: int| 0 <= m < n ==> keeps_said(*self, m, chains@[m]@, #[trigger] tests[m]),
                are_kept(made@, got, tests),
            decreases chains@.len() - n,
        ))]
        while n < chains.len() {
            let chain = &chains[n];
            let start = result.as_ref().map(Plan::again);
            proof_decl! {
                let ghost before = made@;
                let ghost (had, asked) = (got, tests);
            }
            let plan = self.chained(start, chain, taken, plans, events, window);
            let test = self.keeps(n, chain, at);
            proof_decl! { let ghost (answer, kept) = (rows_in(plan), test); }
            proof! { assert(keeps_said(*self, n as int, chains@[n as int]@, kept)); }
            if let Some(plan) = plan {
                proof_decl! { let ghost from = plan.formal(); }
                let filtered = plan.filter(test);
                proof_decl! { let ghost bare = filtered.formal(); }
                let filtered = filtered.at(at, &[]);
                proof! {
                    assert(is_node(bare, "filter"@, seq![("input"@, from), ("where"@, kept.formal())]));
                    assert(dressed(filtered.formal(), bare));
                }
                made.push(filtered);
                proof! { assert(made@.drop_last() =~= before); }
            }
            proof! {
                got = got.push(answer);
                tests = tests.push(kept);
                assert(got.drop_last() =~= had);
                assert(tests.drop_last() =~= asked);
                assert(are_kept(made@, got, tests));
                if sized {
                    assert forall|m: int| 0 <= m < n + 1 implies chain_ran(
                        *self, *events, of, plans@, chains@[m]@, taken@, rows_in(result), #[trigger] got[m]) by {
                        if m < n {
                            assert(got[m] == had[m]);
                        }
                    }
                }
                assert forall|m: int| 0 <= m < n + 1 implies keeps_said(*self, m, chains@[m]@, #[trigger] tests[m]) by {
                    if m < n {
                        assert(tests[m] == asked[m]);
                    }
                }
            }
            n += 1;
        }
        proof_decl! { let ghost parts = made@; }
        let r = match made.len() {
            0 => result,
            1 => made.pop(),
            _ => {
                let union = Plan::union(made);
                proof_decl! { let ghost bare = union.formal(); }
                let union = union.at(at, &[]);
                proof! {
                    assert(dressed(union.formal(), bare));
                }
                Some(union)
            }
        };
        proof! {
            assert(are_kept(parts, got, tests));
        }
        r
    }

    /// The keys of the join of an input with some others: the placeholders and the equalities that
    /// they share, and the start of the window.
    #[verus_spec(r =>
        ensures
            none_alone(*self) ==> keys_said(*self, *events, window_of(window), input, taken@, r@),
    )]
    fn keys_between(
        &self,
        events: &Events,
        window: Option<&Window>,
        input: usize,
        taken: &[usize],
        at: ByteSpan,
    ) -> Vec<(Term, Term)> {
        let mut keys = self.placeholder_keys(input, taken, at);
        proof_decl! { let ghost shared = keys@; }
        let mut pairs = pair_keys(events, input, taken);
        proof_decl! { let ghost paired = pairs@; }
        keys.append(&mut pairs);
        let started = self.window_key(window, input, taken, at);
        proof_decl! { let ghost start = started; }
        if let Some(key) = started {
            keys.push(key);
        }
        proof! {
            assert(keys@ =~= shared + paired + match start {
                Some(key) => seq![key],
                None => Seq::empty(),
            });
            if none_alone(*self) {
                lemma_keys_said(*self, *events, window_of(window), input, taken@, shared, paired, start, keys@);
            }
        }
        keys
    }

    /// Whether two variables of the events, or of the detections, may have one. The entity graph
    /// is not among them: its rows have no id.
    // unproved(no-promise): it says which joins ask that their events are two
    #[verus_spec]
    pub(super) fn may_be_one(&self, one: usize, other: usize) -> bool {
        if one >= self.inputs.len() || other >= self.inputs.len() {
            return false;
        }
        matches!(
            (&self.inputs[one].source, &self.inputs[other].source),
            (Source::Events, Source::Events) | (Source::Detections, Source::Detections)
        )
    }

    /// That the events of two variables are two, which no page says that they have to be. An
    /// event that is absent is not the other.
    #[verus_spec(r =>
        ensures
            lets_twice(*self, r),
    )]
    pub(super) fn not_one(&self, one: usize, right: usize) -> Predicate {
        let at = self.place_of_input(right);
        let ctx = Ctx::Where { right };
        let (first, second) = (
            self.named(one, "$id", ctx).at(at, &[]),
            self.named(right, "$id", ctx).at(at, &[]),
        );
        let same = Predicate::test(first, Op::Eq(None), vec![second], Truth::False).at(at, &[]);
        let yes = Predicate::literal(Truth::True);
        let no = Predicate::not(same).at(at, &[]);
        let why = self.profile.unknown("same_event");
        proof_decl! { let ghost (bare, other) = (yes.formal(), no.formal()); }
        let open = Predicate::open(&why, yes, no);
        proof_decl! { let ghost node = open.formal(); }
        let r = open.at(at, &[]);
        proof! {
            assert(why.name() =~= open_name(*self, "same_event"@));
            lemma_lets_twice(*self, r, node, why, bare, other);
        }
        r
    }

    /// The tests that the event of an input is that of no other before it. Two that may both be
    /// absent are tested with their group: see [`Self::chains`].
    #[verus_spec(r =>
        ensures
            forall|k: int| 0 <= k < r@.len() ==> lets_twice(*self, #[trigger] r@[k]),
    )]
    fn not_twice(&self, input: usize, taken: &[usize]) -> Vec<Predicate> {
        let mut out: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= taken@.len(),
                forall|k: int| 0 <= k < out@.len() ==> lets_twice(*self, #[trigger] out@[k]),
            decreases taken@.len() - i,
        ))]
        while i < taken.len() {
            let other = taken[i];
            let both_absent = self.optional.contains(&input) && self.optional.contains(&other);
            if !both_absent && self.may_be_one(input, other) {
                out.push(self.not_one(other, input));
            }
            i += 1;
        }
        out
    }

    /// The tests of the join of an input with some others: those given, that of a sliding window,
    /// the intervals of entities and that no event is taken twice.
    #[verus_spec(r =>
        ensures
            tests_said(*self, window_of(window), input, taken@, of@, r@),
    )]
    fn tests_between(
        &self,
        events: &Events,
        window: Option<&Window>,
        input: usize,
        taken: &[usize],
        of: &[Predicate],
    ) -> Vec<Predicate> {
        let mut wheres = tests_again(of);
        proof_decl! { let ghost given = wheres@; }
        let slid = self.slid_to(window, input);
        proof_decl! { let ghost slide = slid; }
        if let Some(slid) = slid {
            wheres.push(slid);
        }
        let mut held = self.intervals(events, input, taken);
        proof_decl! { let ghost times = held@; }
        wheres.append(&mut held);
        let mut twice = self.not_twice(input, taken);
        proof_decl! { let ghost apart = twice@; }
        wheres.append(&mut twice);
        proof! {
            assert(wheres@ =~= given + match slide {
                Some(test) => seq![test],
                None => Seq::empty(),
            } + times + apart);
            lemma_tests_said(*self, window_of(window), input, taken@, of@, given, slide, times, apart, wheres@);
        }
        wheres
    }

    /// The rows so far with one input more.
    #[verus_spec(r =>
        requires
            taken@.len() > 0,
        ensures
            none_alone(*self) && !is_full(*self) && input < self.inputs@.len() ==> exists|link: Link| #[trigger] joined_by(
                *self, *events, window_of(window), input, given@, taken@, (r.formal(), left.formal(), plan.formal()), link),
    )]
    #[expect(
        clippy::too_many_arguments,
        reason = "the rows on both sides, and what joins them"
    )]
    fn join_one(
        &self,
        events: &Events,
        window: Option<&Window>,
        input: usize,
        given: &[Predicate],
        taken: &[usize],
        left: Plan,
        plan: Plan,
    ) -> Plan {
        let at = self.place_of_input(0);
        proof_decl! { let ghost (before, own) = (left.formal(), plan.formal()); }
        let keys = self.keys_between(events, window, input, taken, at);
        let wheres = self.tests_between(events, window, input, taken, given);
        let every = self.all_optional();
        let absent = !self.is_needed(Some(input));
        let kind = if every {
            JoinKind::Full
        } else if absent {
            JoinKind::Left
        } else {
            JoinKind::Inner
        };
        proof_decl! { let ghost (all_keys, all_tests) = (keys@, wheres@); }
        let joined = join_on(kind, left, plan, keys, wheres, at);
        proof_decl! { let ghost bare = joined.formal(); }
        let r = if every || absent {
            self.beside_absent(joined, taken, input, window, at)
        } else {
            joined
        };
        proof! {
            if none_alone(*self) && !is_full(*self) && input < self.inputs@.len() {
                let link = Link { var: self.inputs@[input as int].var@, plan: own, keys: all_keys, tests: all_tests };
                assert(link_to(*self, *events, window_of(window), input, given@, taken@, link));
                if absent {
                    assert(joins(bare, JoinKind::Left, before, link.plan, link.keys, link.tests));
                }
                assert(joined_by(*self, *events, window_of(window), input, given@, taken@, (r.formal(), before, own), link));
            }
        }
        r
    }

    /// The rows so far with each input of a chain joined to them, one after the other
    /// ([`chain_ran`]).
    #[verus_spec(r =>
        requires
            result is Some ==> taken@.len() > 0,
        ensures
            r is Some ==> result is Some || chain@.len() > 0,
            none_alone(*self) && !is_full(*self) && plans@.len() == self.inputs@.len() ==> chain_ran(
                *self, *events, window_of(window), plans@, chain@, taken@, rows_in(result), rows_in(r)),
            result is None && taken@.len() == 0 && none_alone(*self) && !is_full(*self) && chain@.len() > 0
                && all_need(*self, chain@)
                && plans@.len() == self.inputs@.len()
                ==> r is Some && exists|links: Seq<Link>| #[trigger]
                    chain_links(*self, *events, window_of(window), plans@, chain@, links)
                        && spine(r->0.formal(), links, links.len() as int),
            result is Some && none_alone(*self) && !is_full(*self) && chain@.len() == 1
                && chain@[0].0 < self.inputs@.len() && plans@.len() == self.inputs@.len()
                ==> r is Some && exists|link: Link| #[trigger] joined_by(
                    *self, *events, window_of(window), chain@[0].0, chain@[0].1@, taken@,
                    (r->0.formal(), result->0.formal(), plans@[chain@[0].0 as int].formal()), link),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one walk, with its proof")
    )]
    fn chained(
        &self,
        result: Option<Plan>,
        chain: &Chain,
        taken: &[usize],
        plans: &[Plan],
        events: &Events,
        window: Option<&Window>,
    ) -> Option<Plan> {
        proof_decl! {
            let ghost sized = none_alone(*self) && !is_full(*self) && plans@.len() == self.inputs@.len();
            let ghost right = sized && result is None && taken@.len() == 0 && all_need(*self, chain@);
            let ghost alone = sized && result is Some && chain@.len() == 1 && chain@[0].0 < self.inputs@.len();
            let ghost (start, had) = (result, taken@);
            let ghost mut links: Seq<Link> = Seq::empty();
            let ghost of = window_of(window);
        }
        let mut result = result;
        let mut taken = copy_of(taken);
        let mut i = 0;
        proof! { assert(chain@.take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= chain@.len(),
                of == window_of(window),
                result is Some ==> taken@.len() > 0,
                result is Some ==> start is Some || chain@.len() > 0,
                sized == (none_alone(*self) && !is_full(*self) && plans@.len() == self.inputs@.len()),
                sized ==> taken@ == taken_after(had, chain@.take(i as int), plans@.len() as int),
                sized ==> chain_ran(*self, *events, of, plans@, chain@.take(i as int), had, rows_in(start), rows_in(result)),
                right || alone ==> none_alone(*self) && !is_full(*self) && plans@.len() == self.inputs@.len(),
                right ==> all_need(*self, chain@),
                right ==> taken@ == inputs_of(chain@, i as int),
                right ==> links.len() == i,
                right ==> forall|k: int| 0 <= k < i ==> link_of(*self, *events, of, plans@, chain@, k, #[trigger] links[k]),
                right ==> (i == 0 ==> result is None) && (i > 0 ==> result is Some && spine(result->0.formal(), links, i as int)),
                alone ==> start is Some && chain@.len() == 1 && chain@[0].0 < self.inputs@.len(),
                alone ==> (i == 0 ==> result == start && taken@ == had) && (i == 1 ==> result is Some
                    && exists|link: Link| #[trigger] joined_by(
                        *self, *events, of, chain@[0].0, chain@[0].1@, had,
                        (result->0.formal(), start->0.formal(), plans@[chain@[0].0 as int].formal()), link)),
            decreases chain@.len() - i,
        ))]
        while i < chain.len() {
            let input = chain[i].0;
            proof_decl! { let ghost (was, held) = (rows_in(result), taken@); }
            proof! {
                if right { assert(chain@[i as int].0 < self.inputs@.len()); }
                assert(chain@.take(i + 1).drop_last() =~= chain@.take(i as int));
                assert(chain@.take(i + 1).last() == chain@[i as int]);
            }
            if input >= plans.len() {
                proof! {
                    if sized {
                        assert(chain_ran(*self, *events, of, plans@, chain@.take(i + 1).drop_last(), had, rows_in(start), was));
                        assert(chain_one(*self, *events, of, plans@, chain@.take(i + 1).last(), held, was, was));
                        assert(chain_ran(*self, *events, of, plans@, chain@.take(i + 1), had, rows_in(start), was));
                    }
                }
                i += 1;
                continue;
            }
            let plan = plans[input].again();
            proof_decl! { let ghost own = plan.formal(); }
            let Some(left) = result else {
                proof! {
                    if right {
                        let link = Link { var: self.inputs@[input as int].var@, plan: own, keys: Seq::empty(), tests: Seq::empty() };
                        links = seq![link];
                        assert(link_of(*self, *events, of, plans@, chain@, 0, link));
                        assert(inputs_of(chain@, 1) =~= taken@.push(input));
                    }
                }
                taken.push(input);
                result = Some(plan);
                proof! {
                    if sized {
                        assert(chain_ran(*self, *events, of, plans@, chain@.take(i + 1).drop_last(), had, rows_in(start), was));
                        assert(chain_one(*self, *events, of, plans@, chain@.take(i + 1).last(), held, was, rows_in(result)));
                        assert(chain_ran(*self, *events, of, plans@, chain@.take(i + 1), had, rows_in(start), rows_in(result)));
                    }
                }
                i += 1;
                continue;
            };
            proof_decl! { let ghost (before, sofar) = (left.formal(), links); }
            let joined = self.join_one(
                events,
                window,
                input,
                &chain[i].1,
                taken.as_slice(),
                left,
                plan,
            );
            proof! {
                if right {
                    let link = choose|link: Link| #[trigger] joined_by(
                        *self, *events, of, input, chain@[i as int].1@, taken@, (joined.formal(), before, own), link);
                    assert(!self.optional@.contains(input));
                    links = links.push(link);
                    assert(link_of(*self, *events, of, plans@, chain@, i as int, link));
                    assert(inputs_of(chain@, i + 1) =~= taken@.push(input));
                    lemma_spine_more(before, sofar, i as int, link);
                    assert(joins(joined.formal(), JoinKind::Inner, before, link.plan, link.keys, link.tests)
                        && spine(before, links, i as int));
                    assert(spine(joined.formal(), links, i + 1));
                    assert forall|k: int| 0 <= k < i + 1 implies link_of(*self, *events, of, plans@, chain@, k, #[trigger] links[k]) by {
                        if k < i {
                            assert(links[k] == sofar[k]);
                        }
                    }
                }
            }
            proof_decl! { let ghost got = joined.formal(); }
            taken.push(input);
            result = Some(joined);
            proof! {
                if sized {
                    let link = choose|link: Link| #[trigger] joined_by(
                        *self, *events, of, input, chain@[i as int].1@, held, (got, before, own), link);
                    assert(was == Some(before));
                    assert(rows_in(result) == Some(got));
                    assert(chain_ran(*self, *events, of, plans@, chain@.take(i + 1).drop_last(), had, rows_in(start), was));
                    assert(chain_one(*self, *events, of, plans@, chain@.take(i + 1).last(), held, was, rows_in(result)));
                    assert(chain_ran(*self, *events, of, plans@, chain@.take(i + 1), had, rows_in(start), rows_in(result)));
                }
            }
            i += 1;
        }
        proof! {
            assert(chain@.take(i as int) =~= chain@);
            if right && chain@.len() > 0 {
                assert(chain_links(*self, *events, of, plans@, chain@, links));
            }
        }
        result
    }

    /// The test that holds an input to the window of a pivot event.
    #[verus_spec(r =>
        ensures
            match r {
                Some(test) => window matches Some(w) && (pivot_of(w.kind) matches Some(pivot) && input != pivot
                    && may_time(*self, input as int) && slides_from(*self, *w, pivot, input, input, test)),
                None => window matches Some(w) ==> (pivot_of(w.kind) matches Some(pivot) ==> input == pivot
                    || !events_at(*self, input as int)),
            },
    )]
    fn slid_to(&self, window: Option<&Window>, input: usize) -> Option<Predicate> {
        let window = window?;
        let (WindowKind::After(pivot) | WindowKind::Before(pivot)) = window.kind else {
            return None;
        };
        if input != pivot && self.has_time(input) {
            Some(self.sliding(window, pivot, input, input))
        } else {
            None
        }
    }

    /// The rows of a join with an event that may be absent, or that events may lack: the window
    /// of either side, or what a variable without events reads, which is its zero.
    #[verus_spec(r =>
        requires
            taken@.len() > 0,
        ensures
            btree_set_inv(&self.optional) && !is_full(*self) && input < self.inputs@.len()
                ==> zeros_set(r.formal(), joined.formal(), self.inputs@[input as int]),
    )]
    fn beside_absent(
        &self,
        joined: Plan,
        taken: &[usize],
        input: usize,
        window: Option<&Window>,
        at: ByteSpan,
    ) -> Plan {
        if self.all_optional() {
            self.beside_either(joined, taken, input, window, at)
        } else {
            self.zeros_above(joined, input, at)
        }
    }

    /// The window of either side, where every event may be absent: what
    /// [`Self::either_window`] gives for the first input taken and this one.
    #[verus_spec(r =>
        requires
            taken@.len() > 0,
        ensures
            either_said(*self, taken@[0], input, window_of(window), r.formal(), joined.formal()),
    )]
    fn beside_either(
        &self,
        joined: Plan,
        taken: &[usize],
        input: usize,
        window: Option<&Window>,
        at: ByteSpan,
    ) -> Plan {
        self.either_window(joined, taken[0], input, window, at)
    }
}

/// The inputs of some chains behind those that are there.
#[verus_spec(
    ensures
        chains@.len() == 1 ==> final(taken)@ == old(taken)@ + inputs_of(chains@[0]@, chains@[0]@.len() as int),
        final(taken)@.len() >= old(taken)@.len(),
        (exists|n: int| 0 <= n < chains@.len() && (#[trigger] chains@[n])@.len() > 0) ==> final(taken)@.len() > 0,
)]
fn add_inputs(taken: &mut Vec<usize>, chains: &[Chain]) {
    proof_decl! { let ghost had = taken@; }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= chains@.len(),
            taken@.len() >= had.len(),
            (exists|m: int| 0 <= m < n && (#[trigger] chains@[m])@.len() > 0) ==> taken@.len() > 0,
            n == 0 ==> taken@ == had,
            n == 1 ==> taken@ == had + inputs_of(chains@[0]@, chains@[0]@.len() as int),
        decreases chains@.len() - n,
    ))]
    while n < chains.len() {
        let chain = &chains[n];
        proof_decl! { let ghost before = taken@; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= chain@.len(),
                chain@ == chains@[n as int]@,
                taken@ == before + inputs_of(chain@, i as int),
            decreases chain@.len() - i,
        ))]
        while i < chain.len() {
            taken.push(chain[i].0);
            proof! { assert(inputs_of(chain@, i + 1) =~= inputs_of(chain@, i as int).push(chain@[i as int].0)); }
            i += 1;
        }
        n += 1;
    }
}

/// Some inputs once more.
#[verus_spec(r =>
    ensures
        r@ == of@,
)]
fn copy_of(of: &[usize]) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@ == of@.take(i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        out.push(of[i]);
        proof! { assert(of@.take(i + 1) =~= of@.take(i as int).push(of@[i as int])); }
        i += 1;
    }
    proof! { assert(of@.take(i as int) =~= of@); }
    out
}

/// Some tests once more.
#[verus_spec(r =>
    ensures
        same_tests(r@, of@),
)]
fn tests_again(of: &[Predicate]) -> Vec<Predicate> {
    let mut out: Vec<Predicate> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] out@[k]).formal() == of@[k].formal(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        out.push(of[i].again());
        i += 1;
    }
    out
}

verus! {

// ---- What an input is
/// Whether an input is the entity graph.
pub(super) open spec fn entity_at(l: Lowering, i: int) -> bool {
    0 <= i < l.inputs@.len() && l.inputs@[i].source is Graph
}

/// Whether an input is events or detections, whose rows have a time.
pub(super) open spec fn events_at(l: Lowering, i: int) -> bool {
    0 <= i < l.inputs@.len() && has_own(l.inputs@[i].source)
}

/// Whether the rows of an input have a time: those of events and of detections, and those of a
/// stage whose windows do not overlap.
pub(super) open spec fn is_timed(l: Lowering, i: int) -> bool {
    0 <= i < l.inputs@.len() && (l.inputs@[i].source is Events || l.inputs@[i].source is Detections
        || (stage_blocks(l, l.inputs@[i]) matches Some(Blocks::Apart(_))))
}

/// Whether the rows of an input may have a time: those of the graph and of a table have none.
pub(super) open spec fn may_time(l: Lowering, i: int) -> bool {
    0 <= i < l.inputs@.len() && !(l.inputs@[i].source is Graph) && !(l.inputs@[i].source is Table)
}

/// Whether one of two inputs is an entity and the other may have a time.
pub(super) open spec fn entity_with(l: Lowering, a: usize, b: usize) -> bool {
    ||| entity_at(l, a as int) && may_time(l, b as int)
    ||| entity_at(l, b as int) && may_time(l, a as int)
}

/// The pivot of a sliding window.
pub(super) open spec fn pivot_of(kind: WindowKind) -> Option<usize> {
    match kind {
        WindowKind::After(p) => Some(p),
        WindowKind::Before(p) => Some(p),
        _ => None,
    }
}

/// The blocks of the window of the stage that an input reads.
pub(super) open spec fn stage_blocks(l: Lowering, input: Input) -> Option<Blocks> {
    match input.source {
        Source::Stage(name) => match l.stages.at(name@) {
            Some(stage) => stage.window,
            None => None,
        },
        _ => None,
    }
}

/// Whether a window is one whose start is a column of each row.
pub(super) open spec fn in_blocks(window: Window) -> bool {
    window.kind is Tumbling || window.kind is Hop
}

/// The window itself.
pub(super) open spec fn window_of(window: Option<&Window>) -> Option<Window> {
    match window {
        Some(w) => Some(*w),
        None => None,
    }
}

// ---- The columns of an input
/// Whether a search has several rows of one event or entity ([`Lowering::copies`]).
pub(super) open spec fn copies_rows(l: Lowering) -> bool {
    l.search && l.rows && exists|i: int|
        0 <= i < l.inputs@.len() && #[trigger] l.inputs@[i].unnests_some()
}

/// Whether the rows of an input get a number each: it has no ids, and its rows are copied or it
/// is a data table that something of `counts` counts.
pub(super) open spec fn is_numbered(l: Lowering, input: int) -> bool {
    0 <= input < l.inputs@.len() && !has_own(l.inputs@[input].source) && (copies_rows(l)
        || l.inputs@[input].source is Table && exists|n: int|
        0 <= n < l.counts@.len() && counted_input(l, (#[trigger] l.counts@[n]).0@) == Some(input))
}

/// Whether a term says the constant `true`.
pub(super) open spec fn says_true(t: Term) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(t.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
            Constant::Bool(true).says(),
            v,
        ))
}

/// Whether a mark, named before the variable's name is put before it, is that of an input: the
/// row's number under `ROW` where it is numbered; `true` where it has no ids, no number and may be
/// absent; else none.
pub(super) open spec fn is_mark_of(
    l: Lowering,
    input: usize,
    mark: Option<(String, Term)>,
) -> bool {
    if is_numbered(l, input as int) {
        mark matches Some(m) && m.0@ == ROW@ && reads(m.1, means::Term::Field(ROW@, None))
    } else if 0 <= input < l.inputs@.len() && !has_own(l.inputs@[input as int].source)
        && l.optional@.contains(input) {
        mark matches Some(m) && m.0@ == ROW@ && says_true(m.1)
    } else {
        mark is None
    }
}

/// Whether some names are those of the columns of an input ([`is_listed`]), and no other.
pub(super) open spec fn lists_carried(one: Input, names: Seq<String>) -> bool {
    forall|name: Text| #[trigger]
        is_listed(one, name) <==> exists|k: int|
            0 <= k < names.len() && (#[trigger] names[k])@ == name
}

/// Whether some columns are one for each of some names but the placeholders', in their order:
/// the column of that name, under the variable's.
pub(super) open spec fn are_own_columns(
    one: Input,
    set: Seq<(String, Term)>,
    names: Seq<String>,
) -> bool
    decreases names.len(),
{
    if names.len() == 0 {
        set.len() == 0
    } else if "$ph."@.is_prefix_of(names.last()@) {
        are_own_columns(one, set, names.drop_last())
    } else {
        set.len() > 0 && set.last().0@ == above(one, names.last()@) && reads(
            set.last().1,
            means::Term::Field(names.last()@, None),
        ) && are_own_columns(one, set.drop_last(), names.drop_last())
    }
}

/// Whether some columns are those of an input under its name, for these names and this mark, which
/// is the last where there is one.
pub(super) open spec fn under_as(
    l: Lowering,
    input: usize,
    set: Seq<(String, Term)>,
    names: Seq<String>,
    mark: Option<(String, Term)>,
) -> bool {
    let one = l.inputs@[input as int];
    lists_carried(one, names) && is_mark_of(l, input, mark) && match mark {
        None => are_own_columns(one, set, names),
        Some(m) => set.len() > 0 && set.last().0@ == above(one, m.0@) && set.last().1 == m.1
            && are_own_columns(one, set.drop_last(), names),
    }
}

/// Whether some columns are those of an input under its name.
pub(super) open spec fn is_under(l: Lowering, input: usize, set: Seq<(String, Term)>) -> bool {
    exists|names: Seq<String>, mark: Option<(String, Term)>| #[trigger]
        under_as(l, input, set, names, mark)
}

// ---- The time of an entity
/// What the time of an event and the two ends of an interval are worth: a time, and each end a
/// time or nothing.
pub(super) open spec fn interval_worth(
    w: World,
    s: Scope,
    time: Term,
    t: int,
    start: Term,
    a: Value,
    end: Term,
    b: Value,
) -> bool {
    worth(w, time, s, Value::Time(t)) && worth(w, start, s, a) && worth(w, end, s, b) && (
    a is Missing || a is Time) && (b is Missing || b is Time)
}

/// Whether a time is from the start, where there is one, and before the end, where there is one.
pub(super) open spec fn is_within(t: int, start: Value, end: Value) -> bool {
    (start matches Value::Time(x) ==> x <= t) && (end matches Value::Time(y) ==> t < y)
}

/// Whether a test says that a term has no value.
pub(super) open spec fn is_unset(r: Predicate, value: Term) -> bool {
    forall|p: means::Predicate| #[trigger]
        says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && (
        *q matches means::Predicate::Present(x, empty) && says_term(value.formal(), x) && empty
            == means::Choice::Set(false)))
}

/// An end of an entity's interval as its record has it.
pub(super) open spec fn end_of(entity: Record, end: Text) -> Value {
    looked(Value::Map(entity), "metadata.interval."@ + end)
}

/// Whether the three columns of one end of the interval hold what the record holds.
pub(super) open spec fn end_row(
    l: Lowering,
    w: World,
    s: Scope,
    graph: usize,
    right: usize,
    column: Text,
    v: Value,
) -> bool {
    let ctx = Ctx::Where { right };
    &&& is_time_value(v)
    &&& gives(w, read_term(l, graph as int, column, ctx), s, v)
    &&& gives(
        w,
        read_term(l, graph as int, column + ".seconds"@, ctx),
        s,
        part_of_time(v, "seconds"@),
    )
    &&& gives(w, read_term(l, graph as int, column + ".nanos"@, ctx), s, part_of_time(v, "nanos"@))
}

/// Whether a row has the time of the event and the ends of the interval of the entity.
pub(super) open spec fn interval_row(
    l: Lowering,
    w: World,
    s: Scope,
    graph: usize,
    event: usize,
    right: usize,
    t: int,
    entity: Record,
) -> bool {
    &&& gives(w, read_term(l, event as int, "$time"@, Ctx::Where { right }), s, Value::Time(t))
    &&& end_row(
        l,
        w,
        s,
        graph,
        right,
        "metadata.interval.start_time"@,
        end_of(entity, "start_time"@),
    )
    &&& end_row(l, w, s, graph, right, "metadata.interval.end_time"@, end_of(entity, "end_time"@))
}

/// Whether this may be said of an entity: yes only where it shares something with an input that
/// may have a time and has to be there, and no only where it shares nothing with any such event or
/// detection.
pub(super) open spec fn met_another(l: Lowering, events: Events, graph: usize, r: bool) -> bool {
    &&& r ==> exists|i: int|
        0 <= i < l.inputs@.len() && #[trigger] may_time(l, i) && !l.optional@.contains(i as usize)
            && meets_said(l, events, graph, i as usize)
    &&& !r ==> forall|i: int| #[trigger]
        events_at(l, i) && !l.optional@.contains(i as usize) ==> !meets_said(
            l,
            events,
            graph,
            i as usize,
        )
}

/// One of the two may be said.
proof fn lemma_met_either(l: Lowering, events: Events, graph: usize)
    ensures
        exists|b: bool| met_another(l, events, graph, b),
{
    if exists|i: int|
        0 <= i < l.inputs@.len() && #[trigger] may_time(l, i) && !l.optional@.contains(i as usize)
            && meets_said(l, events, graph, i as usize) {
        assert(met_another(l, events, graph, true));
    } else {
        assert forall|i: int| #[trigger]
            events_at(l, i) && !l.optional@.contains(i as usize) implies !meets_said(
            l,
            events,
            graph,
            i as usize,
        ) by {
            assert(may_time(l, i));
        }
        assert(met_another(l, events, graph, false));
    }
}

// ---- The joins of several chains
/// Whether a plan is another once more.
pub(super) open spec fn same_plan(a: Option<Plan>, b: Option<Plan>) -> bool {
    match b {
        Some(plan) => a matches Some(other) && other.formal() == plan.formal(),
        None => a is None,
    }
}

/// What some rows are, if there are any.
pub(super) open spec fn rows_in(plan: Option<Plan>) -> Option<formal::Json> {
    match plan {
        Some(plan) => Some(plan.formal()),
        None => None,
    }
}

/// The inputs taken after a chain: those of before, and each of the chain that has a plan.
pub(super) open spec fn taken_after(
    taken: Seq<usize>,
    chain: Seq<(usize, Vec<Predicate>)>,
    plans: int,
) -> Seq<usize>
    decreases chain.len(),
{
    if chain.len() == 0 {
        taken
    } else if chain.last().0 < plans {
        taken_after(taken, chain.drop_last(), plans).push(chain.last().0)
    } else {
        taken_after(taken, chain.drop_last(), plans)
    }
}

/// Whether some rows are others with one input of a chain: the same where it has no plan, its
/// plan where there are none, and else those joined with it ([`joined_by`]).
pub(super) open spec fn chain_one(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    plans: Seq<Plan>,
    one: (usize, Vec<Predicate>),
    taken: Seq<usize>,
    mid: Option<formal::Json>,
    r: Option<formal::Json>,
) -> bool {
    let (input, given) = one;
    if input >= plans.len() {
        r == mid
    } else {
        match mid {
            None => r == Some(plans[input as int].formal()),
            Some(left) => r matches Some(j) && exists|link: Link| #[trigger]
                joined_by(
                    l,
                    events,
                    window,
                    input,
                    given@,
                    taken,
                    (j, left, plans[input as int].formal()),
                    link,
                ),
        }
    }
}

/// What the rows so far are with each input of a chain, one after the other ([`chain_one`]).
pub(super) open spec fn chain_ran(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    plans: Seq<Plan>,
    chain: Seq<(usize, Vec<Predicate>)>,
    taken: Seq<usize>,
    start: Option<formal::Json>,
    r: Option<formal::Json>,
) -> bool
    decreases chain.len(),
{
    if chain.len() == 0 {
        r == start
    } else {
        exists|mid: Option<formal::Json>|
            {
                &&& #[trigger] chain_one(
                    l,
                    events,
                    window,
                    plans,
                    chain.last(),
                    taken_after(taken, chain.drop_last(), plans.len() as int),
                    mid,
                    r,
                )
                &&& chain_ran(l, events, window, plans, chain.drop_last(), taken, start, mid)
            }
    }
}

/// What the test of [`Lowering::keeps`] says for the chain of this number.
pub(super) open spec fn keeps_said(
    l: Lowering,
    n: int,
    chain: Seq<(usize, Vec<Predicate>)>,
    r: Predicate,
) -> bool {
    exists|used: Seq<(usize, Term)>|
        #![trigger there_terms(l, Ctx::Above, used)]
        {
            &&& there_terms(l, Ctx::Above, used)
            &&& forall|k: int|
                0 <= k < used.len() ==> chain_inputs(chain).contains((#[trigger] used[k]).0)
            &&& forall|w: World, s: Scope, v: spec_fn(usize) -> Value|
                #![trigger all_worth(w, used, s, v)]
                all_worth(w, used, s, v) ==> true_when(
                    w,
                    r,
                    s,
                    rotation_keeps(n, chain_inputs(chain), |x: usize| there_is(v(x))),
                )
        }
}

/// Whether some plans are those of the chains that gave one, in the order of the chains, each
/// under the filter of its chain.
pub(super) open spec fn are_kept(
    parts: Seq<Plan>,
    got: Seq<Option<formal::Json>>,
    tests: Seq<Predicate>,
) -> bool
    decreases got.len(),
{
    if got.len() == 0 {
        parts.len() == 0
    } else {
        match got.last() {
            None => are_kept(parts, got.drop_last(), tests.drop_last()),
            Some(plan) => parts.len() > 0 && is_step(
                parts.last().formal(),
                "filter"@,
                seq![("input"@, plan), ("where"@, tests.last().formal())],
            ) && are_kept(parts.drop_last(), got.drop_last(), tests.drop_last()),
        }
    }
}

/// Whether some rows are others with the zeros of one input: the same where there is no such one.
pub(super) open spec fn zeroed_one(
    l: Lowering,
    input: usize,
    j: formal::Json,
    from: formal::Json,
) -> bool {
    if input < l.inputs@.len() {
        zeros_set(j, from, l.inputs@[input as int])
    } else {
        j == from
    }
}

/// Whether some rows are others with the zeros of each input of some, one input after the other.
pub(super) open spec fn zeroed_in_turn(
    l: Lowering,
    j: formal::Json,
    from: formal::Json,
    order: Seq<usize>,
) -> bool
    decreases order.len(),
{
    if order.len() == 0 {
        j == from
    } else {
        exists|m: formal::Json|
            {
                &&& #[trigger] zeroed_one(l, order.last(), j, m)
                &&& zeroed_in_turn(l, m, from, order.drop_last())
            }
    }
}

// ---- The order
/// Whether some inputs are all of `n`, each once.
pub(super) open spec fn is_order(order: Seq<usize>, n: int) -> bool {
    &&& order.len() == n
    &&& order.no_duplicates()
    &&& forall|k: int| 0 <= k < order.len() ==> order[k] < n
    &&& forall|i: usize| i < n ==> order.contains(i)
}

/// Whether an input, if there is one, waits among the first.
spec fn waits(one: Option<usize>, order: Seq<usize>, i: int) -> bool {
    one matches Some(k) ==> k < i && !order.contains(k)
}

/// So many inputs, each once, are no more than there are.
proof fn lemma_few(order: Seq<usize>, n: int)
    requires
        0 <= n,
        order.no_duplicates(),
        forall|k: int| 0 <= k < order.len() ==> order[k] < n,
    ensures
        order.len() <= n,
    decreases n,
{
    if n == 0 {
        if order.len() > 0 {
            assert(order[0] < 0);
        }
    } else if exists|k: int| 0 <= k < order.len() && order[k] == n - 1 {
        let k = choose|k: int| 0 <= k < order.len() && order[k] == n - 1;
        let less = order.remove(k);
        assert forall|a: int, b: int|
            0 <= a < less.len() && 0 <= b < less.len() && a != b implies less[a] != less[b] by {
            let (x, y) = (
                if a < k {
                    a
                } else {
                    a + 1
                },
                if b < k {
                    b
                } else {
                    b + 1
                },
            );
            assert(order[x] == less[a] && order[y] == less[b]);
        }
        assert forall|a: int| 0 <= a < less.len() implies less[a] < n - 1 by {
            let x = if a < k {
                a
            } else {
                a + 1
            };
            assert(order[x] == less[a]);
            assert(order[x] != order[k]);
        }
        lemma_few(less, n - 1);
    } else {
        lemma_few(order, n - 1);
    }
}

/// Those that have every input are as many as there are.
proof fn lemma_many(order: Seq<usize>, n: usize)
    requires
        forall|i: usize| i < n ==> order.contains(i),
    ensures
        n <= order.len(),
    decreases n,
{
    if n > 0 {
        let last = (n - 1) as usize;
        assert(order.contains(last));
        let k = choose|k: int| 0 <= k < order.len() && order[k] == last;
        let less = order.remove(k);
        assert forall|i: usize| i < last implies less.contains(i) by {
            assert(order.contains(i));
            let m = choose|m: int| 0 <= m < order.len() && order[m] == i;
            let at = if m < k {
                m
            } else {
                m - 1
            };
            assert(less[at] == i);
        }
        lemma_many(less, last);
    }
}

/// As many as there are, each once, are all of them.
proof fn lemma_all_there(order: Seq<usize>, n: int)
    requires
        0 <= n <= order.len(),
        order.no_duplicates(),
        forall|k: int| 0 <= k < order.len() ==> order[k] < n,
    ensures
        is_order(order, n),
{
    lemma_few(order, n);
    assert forall|i: usize| i < n implies order.contains(i) by {
        if !order.contains(i) {
            let more = order.push(i);
            assert forall|a: int, b: int|
                0 <= a < more.len() && 0 <= b < more.len() && a != b implies more[a] != more[b] by {
                if a < order.len() {
                    assert(order.contains(order[a]));
                }
                if b < order.len() {
                    assert(order.contains(order[b]));
                }
            }
            lemma_few(more, n);
        }
    }
}

// ---- The plan of an input
/// A name of the profile's, as the environment has it.
pub(super) open spec fn open_name(l: Lowering, name: Text) -> Text {
    l.profile.says().language + seq![':'] + name
}

/// The name of the step of the hop windows of some seconds.
pub(super) open spec fn open_step(l: Lowering, seconds: int) -> Text {
    open_name(l, "hop_step"@) + seq![':'] + opentide_semantics::text::int_text(seconds)
}

/// Whether the rows of an input are detections, of whose windows nothing is said.
pub(super) open spec fn detections_at(l: Lowering, i: int) -> bool {
    0 <= i < l.inputs@.len() && l.inputs@[i].source is Detections
}

/// Whether a plan has the windows of `match` on the rows of another, those of an input of events:
/// a column with the start of the block, or a row for each hop. An entity and a data table have
/// none, and a sliding window is a test of the join. Of detections it says nothing
/// ([`super::overlapped`]).
pub(super) open spec fn in_windows(
    l: Lowering,
    input: int,
    window: Window,
    j: formal::Json,
    from: formal::Json,
) -> bool {
    if detections_at(l, input) {
        true
    } else if events_at(l, input) {
        match window.kind {
            WindowKind::Tumbling => tumbles(
                j,
                from,
                "$time"@,
                window.seconds as int,
                open_name(l, "tumbling_origin"@),
            ),
            WindowKind::Hop => hops_over(
                j,
                from,
                "$time"@,
                window.seconds as int,
                (open_step(l, window.seconds as int), open_name(l, "hop_origin"@)),
            ),
            _ => j == from,
        }
    } else {
        may_time(l, input) || j == from
    }
}

/// The columns of placeholders, without where the query writes them.
pub(super) open spec fn columns_of(bound: Seq<(String, Term, ByteSpan)>) -> Seq<(String, Term)> {
    bound.map_values(|c: (String, Term, ByteSpan)| (c.0, c.1))
}

/// Whether some columns are others once more.
pub(super) open spec fn same_columns(a: Seq<(String, Term)>, b: Seq<(String, Term)>) -> bool {
    a.len() == b.len() && forall|k: int|
        0 <= k < a.len() ==> (#[trigger] a[k]).0@ == b[k].0@ && a[k].1.formal() == b[k].1.formal()
}

/// Whether some tests are others once more.
pub(super) open spec fn same_tests(a: Seq<Predicate>, b: Seq<Predicate>) -> bool {
    a.len() == b.len() && forall|k: int|
        0 <= k < a.len() ==> (#[trigger] a[k]).formal() == b[k].formal()
}

/// Whether some names are those of the columns of placeholders.
pub(super) open spec fn names_of_bound(
    names: Seq<String>,
    bound: Seq<(String, Term, ByteSpan)>,
) -> bool {
    names.len() == bound.len() && forall|k: int|
        0 <= k < names.len() ==> (#[trigger] names[k])@ == bound[k].0@
}

/// Whether the filters and placeholders were sorted for each input.
pub(super) open spec fn events_sized(l: Lowering, events: Events) -> bool {
    events.bound@.len() == l.inputs@.len() && events.filters@.len() == l.inputs@.len()
}

/// Whether a plan is that of the rows of an input over its source, with the placeholders and
/// the filters that `events` sorted to it and no other.
pub(super) open spec fn reads_as_told(
    l: Lowering,
    events: Events,
    input: int,
    j: formal::Json,
    base: formal::Json,
) -> bool {
    exists|c: Seq<(String, Term)>, t: Seq<Predicate>| #[trigger]
        reads_over(l.inputs@[input], j, base, c, t) && same_columns(
            c,
            columns_of(events.bound@[input]@),
        ) && same_tests(t, events.filters@[input]@)
}

/// Whether a plan is the rows of the table of the world that has this name.
pub(super) open spec fn reads_table(j: formal::Json, name: Text) -> bool {
    exists|bare: formal::Json| #[trigger]
        dressed(j, bare) && is_node(bare, "source"@, seq![("name"@, formal::Json::Str(name))])
}

/// Whether some strings are the names of a set, each at least once.
pub(super) open spec fn names_all(names: Names, listed: Seq<String>) -> bool {
    forall|name: Text| #[trigger]
        names.has(name) <==> exists|k: int| 0 <= k < listed.len() && (#[trigger] listed[k])@ == name
}

/// So the texts of the list are the set.
proof fn lemma_listed(names: Names, listed: Seq<String>, name: Text)
    requires
        names_all(names, listed),
    ensures
        views(listed).contains(name) <==> names.has(name),
{
    if names.has(name) {
        let k = choose|k: int| 0 <= k < listed.len() && (#[trigger] listed[k])@ == name;
        assert(views(listed)[k] == name);
    }
    if views(listed).contains(name) {
        let k = choose|k: int| 0 <= k < views(listed).len() && views(listed)[k] == name;
        assert(listed[k]@ == name);
    }
}

/// Whether a plan is the reference of a table of the environment with these columns.
pub(super) open spec fn is_table_rows(j: formal::Json, table: Text, columns: Seq<String>) -> bool {
    is_node(j, "reference"@, seq![("name"@, formal::Json::Str(table)), ("columns"@, each(columns))])
}

/// Whether a plan is what [`Lowering::graph`] gives of an input when these columns are asked.
pub(super) open spec fn graph_rows(
    l: Lowering,
    input: usize,
    columns: Seq<Text>,
    j: formal::Json,
) -> bool {
    exists|base: formal::Json|
        is_placed(
            base,
            "reference"@,
            seq![
                ("name"@, formal::Json::Str("graph"@)),
                ("columns"@, listed_texts(columns_with(columns, changes_of(l.setup@, input)))),
            ],
        ) && #[trigger] operated_in_turn(j, base, changes_of(l.setup@, input), written_in(l))
}

/// Whether a plan is the rows of the source of an input that is no events or detections: of a
/// data table the reference of its name with its columns; of a stage the plan `stage::` and its
/// name; else the graph after `setup`, asked the columns of the input and both ends of the
/// interval.
pub(super) open spec fn is_source_rows(l: Lowering, input: int, j: formal::Json) -> bool {
    let one = l.inputs@[input];
    match one.source {
        Source::Table(table) => exists|columns: Seq<String>|
            names_all(one.table, columns) && #[trigger] is_table_rows(j, table@, columns),
        Source::Stage(stage) => is_node(
            j,
            "ref"@,
            seq![("plan"@, formal::Json::Str("stage::"@ + stage@))],
        ),
        _ => exists|columns: Seq<Text>|
            {
                &&& forall|name: Text| #[trigger]
                    columns.contains(name) <==> one.table.has(name) || name
                        == "metadata.interval.start_time"@ || name == "metadata.interval.end_time"@
                &&& #[trigger] graph_rows(l, input as usize, columns, j)
            },
    }
}

/// The members of the `window` that numbers the rows of a plan under [`ROW`].
pub(super) open spec fn numbered_members(from: formal::Json, number: Aggregate) -> Seq<
    (Text, formal::Json),
> {
    seq![
        ("input"@, from),
        ("partition"@, each(Seq::<Term>::empty())),
        ("order"@, formal::Json::List(Seq::empty())),
        ("frame"@, formal::Json::Str("all"@)),
        ("aggs"@, each(seq![number])),
    ]
}

/// Whether some rows are others with the number of each under [`ROW`]: one `window` over them
/// all, with `row_number`.
pub(super) open spec fn is_numbering(
    j: formal::Json,
    from: formal::Json,
    number: Aggregate,
) -> bool {
    dressed(number.formal(), aggregate_json(ROW@, Agg::RowNumber)) && is_step(
        j,
        "window"@,
        numbered_members(from, number),
    )
}

/// Whether a plan is the rows of a source, numbered where the input's are.
pub(super) open spec fn is_other_over(
    l: Lowering,
    input: int,
    j: formal::Json,
    rows: formal::Json,
    below: formal::Json,
) -> bool {
    dressed(below, rows) && if is_numbered(l, input) {
        exists|number: Aggregate| #[trigger] is_numbering(j, below, number)
    } else {
        j == below
    }
}

/// Whether a plan is what [`Lowering::other_plan`] gives of an input: the rows of its source
/// ([`is_source_rows`]), with a number for each where [`is_numbered`].
pub(super) open spec fn is_other_source(l: Lowering, input: int, j: formal::Json) -> bool {
    exists|rows: formal::Json, below: formal::Json|
        is_source_rows(l, input, rows) && #[trigger] is_other_over(l, input, j, rows, below)
}

/// Whether a plan is the rows of the source of an input, before anything is read of them: of
/// events and of detections those of their own table.
pub(super) open spec fn is_source_of(l: Lowering, input: int, j: formal::Json) -> bool {
    match l.inputs@[input].source {
        Source::Events => reads_table(j, "events"@),
        Source::Detections => reads_table(j, "detection"@),
        _ => is_other_source(l, input, j),
    }
}

/// The same with the windows of `match`, over the rows of the source of the input.
pub(super) open spec fn input_over(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    input: int,
    j: formal::Json,
    base: formal::Json,
) -> bool {
    is_source_of(l, input, base) && exists|below: formal::Json| #[trigger]
        reads_as_told(l, events, input, below, base) && match window {
            Some(w) => in_windows(l, input, w, j, below),
            None => j == below,
        }
}

/// Whether a plan is what a join takes of an input: those rows with the columns of the input
/// under the variable's name, and the placeholders' under theirs.
pub(super) open spec fn plan_of(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    input: int,
    j: formal::Json,
) -> bool {
    exists|mid: formal::Json, base: formal::Json, mark: Option<(String, Term)>, names: Seq<String>|
        #![trigger carries(l.inputs@[input], j, mid, mark, names), input_over(l, events, window, input, mid, base)]
        carries(l.inputs@[input], j, mid, mark, names) && input_over(
            l,
            events,
            window,
            input,
            mid,
            base,
        ) && names_of_bound(names, events.bound@[input]@) && (has_own(l.inputs@[input].source)
            ==> mark is None)
}

// ---- The keys
/// Whether what is kept of a placeholder is right: a condition for each input that has it.
pub(super) open spec fn kept_well(found: Placeholder) -> bool {
    btree_map_inv(&found.by) && found.by@.dom() == found.inputs@.to_set()
}

/// Whether that is so of every placeholder.
pub(super) open spec fn well_kept(l: Lowering) -> bool {
    btree_set_inv(&l.optional) && forall|n: int|
        0 <= n < l.placeholders.entries().len() ==> kept_well(
            (#[trigger] l.placeholders.entries()[n]).1,
        )
}

/// Whether no event may be absent.
pub(super) open spec fn all_there(l: Lowering) -> bool {
    well_kept(l) && l.optional@ == Set::<usize>::empty()
}

/// Whether every input that has a placeholder may be absent.
pub(super) open spec fn all_lack(l: Lowering, found: Placeholder) -> bool {
    forall|k: int|
        0 <= k < found.inputs@.len() ==> l.optional@.contains(#[trigger] found.inputs@[k])
}

/// Whether each placeholder of some events is one of an event that has to be there.
pub(super) open spec fn none_alone(l: Lowering) -> bool {
    well_kept(l) && forall|n: int|
        0 <= n < l.placeholders.entries().len() && (
        #[trigger] l.placeholders.entries()[n]).1.inputs@.len() > 0 ==> !all_lack(
            l,
            l.placeholders.entries()[n].1,
        )
}

/// Whether there are several inputs and each may be absent.
pub(super) open spec fn is_full(l: Lowering) -> bool {
    l.inputs@.len() > 1 && l.optional@.len() == l.inputs@.len()
}

/// Where no event may be absent, no placeholder is of absent ones alone.
pub(super) proof fn lemma_there_none_alone(l: Lowering)
    requires
        all_there(l),
    ensures
        none_alone(l),
        !is_full(l),
{
    assert forall|n: int|
        0 <= n < l.placeholders.entries().len() && (
        #[trigger] l.placeholders.entries()[n]).1.inputs@.len() > 0 implies !all_lack(
        l,
        l.placeholders.entries()[n].1,
    ) by {
        assert(!l.optional@.contains(l.placeholders.entries()[n].1.inputs@[0]));
    }
}

/// A placeholder that an input shares is one of an event that has to be there.
pub(super) proof fn lemma_shared_held(l: Lowering, n: int, input: usize, taken: Seq<usize>)
    requires
        none_alone(l),
        0 <= n < l.placeholders.entries().len(),
    ensures
        shares(l.placeholders.entries()[n].1, input, taken) ==> !all_lack(
            l,
            l.placeholders.entries()[n].1,
        ),
{
    let found = l.placeholders.entries()[n].1;
    assert(kept_well(found));
    if shares(found, input, taken) {
        assert(found.by@.dom().contains(input));
        assert(found.inputs@.to_set().contains(input));
        assert(found.inputs@.contains(input));
    }
}

/// Whether an input has a placeholder, and one of `taken` has it by another condition.
pub(super) open spec fn shares(found: Placeholder, input: usize, taken: Seq<usize>) -> bool {
    found.by@.contains_key(input) && exists|k: int|
        0 <= k < taken.len() && found.by@.contains_key(#[trigger] taken[k]) && found.by@[taken[k]]
            != found.by@[input]
}

/// What the column of a placeholder holds on a row.
pub(super) open spec fn held_in(w: World, s: Scope, name: Text) -> Value {
    one(column(Value::Map(s.row), "$ph."@ + name))
}

/// Whether a term is worth what the column of a placeholder holds, where a search keeps the
/// letters of its keys.
pub(super) open spec fn has_column(l: Lowering, of: Term, name: Text) -> bool {
    l.profile.says().language == "yaral"@ ==> forall|w: World, s: Scope|
        keeps_case(l, w) ==> worth(w, of, s, #[trigger] held_in(w, s, name))
}

/// Whether a key is the column of a placeholder on each side.
pub(super) open spec fn is_column(l: Lowering, name: Text, key: (Term, Term)) -> bool {
    has_column(l, key.0, name) && has_column(l, key.1, name)
}

/// Whether a key is that of a placeholder that the input shares.
pub(super) open spec fn by_placeholder(
    l: Lowering,
    input: usize,
    taken: Seq<usize>,
    key: (Term, Term),
) -> bool {
    exists|n: int|
        0 <= n < l.placeholders.entries().len() && shares(
            (#[trigger] l.placeholders.entries()[n]).1,
            input,
            taken,
        ) && is_column(l, l.placeholders.entries()[n].0@, key)
}

/// Whether an equality is between the input and one of `taken`.
pub(super) open spec fn ties(pair: Pair, input: usize, taken: Seq<usize>) -> bool {
    pair.right == input && taken.contains(pair.left) || pair.left == input && taken.contains(
        pair.right,
    )
}

/// Whether a key is an equality with the side of the input on the right.
pub(super) open spec fn is_turned(
    pair: Pair,
    input: usize,
    taken: Seq<usize>,
    key: (Term, Term),
) -> bool {
    if pair.right == input && taken.contains(pair.left) {
        key.0.formal() == pair.terms.0.formal() && key.1.formal() == pair.terms.1.formal()
    } else {
        key.0.formal() == pair.terms.1.formal() && key.1.formal() == pair.terms.0.formal()
    }
}

/// Whether a key is one of the equalities between the input and one of `taken`.
pub(super) open spec fn of_pair(
    events: Events,
    input: usize,
    taken: Seq<usize>,
    key: (Term, Term),
) -> bool {
    exists|n: int|
        0 <= n < events.pairs@.len() && ties(#[trigger] events.pairs@[n], input, taken)
            && is_turned(events.pairs@[n], input, taken, key)
}

/// Whether a key is the start of the window, of the input and of the first of `taken` that has
/// one.
pub(super) open spec fn of_window(
    l: Lowering,
    input: usize,
    taken: Seq<usize>,
    key: (Term, Term),
) -> bool {
    may_time(l, input as int) && exists|k: int|
        0 <= k < taken.len() && may_time(l, (#[trigger] taken[k]) as int) && (forall|m: int|
            0 <= m < k ==> !events_at(l, #[trigger] taken[m] as int)) && reads(
            key.0,
            read_term(l, taken[k] as int, "$ws"@, Ctx::Above),
        ) && reads(key.1, read_term(l, input as int, "$ws"@, Ctx::Above))
}

/// Whether the keys of the join that adds an input are those that it shares with `taken`: its
/// placeholders, its equalities and its window, each, and no other.
pub(super) open spec fn keys_said(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    input: usize,
    taken: Seq<usize>,
    keys: Seq<(Term, Term)>,
) -> bool {
    &&& forall|k: int|
        0 <= k < keys.len() ==> by_placeholder(l, input, taken, #[trigger] keys[k]) || of_pair(
            events,
            input,
            taken,
            keys[k],
        ) || (window matches Some(w) && in_blocks(w) && of_window(l, input, taken, keys[k]))
    &&& forall|n: int|
        0 <= n < l.placeholders.entries().len() && shares(
            (#[trigger] l.placeholders.entries()[n]).1,
            input,
            taken,
        ) ==> exists|k: int|
            0 <= k < keys.len() && is_column(l, l.placeholders.entries()[n].0@, #[trigger] keys[k])
    &&& forall|n: int|
        0 <= n < events.pairs@.len() && ties(#[trigger] events.pairs@[n], input, taken) ==> exists|
            k: int,
        |
            0 <= k < keys.len() && is_turned(events.pairs@[n], input, taken, #[trigger] keys[k])
    &&& (window matches Some(w) && in_blocks(w)) && events_at(l, input as int) && (exists|m: int|
        0 <= m < taken.len() && events_at(l, #[trigger] taken[m] as int)) ==> exists|k: int|
        0 <= k < keys.len() && of_window(l, input, taken, #[trigger] keys[k])
}

/// The keys one kind after the other.
proof fn lemma_keys_said(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    input: usize,
    taken: Seq<usize>,
    shared: Seq<(Term, Term)>,
    pairs: Seq<(Term, Term)>,
    start: Option<(Term, Term)>,
    keys: Seq<(Term, Term)>,
)
    requires
        forall|k: int|
            0 <= k < shared.len() ==> by_placeholder(l, input, taken, #[trigger] shared[k]),
        forall|n: int|
            0 <= n < l.placeholders.entries().len() && shares(
                (#[trigger] l.placeholders.entries()[n]).1,
                input,
                taken,
            ) ==> exists|k: int|
                0 <= k < shared.len() && is_column(
                    l,
                    l.placeholders.entries()[n].0@,
                    #[trigger] shared[k],
                ),
        forall|k: int| 0 <= k < pairs.len() ==> of_pair(events, input, taken, #[trigger] pairs[k]),
        forall|n: int|
            0 <= n < events.pairs@.len() && ties(#[trigger] events.pairs@[n], input, taken)
                ==> exists|k: int|
                0 <= k < pairs.len() && is_turned(
                    events.pairs@[n],
                    input,
                    taken,
                    #[trigger] pairs[k],
                ),
        match start {
            Some(key) => window matches Some(w) && in_blocks(w) && of_window(l, input, taken, key),
            None => window matches Some(w) && in_blocks(w) ==> !events_at(l, input as int)
                || forall|k: int|
                0 <= k < taken.len() ==> !events_at(l, #[trigger] taken[k] as int),
        },
        keys == shared + pairs + match start {
            Some(key) => seq![key],
            None => Seq::empty(),
        },
    ensures
        keys_said(l, events, window, input, taken, keys),
{
    let (a, b) = (shared.len() as int, pairs.len() as int);
    assert forall|k: int| 0 <= k < keys.len() implies by_placeholder(
        l,
        input,
        taken,
        #[trigger] keys[k],
    ) || of_pair(events, input, taken, keys[k]) || (window matches Some(w) && in_blocks(w)
        && of_window(l, input, taken, keys[k])) by {
        if k < a {
            assert(keys[k] == shared[k]);
        } else if k < a + b {
            assert(keys[k] == pairs[k - a]);
        } else {
            assert(keys[k] == start->0);
        }
    }
    assert forall|n: int|
        0 <= n < l.placeholders.entries().len() && shares(
            (#[trigger] l.placeholders.entries()[n]).1,
            input,
            taken,
        ) implies exists|k: int|
        0 <= k < keys.len() && is_column(l, l.placeholders.entries()[n].0@, #[trigger] keys[k]) by {
        let k = choose|k: int|
            0 <= k < shared.len() && is_column(
                l,
                l.placeholders.entries()[n].0@,
                #[trigger] shared[k],
            );
        assert(keys[k] == shared[k]);
    }
    assert forall|n: int|
        0 <= n < events.pairs@.len() && ties(
            #[trigger] events.pairs@[n],
            input,
            taken,
        ) implies exists|k: int|
        0 <= k < keys.len() && is_turned(events.pairs@[n], input, taken, #[trigger] keys[k]) by {
        let k = choose|k: int|
            0 <= k < pairs.len() && is_turned(events.pairs@[n], input, taken, #[trigger] pairs[k]);
        assert(keys[a + k] == pairs[k]);
    }
    if start is Some {
        assert(keys[a + b] == start->0);
    }
}

// ---- The tests
/// Whether a test holds the time of an input to the window of the pivot.
pub(super) open spec fn slides_from(
    l: Lowering,
    window: Window,
    pivot: usize,
    other: usize,
    right: usize,
    test: Predicate,
) -> bool {
    detections_at(l, other as int) || exists|p: Term, t: Term| #[trigger]
        super::sliding::slid(
            test,
            p,
            t,
            window.seconds as int,
            window.kind is After,
            open_name(l, "window_edges"@),
        ) && reads(p, read_term(l, pivot as int, "$time"@, Ctx::Where { right })) && reads(
            t,
            read_term(l, other as int, "$time"@, Ctx::Where { right }),
        )
}

/// Whether a test is that of a sliding window for an input.
pub(super) open spec fn slides_to(
    l: Lowering,
    window: Option<Window>,
    input: usize,
    test: Predicate,
) -> bool {
    window matches Some(w) && (pivot_of(w.kind) matches Some(pivot) && input != pivot && may_time(
        l,
        input as int,
    ) && slides_from(l, w, pivot, input, input, test))
}

/// Whether the tests of the join that adds an input are those that it was given, that of the
/// sliding window, those of the intervals of entities, and those that no event is taken twice.
pub(super) open spec fn tests_said(
    l: Lowering,
    window: Option<Window>,
    input: usize,
    taken: Seq<usize>,
    given: Seq<Predicate>,
    tests: Seq<Predicate>,
) -> bool {
    &&& forall|k: int|
        0 <= k < tests.len() ==> among(given, #[trigger] tests[k]) || slides_to(
            l,
            window,
            input,
            tests[k],
        ) || lets_twice(l, tests[k]) || exists|m: int|
            0 <= m < taken.len() && entity_with(l, input, #[trigger] taken[m])
    &&& forall|g: int| 0 <= g < given.len() ==> among(tests, #[trigger] given[g])
    &&& (window matches Some(w) && pivot_of(w.kind) matches Some(pivot) && input != pivot)
        && events_at(l, input as int) ==> exists|k: int|
        0 <= k < tests.len() && slides_to(l, window, input, #[trigger] tests[k])
}

/// Whether a test holds of every row where one event may be that of two variables.
pub(super) open spec fn lets_twice(l: Lowering, test: Predicate) -> bool {
    forall|w: World, s: Scope|
        !second(w.env, open_name(l, "same_event"@)) ==> #[trigger] true_when(w, test, s, true)
}

/// What is open between true and something else is true where the first is taken.
proof fn lemma_open_first(w: World, of: means::Open<means::Predicate>, s: Scope)
    requires
        of.candidates matches Some(ps) && ps.len() == 2 && ps[0] == means::Predicate::Lit(
            Truth::True,
        ),
        !second(w.env, of.id),
    ensures
        tells(w, means::Predicate::Open(of), s, true),
{
    broadcast use lemma_open_pred;

    let first = of.candidates->0[0];
    lemma_literal_tells(w, Truth::True, s);
    reveal(tells);
}

/// A predicate that is open between true and something else is such a test.
proof fn lemma_lets_twice(
    l: Lowering,
    test: Predicate,
    node: formal::Json,
    why: Unknown,
    yes: formal::Json,
    no: formal::Json,
)
    requires
        dressed(test.formal(), node),
        why.name() == open_name(l, "same_event"@),
        forall|p: means::Predicate| #[trigger]
            says(yes, p) ==> p == means::Predicate::Lit(Truth::True),
        forall|p: means::Predicate| #[trigger]
            says(node, p) ==> (p matches means::Predicate::Open(of) && opens(of, why, yes, no)),
    ensures
        lets_twice(l, test),
{
    assert forall|w: World, s: Scope|
        !second(w.env, open_name(l, "same_event"@)) implies #[trigger] true_when(
        w,
        test,
        s,
        true,
    ) by {
        assert forall|p: means::Predicate| #[trigger] says(test.formal(), p) implies tells(
            w,
            p,
            s,
            true,
        ) by {
            lemma_dressed(test.formal(), node, p);
            let of = p->Open_0;
            lemma_open_first(w, of, s);
        }
    }
}

/// Whether a test is written as one of some.
pub(super) open spec fn among(tests: Seq<Predicate>, test: Predicate) -> bool {
    exists|k: int| 0 <= k < tests.len() && (#[trigger] tests[k]).formal() == test.formal()
}

/// The tests one kind after the other.
proof fn lemma_tests_said(
    l: Lowering,
    window: Option<Window>,
    input: usize,
    taken: Seq<usize>,
    given: Seq<Predicate>,
    again: Seq<Predicate>,
    slide: Option<Predicate>,
    times: Seq<Predicate>,
    apart: Seq<Predicate>,
    tests: Seq<Predicate>,
)
    requires
        same_tests(again, given),
        match slide {
            Some(test) => slides_to(l, window, input, test),
            None => window matches Some(w) ==> (pivot_of(w.kind) matches Some(pivot) ==> input
                == pivot || !events_at(l, input as int)),
        },
        times.len() > 0 ==> exists|k: int|
            0 <= k < taken.len() && entity_with(l, input, #[trigger] taken[k]),
        tests == again + match slide {
            Some(test) => seq![test],
            None => Seq::empty(),
        } + times + apart,
        forall|k: int| 0 <= k < apart.len() ==> lets_twice(l, #[trigger] apart[k]),
    ensures
        tests_said(l, window, input, taken, given, tests),
{
    let a = again.len() as int;
    assert forall|k: int| 0 <= k < tests.len() implies among(given, #[trigger] tests[k])
        || slides_to(l, window, input, tests[k]) || lets_twice(l, tests[k]) || exists|m: int|
        0 <= m < taken.len() && entity_with(l, input, #[trigger] taken[m]) by {
        if k < a {
            assert(tests[k] == again[k]);
            assert(given[k].formal() == tests[k].formal());
        } else if slide is Some && k == a {
            assert(tests[k] == slide->0);
        } else if k >= tests.len() - apart.len() {
            assert(tests[k] == apart[k - (tests.len() - apart.len())]);
        } else {
            assert(times.len() > 0);
        }
    }
    assert forall|g: int| 0 <= g < given.len() implies among(tests, #[trigger] given[g]) by {
        assert(tests[g] == again[g]);
        assert(again[g].formal() == given[g].formal());
    }
    if slide is Some {
        assert(tests[a] == slide->0);
    }
}

// ---- The joins
/// The first inputs of a chain.
pub(super) open spec fn inputs_of(chain: Seq<(usize, Vec<Predicate>)>, n: int) -> Seq<usize> {
    Seq::new(n as nat, |k: int| chain[k].0)
}

/// Whether a link is of the input at `i` of a chain, with the keys and tests that it shares with
/// those before it.
pub(super) open spec fn link_on(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Seq<(usize, Vec<Predicate>)>,
    i: int,
    link: Link,
) -> bool {
    let input = chain[i].0;
    &&& link.var == l.inputs@[input as int].var@
    &&& i > 0 ==> keys_said(l, events, window, input, inputs_of(chain, i), link.keys) && tests_said(
        l,
        window,
        input,
        inputs_of(chain, i),
        chain[i].1@,
        link.tests,
    )
}

/// Whether a link adds an input to those of `taken`, with a plan of its own, on what it shares
/// with them and where the tests that it was given hold.
pub(super) open spec fn link_to(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    input: usize,
    given: Seq<Predicate>,
    taken: Seq<usize>,
    link: Link,
) -> bool {
    &&& link.var == l.inputs@[input as int].var@
    &&& keys_said(l, events, window, input, taken, link.keys)
    &&& tests_said(l, window, input, taken, given, link.tests)
}

/// Whether some rows are the left join of others with a link's, with the zeros of its input.
pub(super) open spec fn left_on(
    j: formal::Json,
    left: formal::Json,
    link: Link,
    one: Input,
) -> bool {
    exists|k: formal::Json| #[trigger]
        joins(k, JoinKind::Left, left, link.plan, link.keys, link.tests) && zeros_set(j, k, one)
}

/// Whether the rows with one input more are those of a link.
pub(super) open spec fn joined_by(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    input: usize,
    given: Seq<Predicate>,
    taken: Seq<usize>,
    (j, left, plan): (formal::Json, formal::Json, formal::Json),
    link: Link,
) -> bool {
    &&& link_to(l, events, window, input, given, taken, link)
    &&& link.plan == plan
    &&& if l.optional@.contains(input) {
        left_on(j, left, link, l.inputs@[input as int])
    } else {
        joins(j, JoinKind::Inner, left, link.plan, link.keys, link.tests)
    }
}

/// The same with its plan among some.
spec fn link_of(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    plans: Seq<Plan>,
    chain: Seq<(usize, Vec<Predicate>)>,
    i: int,
    link: Link,
) -> bool {
    link_on(l, events, window, chain, i, link) && link.plan == plans[chain[i].0 as int].formal()
}

/// Whether some links are those of a chain, one for each input of it.
spec fn chain_links(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    plans: Seq<Plan>,
    chain: Seq<(usize, Vec<Predicate>)>,
    links: Seq<Link>,
) -> bool {
    links.len() == chain.len() && forall|i: int|
        0 <= i < links.len() ==> link_of(l, events, window, plans, chain, i, #[trigger] links[i])
}

/// Whether some links are those of a chain, each with the plan of its input.
pub(super) open spec fn joined_as(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Seq<(usize, Vec<Predicate>)>,
    links: Seq<Link>,
) -> bool {
    links.len() == chain.len() && forall|i: int|
        0 <= i < links.len() ==> link_on(l, events, window, chain, i, #[trigger] links[i])
            && plan_of(l, events, window, chain[i].0 as int, links[i].plan)
}

/// More links say nothing of the first joins.
proof fn lemma_spine_more(j: formal::Json, links: Seq<Link>, n: int, link: Link)
    requires
        1 <= n <= links.len(),
        spine(j, links, n),
    ensures
        spine(j, links.push(link), n),
    decreases n,
{
    let more = links.push(link);
    assert(more[0] == links[0] && more[n - 1] == links[n - 1]);
    if n > 1 {
        let m = choose|m: formal::Json| #[trigger]
            joins(j, JoinKind::Inner, m, links[n - 1].plan, links[n - 1].keys, links[n - 1].tests)
                && spine(m, links, n - 1);
        lemma_spine_more(m, links, n - 1, link);
        assert(joins(j, JoinKind::Inner, m, more[n - 1].plan, more[n - 1].keys, more[n - 1].tests)
            && spine(m, more, n - 1));
    }
}

/// Whether each input of a chain has to be there.
pub(super) open spec fn all_need(l: Lowering, chain: Seq<(usize, Vec<Predicate>)>) -> bool {
    forall|i: int|
        0 <= i < chain.len() ==> (#[trigger] chain[i]).0 < l.inputs@.len() && !l.optional@.contains(
            chain[i].0,
        )
}

/// Whether some chains are one, of one input that may be absent.
pub(super) open spec fn is_lone(l: Lowering, chains: Vec<Chain>) -> bool {
    chains@.len() == 1 && chains@[0]@.len() == 1 && chains@[0]@[0].0 < l.inputs@.len()
        && l.optional@.contains(chains@[0]@[0].0)
}

/// Whether the joins are those of the events that have to be there, and behind them one for each
/// that may be absent.
pub(super) open spec fn stand_apart(l: Lowering, joins: Seq<Vec<Chain>>) -> bool {
    &&& joins.len() > 1
    &&& joins[0]@.len() == 1
    &&& joins[0]@[0]@.len() > 0
    &&& all_need(l, joins[0]@[0]@)
    &&& forall|g: int| 1 <= g < joins.len() ==> is_lone(l, #[trigger] joins[g])
}

/// The inputs of the first `g` of some joins.
pub(super) open spec fn taken_at(joins: Seq<Vec<Chain>>, g: int) -> Seq<usize>
    decreases g,
{
    if g <= 0 {
        Seq::empty()
    } else {
        taken_at(joins, g - 1) + inputs_of(joins[g - 1]@[0]@, joins[g - 1]@[0]@.len() as int)
    }
}

/// The joins of the events that have to be there, with their rows, and behind them the links of
/// those that may be absent, with their inputs.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct Apart {
    pub first: formal::Json,
    pub links: Seq<Link>,
    pub lasts: Seq<Link>,
    pub ones: Seq<Input>,
}

/// Whether some rows are those of the first joins and of the first `n` links behind them.
pub(super) open spec fn apart_upto(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    joins: Seq<Vec<Chain>>,
    j: formal::Json,
    apart: Apart,
    n: int,
) -> bool {
    &&& joined_as(l, events, window, joins[0]@[0]@, apart.links)
    &&& spine(apart.first, apart.links, apart.links.len() as int)
    &&& apart.lasts.len() == n && apart.ones.len() == n
    &&& left_spine(j, apart.first, apart.lasts, apart.ones, n)
    &&& forall|g: int|
        0 <= g < n ==> is_last(
            l,
            events,
            window,
            joins,
            g,
            #[trigger] apart.lasts[g],
            apart.ones[g],
        )
}

/// Whether a link is that of an event that may be absent: on what it shares with the inputs
/// before it, where the conditions of its chain hold, and with the plan of its rows.
pub(super) open spec fn is_last(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    joins: Seq<Vec<Chain>>,
    g: int,
    link: Link,
    one: Input,
) -> bool {
    let (input, given) = joins[g + 1]@[0]@[0];
    &&& one == l.inputs@[input as int]
    &&& link_to(l, events, window, input, given@, taken_at(joins, g + 1), link)
    &&& plan_of(l, events, window, input as int, link.plan)
}

/// Whether some rows are those of all these joins.
pub(super) open spec fn joined_apart_as(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    joins: Seq<Vec<Chain>>,
    j: formal::Json,
    apart: Apart,
) -> bool {
    apart_upto(l, events, window, joins, j, apart, joins.len() - 1)
}

/// More links say nothing of the first left joins.
proof fn lemma_left_more(
    j: formal::Json,
    m: formal::Json,
    lasts: Seq<Link>,
    ones: Seq<Input>,
    n: int,
    link: Link,
    one: Input,
)
    requires
        0 <= n <= lasts.len(),
        ones.len() == lasts.len(),
        left_spine(j, m, lasts, ones, n),
    ensures
        left_spine(j, m, lasts.push(link), ones.push(one), n),
    decreases n,
{
    if n > 0 {
        let (more, others) = (lasts.push(link), ones.push(one));
        let last = lasts[n - 1];
        assert(more[n - 1] == last && others[n - 1] == ones[n - 1]);
        let (k, below) = choose|k: formal::Json, below: formal::Json|
            #![trigger joins(k, JoinKind::Left, below, last.plan, last.keys, last.tests)]
            zeros_set(j, k, ones[n - 1]) && joins(
                k,
                JoinKind::Left,
                below,
                last.plan,
                last.keys,
                last.tests,
            ) && left_spine(below, m, lasts, ones, n - 1);
        lemma_left_more(below, m, lasts, ones, n - 1, link, one);
        assert(joins(
            k,
            JoinKind::Left,
            below,
            more[n - 1].plan,
            more[n - 1].keys,
            more[n - 1].tests,
        ));
    }
}

/// One link more behind the others.
proof fn lemma_apart_more(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    all: Seq<Vec<Chain>>,
    before: formal::Json,
    j: formal::Json,
    had: Apart,
    link: Link,
    g: int,
)
    requires
        1 <= g < all.len(),
        is_lone(l, all[g]),
        apart_upto(l, events, window, all, before, had, g - 1),
        link_to(l, events, window, all[g]@[0]@[0].0, all[g]@[0]@[0].1@, taken_at(all, g), link),
        plan_of(l, events, window, all[g]@[0]@[0].0 as int, link.plan),
        left_on(j, before, link, l.inputs@[all[g]@[0]@[0].0 as int]),
    ensures
        apart_upto(
            l,
            events,
            window,
            all,
            j,
            Apart {
                lasts: had.lasts.push(link),
                ones: had.ones.push(l.inputs@[all[g]@[0]@[0].0 as int]),
                ..had
            },
            g,
        ),
{
    let one = l.inputs@[all[g]@[0]@[0].0 as int];
    let (lasts, ones) = (had.lasts.push(link), had.ones.push(one));
    lemma_left_more(before, had.first, had.lasts, had.ones, g - 1, link, one);
    let k = choose|k: formal::Json| #[trigger]
        joins(k, JoinKind::Left, before, link.plan, link.keys, link.tests) && zeros_set(j, k, one);
    assert(lasts[g - 1] == link && ones[g - 1] == one);
    assert(joins(
        k,
        JoinKind::Left,
        before,
        lasts[g - 1].plan,
        lasts[g - 1].keys,
        lasts[g - 1].tests,
    ));
    assert(left_spine(j, had.first, lasts, ones, g));
    assert forall|i: int| 0 <= i < g implies is_last(
        l,
        events,
        window,
        all,
        i,
        #[trigger] lasts[i],
        ones[i],
    ) by {
        if i < g - 1 {
            assert(lasts[i] == had.lasts[i] && ones[i] == had.ones[i]);
        }
    }
}

} // verus!
