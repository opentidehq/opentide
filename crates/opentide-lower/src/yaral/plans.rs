//! The plan of a query made of what was read: zero value filters, joins,
//! windows, the group and what comes after it.
//!
//! What is proved: the `group` has the keys of `match` and the bounds of its window behind them,
//! with the aggregates (`summed`), and the columns of `outcome` and the filters of `condition`
//! stand over it, or over the joined rows, in their order (`over_rows`). `found_groups` says what
//! the rows of those are. The rest of the file is pending #5246.

use std::collections::HashSet;
use vstd::prelude::*;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::{json as formal, module as means, value::Text};
use opentide_yaral::reading::{Line, Query, Says, Sign};

use super::absent::Chain;
use super::carried::carried;
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_placed, reads};
#[cfg(verus_keep_ghost)]
use super::conditions::{is_sifted, tests_of};
use super::exists::ROW;
use super::fields::{self, Source};
#[cfg(verus_keep_ghost)]
use super::fits::read_term;
#[cfg(verus_keep_ghost)]
use super::found::{lemma_sifted_alike, sets_of, stands_over};
use super::funcs::duration;
#[cfg(verus_keep_ghost)]
use super::grouping::{adds_bounds, groups_by, is_summed, lemma_groups_by};
use super::paired::join_on;
use super::query::{
    Blocks, Conditions, Events, Outcomes, Rest, Window, WindowKind, assignment, bare_variable,
};
use super::read_rows::over_input;
use super::shape::{INPUTS, TALL, filtered, height, mapped, stages, too_tall};
#[cfg(verus_keep_ghost)]
use super::sifted::sets_turned;
use super::sliding::{far_end, slides};
use super::tail::is_true;
use super::windows::{hopped, tumbled};
use super::{Ctx, Lowering, Placeholder};
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Choice, Constant, Frame, From, Keys, Limit, Op, Order, Plan,
    Predicate, Term, Why,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Chosen as _, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
use crate::words::{BoxRows, JoinKind, MissingKey, OnEmpty, Truth};

impl Lowering<'_, '_> {
    /// The zero value filters of the match variables.
    // unproved(pending #5246)
    pub(super) fn zero_filters(&mut self, parts: &Query, events: &mut Events) {
        if self.search {
            return;
        }
        if self.option(parts, "allow_zero_values").is_some_and(is_true) {
            return;
        }
        let Some(at) = parts.matched.first().map(|clause| &clause.at) else {
            return;
        };
        let place = self.session.place(*at);
        let keys: Vec<String> = self.keys.iter().cloned().collect();
        for name in keys {
            let Some(found) = self.placeholders.get(&name) else {
                continue;
            };
            let (false, Some(zero)) = (found.made, found.zero.clone()) else {
                continue;
            };
            // What is joined with one that has a value has that value too.
            let there = |i: &&usize| !self.optional.contains(i);
            let on: Vec<usize> = match found.inputs.iter().find(there) {
                Some(first) => vec![*first],
                None => found.inputs.clone(),
            };
            let column = Term::field(&format!("$ph.{name}"), None).at(place, &[]);
            let test = match (&zero, zero.term(self.profile)) {
                (_, Some(zero)) => Predicate::test(
                    column,
                    Op::Eq(None),
                    vec![zero.at(place, &[])],
                    Truth::False,
                )
                .negated(),
                (fields::Zero::EnumOpen(_), None) => Predicate::present(column),
                _ => continue,
            };
            let test = test.from(From::Engine).at(place, &[]);
            for input in on {
                if let Some(filters) = events.filters.get_mut(input) {
                    filters.push(test.again());
                }
            }
        }
    }

    /// The order in which the inputs are joined: what is connected, then the
    /// rest, with those that may be absent last.
    pub(super) fn join_order(&self, events: &Events, window: Option<&Window>) -> Vec<usize> {
        let count = self.inputs.len();
        let absent = &self.optional;
        let mut order: Vec<usize> = Vec::new();
        let pivot = match window.map(|w| &w.kind) {
            Some(WindowKind::After(p) | WindowKind::Before(p)) => Some(*p),
            _ => None,
        };
        if let Some(p) = pivot {
            order.push(p);
        }
        let connected = |a: usize, order: &[usize]| {
            self.placeholders
                .iter()
                .any(|(_, p)| p.inputs.contains(&a) && p.inputs.iter().any(|i| order.contains(i)))
                || events.pairs.iter().any(|p| {
                    (p.left == a && order.contains(&p.right))
                        || (p.right == a && order.contains(&p.left))
                })
        };
        while order.len() < count {
            let waiting: Vec<usize> = (0..count).filter(|i| !order.contains(i)).collect();
            let present: Vec<usize> = waiting
                .iter()
                .copied()
                .filter(|i| !absent.contains(i))
                .collect();
            let among = if present.is_empty() {
                &waiting
            } else {
                &present
            };
            let next = among
                .iter()
                .copied()
                .find(|i| connected(*i, &order))
                .or_else(|| among.first().copied());
            match next {
                Some(next) => order.push(next),
                None => break,
            }
        }
        order
    }

    /// The window's bins or hops on an input that has events.
    pub(super) fn windowed(&mut self, plan: Plan, input: usize, window: &Window) -> Plan {
        let Some(one) = self.inputs.get(input) else {
            return plan;
        };
        if !self.has_time(input) {
            return plan;
        }
        let at = self.session.place(window.at);
        // The rows of a stage are where its own windows start.
        let time = match one.source {
            Source::Stage(_) => "window_start",
            _ => "$time",
        };
        match window.kind {
            WindowKind::Tumbling => {
                let origin = self.profile.unknown("tumbling_origin");
                tumbled(plan, time, window.seconds, &origin, at)
            }
            WindowKind::Hop => {
                let step = self.profile.unknown("hop_step");
                let origin = self.profile.unknown("hop_origin");
                hopped(plan, time, window.seconds, &step, &origin, at)
            }
            WindowKind::After(_) | WindowKind::Before(_) => plan,
        }
    }

    /// The time between an event and the pivot of a sliding window.
    pub(super) fn sliding(
        &mut self,
        window: &Window,
        pivot: usize,
        other: usize,
        right: usize,
    ) -> Predicate {
        let at = self.session.place(window.at);
        let ctx = Ctx::Where { right };
        let pivot_time = self.named(pivot, "$time", ctx).at(at, &[]);
        let time = self.named(other, "$time", ctx).at(at, &[]);
        let after = matches!(window.kind, WindowKind::After(_));
        let why = self.profile.unknown("window_edges");
        slides(&pivot_time, &time, window.seconds, after, &why, at)
    }

    /// An entity applies at the time of an event.
    fn interval(&mut self, graph: usize, event: usize, right: usize) -> Predicate {
        let at = self.inputs.get(graph).map_or(ByteSpan::new(0, 0), |i| i.at);
        let at = self.session.place(at);
        let ctx = Ctx::Where { right };
        let time = self.named(event, "$time", ctx).at(at, &[]);
        let start = self
            .named(graph, "metadata.interval.start_time", ctx)
            .at(at, &[]);
        let end = self
            .named(graph, "metadata.interval.end_time", ctx)
            .at(at, &[]);
        let bounds = |inclusive: bool| {
            let low = Predicate::test(time.again(), Op::Ge, vec![start.again()], Truth::False)
                .converted(crate::words::As::Time)
                .at(at, &[]);
            let op = if inclusive { Op::Le } else { Op::Lt };
            let high = Predicate::test(time.again(), op, vec![end.again()], Truth::False)
                .converted(crate::words::As::Time)
                .at(at, &[]);
            Predicate::all(vec![low, high]).at(at, &[])
        };
        Predicate::open(
            &self.profile.unknown("interval_edges"),
            bounds(true),
            bounds(false),
        )
        .at(at, &[])
    }

    /// Whether a search has several rows of one event or entity, one for each
    /// element of a repeated field, of which it gives one for each value that it
    /// shows. Known once all that the query reads is read.
    // unproved(pending #5246)
    pub(super) fn copies(&self) -> bool {
        self.search && self.rows && self.inputs.iter().any(fields::Input::unnests)
    }

    /// What tells the event or the row of an input from every other one, also in
    /// its copies.
    // unproved(pending #5246)
    pub(super) fn identity(&self, input: usize) -> Term {
        let name = if self.has_no_id(input) { ROW } else { "$id" };
        self.named(input, name, Ctx::Above)
    }

    /// The plan of each input, below any join.
    pub(super) fn input_plan(
        &mut self,
        input: usize,
        events: &Events,
        window: Option<&Window>,
    ) -> Plan {
        let at = self
            .session
            .place(self.inputs.get(input).map_or(ByteSpan::new(0, 0), |i| i.at));
        let Some(one) = self.inputs.get(input) else {
            return Plan::source(&["events".to_owned()]).at(at, &[]);
        };
        let base = match &one.source {
            Source::Events => Plan::source(&["events".to_owned()]),
            Source::Detections => Plan::source(&["detection".to_owned()]),
            Source::Graph => {
                let mut columns: Vec<String> = one.table.iter().cloned().collect();
                for name in ["metadata.interval.start_time", "metadata.interval.end_time"] {
                    if !columns.iter().any(|c| c == name) {
                        columns.push(name.to_owned());
                    }
                }
                self.graph(input, columns, at)
            }
            Source::Table(table) => Plan::reference(table, one.table.iter().cloned().collect()),
            Source::Stage(stage) => Plan::named(&format!("stage::{stage}")),
        }
        .at(at, &[]);
        // Two rows of a table may be alike, so each has a number before it is
        // copied. Whichever the engine gives it, no other row has it.
        let base = if self.copies() && self.has_no_id(input) {
            let number = Aggregate::new(ROW, Agg::RowNumber).at(at, &[]);
            base.window(Keys::None, Order::default(), Frame::All, vec![number])
                .at(at, &[])
        } else {
            base
        };
        let bound = events
            .bound
            .get(input)
            .into_iter()
            .flatten()
            .map(|(name, value, span)| (name.clone(), value.again(), self.session.place(*span)))
            .collect();
        let filters = events
            .filters
            .get(input)
            .into_iter()
            .flatten()
            .map(|filter| {
                let span = crate::form::under(filter.draft(), "at").and_then(places);
                (filter.again(), span.unwrap_or(at))
            })
            .collect();
        let mut plan = over_input(one, base, bound, filters, at);
        if let Some(window) = window {
            plan = self.windowed(plan, input, window);
        }
        plan
    }

    /// One row of one input, with its columns under the variable's name.
    pub(super) fn projected(
        &self,
        input: usize,
        plan: Plan,
        events: &Events,
        at: ByteSpan,
    ) -> Plan {
        let Some(one) = self.inputs.get(input) else {
            return plan;
        };
        let marked = self.has_no_id(input);
        let mark = if marked && self.copies() {
            Some((ROW.to_owned(), Term::field(ROW, None).at(at, &[])))
        } else if marked && self.optional.contains(&input) {
            Some((
                ROW.to_owned(),
                Term::constant(Constant::Bool(true)).at(at, &[]),
            ))
        } else {
            None
        };
        let bound = events
            .bound
            .get(input)
            .into_iter()
            .flatten()
            .map(|(name, _, _)| name.clone())
            .collect();
        carried(one, plan, mark, bound, at)
    }

    /// The inputs joined, in order, each with the conditions of its join. An
    /// input's columns are those that something read before this.
    // unproved(pending #5246)
    pub(super) fn joined(
        &mut self,
        events: &Events,
        window: Option<&Window>,
        order: &[usize],
        joins: Vec<Vec<Chain>>,
    ) -> Plan {
        let at = self
            .session
            .place(self.inputs.first().map_or(ByteSpan::new(0, 0), |i| i.at));
        let mut plans: Vec<Plan> = Vec::new();
        for input in 0..self.inputs.len() {
            let plan = self.input_plan(input, events, window);
            plans.push(self.projected(input, plan, events, at));
        }
        let mut taken: Vec<usize> = Vec::new();
        let mut result: Option<Plan> = None;
        for chains in joins {
            let mut made: Vec<Plan> = Vec::new();
            let inputs: Vec<usize> = chains.iter().flatten().map(|(input, _)| *input).collect();
            let several = chains.len() > 1;
            for (n, chain) in chains.into_iter().enumerate() {
                let keeps = several.then(|| self.keeps(n, &chain, at));
                let start = result.as_ref().map(Plan::again);
                let plan = self.chained(start, chain, &taken, &plans, events, window);
                made.extend(plan.map(|plan| match keeps {
                    Some(keeps) => plan.filter(keeps).at(at, &[]),
                    None => plan,
                }));
            }
            taken.extend(inputs);
            result = if made.len() > 1 {
                Some(Plan::union(made).at(at, &[]))
            } else {
                made.pop().or(result)
            };
        }
        if self.all_optional() {
            result = result.map(|joined| {
                order
                    .iter()
                    .fold(joined, |plan, input| self.zeros_above(plan, *input, at))
            });
        }
        result.unwrap_or_else(|| Plan::source(&["events".to_owned()]).at(at, &[]))
    }

    /// The rows so far with each input of a chain joined to them.
    // unproved(pending #5246)
    fn chained(
        &mut self,
        mut result: Option<Plan>,
        chain: Chain,
        taken: &[usize],
        plans: &[Plan],
        events: &Events,
        window: Option<&Window>,
    ) -> Option<Plan> {
        let at = self
            .session
            .place(self.inputs.first().map_or(ByteSpan::new(0, 0), |i| i.at));
        let mut taken = taken.to_vec();
        for (input, mut wheres) in chain {
            let Some(plan) = plans.get(input).map(Plan::again) else {
                continue;
            };
            let Some(left) = result.take() else {
                taken.push(input);
                result = Some(plan);
                continue;
            };
            let mut keys = self.placeholder_keys(input, &taken, at);
            keys.extend(Self::pair_keys(events, input, &taken));
            if let Some(window) = window
                && matches!(window.kind, WindowKind::Tumbling | WindowKind::Hop)
                && let (Some(&first), true) = (
                    taken.iter().find(|i| self.has_time(**i)),
                    self.has_time(input),
                )
            {
                let l = self.named(first, "$ws", Ctx::Above).at(at, &[]);
                let r = self.named(input, "$ws", Ctx::Above).at(at, &[]);
                keys.push((l, r));
            }
            if let Some(window) = window
                && let WindowKind::After(pivot) | WindowKind::Before(pivot) = window.kind
                && input != pivot
                && self.has_time(input)
            {
                wheres.push(self.sliding(window, pivot, input, input));
            }
            wheres.append(&mut self.intervals(events, input, &taken));
            let absent = self.optional.contains(&input);
            let kind = if self.all_optional() {
                JoinKind::Full
            } else if absent {
                JoinKind::Left
            } else {
                JoinKind::Inner
            };
            let mut joined = join_on(kind, left, plan, keys, wheres, at);
            if self.all_optional() {
                joined = self.either_window(joined, taken[0], input, window, at);
            } else if absent {
                // What a variable without events reads is its zero.
                joined = self.zeros_above(joined, input, at);
            }
            taken.push(input);
            result = Some(joined);
        }
        result
    }

    /// The equalities between `input` and what is already joined.
    fn pair_keys(events: &Events, input: usize, taken: &[usize]) -> Vec<(Term, Term)> {
        let mut keys = Vec::new();
        for pair in &events.pairs {
            let (a, b) = (pair.left, pair.right);
            let (l, r) = if b == input && taken.contains(&a) {
                (&pair.terms.0, &pair.terms.1)
            } else if a == input && taken.contains(&b) {
                (&pair.terms.1, &pair.terms.0)
            } else {
                continue;
            };
            keys.push((l.again(), r.again()));
        }
        keys
    }

    /// The variables `input` shares with what is already joined, but one that the
    /// same condition makes of others on each of them: it is equal where those
    /// are. One that only events have that may be absent is no key: see
    /// [`Self::chains`].
    // unproved(pending #5246)
    fn placeholder_keys(&self, input: usize, taken: &[usize], at: ByteSpan) -> Vec<(Term, Term)> {
        let shared = |found: &Placeholder| {
            let by = found.by.get(&input);
            by.is_some()
                && taken
                    .iter()
                    .filter_map(|other| found.by.get(other))
                    .any(|other| Some(other) != by)
        };
        self.placeholders
            .iter()
            .filter(|(_, found)| shared(found) && (self.all_optional() || !self.is_open(found)))
            .map(|(name, _)| {
                let key = Term::field(&format!("$ph.{name}"), None).at(at, &[]);
                let key = self.search_key(key, self.typed_placeholder(name), at);
                (key.again(), key)
            })
            .collect()
    }

    /// The times in which entities have to hold, as far as the join of `input`
    /// with those `taken` can test them. Two that may both be absent are tested
    /// with their group: see [`Self::chains`].
    // unproved(pending #5246)
    fn intervals(&mut self, events: &Events, input: usize, taken: &[usize]) -> Vec<Predicate> {
        let mut out = Vec::new();
        for &other in taken {
            let both_absent = self.optional.contains(&input) && self.optional.contains(&other);
            if let Some((entity, event)) = self.timed_pair(input, other)
                && !both_absent
            {
                out.push(self.held(events, entity, event, input));
            }
        }
        out
    }

    /// Whether an input is an entity, which holds for an interval.
    // unproved(pending #5246)
    fn is_entity(&self, input: usize) -> bool {
        self.inputs
            .get(input)
            .is_some_and(|i| i.source == Source::Graph)
    }

    /// Of two inputs, the entity and the event, where one is each and the event
    /// has a time.
    // unproved(pending #5246)
    pub(super) fn timed_pair(&self, one: usize, other: usize) -> Option<(usize, usize)> {
        let (entity, event) = if self.is_entity(one) {
            (one, other)
        } else {
            (other, one)
        };
        (self.is_entity(entity) && self.has_time(event)).then_some((entity, event))
    }

    /// When an entity has to hold at the time of an event of the row. Where the
    /// two share nothing, and the entity shares something with another that has
    /// a time and has to be there, no page says whether it has to. An entity that
    /// shares nothing with any such event is held to each.
    // unproved(pending #5246)
    pub(super) fn held(
        &mut self,
        events: &Events,
        graph: usize,
        event: usize,
        right: usize,
    ) -> Predicate {
        let holds = self.interval(graph, event, right);
        let meets_another = (0..self.inputs.len()).any(|i| {
            self.has_time(i) && !self.optional.contains(&i) && self.meets(events, graph, i)
        });
        if self.meets(events, graph, event) || !meets_another {
            return holds;
        }
        let at = self.inputs.get(graph).map_or(ByteSpan::new(0, 0), |i| i.at);
        let at = self.session.place(at);
        let nothing = Predicate::literal(Truth::True).at(at, &[]);
        Predicate::open(&self.profile.unknown("interval_events"), holds, nothing).at(at, &[])
    }

    pub(super) fn has_time(&self, input: usize) -> bool {
        self.inputs.get(input).is_some_and(|i| {
            matches!(i.source, Source::Events | Source::Detections)
                || self.stage_window(i).and_then(Blocks::seconds).is_some()
        })
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The window of the stage an input reads, as [`super::query::Stage`] has it.
    #[verus_spec(r =>
        ensures
            r is Some <==> (input.source matches Source::Stage(name) && self.stages.at(name@) matches Some(stage)
                && stage.window is Some),
    )]
    pub(super) fn stage_window(&self, input: &fields::Input) -> Option<Blocks> {
        match &input.source {
            Source::Stage(name) => self.stages.get(name.as_str())?.window,
            _ => None,
        }
    }
}

impl Lowering<'_, '_> {
    /// The window of a joined row of which either side may have no event.
    fn either_window(
        &self,
        plan: Plan,
        first: usize,
        input: usize,
        window: Option<&Window>,
        at: ByteSpan,
    ) -> Plan {
        let names: &[&str] = match window.map(|w| &w.kind) {
            Some(WindowKind::Tumbling) => &["$ws"],
            Some(WindowKind::Hop) => &["$ws", "$we"],
            _ => &[],
        };
        let set: Vec<(String, Term)> = names
            .iter()
            .map(|name| {
                let sides = [first, input]
                    .map(|i| self.named(i, name, Ctx::Above).at(at, &[]))
                    .into();
                let var = self.inputs.get(first).map_or("", |i| i.shown.as_str());
                (
                    format!("{var}.{name}"),
                    Term::call("coalesce", sides).at(at, &[]),
                )
            })
            .collect();
        if set.is_empty() {
            return plan;
        }
        plan.map(set).at(at, &[])
    }

    /// The columns of an absent event read their zeros. A row of a data table
    /// that is not there has none: the page counts no value of it.
    pub(super) fn zeros_above(&self, plan: Plan, input: usize, at: ByteSpan) -> Plan {
        let Some(one) = self.inputs.get(input) else {
            return plan;
        };
        let mut set: Vec<(String, Term)> = Vec::new();
        for (name, zero) in &one.zeros {
            let column = format!("{}.{name}", one.shown);
            if set.iter().any(|(made, _)| *made == column) {
                continue;
            }
            let value = vec![
                Term::field(&column, None).at(at, &[]),
                zero.again().at(at, &[]),
            ];
            set.push((column, Term::call("coalesce", value).at(at, &[])));
        }
        if set.is_empty() {
            return plan;
        }
        plan.map(set).at(at, &[])
    }

    /// Whether events of which each may be missing are joined by what they
    /// share alone, so that a row of either side has its keys and its window.
    fn joins_either(&self, events: &Events, window: Option<&Window>) -> bool {
        let every = 0..self.inputs.len();
        let shared = |name: &String| {
            self.placeholders
                .get(name)
                .is_some_and(|p| every.clone().all(|i| p.inputs.contains(&i)))
        };
        events.pairs.is_empty()
            && events.wheres.is_empty()
            && !self.keys.is_empty()
            && self.keys.iter().all(shared)
            && self
                .placeholders
                .iter()
                .all(|(name, p)| p.inputs.len() == 1 || shared(name))
            && every.clone().all(|i| self.has_time(i))
            && !matches!(
                window.map(|w| &w.kind),
                Some(WindowKind::After(_) | WindowKind::Before(_))
            )
    }

    /// The box a whole query is, where a part of it says what nothing here has.
    // unproved(pending #5246)
    fn refused(
        &mut self,
        parts: &Query,
        events: &Events,
        window: Option<&Window>,
        grouped: bool,
    ) -> Option<Plan> {
        let pivot = match window.map(|w| &w.kind) {
            Some(WindowKind::After(p) | WindowKind::Before(p)) => Some(*p),
            _ => None,
        };
        let of_events =
            |i: &&fields::Input| matches!(i.source, Source::Events | Source::Detections);
        let mut read = self.inputs.iter().filter(of_events);
        let outer = |s: &Line| matches!(s.says, Says::Outer(_));
        // Outside the events a join is an error of the check: it is no inner join either.
        let mut statements = (parts.events.iter())
            .chain(&parts.outcome)
            .chain(&parts.condition);
        let (name, what) = if statements.any(outer) {
            ("yaral.outer_join", "a `left join` or `right join`")
        } else if pivot.is_some_and(|p| self.optional.contains(&p))
            || (self.all_optional() && !self.joins_either(events, window))
        {
            ("yaral.condition", "an event absent in one branch")
        } else if let Some(what) = self.unjoined(events, &self.join_order(events, window)) {
            ("yaral.condition", what)
        } else if self.inputs.iter().filter(of_events).count() > 1 && read.any(|i| i.var.is_empty())
        {
            // No page says whether a bare field is of the event a variable
            // names or of one more.
            ("yaral.bare_field", "fields with and without a variable")
        } else if parts.matched.len() > 1 {
            ("yaral.match", "several `match` sections")
        } else if !self.staged && parts.select.len() + parts.unselect.len() > 1 {
            ("yaral.select", "several `select` or `unselect` sections")
        } else if !self.staged
            && (parts.select.iter()).any(|section| self.selects_twice(&section.of, grouped))
        {
            ("yaral.select", "a column selected twice")
        } else if twice(parts.outcome.iter().filter_map(assigned)) {
            ("yaral.outcome", "an outcome variable assigned twice")
        } else if parts
            .outcome
            .iter()
            .filter_map(assigned)
            .any(|name| self.keys.contains(&name) || window.is_some() && is_bound(&name))
        {
            // The result would have two columns of one name.
            (
                "yaral.outcome",
                "an outcome variable named as another column",
            )
        } else {
            return None;
        };
        let of = Boxed::new(name, Why::Unsupported, vec![Argument::Of(Term::text(what))]);
        Some(Plan::boxed(of, Vec::new(), BoxRows::Any))
    }

    /// Puts the whole query together.
    // unproved(pending #5246)
    pub(super) fn materialize(
        &mut self,
        parts: &Query,
        mut events: Events,
        rest: Rest,
        outcomes: Outcomes,
        condition: Conditions,
        grouped: bool,
    ) -> Plan {
        let at = self.session.place(parts.at);
        let window = rest.window.clone();
        if let Some(whole) = self.refused(parts, &events, window.as_ref(), grouped) {
            return whole.at(at, &[]);
        }
        if self.inputs.len() > INPUTS {
            return too_tall(at);
        }
        self.zero_filters(parts, &mut events);
        // All that the query reads is read before the plan of an input is made,
        // which has the columns that were read and no other.
        let order = self.join_order(&events, window.as_ref());
        let joins = self.chains(&events, &order);
        let tail = self.tail(parts, grouped);
        let mut plan = if self.inputs.len() == 1 {
            self.input_plan(0, &events, window.as_ref())
        } else {
            self.joined(&events, window.as_ref(), &order, joins)
        };
        let (counted, counts): (Vec<String>, Vec<Aggregate>) = std::mem::take(&mut self.counts)
            .into_iter()
            .map(|(name, one)| (format!("$count.{name}"), one))
            .unzip();
        let group_at = self.session.place(rest.at.unwrap_or(parts.at));
        let blocks = window
            .as_ref()
            .is_some_and(|w| w.kind == WindowKind::Tumbling);
        // The page has a row with a count of 0 for a block without events.
        let none = (blocks && self.may_hold_of_none(parts)).then(|| self.empty_windows());
        plan = if grouped {
            let mut aggs = outcomes.aggregates;
            aggs.extend(counts);
            let first = self.timed_first();
            let bounded = window.as_ref().map(|window| (first, window));
            let plan = self.summed(plan, rest.keys, bounded, aggs, group_at);
            self.over_rows(
                beside_none(plan, none, group_at),
                outcomes.after,
                condition.filters,
            )
        } else {
            self.over_rows(
                beside_none(plan, none, group_at),
                outcomes.rows,
                condition.filters,
            )
        };
        // Copies of an event, or several rows of a table that match it, are
        // one detection of the event.
        if !grouped
            && !self.search
            && (self.inputs.len() > 1 || self.inputs.iter().any(fields::Input::unnests))
        {
            let ids = (0..self.inputs.len())
                .filter(|i| !self.has_no_id(*i))
                .map(|i| self.named(i, "$id", Ctx::Above).at(at, &[]))
                .collect();
            plan = plan
                .keep(
                    Limit::stated(1),
                    Keys::by(ids, MissingKey::Same),
                    Order::default(),
                )
                .at(at, &[]);
        }
        for (step, at) in tail {
            plan = step.over(plan, at);
        }
        // A count that is no outcome is not a column of the result.
        if grouped && !counted.is_empty() {
            plan = plan.without(counted).at(at, &[]);
        }
        if height(plan.draft()) > TALL {
            return too_tall(at);
        }
        plan
    }

    /// The input whose window is that of the groups: one that is there in every row, or the one
    /// the joins gave a window.
    // unproved(pending #5246): which input it is; what is proved of its columns holds of any
    fn timed_first(&self) -> usize {
        let timed: Vec<usize> = (0..self.inputs.len())
            .filter(|i| self.has_time(*i))
            .collect();
        timed
            .iter()
            .find(|i| !self.optional.contains(i))
            .or(timed.first())
            .copied()
            .unwrap_or(0)
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The `group` of a query: by the things of `match` and the bounds of its window, which
    /// `window` has with the input that they are read from. Without either a rule has a row for
    /// each choice of events, and a search one of them all.
    #[verus_spec(r =>
        ensures
            is_summed(*self, r.formal(), plan.formal(), keys@, match window {
                Some((first, window)) => Some((first as int, window.kind, window.seconds as int)),
                None => None,
            }, aggs@),
    )]
    fn summed(
        &self,
        plan: Plan,
        keys: Vec<(String, Term)>,
        window: Option<(usize, &Window)>,
        aggs: Vec<Aggregate>,
        at: ByteSpan,
    ) -> Plan {
        let mut keys = keys;
        if let Some((first, window)) = window {
            self.bound_keys(first, window, &mut keys);
        }
        if !keys.is_empty() {
            grouped_by(plan, keys, aggs, at)
        } else if self.search {
            let on_empty = Choice::open(
                &self.profile.unknown("empty_search"),
                OnEmpty::Row,
                OnEmpty::None,
            );
            let r = grouped_whole(plan, aggs, on_empty, at);
            proof! { assert(keys@ =~= Seq::empty()); }
            r
        } else {
            grouped_by(plan, self.event_ids(at), aggs, at)
        }
    }

    /// The start and end of a window, as keys, where the rows have it from this input or from the
    /// pivot. The pivot is a key before them.
    #[verus_spec(
        ensures
            adds_bounds(*self, first as int, window.kind, window.seconds as int, old(keys)@, final(keys)@),
    )]
    fn bound_keys(&self, first: usize, window: &Window, keys: &mut Vec<(String, Term)>) {
        proof_decl! { let ghost had = keys@; }
        let at = self.session.place(window.at);
        let width = duration(window.seconds);
        let (start, end) = match window.kind {
            WindowKind::Tumbling => {
                let start = self.key_of(first, "$ws", at);
                let end = far_end(&start, true, width, at);
                (start, end)
            }
            WindowKind::Hop => {
                let start = self.key_of(first, "$ws", at);
                let end = self.key_of(first, "$we", at);
                (start, end)
            }
            WindowKind::After(pivot) => {
                let time = self.key_of(pivot, "$time", at);
                let id = self.key_of(pivot, "$id", at);
                keys.push(("$pivot".to_owned(), id));
                let end = far_end(&time, true, width, at);
                (time, end)
            }
            WindowKind::Before(pivot) => {
                let time = self.key_of(pivot, "$time", at);
                let id = self.key_of(pivot, "$id", at);
                keys.push(("$pivot".to_owned(), id));
                let start = far_end(&time, false, width, at);
                (start, time)
            }
        };
        keys.push(("window_start".to_owned(), start));
        keys.push(("window_end".to_owned(), end));
        proof! { assert(keys@.take(had.len() as int) =~= had); }
    }

    /// A column of an input as a key.
    #[verus_spec(r =>
        ensures
            reads(r, read_term(*self, input as int, name@, Ctx::Above)),
    )]
    fn key_of(&self, input: usize, name: &str, at: ByteSpan) -> Term {
        let made = self.named(input, name, Ctx::Above);
        proof_decl! { let ghost first = made; }
        let r = made.at(at, &[]);
        proof! { lemma_placed(r, first, read_term(*self, input as int, name@, Ctx::Above)); }
        r
    }

    /// The columns of `outcome` in their order, and the filters of `condition` in theirs over
    /// them, where the query has them; each filter is a stage of it.
    #[verus_spec(r =>
        ensures
            stands_over(r.formal(), plan.formal(), columns@, filters@),
            *final(self) == (Lowering { session: final(self).session, ..*old(self) }),
            final(self).session.keeps(*old(self).session),
            final(self).session.source() == old(self).session.source(),
    )]
    fn over_rows(
        &mut self,
        plan: Plan,
        columns: Vec<(String, Term, ByteSpan)>,
        filters: Vec<(Predicate, ByteSpan)>,
    ) -> Plan {
        proof_decl! {
            let ghost from = plan.formal();
            let ghost (set, tests) = (columns@, filters@);
        }
        let columns = self.placed(columns);
        let plan = mapped(plan, columns);
        proof_decl! { let ghost under = plan.formal(); }
        let filters = self.above(filters);
        proof_decl! { let ghost now = filters@; }
        let r = filtered(plan, filters);
        proof! {
            assert(sets_turned(under, from, sets_of(set)));
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies is_sifted(
                under, tests, p) by {
                lemma_sifted_alike(under, now, tests, p);
            }
        }
        r
    }

    /// Columns with their places.
    #[verus_spec(r =>
        ensures
            sets_of(r@) == sets_of(columns@),
    )]
    fn placed(&self, columns: Vec<(String, Term, ByteSpan)>) -> Vec<(String, Term, ByteSpan)> {
        proof_decl! { let ghost all = columns@; }
        let mut columns = columns;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                columns@.len() == all.len(),
                forall|k: int| 0 <= k < all.len() ==> (#[trigger] columns@[k]).0 == all[k].0
                    && columns@[k].1 == all[k].1,
            decreases columns@.len() - i,
        ))]
        while i < columns.len() {
            let at = self.session.place(columns[i].2);
            columns[i].2 = at;
            i += 1;
        }
        proof! { assert(sets_of(columns@) =~= sets_of(all)); }
        columns
    }

    /// The filters of `condition` where the query has them, each a stage of it.
    #[verus_spec(r =>
        ensures
            tests_of(r@) == tests_of(filters@),
            *final(self) == (Lowering { session: final(self).session, ..*old(self) }),
            final(self).session.keeps(*old(self).session),
            final(self).session.source() == old(self).session.source(),
    )]
    fn above(&mut self, filters: Vec<(Predicate, ByteSpan)>) -> Vec<(Predicate, ByteSpan)> {
        proof_decl! { let ghost all = filters@; }
        let mut written: Vec<ByteSpan> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= filters@.len(),
            decreases filters@.len() - i,
        ))]
        while i < filters.len() {
            written.push(filters[i].1);
            i += 1;
        }
        let stages = stages(written);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= stages@.len(),
                *self == (Lowering { session: self.session, ..*old(self) }),
                self.session.keeps(*old(self).session),
                self.session.source() == old(self).session.source(),
            decreases stages@.len() - i,
        ))]
        while i < stages.len() {
            self.session.stage(stages[i]);
            i += 1;
        }
        let mut filters = filters;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= filters@.len(),
                filters@.len() == all.len(),
                forall|k: int| 0 <= k < all.len() ==> (#[trigger] filters@[k]).0 == all[k].0,
            decreases filters@.len() - i,
        ))]
        while i < filters.len() {
            let at = self.session.place(filters[i].1);
            filters[i].1 = at;
            i += 1;
        }
        proof! { assert(tests_of(filters@) =~= tests_of(all)); }
        filters
    }
}

/// A row for each combination of keys, a missing one being like any other.
#[verus_spec(r =>
    ensures
        groups_by(r.formal(), plan.formal(), keys@, aggs@),
)]
fn grouped_by(plan: Plan, keys: Vec<(String, Term)>, aggs: Vec<Aggregate>, at: ByteSpan) -> Plan {
    proof_decl! {
        let ghost (from, by, of) = (plan.formal(), keys@, aggs@);
        let ghost mut options: Seq<(Text, formal::Json)> = Seq::empty();
        let ghost mut last: Seq<(Text, formal::Json)> = Seq::empty();
    }
    let keys = Keys::by(keys, MissingKey::Same);
    proof! {
        options = keys.options();
        if keys is None {
            last = seq![("on_empty"@, OnEmpty::None.chosen())];
        }
    }
    let bare = plan.group(keys, aggs, OnEmpty::None);
    proof_decl! { let ghost node = bare.formal(); }
    let r = bare.at(at, &[]);
    proof! { lemma_groups_by(r.formal(), node, from, by, of, options, last); }
    r
}

/// One row of all there are; whether of none too, the engine says.
#[verus_spec(r =>
    ensures
        groups_by(r.formal(), plan.formal(), Seq::empty(), aggs@),
)]
fn grouped_whole(
    plan: Plan,
    aggs: Vec<Aggregate>,
    on_empty: Choice<OnEmpty>,
    at: ByteSpan,
) -> Plan {
    proof_decl! {
        let ghost (from, of) = (plan.formal(), aggs@);
        let ghost last = seq![("on_empty"@, on_empty.formal())];
    }
    let bare = plan.group(Keys::None, aggs, on_empty);
    proof_decl! { let ghost node = bare.formal(); }
    let r = bare.at(at, &[]);
    proof! { lemma_groups_by(r.formal(), node, from, Seq::empty(), of, Seq::empty(), last); }
    r
}

/// The rows of a plan, and of the windows without events those that a box stands for.
#[verus_spec(r =>
    ensures
        none is None ==> r == plan,
)]
fn beside_none(plan: Plan, none: Option<Boxed>, at: ByteSpan) -> Plan {
    match none {
        Some(none) => Plan::boxed(none, vec![plan], BoxRows::Any).at(at, &[]),
        None => plan,
    }
}

/// The span a part's `at` says.
pub(super) fn places(of: &crate::form::Json) -> Option<ByteSpan> {
    match &of.kind {
        opentide_mir::Kind::List(items) => match items.as_slice() {
            [a, b] => match (&a.kind, &b.kind) {
                (opentide_mir::Kind::Int(a), opentide_mir::Kind::Int(b)) => Some(ByteSpan::new(
                    usize::try_from(*a).ok()?,
                    usize::try_from(*b).ok()?,
                )),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// Whether a name is that of a column a window adds.
// unproved(pending #5246)
fn is_bound(name: &str) -> bool {
    name == "window_start" || name == "window_end"
}

/// Whether a name stands twice.
// unproved(pending #5246)
pub(super) fn twice(mut names: impl Iterator<Item = String>) -> bool {
    let mut seen = HashSet::new();
    !names.all(|name| seen.insert(name))
}

/// The variable an outcome statement assigns.
// unproved(pending #5246)
fn assigned(statement: &Line) -> Option<String> {
    let (left, sign, _) = assignment(statement)?;
    (sign == Sign::Eq).then_some(())?;
    bare_variable(left)
}
