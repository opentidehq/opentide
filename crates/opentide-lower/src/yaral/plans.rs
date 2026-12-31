//! The plan of a query made of what was read: zero value filters, joins,
//! windows, the group and what comes after it.
//!
//! Verus: pending #5246

use std::collections::HashSet;

use opentide_core::ByteSpan;
use opentide_yaral::reading::{Line, Query, Says, Sign};

use super::exists::ROW;
use super::fields::{self, Source};
use super::funcs::duration;
use super::query::{
    Conditions, Events, Outcomes, Rest, Window, WindowKind, assignment, bare_variable,
};
use super::shape::{INPUTS, TALL, filtered, height, mapped, stages, too_tall};
use super::tail::is_true;
use super::{Ctx, Lowering};
use crate::form::{
    Aggregate, Argument, Boxed, Choice, Constant, From, Keys, Limit, Op, Order, Plan, Predicate,
    Term, Why,
};
use crate::words::{BoxRows, MissingKey, OnEmpty, Truth};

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

    /// What tells the event or the row of an input from every other one, also in
    /// its copies.
    // unproved(pending #5246)
    pub(super) fn identity(&self, input: usize) -> Term {
        let name = if self.has_no_id(input) { ROW } else { "$id" };
        self.named(input, name, Ctx::Above)
    }
}

impl Lowering<'_, '_> {
    /// The window of a joined row of which either side may have no event.
    pub(super) fn either_window(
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

    /// The filters of `condition` where the query has them, each a stage of it.
    fn above(&mut self, filters: Vec<(Predicate, ByteSpan)>) -> Vec<(Predicate, ByteSpan)> {
        let written: Vec<ByteSpan> = filters.iter().map(|(_, at)| *at).collect();
        for at in stages(&written) {
            self.session.stage(at);
        }
        let placed = filters.into_iter();
        placed
            .map(|(filter, at)| (filter, self.session.place(at)))
            .collect()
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
        let (counted, mut counts): (Vec<String>, Vec<Aggregate>) = std::mem::take(&mut self.counts)
            .into_iter()
            .map(|(name, one)| (format!("$count.{name}"), one))
            .unzip();
        let group_at = self.session.place(rest.at.unwrap_or(parts.at));
        if grouped {
            let mut keys = rest.keys;
            let mut aggs = outcomes.aggregates;
            aggs.append(&mut counts);
            if let Some(window) = &window {
                self.window_keys(window, &mut keys);
            }
            if keys.is_empty() {
                // Without a window a rule gives a row for each event.
                if self.search {
                    let on_empty = Choice::open(
                        &self.profile.unknown("empty_search"),
                        OnEmpty::Row,
                        OnEmpty::None,
                    );
                    plan = plan.group(Keys::None, aggs, on_empty).at(group_at, &[]);
                } else {
                    keys = self.event_ids(group_at);
                    plan = plan
                        .group(Keys::by(keys, MissingKey::Same), aggs, OnEmpty::None)
                        .at(group_at, &[]);
                }
            } else {
                plan = plan
                    .group(Keys::by(keys, MissingKey::Same), aggs, OnEmpty::None)
                    .at(group_at, &[]);
            }
        }
        if window
            .as_ref()
            .is_some_and(|w| w.kind == WindowKind::Tumbling)
            && self.may_hold_of_none(parts)
        {
            // The page has a row with a count of 0 for a block without events.
            plan = Plan::boxed(self.empty_windows(), vec![plan], BoxRows::Any).at(group_at, &[]);
        }
        let after = if grouped {
            outcomes.after
        } else {
            outcomes.rows
        };
        let after = after
            .into_iter()
            .map(|(name, term, span)| (name, term, self.session.place(span)))
            .collect();
        plan = mapped(plan, after);
        let conditions = self.above(condition.filters);
        plan = filtered(plan, conditions);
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

    /// The start and end of the window, as keys.
    pub(super) fn window_keys(&mut self, window: &Window, keys: &mut Vec<(String, Term)>) {
        let at = self.session.place(window.at);
        // One that is there in every row, or the one the joins gave a window.
        let timed: Vec<usize> = (0..self.inputs.len())
            .filter(|i| self.has_time(*i))
            .collect();
        let first = timed
            .iter()
            .find(|i| !self.optional.contains(i))
            .or(timed.first())
            .copied()
            .unwrap_or(0);
        let width = Term::constant(Constant::Duration(duration(window.seconds))).at(at, &[]);
        match window.kind {
            WindowKind::Tumbling => {
                let start = self.named(first, "$ws", Ctx::Above).at(at, &[]);
                let end = Term::call("add", vec![start.again(), width]).at(at, &[]);
                keys.push(("window_start".to_owned(), start));
                keys.push(("window_end".to_owned(), end));
            }
            WindowKind::Hop => {
                let start = self.named(first, "$ws", Ctx::Above).at(at, &[]);
                let end = self.named(first, "$we", Ctx::Above).at(at, &[]);
                keys.push(("window_start".to_owned(), start));
                keys.push(("window_end".to_owned(), end));
            }
            WindowKind::After(pivot) | WindowKind::Before(pivot) => {
                let time = self.named(pivot, "$time", Ctx::Above).at(at, &[]);
                let id = self.named(pivot, "$id", Ctx::Above).at(at, &[]);
                let (start, end) = if matches!(window.kind, WindowKind::After(_)) {
                    (
                        time.again(),
                        Term::call("add", vec![time, width]).at(at, &[]),
                    )
                } else {
                    (
                        Term::call("subtract", vec![time.again(), width]).at(at, &[]),
                        time,
                    )
                };
                keys.push(("$pivot".to_owned(), id));
                keys.push(("window_start".to_owned(), start));
                keys.push(("window_end".to_owned(), end));
            }
        }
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
