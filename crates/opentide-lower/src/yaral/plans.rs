//! The plan of a query made of what was read: zero value filters, joins,
//! windows, the group and what comes after it.
//!
//! What is proved: the `group` has the keys of `match` and the bounds of its window behind them,
//! with the aggregates (`summed`), and the columns of `outcome` and the filters of `condition`
//! stand over it, or over the joined rows, in their order (`over_rows`). `found_groups` says what
//! the rows of those are. The rest of the file is pending #5246.

use std::collections::HashSet;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::{json as formal, module as means, value::Text};
use opentide_yaral::reading::{Line, Query, Says, Sign};
use vstd::prelude::*;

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
use super::query::{
    Conditions, Events, Outcomes, Rest, Window, WindowKind, assignment, bare_variable,
};
use super::shape::{INPUTS, TALL, filtered, height, mapped, stages, too_tall};
#[cfg(verus_keep_ghost)]
use super::sifted::sets_turned;
use super::sliding::far_end;
use super::tail::is_true;
use super::{Ctx, Lowering};
use crate::form::{
    Aggregate, Argument, Boxed, Choice, From, Keys, Limit, Op, Order, Plan, Predicate, Term, Why,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Chosen as _, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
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
#[verus_spec(r =>
    ensures
        r matches Some(span) ==> json(*of) == formal::Json::List(
            seq![formal::Json::Int(span.start as int), formal::Json::Int(span.end as int)],
        ),
)]
pub(super) fn places(of: &crate::form::Json) -> Option<ByteSpan> {
    let opentide_mir::Kind::List(items) = &of.kind else {
        return None;
    };
    if items.len() != 2 {
        return None;
    }
    let (opentide_mir::Kind::Int(a), opentide_mir::Kind::Int(b)) = (&items[0].kind, &items[1].kind)
    else {
        return None;
    };
    let (Ok(start), Ok(end)) = (usize::try_from(*a), usize::try_from(*b)) else {
        return None;
    };
    proof! {
        assert(json(*of)->List_0 =~= seq![json(items@[0]), json(items@[1])]);
    }
    Some(ByteSpan { start, end })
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
