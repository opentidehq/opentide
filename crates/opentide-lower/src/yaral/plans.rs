//! The plan of a query made of what was read: zero value filters, joins,
//! windows, the group and what comes after it.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_yaral::ast::{self, Expr};

use super::clauses::written_of;
use super::exists::ROW;
use super::expr::unparen;
use super::fields::{self, Source};
use super::funcs::duration;
use super::query::{Conditions, Events, Outcomes, Parts, Rest, Window, WindowKind};
use super::shape::{INPUTS, TALL, filtered, height, mapped, too_tall};
use super::{Ctx, Lowering, Placeholder, span};
use crate::form::{
    Aggregate, Argument, Boxed, Choice, Constant, Duration, From, Keys, Limit, Op, Order, Plan,
    Predicate, Term, Why,
};
use crate::words::{BoxRows, Dir, JoinKind, MissingKey, OnEmpty, Place, Truth};

/// A literal `true` of an option.
pub(super) fn is_true(value: &ast::SettingValue) -> bool {
    value
        .syntax()
        .text()
        .to_string()
        .eq_ignore_ascii_case("true")
}

impl Lowering<'_, '_> {
    pub(super) fn option(&self, parts: &Parts, name: &str) -> Option<ast::SettingValue> {
        parts
            .options
            .iter()
            .filter(|o| {
                o.option_key()
                    .and_then(|k| k.ident_token())
                    .is_some_and(|t| t.text().eq_ignore_ascii_case(name))
            })
            .filter_map(ast::OptionEntry::value)
            .next_back()
    }

    /// The zero value filters of the match variables.
    pub(super) fn zero_filters(&mut self, parts: &Parts, events: &mut Events) {
        if self.search {
            return;
        }
        if self
            .option(parts, "allow_zero_values")
            .is_some_and(|v| is_true(&v))
        {
            return;
        }
        let Some((at, _)) = parts.matched.first() else {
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
                .values()
                .any(|p| p.inputs.contains(&a) && p.inputs.iter().any(|i| order.contains(i)))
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
        let time = Term::field(time, None).at(at, &[]);
        match window.kind {
            WindowKind::Tumbling => {
                // The page's blocks of an hour and of ten minutes start on the
                // hour, as the epoch's grid does for a size that divides a day.
                let origin = if 86_400 % window.seconds == 0 {
                    Term::constant(Constant::Time(0)).at(at, &[])
                } else {
                    self.epoch("tumbling_origin", at)
                };
                let bin = Term::call("bin", vec![time])
                    .with("width", Limit::stated(duration(window.seconds)))
                    .with("origin", origin)
                    .at(at, &[]);
                plan.map(vec![("$ws".to_owned(), bin)]).at(at, &[])
            }
            WindowKind::Hop => {
                let step = Limit::any(
                    &self.profile.unknown("hop_step"),
                    Some(Duration::seconds((window.seconds / 10).max(1))),
                );
                let origin = self.epoch("hop_origin", at);
                plan.hop(
                    time,
                    Limit::stated(duration(window.seconds)),
                    step,
                    "$ws",
                    "$we",
                )
                .with("origin", origin)
                .at(at, &[])
            }
            WindowKind::After(_) | WindowKind::Before(_) => plan,
        }
    }

    /// An open origin of which the pages show one example.
    pub(super) fn epoch(&self, name: &str, at: ByteSpan) -> Term {
        let example = crate::form::object(vec![
            ("type", crate::form::text("time")),
            ("value", crate::form::text("1970-01-01T00:00:00Z")),
        ]);
        Term::any(&self.profile.unknown(name))
            .with("example", example)
            .at(at, &[])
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
        let width = Term::constant(Constant::Duration(duration(window.seconds))).at(at, &[]);
        let after = matches!(window.kind, WindowKind::After(_));
        let (low, high) = if after {
            (
                pivot_time.again(),
                Term::call("add", vec![pivot_time, width]).at(at, &[]),
            )
        } else {
            (
                Term::call("subtract", vec![pivot_time.again(), width]).at(at, &[]),
                pivot_time,
            )
        };
        let bounds = |inclusive: bool| {
            let low =
                Predicate::test(time.again(), Op::Ge, vec![low.again()], Truth::False).at(at, &[]);
            let high_op = if inclusive { Op::Le } else { Op::Lt };
            let high = Predicate::test(time.again(), high_op, vec![high.again()], Truth::False)
                .at(at, &[]);
            Predicate::all(vec![low, high]).at(at, &[])
        };
        Predicate::open(
            &self.profile.unknown("window_edges"),
            bounds(true),
            bounds(false),
        )
        .at(at, &[])
    }

    /// An entity applies at the time of the event it is joined with.
    pub(super) fn interval(&mut self, graph: usize, event: usize, right: usize) -> Predicate {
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
                Plan::reference("graph", columns)
            }
            Source::Table(table) => Plan::reference(table, one.table.iter().cloned().collect()),
            Source::Stage(stage) => Plan::named(&format!("stage::{stage}")),
        }
        .at(at, &[]);
        let mut plan = match &one.source {
            Source::Stage(_) => base,
            _ => one.plan(base, at),
        };
        let bound = events
            .bound
            .get(input)
            .into_iter()
            .flatten()
            .map(|(name, value, span)| (name.clone(), value.again(), self.session.place(*span)))
            .collect();
        plan = mapped(plan, bound);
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
        plan = filtered(plan, filters);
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
        let var = if one.var.is_empty() {
            "events"
        } else {
            &one.var
        };
        let mut names = one.columns();
        if matches!(one.source, Source::Graph) {
            names.push("metadata.interval.start_time".to_owned());
            names.push("metadata.interval.end_time".to_owned());
            names.extend(one.table.iter().cloned());
        }
        if matches!(one.source, Source::Table(_) | Source::Stage(_)) {
            names.extend(one.table.iter().cloned());
        }
        if matches!(
            one.source,
            Source::Events | Source::Detections | Source::Stage(_)
        ) {
            names.push("$id".to_owned());
            names.push("$time".to_owned());
            names.push("$ws".to_owned());
            names.push("$we".to_owned());
        }
        let marked = self.has_no_id(input);
        names.sort();
        names.dedup();
        let mut set: Vec<(String, Term)> = names
            .iter()
            .filter(|n| !n.starts_with("$ph."))
            .map(|n| (format!("{var}.{n}"), Term::field(n, None).at(at, &[])))
            .collect();
        if marked && self.optional.contains(&input) {
            let there = Term::constant(Constant::Bool(true)).at(at, &[]);
            set.push((format!("{var}.{ROW}"), there));
        }
        for (name, _, _) in events.bound.get(input).into_iter().flatten() {
            set.push((name.clone(), Term::field(name, None).at(at, &[])));
        }
        plan.project(set, Vec::new()).at(at, &[])
    }

    /// The inputs joined, in order.
    pub(super) fn joined(
        &mut self,
        events: &Events,
        window: Option<&Window>,
        order: &[usize],
    ) -> Plan {
        let at = self
            .session
            .place(self.inputs.first().map_or(ByteSpan::new(0, 0), |i| i.at));
        let mut plans: Vec<Option<Plan>> = Vec::new();
        for input in 0..self.inputs.len() {
            let plan = self.input_plan(input, events, window);
            plans.push(Some(self.projected(input, plan, events, at)));
        }
        let mut taken: Vec<usize> = Vec::new();
        let mut done_where = vec![false; events.wheres.len()];
        let mut done_pairs = vec![false; events.pairs.len()];
        let mut result: Option<Plan> = None;
        for &input in order {
            let Some(plan) = plans.get_mut(input).and_then(Option::take) else {
                continue;
            };
            let Some(left) = result.take() else {
                taken.push(input);
                result = Some(plan);
                continue;
            };
            let mut keys = self.placeholder_keys(input, &taken, at);
            for (n, pair) in events.pairs.iter().enumerate() {
                let (a, b) = (pair.left, pair.right);
                let terms = if b == input && taken.contains(&a) {
                    Some((pair.terms.0.again(), pair.terms.1.again(), a))
                } else if a == input && taken.contains(&b) {
                    Some((pair.terms.1.again(), pair.terms.0.again(), b))
                } else {
                    None
                };
                if let Some((l, r, from)) = terms {
                    let l = self.renamed_for_join(from, l);
                    let r = self.renamed_for_join(input, r);
                    keys.push((l, r));
                    done_pairs[n] = true;
                }
            }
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
            let mut wheres: Vec<Predicate> = Vec::new();
            for (n, conjunct) in events.wheres.iter().enumerate() {
                if !done_where[n]
                    && conjunct
                        .reads
                        .iter()
                        .all(|i| taken.contains(i) || *i == input)
                {
                    let made = self.truth(&conjunct.expr.clone(), Ctx::Where { right: input }, 0);
                    wheres.push(made);
                    done_where[n] = true;
                }
            }
            if let Some(window) = window
                && let WindowKind::After(pivot) | WindowKind::Before(pivot) = window.kind
                && input != pivot
                && self.has_time(input)
            {
                wheres.push(self.sliding(window, pivot, input, input));
            }
            wheres.append(&mut self.intervals(input, &taken));
            let absent = self.optional.contains(&input);
            let kind = if self.all_optional() {
                JoinKind::Full
            } else if absent {
                JoinKind::Left
            } else {
                JoinKind::Inner
            };
            let on = if keys.is_empty() {
                Keys::None
            } else {
                Keys::by(keys, MissingKey::Same)
            };
            let mut joined = Plan::join(kind, left, plan, on);
            if !wheres.is_empty() {
                let meets = if wheres.len() == 1 {
                    wheres
                        .pop()
                        .unwrap_or_else(|| Predicate::literal(Truth::True))
                } else {
                    Predicate::all(wheres).at(at, &[])
                };
                joined = joined.with("where", crate::form::Value::json(meets));
            }
            joined = joined.at(at, &[]);
            if self.all_optional() {
                joined = self.either_window(joined, taken[0], input, window, at);
            } else if absent {
                // What a variable without events reads is its zero.
                joined = self.zeros_above(joined, input, at);
            }
            taken.push(input);
            result = Some(joined);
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

    /// The variables `input` shares with what is already joined.
    fn placeholder_keys(&self, input: usize, taken: &[usize], at: ByteSpan) -> Vec<(Term, Term)> {
        let shared = |found: &Placeholder| {
            found.inputs.contains(&input) && found.inputs.iter().any(|i| taken.contains(i))
        };
        self.placeholders
            .iter()
            .filter(|(_, found)| shared(found))
            .map(|(name, _)| {
                let key = Term::field(&format!("$ph.{name}"), None).at(at, &[]);
                let key = self.search_key(key, self.typed_placeholder(name), at);
                (key.again(), key)
            })
            .collect()
    }

    /// When the entity of a graph input has to hold, against the events joined
    /// with it.
    fn intervals(&mut self, input: usize, taken: &[usize]) -> Vec<Predicate> {
        let graph = |l: &Self, i: usize| l.inputs.get(i).is_some_and(|x| x.source == Source::Graph);
        if graph(self, input) {
            let event = taken.iter().copied().find(|i| self.has_time(*i));
            return event
                .map(|e| self.interval(input, e, input))
                .into_iter()
                .collect();
        }
        if !self.has_time(input) {
            return Vec::new();
        }
        let graphs: Vec<usize> = taken.iter().copied().filter(|i| graph(self, *i)).collect();
        graphs
            .into_iter()
            .map(|g| self.interval(g, input, input))
            .collect()
    }

    pub(super) fn has_time(&self, input: usize) -> bool {
        self.inputs.get(input).is_some_and(|i| {
            matches!(i.source, Source::Events | Source::Detections)
                || self.stage_window(i).flatten().is_some()
        })
    }

    /// The window of the stage an input reads, as [`super::query::Stage`] has it.
    pub(super) fn stage_window(&self, input: &fields::Input) -> Option<Option<i64>> {
        match &input.source {
            Source::Stage(name) => self.stages.get(name)?.window,
            _ => None,
        }
    }

    /// A key read over an input's own columns, under the variable's name.
    pub(super) fn renamed_for_join(&self, input: usize, term: Term) -> Term {
        let name = crate::form::under(term.draft(), "field").and_then(|f| match &f.kind {
            opentide_mir::Kind::Str(name) => Some(name.clone()),
            _ => None,
        });
        let at = crate::form::under(term.draft(), "at").and_then(places);
        match (name, at) {
            (Some(name), Some(at)) => self.named(input, &name, Ctx::Above).at(at, &[]),
            _ => term,
        }
    }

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
                let var = self.inputs.get(first).map_or("", |i| i.var.as_str());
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
            let column = format!("{}.{name}", one.var);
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

    /// Puts the whole query together.
    pub(super) fn materialize(
        &mut self,
        parts: &Parts,
        mut events: Events,
        rest: Rest,
        outcomes: Outcomes,
        condition: Conditions,
        grouped: bool,
    ) -> Plan {
        let at = self.session.place(parts.at);
        let window = rest.window.clone();
        let pivot = match window.as_ref().map(|w| &w.kind) {
            Some(WindowKind::After(p) | WindowKind::Before(p)) => Some(*p),
            _ => None,
        };
        if pivot.is_some_and(|p| self.optional.contains(&p))
            || (self.all_optional() && !self.joins_either(&events, window.as_ref()))
        {
            let of = Boxed::new(
                "yaral.condition",
                Why::Unsupported,
                vec![Argument::Of(Term::text("an event absent in one branch"))],
            );
            return Plan::boxed(of, Vec::new(), BoxRows::Any).at(at, &[]);
        }
        if self.inputs.len() > INPUTS {
            return too_tall(at);
        }
        self.zero_filters(parts, &mut events);
        let mut plan = if self.inputs.len() == 1 {
            self.input_plan(0, &events, window.as_ref())
        } else {
            let order = self.join_order(&events, window.as_ref());
            self.joined(&events, window.as_ref(), &order)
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
                    for input in (0..self.inputs.len()).filter(|i| !self.has_no_id(*i)) {
                        let id = self.named(input, "$id", Ctx::Above).at(group_at, &[]);
                        keys.push((format!("$id.{input}"), id));
                    }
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
        let conditions = condition
            .filters
            .into_iter()
            .map(|(filter, span)| {
                self.session.stage(span);
                (filter, self.session.place(span))
            })
            .collect();
        plan = filtered(plan, conditions);
        // What only `condition` counted is not a column of the result.
        if grouped && !counted.is_empty() {
            plan = plan.without(counted).at(at, &[]);
        }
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
        let plan = self.tail(parts, plan, grouped);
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

    /// `dedup`, `order`, `limit`, `select`, `export`, `setup` and suppression.
    pub(super) fn tail(&mut self, parts: &Parts, mut plan: Plan, grouped: bool) -> Plan {
        let ctx = if grouped { Ctx::Grouped } else { Ctx::Above };
        for (at, section) in &parts.dedup {
            let exprs: Vec<Expr> = section.exprs().collect();
            let per: Vec<Term> = exprs.iter().map(|e| self.value(e, ctx, 0)).collect();
            if per.is_empty() {
                continue;
            }
            self.session.stage(*at);
            let at = self.session.place(*at);
            plan = plan
                .keep(
                    Limit::stated(1),
                    Keys::by(per, MissingKey::Same),
                    Order::default(),
                )
                .at(at, &[]);
        }
        self.sorted(parts, plan, ctx)
    }

    /// `order` and `limit`, then what is left of the tail.
    fn sorted(&mut self, parts: &Parts, mut plan: Plan, ctx: Ctx) -> Plan {
        let mut order = Vec::new();
        for (at, section) in &parts.order {
            for item in section.order_items() {
                let Some(value) = item.value() else { continue };
                let term = self.value(&value, ctx, 0);
                let down = item
                    .direction()
                    .is_some_and(|t| t.text().eq_ignore_ascii_case("desc"));
                let dir = if down { Dir::Desc } else { Dir::Asc };
                order.push((term, Choice::of(dir), Choice::of(Place::Last)));
            }
            if parts.limit.is_empty() {
                self.session.stage(*at);
                self.session
                    .leave_out(*at, "a sort that nothing cuts changes no row");
            }
        }
        for (at, section) in &parts.limit {
            let Some(n) = section
                .integer_token()
                .and_then(|t| t.text().parse::<u32>().ok())
            else {
                continue;
            };
            self.session.stage(*at);
            let at = self.session.place(*at);
            let sort = Order(std::mem::take(&mut order));
            plan = plan.keep(Limit::stated(n), Keys::None, sort).at(at, &[]);
        }
        for (at, exprs) in &parts.select {
            let set: Vec<(String, Term)> = exprs
                .iter()
                .map(|e| (column_name(e), self.value(e, ctx, 0)))
                .collect();
            let names = set.iter().map(|(n, _)| n.clone()).collect();
            self.session.stage(*at);
            let at = self.session.place(*at);
            plan = plan.project(set, names).at(at, &[]);
        }
        for (at, exprs) in &parts.unselect {
            let names = exprs.iter().map(column_name).collect();
            self.session.stage(*at);
            let at = self.session.place(*at);
            plan = plan.without(names).at(at, &[]);
        }
        for (at, section) in &parts.export {
            for statement in section.statements() {
                let ast::Statement::Expr(Expr::TableCall(call)) = statement else {
                    continue;
                };
                let Some(table) = call.table().and_then(|t| t.reference_list_token()) else {
                    continue;
                };
                self.session.stage(*at);
                let at = self.session.place(*at);
                plan = plan.write(table.text().trim_start_matches('%')).at(at, &[]);
            }
        }
        if let Some(value) = self.option(parts, "suppression_window") {
            let at = span(value.syntax());
            self.session.stage(at);
            let at = self.session.place(at);
            let of = Boxed::new(
                "options.suppression_window",
                Why::Unsupported,
                vec![Argument::Of(
                    Term::text(&value.syntax().text().to_string()).at(at, &[]),
                )],
            );
            plan = Plan::boxed(of, vec![plan], BoxRows::Some)
                .sets(Vec::new())
                .at(at, &[]);
        }
        for at in &parts.setup {
            self.session.stage(*at);
            let at = self.session.place(*at);
            let of = Boxed::new(
                "setup",
                Why::Unsupported,
                vec![Argument::Of(Term::text("graph operations").at(at, &[]))],
            );
            plan = Plan::boxed(of, vec![plan], BoxRows::Any).at(at, &[]);
        }
        plan
    }
}

/// The column `select` and `unselect` name.
pub(super) fn column_name(expr: &Expr) -> String {
    match unparen(expr.clone()) {
        Expr::UdmField(_) | Expr::BareField(_) => written_of(&unparen(expr.clone())),
        other => other
            .syntax()
            .text()
            .to_string()
            .trim_start_matches('$')
            .to_owned(),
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
