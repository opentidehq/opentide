//! The queries of `correlate()` that add to a match without deciding it: its
//! `aggregation` queries, `includeMatchesOnceOnly` and `jitterTolerance`.
//!
//! An aggregation query is an `apply` over the matches: for each, the events
//! that its links and its window keep, folded into one row.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_cql::ast;
use opentide_parse::ast::AstNode;

use crate::form::{Agg, Aggregate, Constant, Duration, Frame, Keys, Op, Plan, Predicate, Term};
use crate::words::{MissingKey, Truth};

use super::super::args::{Arg, Call};
use super::super::stats::Folds;
use super::super::{Columns, DEPTH, Flow, Lowerer, text};
use super::{Link, Pattern, Query};

/// The most aggregation queries that are lowered.
const AGGREGATIONS: usize = 8;

/// The aggregate functions that give one row.
const ONE_ROW: [&str; 11] = [
    "avg",
    "collect",
    "count",
    "max",
    "min",
    "percentile",
    "range",
    "selectFromMax",
    "selectFromMin",
    "selectLast",
    "sum",
];

/// What a call asks beside the sequence of its queries.
pub(super) struct More {
    /// Whether an event is in one match only.
    pub(super) once: bool,
    /// How far out of order, in seconds, an event of a sequence may be.
    pub(super) jitter: Option<i64>,
    pub(super) aggregations: Vec<Aggregation>,
    /// `within` in seconds.
    seconds: Option<i64>,
    /// The column of an event that orders it.
    clock: &'static str,
    /// The columns of the rows that every query reads.
    before: Columns,
}

/// `after:` or `before:`: the time of a query's event, and what is added to it
/// in seconds.
#[derive(Clone, Copy)]
struct Bound {
    query: usize,
    offset: i64,
}

/// One aggregation query.
pub(super) struct Aggregation {
    name: String,
    /// The stages before the aggregate.
    steps: Vec<ast::Step>,
    pub(super) links: Vec<Link>,
    /// The query and the field each of those links to.
    pub(super) ends: Vec<(usize, String)>,
    /// The aggregate functions, and where their stage is.
    functions: Vec<Arg>,
    aggregate: ByteSpan,
    after: Option<Bound>,
    before: Option<Bound>,
    at: ByteSpan,
}

/// The column of a mandatory query that an aggregation's link reads.
pub(super) fn linked_column(aggregation: usize, link: usize) -> String {
    format!("$agg{aggregation}_{link}")
}

/// That column in a match, where a query's `$x` is `$name.x`.
fn linked_in_match(query: &str, aggregation: usize, link: usize) -> String {
    format!("${query}.agg{aggregation}_{link}")
}

/// The query whose name starts a text, the longest there is, and what follows.
fn named<'t>(queries: &[Query], of: &'t str) -> Option<(usize, &'t str)> {
    queries
        .iter()
        .enumerate()
        .filter_map(|(i, q)| Some((i, of.strip_prefix(q.name.as_str())?)))
        .min_by_key(|(_, rest)| rest.len())
}

impl Lowerer<'_> {
    /// What a call asks beside its sequence; `None` where it is not lowered.
    pub(super) fn more(
        &mut self,
        call: &Call,
        cols: &Columns,
        queries: &[Query],
        (ordered, seconds): (bool, Option<i64>),
    ) -> Option<More> {
        let jitter = match call.get("jitterTolerance") {
            None => None,
            Some(jitter) => {
                let jitter = text::seconds(&jitter.literal(self.query)?)?;
                // The vendor takes it only for a sequence, and no longer
                // than `within`.
                if !ordered || jitter < 0 || seconds.is_some_and(|w| jitter > w) {
                    return None;
                }
                Some(jitter)
            }
        };
        let ingest = call
            .all("sequenceBy")
            .first()
            .and_then(|a| a.literal(self.query))
            .is_some_and(|first| first == "@ingesttimestamp");
        Some(More {
            once: call.flag(self.query, "includeMatchesOnceOnly", false)?,
            jitter,
            aggregations: self.aggregations(call, queries, seconds)?,
            seconds,
            clock: if ingest { "$arrived" } else { "$time" },
            before: cols.clone(),
        })
    }

    /// The aggregation queries of a call; `None` where one is not lowered.
    fn aggregations(
        &mut self,
        call: &Call,
        queries: &[Query],
        within: Option<i64>,
    ) -> Option<Vec<Aggregation>> {
        let all: Vec<Arg> = call
            .all("aggregation")
            .iter()
            .flat_map(Arg::elements)
            .collect();
        if all.len() > AGGREGATIONS || self.depth >= DEPTH / 4 {
            return None;
        }
        let mut out: Vec<Aggregation> = Vec::new();
        for of in &all {
            let one = self.correlated_aggregation(of, queries, within)?;
            let taken = out.iter().any(|a| a.name == one.name)
                || queries.iter().any(|q| q.name == one.name);
            if taken {
                return None;
            }
            out.push(one);
        }
        Some(out)
    }

    /// `name: { filters | links | aggregate } after: "A" before: "B +5m"`.
    fn correlated_aggregation(
        &mut self,
        of: &Arg,
        queries: &[Query],
        within: Option<i64>,
    ) -> Option<Aggregation> {
        let (mut after, mut before) = (None, None);
        let expr = match ast::AttributedExpr::cast(of.node.clone())? {
            ast::AttributedExpr::Expr(expr) => expr,
            ast::AttributedExpr::AttributedExpression(with) => {
                for attribute in with.expression_attributes() {
                    let name = text::text(self.query, attribute.name()?.syntax());
                    let name = name.to_ascii_lowercase();
                    let value = Arg::new(attribute.value()?.syntax().clone());
                    let bound = bound(queries, &value.literal(self.query)?)?;
                    let slot = match name.as_str() {
                        "after" => &mut after,
                        "before" => &mut before,
                        _ => return None,
                    };
                    if slot.replace(bound).is_some() {
                        return None;
                    }
                }
                with.expression()?
            }
        };
        let ast::Expr::NamedSubquery(subquery) = expr else {
            return None;
        };
        // The vendor refuses an offset from an open end that leaves no time.
        if let (Some(within), true) = (within, after.is_some() != before.is_some())
            && after
                .or(before)
                .is_some_and(|b| b.offset.saturating_abs() >= within)
        {
            return None;
        }
        let mut steps = Vec::new();
        let mut links = Vec::new();
        let mut ends = Vec::new();
        let mut aggregate = None;
        for step in subquery.query()?.pipeline()?.steps() {
            // Nothing follows the aggregate here.
            if aggregate.is_some() {
                return None;
            }
            let at = text::span(step.syntax());
            match step {
                ast::Step::LinkConstraint(link) => {
                    let other = text::field_name(self.query, link.right()?.syntax());
                    let (query, field) = named(queries, &other)?;
                    let field = field.strip_prefix('.').filter(|f| !f.is_empty())?;
                    ends.push((query, field.to_owned()));
                    links.push(Link {
                        field: text::field_name(self.query, link.left()?.syntax()),
                        other,
                        at,
                    });
                }
                ast::Step::FunctionCall(ref call) => {
                    let read = Call::read(self.query, call);
                    if read.function.is_some_and(|f| !f.aggregate) {
                        steps.push(step);
                    } else if ONE_ROW.contains(&read.name.as_str()) {
                        aggregate = Some((vec![Arg::new(call.syntax().clone())], at));
                    } else {
                        return None;
                    }
                }
                ast::Step::StatsShorthand(list) => {
                    let mut functions = Vec::new();
                    for element in list.array_elements() {
                        let ast::ArrayElement::AttributedExpr(of) = element else {
                            return None;
                        };
                        let function = Arg::new(of.syntax().clone());
                        let Some(ast::Expr::FunctionCall(call)) = &function.expr else {
                            return None;
                        };
                        if !ONE_ROW.contains(&Call::read(self.query, call).name.as_str()) {
                            return None;
                        }
                        functions.push(function);
                    }
                    aggregate = Some((functions, at));
                }
                ast::Step::SavedQuery(_) => return None,
                step => steps.push(step),
            }
        }
        let (functions, aggregate) = aggregate?;
        Some(Aggregation {
            name: text::text(self.query, subquery.name()?.syntax()).to_owned(),
            steps,
            links,
            ends,
            functions,
            aggregate,
            after,
            before,
            at: text::span(subquery.syntax()),
        })
    }

    /// Each match with the one row of each aggregation query, and the names of
    /// the columns those add.
    pub(super) fn aggregated(
        &mut self,
        of: &Pattern,
        source: &Plan,
        flow: &mut Flow,
        at: ByteSpan,
    ) -> Option<Vec<(String, bool)>> {
        let mut columns = Vec::new();
        for (a, aggregation) in of.more.aggregations.iter().enumerate() {
            let mut own = Flow::new(self.at(source.again(), aggregation.at));
            own.cols = of.more.before.clone();
            self.depth += 1;
            self.stages(&aggregation.steps, &mut own);
            self.depth -= 1;
            let (params, mut tests) = self.aggregation_links(of, a, aggregation, &own);
            let (window, times) = self.aggregation_window(of, aggregation);
            tests.extend(times);
            let params: Vec<(String, Term)> = params.into_iter().chain(window).collect();
            match tests.len() {
                0 => {}
                1 => {
                    let test = tests.remove(0);
                    self.node(&mut own, aggregation.at, |plan| plan.filter(test));
                }
                _ => {
                    let all = self.at(Predicate::all(tests), aggregation.at);
                    self.node(&mut own, aggregation.at, |plan| plan.filter(all));
                }
            }
            let mut folds = Folds::default();
            folds.a_row_always();
            for function in &aggregation.functions {
                self.folded(function, &own.cols, &mut folds)?;
            }
            let made = folds.named_columns();
            self.grouped(&mut own, aggregation.aggregate, Vec::new(), None, folds);
            let set = made
                .iter()
                .map(|(name, _)| {
                    let value = self.at(Term::field(name, None), aggregation.aggregate);
                    (format!("{}.{name}", aggregation.name), value)
                })
                .collect();
            self.node(&mut own, aggregation.aggregate, |plan| {
                plan.project(set, Vec::new())
            });
            columns.extend(
                made.into_iter()
                    .map(|(name, number)| (format!("{}.{name}", aggregation.name), number)),
            );
            let inner = own.plan;
            self.node(flow, at, |plan| plan.apply(params, inner, false));
        }
        Some(columns)
    }

    /// The parameters that hold the values a match gives an aggregation's
    /// links, and the tests that keep its events to them. The fields every
    /// event of a match shares are links too.
    fn aggregation_links(
        &mut self,
        of: &Pattern,
        a: usize,
        aggregation: &Aggregation,
        own: &Flow,
    ) -> (Vec<(String, Term)>, Vec<Predicate>) {
        let name = |i: usize| of.queries.get(i).map_or("", |q| q.name.as_str());
        let mut values: Vec<(String, String, ByteSpan)> = aggregation
            .links
            .iter()
            .zip(&aggregation.ends)
            .enumerate()
            .map(|(l, (link, (query, _)))| {
                let column = linked_in_match(name(*query), a, l);
                (link.field.clone(), column, link.at)
            })
            .collect();
        for (k, field) in of.shared.iter().enumerate() {
            if !aggregation.links.iter().any(|l| &l.field == field) {
                let column = format!("${}.key{k}", name(of.root));
                values.push((field.clone(), column, aggregation.at));
            }
        }
        let mut params = Vec::new();
        let mut tests = Vec::new();
        for (l, (field, column, at)) in values.into_iter().enumerate() {
            let param = format!("link{l}");
            params.push((param.clone(), self.at(Term::field(&column, None), at)));
            let own = self.text_key(&field, &own.cols, at);
            let value = self.at(Term::param(&param), at);
            let same = Predicate::test(own, Op::Eq(None), vec![value], Truth::False);
            tests.push(self.at(same, at));
        }
        (params, tests)
    }

    /// The window of an aggregation: from the time `after` names to the one
    /// `before` does. `within` gives an end that is open, and both where there
    /// is neither.
    fn aggregation_window(
        &self,
        of: &Pattern,
        aggregation: &Aggregation,
    ) -> (Vec<(String, Term)>, Vec<Predicate>) {
        let at = aggregation.at;
        let time = |i: usize| {
            let name = of.queries.get(i).map_or("", |q| q.name.as_str());
            self.at(Term::field(&format!("${name}.time"), None), at)
        };
        let moved = |from: Term, seconds: i64| {
            if seconds == 0 {
                return from;
            }
            let by = Constant::Duration(Duration::seconds(seconds.saturating_abs()));
            let by = self.at(Term::constant(by), at);
            let way = if seconds < 0 { "subtract" } else { "add" };
            self.at(Term::call(way, vec![from, by]), at)
        };
        let every = |of_times: &str| {
            let all = (0..of.queries.len()).map(time).collect();
            self.at(Term::call(of_times, all), at)
        };
        let after = aggregation.after.map(|b| moved(time(b.query), b.offset));
        let before = aggregation.before.map(|b| moved(time(b.query), b.offset));
        let (from, to) = match (after, before, of.more.seconds) {
            (None, None, Some(_)) => (Some(every("least")), Some(every("greatest"))),
            (Some(after), None, Some(within)) => (Some(after), Some(moved(every("least"), within))),
            (None, Some(before), Some(within)) => (
                Some(moved(every("greatest"), within.saturating_neg())),
                Some(before),
            ),
            (after, before, _) => (after, before),
        };
        let mut params = Vec::new();
        let mut tests = Vec::new();
        for (param, value, op) in [("from", from, Op::Ge), ("to", to, Op::Le)] {
            let Some(value) = value else { continue };
            params.push((param.to_owned(), value));
            let own = self.at(Term::field(of.more.clock, None), at);
            let edge = self.at(Term::param(param), at);
            let test = Predicate::test(own, op, vec![edge], Truth::False);
            tests.push(self.at(test, at));
        }
        (params, tests)
    }

    /// `includeMatchesOnceOnly`: in the order of the matches, one is kept
    /// where no match kept before it has one of its events for the same query.
    pub(super) fn matches_once(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        queries: &[Query],
        (root, most): (usize, u32),
        ordered: bool,
    ) {
        // A root has only so many matches, and the page does not say whether
        // those that are left out count towards them.
        let rank = "$rank";
        let name = queries.get(root).map_or("", |q| q.name.as_str());
        let key = self.at(Term::field(&format!("${name}.id"), None), at);
        let number = self.at(Aggregate::new(rank, Agg::RowNumber), at);
        let order = self.matches_order(queries, ordered, at);
        self.node(flow, at, |plan| {
            let keys = Keys::by(vec![key], MissingKey::Same);
            plan.window(keys, order, Frame::All, vec![number])
        });
        let place = self.at(Term::field(rank, None), at);
        let most = self.whole(most.into(), at);
        let first = self.holds(place, Op::Le, most, at);
        let all = self.at(Predicate::literal(Truth::True), at);
        let first = Predicate::open(&self.profile.unknown("once_root"), first, all);
        let first = self.at(first, at);
        self.node(flow, at, |plan| plan.filter(first));

        let used = |i: usize| format!("$used{i}");
        let taken = "$taken";
        let id = |name: &str| self.at(Term::field(&format!("${name}.id"), None), at);
        let state = (0..queries.len())
            .map(|i| (used(i), self.at(Term::call("list", Vec::new()), at)))
            .chain([(
                taken.to_owned(),
                self.at(Term::constant(Constant::Bool(false)), at),
            )])
            .collect();
        // One query's events, or those of every query: the page says both.
        let unused = |i: usize, name: &str| {
            let held = self.at(Term::field(&used(i), None), at);
            let found = self.at(Term::call("index_of", vec![held, id(name)]), at);
            let found = self.at(Predicate::present(found), at);
            self.at(Predicate::not(found), at)
        };
        let mut own = Vec::new();
        let mut any = Vec::new();
        let mut set = Vec::new();
        for (i, query) in queries.iter().enumerate() {
            own.push(unused(i, &query.name));
            any.extend((0..queries.len()).map(|j| unused(j, &query.name)));
            let held = self.at(Term::field(&used(i), None), at);
            let one = self.at(Term::call("list", vec![id(&query.name)]), at);
            let more = Term::call("list_concat", vec![held, one]);
            set.push((used(i), self.at(more, at)));
        }
        let yes = |of: bool| self.at(Term::constant(Constant::Bool(of)), at);
        set.push((taken.to_owned(), yes(true)));
        let own = self.at(Predicate::all(own), at);
        let any = self.at(Predicate::all(any), at);
        let free = Predicate::open(&self.profile.unknown("once_scope"), own, any);
        let free = self.at(free, at);
        let always = self.at(Predicate::literal(Truth::True), at);
        let no = vec![(taken.to_owned(), yes(false))];
        let steps = vec![(free, set), (always, no)];
        let emit = self.at(Term::field(taken, None), at);
        let emit = self.at(Predicate::truth(emit), at);
        let order = self.matches_order(queries, ordered, at);
        self.node(flow, at, |plan| {
            plan.scan(Keys::None, order, state, steps, emit)
        });
        let state = (0..queries.len())
            .map(used)
            .chain([taken.to_owned(), rank.to_owned()])
            .collect();
        self.node(flow, at, |plan| plan.without(state));
    }

    /// What `jitterTolerance` asks of the event of one query against those of
    /// the queries before it: none is more than this much after it.
    pub(super) fn jitter(
        &self,
        of: &Pattern,
        i: usize,
        seconds: i64,
        at: ByteSpan,
    ) -> Option<Predicate> {
        let not_before = |j: usize| {
            let name = of.queries.get(j).map_or("", |q| q.name.as_str());
            let other = self.at(Term::field(of.more.clock, Some(name)), at);
            let by = Constant::Duration(Duration::seconds(seconds));
            let by = self.at(Term::constant(by), at);
            let least = self.at(Term::call("subtract", vec![other, by]), at);
            let own = self.at(Term::field(of.more.clock, None), at);
            let test = Predicate::test(own, Op::Ge, vec![least], Truth::False);
            self.at(test, at)
        };
        let next = not_before(i.checked_sub(1)?);
        if i == 1 {
            return Some(next);
        }
        let mut all: Vec<Predicate> = (0..i).map(not_before).collect();
        let all = self.at(Predicate::all(std::mem::take(&mut all)), at);
        // Whether it holds only between neighbours is not said.
        let either = Predicate::open(&self.profile.unknown("jitter_pairs"), all, next);
        Some(self.at(either, at))
    }
}

/// `"A"`, `"A +5m"`, `"B -10s"`.
fn bound(queries: &[Query], written: &str) -> Option<Bound> {
    let (query, rest) = named(queries, written.trim())?;
    let rest = rest.trim();
    let offset = if rest.is_empty() {
        0
    } else if let Some(length) = rest.strip_prefix('+') {
        text::seconds(length.trim())?
    } else {
        text::seconds(rest.strip_prefix('-')?.trim())?.checked_neg()?
    };
    Some(Bound { query, offset })
}
