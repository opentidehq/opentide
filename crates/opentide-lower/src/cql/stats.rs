//! Aggregate functions: `groupBy()`, `stats()`, `top()`, `bucket()` and the
//! functions that fold rows.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_cql::SyntaxKind;
use opentide_cql::ast;
use opentide_parse::ast::AstNode;

use crate::form::{
    Agg, Aggregate, Choice, Duration, From, Keys, Limit, Order, Predicate, Term, int,
    text as text_of,
};
use crate::words::{Dir, Method, MissingKey, OfOne, OnEmpty, Over, PastGroups, Place};

use super::args::{Arg, Call};
use super::text;
use super::{Columns, DEPTH, Event, Flow, Lowerer};

/// The groups `groupBy()` keeps unless told, and the most it keeps.
const GROUPS: (u32, u32) = (20_000, 1_000_000);

/// The values `collect()` keeps unless told.
const COLLECTED: u32 = 2_000;

/// The values `top()` keeps unless told.
const TOP: u32 = 10;

/// The series `bucket()` keeps unless told.
const SERIES: u32 = 10;

/// The aggregates of one grouping.
#[derive(Default)]
pub(super) struct Folds {
    aggs: Vec<Aggregate>,
    /// Columns made from the aggregates.
    after: Vec<(String, Term)>,
    /// Columns that only those read.
    scratch: Vec<String>,
    /// The columns the grouping gives, and whether each holds a number.
    columns: Vec<(String, bool)>,
    /// Those every row of it has: counts.
    always: Vec<String>,
    /// Whether anything but `min` and `max` is in it.
    counts: bool,
    /// The stages that follow inside a `{}` that is the whole function.
    then: Vec<ast::Step>,
    /// The span of the stage the next aggregate stands for.
    stage: Option<ByteSpan>,
}

impl Folds {
    fn column(&mut self, name: &str, number: bool) {
        self.columns.push((name.to_owned(), number));
    }
}

/// What an aggregate reads: the columns, and the rows of a `{}` it is in.
struct Source<'a> {
    cols: &'a Columns,
    only: Option<&'a Predicate>,
}

impl Lowerer<'_> {
    /// A function that folds all rows into one.
    pub(super) fn stats_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let mut folds = Folds::default();
        let from = Source {
            cols: &flow.cols,
            only: None,
        };
        let done = if call.name == "stats" {
            match call.get("function") {
                Some(function) if call.only(&["function"]) => {
                    self.items(function, &from, &mut folds, false)
                }
                _ => None,
            }
        } else {
            self.fold(call, &from, &mut folds)
        };
        match done {
            Some(()) => self.grouped(flow, at, Vec::new(), None, folds),
            None => self.box_call(call, flow, at),
        }
    }

    /// `[f(), g()]` as a stage.
    pub(super) fn shorthand_stats(
        &mut self,
        shorthand: &ast::StatsShorthand,
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        let mut folds = Folds::default();
        let from = Source {
            cols: &flow.cols,
            only: None,
        };
        let done = shorthand.array_elements().try_for_each(|element| {
            let node = match element {
                ast::ArrayElement::AttributedExpr(of) => of.syntax().clone(),
                ast::ArrayElement::Assignment(of) => of.syntax().clone(),
            };
            self.items(&Arg::new(node), &from, &mut folds, false)
                .ok_or(())
        });
        match done {
            Ok(()) => self.grouped(flow, at, Vec::new(), None, folds),
            Err(()) => self.opaque(flow, at, "stats", crate::form::Why::Unsupported),
        }
    }

    pub(super) fn group_by(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let mut keys = Vec::new();
        let mut folds = Folds::default();
        match self.grouping(call, &flow.cols, &mut keys, &mut folds) {
            Some(limit) => self.grouped(flow, at, keys, Some(limit), folds),
            None => self.box_call(call, flow, at),
        }
    }

    /// The keys and aggregates of a `groupBy()`, one inside another adding its
    /// keys, and its limit.
    fn grouping(
        &mut self,
        call: &Call,
        cols: &Columns,
        keys: &mut Vec<String>,
        folds: &mut Folds,
    ) -> Option<Limit<u32>> {
        if !call.only(&["field", "function", "limit"]) || self.depth >= DEPTH {
            return None;
        }
        for field in call.all("field") {
            keys.push(field.literal(self.query)?);
        }
        let limit = match call.get("limit") {
            None => Limit::by(From::Default, GROUPS.0),
            Some(limit) => match limit.literal(self.query)?.as_str() {
                "max" => Limit::stated(GROUPS.1),
                n => Limit::stated(n.parse().ok()?),
            },
        };
        let from = Source { cols, only: None };
        let Some(function) = call.get("function") else {
            let count = self.at(Aggregate::new("_count", Agg::Rows), call.at);
            folds.aggs.push(count);
            folds.column("_count", true);
            folds.always.push("_count".to_owned());
            folds.counts = true;
            return Some(limit);
        };
        if let Some(ast::Expr::FunctionCall(inner)) = &function.expr {
            let inner = Call::read(self.query, inner);
            if inner.name == "groupBy" {
                self.depth += 1;
                let inner = self.grouping(&inner, cols, keys, folds);
                self.depth -= 1;
                return inner.map(|_| limit);
            }
        }
        self.items(function, &from, folds, true)?;
        Some(limit)
    }

    /// The aggregates a `function=` asks for, over rows with these columns.
    pub(super) fn folded(&mut self, of: &Arg, cols: &Columns, folds: &mut Folds) -> Option<()> {
        self.items(of, &Source { cols, only: None }, folds, false)
    }

    /// The aggregates a `function=` asks for.
    fn items(&mut self, of: &Arg, from: &Source<'_>, folds: &mut Folds, alone: bool) -> Option<()> {
        if self.depth >= DEPTH {
            return None;
        }
        self.depth += 1;
        let done = self.item(of, from, folds, alone);
        self.depth -= 1;
        done
    }

    fn item(&mut self, of: &Arg, from: &Source<'_>, folds: &mut Folds, alone: bool) -> Option<()> {
        if of.literal(self.query).is_some_and(|name| name == "count") {
            return self.fold(&Call::bare("count", of.at()), from, folds);
        }
        match &of.expr {
            Some(ast::Expr::Array(_)) => of
                .elements()
                .iter()
                .try_for_each(|e| self.items(e, from, folds, false)),
            Some(ast::Expr::ParenthesizedExpression(inner)) => match inner.expression() {
                Some(inner) => {
                    let inner = Arg::new(inner.syntax().clone());
                    self.items(&inner, from, folds, alone)
                }
                None => None,
            },
            Some(ast::Expr::FunctionCall(call)) => {
                let call = Call::read(self.query, call);
                self.fold(&call, from, folds)
            }
            Some(ast::Expr::Subquery(sub)) => self.subquery(&sub.pipeline()?, from, folds, alone),
            None if of.node.kind() == SyntaxKind::ASSIGNMENT => {
                let assignment = ast::Assignment::cast(of.node.clone())?;
                let call = self.assigned(&assignment)?;
                self.fold(&call, from, folds)
            }
            _ => None,
        }
    }

    /// `name := f()` as the call with `as=name`.
    fn assigned(&self, assignment: &ast::Assignment) -> Option<Call> {
        let ast::Expr::FunctionCall(call) = assignment.value()? else {
            return None;
        };
        let mut call = Call::read(self.query, &call);
        if call.get("as").is_some() || !call.function?.parameters.iter().any(|p| p.name == "as") {
            return None;
        }
        let name = Arg::new(assignment.field()?.syntax().clone());
        call.args.push(("as".to_owned(), name));
        Some(call)
    }

    /// `{ filters | aggregate | ... }`.
    fn subquery(
        &mut self,
        pipeline: &ast::Pipeline,
        from: &Source<'_>,
        folds: &mut Folds,
        alone: bool,
    ) -> Option<()> {
        let mut conditions = Vec::new();
        let mut steps = pipeline.steps();
        let first = loop {
            match steps.next()? {
                ast::Step::Filter(filter) => {
                    let cond = self.condition(&filter, from.cols);
                    if !cond.extracts.is_empty() {
                        return None;
                    }
                    conditions.push(cond.test);
                }
                other => break other,
            }
        };
        if let Some(only) = from.only {
            conditions.push(only.again());
        }
        let only = match conditions.len() {
            0 => None,
            1 => conditions.pop(),
            _ => Some(self.at(Predicate::all(conditions), text::span(pipeline.syntax()))),
        };
        let inner = Source {
            cols: from.cols,
            only: only.as_ref(),
        };
        folds.stage = Some(text::span(first.syntax()));
        match first {
            ast::Step::FunctionCall(call) => {
                let call = Call::read(self.query, &call);
                self.fold(&call, &inner, folds)?;
            }
            ast::Step::StatsShorthand(list) => {
                for element in list.array_elements() {
                    let node = match element {
                        ast::ArrayElement::AttributedExpr(of) => of.syntax().clone(),
                        ast::ArrayElement::Assignment(of) => of.syntax().clone(),
                    };
                    self.items(&Arg::new(node), &inner, folds, false)?;
                }
            }
            ast::Step::Assignment(assignment) => {
                let call = self.assigned(&assignment)?;
                self.fold(&call, &inner, folds)?;
            }
            _ => return None,
        }
        folds.stage = None;
        let rest: Vec<ast::Step> = steps.collect();
        if rest.is_empty() {
            return Some(());
        }
        // Stages after the aggregate work on the grouping's rows.
        if !alone {
            return None;
        }
        folds.then = rest;
        Some(())
    }

    /// One aggregate, at its place.
    fn push(
        &mut self,
        folds: &mut Folds,
        aggregate: Aggregate,
        only: Option<&Predicate>,
        at: ByteSpan,
    ) {
        let aggregate = match only {
            Some(only) => aggregate.only(only.again()),
            None => aggregate,
        };
        let at = folds.stage.take().unwrap_or(at);
        folds.aggs.push(self.at(aggregate, at));
    }

    /// One call of an aggregate function.
    fn fold(&mut self, call: &Call, from: &Source<'_>, folds: &mut Folds) -> Option<()> {
        if call.stray {
            return None;
        }
        match call.name.as_str() {
            "stats" => {
                let function = call.get("function").filter(|_| call.only(&["function"]))?;
                self.items(&function.clone(), from, folds, false)
            }
            "count" => self.count(call, from, folds),
            "sum" | "avg" | "min" | "max" | "range" | "stdDev" => self.numbers(call, from, folds),
            "percentile" => self.percentile(call, from, folds),
            "collect" => self.collect(call, from, folds),
            "selectLast" => self.select_last(call, from, folds),
            "selectFromMax" | "selectFromMin" => self.extreme(call, from, folds),
            _ => None,
        }
    }

    fn count(&mut self, call: &Call, from: &Source<'_>, folds: &mut Folds) -> Option<()> {
        if !call.only(&["field", "distinct", "as"]) {
            return None;
        }
        let name = call.output(self.query)?;
        let distinct = call.flag(self.query, "distinct", false)?;
        let aggregate = match call.get("field") {
            None if !distinct => Aggregate::new(&name, Agg::Rows),
            None => return None,
            Some(field) => {
                let field = field.literal(self.query)?;
                let of = self.read(&field, from.cols, call.at).0;
                if distinct {
                    // An estimate, within a small relative error.
                    Aggregate::new(&name, Agg::Distinct(of)).estimate(Some(("typical", int(2))))
                } else {
                    Aggregate::new(&name, Agg::Count(of))
                }
            }
        };
        self.push(folds, aggregate, from.only, call.at);
        folds.column(&name, true);
        folds.always.push(name);
        folds.counts = true;
        Some(())
    }

    /// The column named by `field`, as a number.
    fn number_of(&mut self, call: &Call, cols: &Columns) -> Option<Term> {
        let field = call.literal(self.query, "field")?;
        let (read, numeric) = self.read(&field, cols, call.at);
        Some(if numeric {
            read
        } else {
            self.at(Term::call("cast", vec![read]).with("to", "real"), call.at)
        })
    }

    fn numbers(&mut self, call: &Call, from: &Source<'_>, folds: &mut Folds) -> Option<()> {
        if !call.only(&["field", "as"]) {
            return None;
        }
        let name = call.output(self.query)?;
        let of = self.number_of(call, from.cols)?;
        match call.name.as_str() {
            "range" => {
                let (low, high) = (self.name("low"), self.name("high"));
                let other = of.again();
                let least = Aggregate::new(&low, Agg::Min(of));
                self.push(folds, least, from.only, call.at);
                let greatest = Aggregate::new(&high, Agg::Max(other));
                self.push(folds, greatest, from.only, call.at);
                let low_of = self.at(Term::field(&low, None), call.at);
                let high_of = self.at(Term::field(&high, None), call.at);
                let width = self.at(Term::call("subtract", vec![high_of, low_of]), call.at);
                folds.after.push((name.clone(), width));
                folds.scratch.extend([low, high]);
            }
            kind => {
                let aggregate = match kind {
                    "sum" => Aggregate::new(&name, Agg::Sum(of)).with(
                        "empty",
                        Choice::open(
                            &self.profile.unknown("sum_empty"),
                            int(0),
                            text_of("missing"),
                        ),
                    ),
                    "avg" => Aggregate::new(&name, Agg::Avg(of)),
                    "min" => Aggregate::new(&name, Agg::Min(of)),
                    "max" => Aggregate::new(&name, Agg::Max(of)),
                    _ => Aggregate::new(&name, Agg::Stdev(of, Over::Sample, OfOne::Zero))
                        .with(
                            "over",
                            Choice::open(
                                &self.profile.unknown("stdev_over"),
                                Over::Sample,
                                Over::Population,
                            ),
                        )
                        .with(
                            "one",
                            Choice::open(
                                &self.profile.unknown("stdev_one"),
                                OfOne::Zero,
                                OfOne::Missing,
                            ),
                        ),
                };
                self.push(folds, aggregate, from.only, call.at);
            }
        }
        folds.column(&name, true);
        folds.counts |= !matches!(call.name.as_str(), "min" | "max" | "range");
        Some(())
    }

    fn percentile(&mut self, call: &Call, from: &Source<'_>, folds: &mut Folds) -> Option<()> {
        if !call.only(&["field", "percentiles", "accuracy", "as"]) {
            return None;
        }
        // The fields are `_50`, or `name_50` with `as=name`.
        let name = match call.get("as") {
            Some(name) => name.literal(self.query)?,
            None => String::new(),
        };
        let mut wanted: Vec<String> = call
            .all("percentiles")
            .iter()
            .map(|p| p.literal(self.query))
            .collect::<Option<_>>()?;
        if wanted.is_empty() {
            wanted = ["50", "75", "99"].map(str::to_owned).to_vec();
        }
        for percent in wanted.iter().take(64) {
            let number: i64 = percent.parse().ok().filter(|p| (0..=100).contains(p))?;
            let column = format!("{name}_{percent}");
            let of = self.number_of(call, from.cols)?;
            let method = Choice::open(
                &self.profile.unknown("percentile_method"),
                Method::Nearest,
                Method::Linear,
            );
            let aggregate =
                Aggregate::new(&column, Agg::Percentile(of, int(number), method)).estimate(None);
            self.push(folds, aggregate, from.only, call.at);
            folds.column(&column, true);
        }
        folds.counts = true;
        Some(())
    }

    /// `collect()`: the different values, in one text.
    fn collect(&mut self, call: &Call, from: &Source<'_>, folds: &mut Folds) -> Option<()> {
        if !call.only(&["fields", "limit", "separator", "multival"])
            || !call.flag(self.query, "multival", true)?
        {
            return None;
        }
        let separator = match call.get("separator") {
            Some(separator) => separator.literal(self.query)?,
            None => "\n".to_owned(),
        };
        let fields = call.all("fields");
        if fields.is_empty() {
            return None;
        }
        for field in fields {
            let field = field.literal(self.query)?;
            let limit = match call.get("limit") {
                None => Limit::by(From::Default, COLLECTED),
                Some(limit) => Limit::stated(limit.literal(self.query)?.parse().ok()?),
            };
            let of = self.read(&field, from.cols, call.at).0;
            let values = self.name("values");
            let aggregate = Aggregate::new(&values, Agg::Set(of))
                .with("max", limit)
                .with("empty", "missing");
            self.push(folds, aggregate, from.only, call.at);
            let list = self.at(Term::field(&values, None), call.at);
            let by = self.at(Term::text(&separator), call.at);
            let joined = self.at(Term::call("join", vec![list, by]), call.at);
            folds.after.push((field.clone(), joined));
            folds.scratch.push(values);
            folds.column(&field, false);
        }
        folds.counts = true;
        Some(())
    }

    /// The events' own order, oldest first.
    fn by_time(&self, at: ByteSpan) -> Order {
        let time = self.at(Term::field("$time", None), at);
        Order(vec![(time, Dir::Asc.into(), Place::Last.into())])
    }

    fn select_last(&mut self, call: &Call, from: &Source<'_>, folds: &mut Folds) -> Option<()> {
        if !call.only(&["fields"]) || from.cols.changed {
            return None;
        }
        let fields = call.all("fields");
        if fields.is_empty() {
            return None;
        }
        for field in fields {
            let field = field.literal(self.query)?;
            let (of, numeric) = self.read(&field, from.cols, call.at);
            let order = self.by_time(call.at);
            let aggregate = Aggregate::new(&field, Agg::Last(of, order.into()));
            self.push(folds, aggregate, from.only, call.at);
            folds.column(&field, numeric);
        }
        folds.counts = true;
        Some(())
    }

    /// `selectFromMax()` and `selectFromMin()`: fields of the event whose
    /// `field` is greatest or least.
    fn extreme(&mut self, call: &Call, from: &Source<'_>, folds: &mut Folds) -> Option<()> {
        if !call.only(&["field", "include"]) {
            return None;
        }
        let by = call.literal(self.query, "field")?;
        let timestamp = by == "@timestamp" && !from.cols.made.contains(&by) && !from.cols.no_time;
        let include = call.all("include");
        if include.is_empty() {
            return None;
        }
        for field in include {
            let field = field.literal(self.query)?;
            let key = |of: &Self| {
                if timestamp {
                    of.at(Term::field("$time", None), call.at)
                } else {
                    let (read, numeric) = of.read(&by, from.cols, call.at);
                    if numeric {
                        read
                    } else {
                        of.at(Term::call("cast", vec![read]).with("to", "real"), call.at)
                    }
                }
            };
            let direction = if call.name == "selectFromMax" {
                Dir::Asc
            } else {
                Dir::Desc
            };
            let order = Order(vec![(key(self), direction.into(), Place::First.into())]);
            let there = self.at(Predicate::present(key(self)), call.at);
            let only = match from.only {
                Some(only) => self.at(Predicate::all(vec![there, only.again()]), call.at),
                None => there,
            };
            let (of, numeric) = self.read(&field, from.cols, call.at);
            let aggregate =
                Aggregate::new(&field, Agg::Last(of, order.into())).with("skip_missing", false);
            self.push(folds, aggregate, Some(&only), call.at);
            folds.column(&field, numeric);
        }
        folds.counts = true;
        Some(())
    }

    /// The grouping node, what is made from its aggregates, and the columns
    /// there are after it.
    pub(super) fn grouped(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        keys: Vec<String>,
        limit: Option<Limit<u32>>,
        folds: Folds,
    ) {
        let pairs: Vec<(String, Term)> = keys
            .iter()
            .map(|name| (name.clone(), self.read(name, &flow.cols, at).0))
            .collect();
        let numbers: Vec<bool> = keys
            .iter()
            .map(|name| self.read(name, &flow.cols, at).1)
            .collect();
        let empty = if folds.counts {
            Choice::open(
                &self.profile.unknown("empty_aggregate"),
                OnEmpty::Row,
                OnEmpty::None,
            )
        } else {
            OnEmpty::None.into()
        };
        let grouped = !pairs.is_empty();
        let aggs = folds.aggs;
        self.node(flow, at, |plan| {
            let node = plan.group(Keys::by(pairs, MissingKey::Same), aggs, empty);
            match limit.filter(|_| grouped) {
                Some(limit) => node.at_most(limit, PastGroups::Partial),
                None => node,
            }
        });
        let after = folds.after;
        if !after.is_empty() {
            self.node(flow, at, |plan| plan.map(after));
        }
        let scratch = folds.scratch;
        if !scratch.is_empty() {
            self.node(flow, at, |plan| plan.without(scratch));
        }
        flow.cols = Columns {
            changed: true,
            no_time: true,
            event: Event::Lost,
            ..Columns::default()
        };
        for (name, number) in keys.iter().zip(numbers) {
            flow.cols.set(name, number);
        }
        for (name, number) in &folds.columns {
            flow.cols.set(name, *number);
        }
        flow.cols.present = folds.always.into_iter().collect();
        flow.aggregated = true;
        for step in folds.then {
            self.step(&step, flow);
        }
    }

    /// `top()`: the values that occur most.
    pub(super) fn top(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let keys: Option<Vec<String>> = call
            .all("field")
            .iter()
            .map(|a| a.literal(self.query))
            .collect();
        let limit = match call.get("limit") {
            None => Some(Limit::by(From::Default, TOP)),
            Some(limit) => limit
                .literal(self.query)
                .and_then(|n| n.parse().ok())
                .map(Limit::stated),
        };
        let folded = call
            .get("sum")
            .map(|a| ("_sum", a))
            .or_else(|| call.get("max").map(|a| ("_max", a)));
        let (Some(keys), Some(limit), true) = (
            keys.filter(|k| !k.is_empty()),
            limit,
            call.only(&["field", "limit", "sum", "max"]),
        ) else {
            return self.box_call(call, flow, at);
        };
        let (column, aggregate) = match folded {
            None => ("_count", Aggregate::new("_count", Agg::Rows)),
            Some((column, field)) => {
                let Some(field) = field.literal(self.query) else {
                    return self.box_call(call, flow, at);
                };
                let (read, _) = self.read(&field, &flow.cols, at);
                let number = self.at(Term::call("cast", vec![read]).with("to", "real"), at);
                let agg = if column == "_sum" {
                    Agg::Sum(number)
                } else {
                    Agg::Max(number)
                };
                (column, Aggregate::new(column, agg))
            }
        };
        let aggregate = self.at(aggregate.estimate(None), at);
        let mut folds = Folds::default();
        folds.aggs.push(aggregate);
        folds.column(column, true);
        folds.counts = true;
        let pairs: Vec<(String, Term)> = keys
            .iter()
            .map(|name| (name.clone(), self.read(name, &flow.cols, at).0))
            .collect();
        let aggs = folds.aggs;
        self.node(flow, at, |plan| {
            plan.group(Keys::by(pairs, MissingKey::Drop), aggs, OnEmpty::None)
        });
        let greatest = self.at(Term::field(column, None), at);
        let order = Order(vec![(greatest, Dir::Desc.into(), Place::Last.into())]);
        self.node(flow, at, |plan| plan.keep(limit, Keys::None, order));
        flow.cols = Columns {
            changed: true,
            no_time: true,
            event: Event::Lost,
            sorted: vec![super::transform::SortKey {
                column: column.to_owned(),
                descending: true,
                number: true,
            }],
            ..Columns::default()
        };
        for name in &keys {
            flow.cols.set(name, false);
        }
        flow.cols.set(column, true);
        flow.aggregated = true;
    }

    /// `bucket()`: a grouping by spans of time.
    pub(super) fn bucket(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if !self.buckets(call, flow, at) {
            self.box_call(call, flow, at);
        }
    }

    fn buckets(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        // The time is the event's, or the `@timestamp` an earlier stage made.
        let made = flow.cols.made.contains("@timestamp");
        if !call.only(&["span", "field", "function", "limit", "timezone"])
            || (!made && (flow.cols.no_time || flow.cols.changed))
        {
            return false;
        }
        if call
            .get("timezone")
            .is_some_and(|z| z.literal(self.query).as_deref() != Some("UTC"))
        {
            return false;
        }
        let width = match call.get("span") {
            None => Limit::any(&self.profile.unknown("bucket_span"), None),
            Some(span) => match span.literal(self.query).and_then(|s| text::seconds(&s)) {
                Some(seconds) => Limit::stated(Duration::seconds(seconds)),
                None => return false,
            },
        };
        let series = match call.get("limit") {
            None => Limit::by(From::Default, SERIES),
            Some(limit) => match limit.literal(self.query).and_then(|n| n.parse().ok()) {
                Some(n) => Limit::stated(n),
                None => return false,
            },
        };
        let Some(fields) = call
            .all("field")
            .iter()
            .map(|a| a.literal(self.query))
            .collect::<Option<Vec<String>>>()
        else {
            return false;
        };
        let mut folds = Folds::default();
        let from = Source {
            cols: &flow.cols,
            only: None,
        };
        match call.get("function") {
            Some(function) => {
                if self.items(function, &from, &mut folds, true).is_none() {
                    return false;
                }
            }
            None => {
                let count = self.at(Aggregate::new("_count", Agg::Rows), at);
                folds.aggs.push(count);
                folds.column("_count", true);
                folds.always.push("_count".to_owned());
                folds.counts = true;
            }
        }
        let time = if made {
            let millis = self.read("@timestamp", &flow.cols, at).0;
            let number = self.at(Term::call("cast", vec![millis]).with("to", "real"), at);
            let time = Term::call("cast", vec![number])
                .with("to", "time")
                .with("unit", "1ms");
            self.at(time, at)
        } else {
            self.at(Term::field("$time", None), at)
        };
        let start = self.at(Term::call("bin", vec![time]).with("width", width), at);
        let millis = Term::call("cast", vec![start])
            .with("to", "int")
            .with("unit", "1ms");
        let millis = self.at(millis, at);
        self.node(flow, at, |plan| {
            plan.map(vec![("_bucket".to_owned(), millis)])
        });
        flow.cols.set("_bucket", true);
        if !fields.is_empty() {
            self.s.bound(
                "bucket series",
                series,
                "bucket() keeps so many values of its field and drops the others",
            );
        }
        let keys: Vec<String> = std::iter::once("_bucket".to_owned())
            .chain(fields)
            .collect();
        let groups = Limit::by(From::Default, GROUPS.0);
        self.grouped(flow, at, keys, Some(groups), folds);
        true
    }
}
