//! Aggregate functions: `groupBy()`, `stats()`, `top()`, `bucket()` and the
//! functions that fold rows.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_cql::SyntaxKind;
use opentide_cql::ast;
use opentide_mir::Kind;
use opentide_parse::ast::AstNode;

use crate::form::{
    Agg, Aggregate, Choice, Constant, From, Json, Keys, Limit, Op, Order, Plan, Predicate, Term,
    int,
};
use crate::words::{
    Clash, Dir, JoinKind, Method, MissingKey, OfOne, OnEmpty, Over, PastGroups, Place,
};

use super::args::{Arg, Call};
use super::filter::parameter_default;
use super::text;
use super::{Columns, DEPTH, Event, Flow, Lowerer};

/// The groups `groupBy()` keeps unless told, and the most it keeps.
pub(super) const GROUPS: (u32, u32) = (20_000, 1_000_000);

/// The values `collect()` keeps unless told.
const COLLECTED: u32 = 2_000;

/// The values `top()` keeps unless told.
const TOP: u32 = 10;

/// What a sum that read no value gives, until the node after it puts the open
/// value in its place. No sum gives a text of its own.
pub(super) const NOTHING: &str = "nothing";

/// The aggregate functions that give several rows.
const SEVERAL: [&str; 6] = ["sort", "head", "tail", "table", "groupBy", "top"];

/// The aggregates of one grouping.
#[derive(Default)]
pub(super) struct Folds {
    pub(super) aggs: Vec<Aggregate>,
    /// Columns made from the aggregates.
    pub(super) after: Vec<(String, Term)>,
    /// Columns that only those read.
    pub(super) scratch: Vec<String>,
    /// The columns the grouping gives, and whether each holds a number.
    pub(super) columns: Vec<(String, bool)>,
    /// Those every row of it has: counts.
    pub(super) always: Vec<String>,
    /// The sums that say with [`NOTHING`] that they read no value.
    nothings: Vec<String>,
    /// Whether anything but `min` and `max` is in it.
    pub(super) counts: bool,
    /// Those of its columns that hold a list: an array.
    pub(super) lists: Vec<String>,
    /// The spans of time a `bucket()` groups by.
    pub(super) spans: Option<super::buckets::Spans>,
    /// The stages that follow inside a `{}` that is the whole function.
    then: Vec<ast::Step>,
    /// The span of the stage the next aggregate stands for.
    stage: Option<ByteSpan>,
    /// The keys that a parameter names, by its default.
    named_by_default: Vec<String>,
    /// Whether no rows still give one.
    a_row: bool,
}

impl Folds {
    /// A count of rows.
    pub(super) fn counted(&mut self, name: &str, count: Aggregate) {
        self.aggs.push(count);
        self.column(name, true);
        self.always.push(name.to_owned());
        self.counts = true;
    }

    /// No rows still give one, as a page says.
    pub(super) fn a_row_always(&mut self) {
        self.a_row = true;
    }

    /// The columns, and whether each holds a number.
    pub(super) fn named_columns(&self) -> Vec<(String, bool)> {
        self.columns.clone()
    }

    fn column(&mut self, name: &str, number: bool) {
        self.columns.push((name.to_owned(), number));
    }

    /// The column of a grouping that gives one, with no stage after it.
    pub(super) fn one_column(&self) -> Option<&str> {
        match self.columns.as_slice() {
            [(name, _)] if self.then.is_empty() => Some(name),
            _ => None,
        }
    }
}

/// What an aggregate reads: the columns, and the rows of a `{}` it is in.
pub(super) struct Source<'a> {
    pub(super) cols: &'a Columns,
    pub(super) only: Option<&'a Predicate>,
}

impl Lowerer<'_> {
    /// A function that folds all rows into one.
    pub(super) fn stats_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if call.name == "stats" && call.only(&["function"]) {
            let functions = call.get("function").map(Arg::elements).unwrap_or_default();
            if self.product(&functions, flow, at) {
                return;
            }
        }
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
        let functions: Vec<Arg> = shorthand
            .array_elements()
            .map(|element| match element {
                ast::ArrayElement::AttributedExpr(of) => Arg::new(of.syntax().clone()),
                ast::ArrayElement::Assignment(of) => Arg::new(of.syntax().clone()),
            })
            .collect();
        if self.product(&functions, flow, at) {
            return;
        }
        let mut folds = Folds::default();
        let from = Source {
            cols: &flow.cols,
            only: None,
        };
        let done = functions
            .iter()
            .try_for_each(|of| self.items(of, &from, &mut folds, false).ok_or(()));
        match done {
            Ok(()) => self.grouped(flow, at, Vec::new(), None, folds),
            Err(()) => self.opaque(flow, at, "stats", crate::form::Why::Unsupported),
        }
    }

    /// Aggregates of one row beside one that gives several: each of its rows
    /// has their columns, and without a row of its own theirs is left alone.
    /// Whether it is that.
    fn product(&mut self, functions: &[Arg], flow: &mut Flow, at: ByteSpan) -> bool {
        let several = |of: &Self, arg: &Arg| match &arg.expr {
            Some(ast::Expr::FunctionCall(call)) => {
                let call = Call::read(of.query, call);
                SEVERAL.contains(&call.name.as_str()).then_some(call)
            }
            _ => None,
        };
        let mut makers = functions.iter().filter_map(|f| several(self, f));
        let (Some(maker), None) = (makers.next(), makers.next()) else {
            return false;
        };
        drop(makers);
        if functions.len() == 1 {
            self.run(&maker, flow, at);
            return true;
        }
        let mut folds = Folds::default();
        for of in functions {
            if several(self, of).is_some() {
                continue;
            }
            let from = Source {
                cols: &flow.cols,
                only: None,
            };
            if self.items(of, &from, &mut folds, false).is_none() {
                return false;
            }
        }
        let name = self.name("events");
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        let input = self.s.plan(&name, input, true);
        let mut one = Flow::new(self.at(input.again(), at));
        one.cols = flow.cols.clone();
        self.grouped(&mut one, at, Vec::new(), None, folds);
        flow.plan = self.at(input, at);
        self.run(&maker, flow, maker.at);
        let several = std::mem::replace(&mut flow.plan, Plan::named(""));
        flow.plan = one.plan;
        // Two that give one column must give one value, or the search fails.
        self.node(flow, at, |plan| {
            let keys = Keys::by(Vec::new(), MissingKey::Same);
            Plan::join(JoinKind::Left, plan, several, keys).clash(Clash::Right)
        });
        let own = |name: &&String| one.cols.numbers.contains(*name);
        for name in &one.cols.made {
            flow.cols.set(name, own(&name));
        }
        flow.cols.lists.extend(one.cols.lists);
        true
    }

    pub(super) fn group_by(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if call.only(&["field", "function", "limit"])
            && let Some(limit) = self.group_limit(call)
            && self.grouped_sequence(call, flow, at, limit)
        {
            return;
        }
        if self.grouped_ends(call, flow, at) || self.grouped_beside(call, flow, at) {
            return;
        }
        let mut keys = Vec::new();
        let mut folds = Folds::default();
        match self.grouping(call, &flow.cols, &mut keys, &mut folds) {
            Some(limit) => self.grouped(flow, at, keys, Some(limit), folds),
            None => self.box_call(call, flow, at),
        }
    }

    /// How many groups a `groupBy()` keeps.
    pub(super) fn group_limit(&self, call: &Call) -> Option<Limit<u32>> {
        Some(match call.get("limit") {
            None => Limit::by(From::Default, GROUPS.0),
            Some(limit) => match limit.literal(self.query)?.as_str() {
                "max" => Limit::stated(GROUPS.1),
                n => Limit::stated(n.parse().ok()?),
            },
        })
    }

    /// The keys and aggregates of a `groupBy()`, one inside another adding its
    /// keys, and its limit.
    pub(super) fn grouping(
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
            let name = match &field.expr {
                // A parameter names the field its default does, until the one
                // who runs the search says another.
                Some(ast::Expr::QueryParameter(of)) => {
                    let name = parameter_default(self.query, of).filter(|n| !n.contains('*'))?;
                    folds.named_by_default.push(name.clone());
                    name
                }
                _ => field.literal(self.query)?,
            };
            if name.is_empty() {
                return None;
            }
            keys.push(name);
        }
        let limit = self.group_limit(call)?;
        let from = Source { cols, only: None };
        let Some(function) = call.get("function") else {
            let count = self.at(Aggregate::new("_count", Agg::Rows), call.at);
            folds.counted("_count", count);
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

    /// The aggregates of one call.
    pub(super) fn fold_call(
        &mut self,
        call: &Call,
        cols: &Columns,
        folds: &mut Folds,
    ) -> Option<()> {
        self.fold(call, &Source { cols, only: None }, folds)
    }

    /// The same, where stages may follow the aggregate in a `{}`.
    pub(super) fn folded_alone(
        &mut self,
        of: &Arg,
        cols: &Columns,
        folds: &mut Folds,
    ) -> Option<()> {
        self.items(of, &Source { cols, only: None }, folds, true)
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
    pub(super) fn push(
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
            "percentage" => self.percentage(call, from, folds),
            "array:union" => self.array_union(call, from, folds),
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
                if distinct {
                    let of = self.key(&field, from.cols, call.at);
                    // An estimate, within a small relative error.
                    Aggregate::new(&name, Agg::Distinct(of)).estimate(Some(("typical", int(2))))
                } else {
                    let of = self.read(&field, from.cols, call.at).0;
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

    /// The column `sum`, or what a sum of nothing is where it says that it
    /// read none.
    fn of_nothing(&self, sum: &str, at: ByteSpan) -> Term {
        let read = |of: &Self| of.at(Term::field(sum, None), at);
        let none = self.at(Term::text(NOTHING), at);
        let none = self.holds(read(self), Op::Eq(None), none, at);
        let zero = self.whole(0, at);
        let missing = self.at(Term::constant(Constant::Missing), at);
        let open = Term::open(&self.profile.unknown("sum_empty"), zero, missing);
        let open = self.at(open, at);
        self.at(Term::choose(vec![(none, open)], Some(read(self))), at)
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
                    // In an aggregation of `correlate()` a sum of nothing
                    // is 0.
                    "sum" if folds.a_row => {
                        Aggregate::new(&name, Agg::Sum(of)).with("empty", int(0))
                    }
                    // What a sum of nothing is, is open. The `empty` of an
                    // aggregate holds a plain value only, so the sum says that
                    // it read none, and a term after it puts the open value
                    // there. A sum that does not fit stays missing.
                    "sum" => {
                        let sum = self.name("sum");
                        let of_nothing = self.of_nothing(&sum, call.at);
                        folds.after.push((name.clone(), of_nothing));
                        folds.scratch.push(sum.clone());
                        folds.nothings.push(sum.clone());
                        Aggregate::new(&sum, Agg::Sum(of)).with("empty", NOTHING)
                    }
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
            // Also `99.9`, whose column is `_99.9`.
            let number: f64 = percent.parse().ok().filter(|p| (0.0..=100.0).contains(p))?;
            let number = match percent.parse::<i64>() {
                Ok(whole) => int(whole),
                Err(_) => Json {
                    at: 0,
                    kind: Kind::Real(number.to_bits()),
                },
            };
            let column = format!("{name}_{percent}");
            let of = self.number_of(call, from.cols)?;
            let method = Choice::open(
                &self.profile.unknown("percentile_method"),
                Method::Nearest,
                Method::Linear,
            );
            let aggregate =
                Aggregate::new(&column, Agg::Percentile(of, number, method)).estimate(None);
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
            let of = self.key(&field, from.cols, call.at);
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
        // Two keys, or two aggregates, of one name: what the search does with
        // them is not known here.
        let twice = |names: Vec<&String>| {
            let mut seen = std::collections::HashSet::new();
            !names.into_iter().all(|name| seen.insert(name))
        };
        if twice(keys.iter().collect()) || twice(folds.columns.iter().map(|c| &c.0).collect()) {
            return self.opaque(flow, at, "groupBy", crate::form::Why::Unsupported);
        }
        let pairs: Vec<(String, Term)> = keys
            .iter()
            .map(|name| {
                // The start of a span is a time until its rows are made.
                let mut value = if folds.spans.is_some() && name == "_bucket" {
                    self.read(name, &flow.cols, at).0
                } else {
                    self.key(name, &flow.cols, at)
                };
                if folds.named_by_default.contains(name) {
                    let other = Term::any(&self.profile.unknown("parameter_value"));
                    let other = self.at(other, at);
                    let unknown = self.profile.unknown("parameter_default");
                    value = self.at(Term::open(&unknown, value, other), at);
                }
                (name.clone(), value)
            })
            .collect();
        let numbers: Vec<bool> = keys
            .iter()
            .map(|name| self.read(name, &flow.cols, at).1)
            .collect();
        let empty = if folds.a_row {
            OnEmpty::Row.into()
        } else if folds.counts {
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
        if let Some(spans) = &folds.spans {
            self.spanned(flow, at, spans, &keys, &folds.always, &folds.nothings);
        }
        let after = folds.after;
        if !after.is_empty() {
            self.node(flow, at, |plan| plan.map(after));
        }
        let scratch = folds.scratch;
        if !scratch.is_empty() {
            self.node(flow, at, |plan| plan.without(scratch));
        }
        self.closes(&flow.cols);
        flow.cols = Columns {
            changed: true,
            no_time: true,
            event: Event::Lost,
            ..Columns::default()
        };
        let spans = folds.spans.is_some();
        for (name, number) in keys.iter().zip(numbers) {
            flow.cols.set(name, number || (spans && name == "_bucket"));
        }
        for (name, number) in &folds.columns {
            flow.cols.set(name, *number);
        }
        flow.cols.lists.extend(folds.lists);
        if spans {
            // The spans come in the order of time.
            flow.cols.sorted = vec![super::transform::SortKey {
                column: "_bucket".to_owned(),
                descending: false,
                number: true,
            }];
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
        let rest = self.top_label(call, folded.is_some(), TOP);
        let (Some(keys), Some(limit), Some(rest), true) = (
            keys.filter(|k| !k.is_empty()),
            limit,
            rest,
            // `error` only says when a warning is given.
            call.only(&["field", "limit", "sum", "max", "error", "as", "rest"]),
        ) else {
            return self.box_call(call, flow, at);
        };
        let written = match call.get("as") {
            Some(name) => match name.literal(self.query) {
                Some(name) => Some(name),
                None => return self.box_call(call, flow, at),
            },
            None => None,
        };
        let named = |default: &str| written.clone().unwrap_or_else(|| default.to_owned());
        let (column, aggregate) = match folded {
            None => {
                let column = named("_count");
                let count = Aggregate::new(&column, Agg::Rows);
                (column, count)
            }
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
                let column = named(column);
                let aggregate = Aggregate::new(&column, agg);
                (column, aggregate)
            }
        };
        let aggregate = self.at(aggregate.estimate(None), at);
        let mut folds = Folds::default();
        folds.aggs.push(aggregate);
        folds.column(&column, true);
        folds.counts = true;
        let pairs: Vec<(String, Term)> = keys
            .iter()
            .map(|name| (name.clone(), self.key(name, &flow.cols, at)))
            .collect();
        let aggs = folds.aggs;
        self.node(flow, at, |plan| {
            plan.group(Keys::by(pairs, MissingKey::Drop), aggs, OnEmpty::None)
        });
        if let Some((label, most)) = &rest {
            self.top_rest(flow, at, &keys, (&column, *most), label);
            self.s.bound(
                "values of top()",
                limit,
                "top() gives this many values, and one row for the rest of them.",
            );
        } else {
            let greatest = self.at(Term::field(&column, None), at);
            let order = Order(vec![(greatest, Dir::Desc.into(), Place::Last.into())]);
            self.node(flow, at, |plan| plan.keep(limit, Keys::None, order));
        }
        self.closes(&flow.cols);
        flow.cols = Columns {
            changed: true,
            no_time: true,
            event: Event::Lost,
            sorted: vec![super::transform::SortKey {
                column: column.clone(),
                descending: true,
                number: true,
            }],
            ..Columns::default()
        };
        // No page says where the row of the rest stands.
        if rest.is_some() {
            flow.cols.sorted.clear();
        }
        for name in &keys {
            flow.cols.set(name, false);
        }
        flow.cols.set(&column, true);
        flow.aggregated = true;
    }
}
