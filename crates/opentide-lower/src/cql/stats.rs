//! Aggregate functions: `groupBy()`, `stats()`, `top()`, `bucket()` and the
//! functions that fold rows.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Assignment, Call, Given, Kind, Pipeline, Stage, Step};

use crate::form::{
    Agg, Aggregate, Choice, Constant, From, Keys, Limit, Op, Order, Plan, Predicate, Term, int,
};
use crate::words::{
    Clash, Dir, JoinKind, Method, MissingKey, OfOne, OnEmpty, Over, PastGroups, Place,
};

use crate::esql::value::stored;

use super::names::Names;
use super::transform::By;
use super::{Columns, DEPTH, Event, Flow, Lowerer};

/// A whole number as a page writes it: decimal digits and nothing else, in a `u32`.
pub(super) fn whole(written: &str) -> Option<u32> {
    if written.is_empty() || !written.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    written.parse().ok()
}

/// Whether the arguments of a `top()` are those the page has: `sum` and `max` are two ways
/// to weigh a group, not both, and the page names the column of `max` nowhere, so it is
/// asked for with `as`; `error` is from 0 to 100.
fn top_asked(call: &Call) -> bool {
    let error = |error: &Arg| {
        error
            .literal()
            .and_then(|n| whole(&n))
            .is_some_and(|n| n <= 100)
    };
    call.only(&["field", "limit", "sum", "max", "error", "as", "rest"])
        && (call.get("sum").is_none() || call.get("max").is_none())
        && (call.get("max").is_none() || call.get("as").is_some())
        && call.get("error").is_none_or(error)
}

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

/// The call an element is, where it gives several rows.
fn several_rows(of: &Arg) -> Option<&Call> {
    match of.expr().map(|e| &e.is) {
        Some(Kind::Call(call)) => SEVERAL.contains(&call.name.as_str()).then_some(call),
        _ => None,
    }
}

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
    then: Vec<Step>,
    /// The span of the stage the next aggregate stands for.
    stage: Option<ByteSpan>,
    /// The keys that a parameter names, by its default.
    named_by_default: Vec<String>,
    /// Whether no rows still give one.
    a_row: bool,
    /// How many functions are in it, as the page counts them.
    functions: usize,
    /// The columns of counts and sums, which hold a number where there is no event: what a
    /// function of no event gives no row for, has no such column.
    noughts: Vec<String>,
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
    pub(super) fn shorthand_stats(&mut self, functions: &[Arg], flow: &mut Flow, at: ByteSpan) {
        if self.product(functions, flow, at) {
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
        let mut makers = functions.iter().filter_map(several_rows);
        let (Some(maker), None) = (makers.next(), makers.next()) else {
            return false;
        };
        if functions.len() == 1 {
            self.run(maker, flow, at);
            return true;
        }
        let mut folds = Folds::default();
        for of in functions {
            if several_rows(of).is_some() {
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
        // The function of several rows is one of the list's too, so the others are not one
        // function alone: of no event they make a row beside its none (functions-stats).
        folds.functions += 1;
        let name = self.name("events");
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        let input = self.s.plan(&name, input, true);
        let mut one = Flow::new(self.at(input.again(), at));
        one.cols = flow.cols.clone();
        self.grouped(&mut one, at, Vec::new(), None, folds);
        flow.plan = self.at(input, at);
        self.run(maker, flow, maker.at);
        let several = std::mem::replace(&mut flow.plan, Plan::named(""));
        flow.plan = one.plan;
        // Two that give one column must give one value, or the search fails.
        self.node(flow, at, |plan| {
            let keys = Keys::by(Vec::new(), MissingKey::Same);
            Plan::join(JoinKind::Left, plan, several, keys).clash(Clash::Right)
        });
        for name in one.cols.made.list() {
            flow.cols.set(name, one.cols.numbers.contains(name));
        }
        for name in one.cols.lists.list() {
            flow.cols.set_list(name);
        }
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

    /// The row that several functions make of no event. A count or a sum of no event may
    /// give no row (`empty_aggregate`, which no page states), and the row then has no column
    /// of it: "If any of the subaggregators outputs zero rows, it is taken as it is
    /// outputting a single empty row" (functions-stats). Gives the values that say so, over
    /// a count of the rows that it adds to the aggregates.
    // unproved(pending #5245): the lists of functions are not proved yet
    fn without_noughts(
        &mut self,
        keyed: bool,
        folds: &mut Folds,
        at: ByteSpan,
    ) -> Vec<(String, Term)> {
        // A group of a key has events, and a row that a page always gives keeps its columns.
        if keyed || folds.a_row || folds.functions < 2 || folds.noughts.is_empty() {
            return Vec::new();
        }
        let seen = self.name("rows");
        let rows = self.at(Aggregate::new(&seen, Agg::Rows), at);
        folds.aggs.push(rows);
        let mut values = Vec::new();
        for name in &folds.noughts {
            let column = stored(name);
            let read = |of: &Self| of.at(Term::field(&column, None), at);
            let none = self.at(Term::field(&seen, None), at);
            let none = self.holds(none, Op::Eq(None), self.whole(0, at), at);
            let missing = self.at(Term::constant(Constant::Missing), at);
            let unknown = self.profile.unknown("empty_aggregate");
            let open = self.at(Term::open(&unknown, read(self), missing), at);
            let value = self.at(Term::choose(vec![(none, open)], Some(read(self))), at);
            values.push((column.clone(), value));
        }
        folds.scratch.push(seen);
        folds.always.retain(|one| !folds.noughts.contains(one));
        values
    }

    /// A node that sets these columns, where there is one to set.
    // unproved(pending #5245): the lists of functions are not proved yet
    fn set_columns(&mut self, flow: &mut Flow, at: ByteSpan, set: Vec<(String, Term)>) {
        if !set.is_empty() {
            self.node(flow, at, |plan| plan.map(set));
        }
    }

    /// How many groups a `groupBy()` keeps.
    pub(super) fn group_limit(&self, call: &Call) -> Option<Limit<u32>> {
        Some(match call.get("limit") {
            None => Limit::by(From::Default, GROUPS.0),
            Some(limit) => match limit.literal()?.as_str() {
                "max" => Limit::stated(GROUPS.1),
                // "at least 1, at most 1,000,000" (functions-groupby).
                n => Limit::stated(whole(n).filter(|n| (1..=GROUPS.1).contains(n))?),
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
        // "field" is required (functions-groupby); `[]` is given, and is no field.
        if !call.only(&["field", "function", "limit"])
            || call.get("field").is_none()
            || self.depth >= DEPTH
        {
            return None;
        }
        for field in call.all("field") {
            let name = match field.expr().map(|e| &e.is) {
                // A parameter names the field its default does, until the one
                // who runs the search says another.
                Some(Kind::Parameter(of)) => {
                    let name = of.default.clone().filter(|n| !n.contains('*'))?;
                    folds.named_by_default.push(name.clone());
                    name
                }
                _ => field.literal()?,
            };
            if name.is_empty() {
                return None;
            }
            // A field named twice groups as it does once.
            if !keys.contains(&name) {
                keys.push(name);
            }
        }
        let limit = self.group_limit(call)?;
        let from = Source { cols, only: None };
        let Some(function) = call.get("function") else {
            let count = self.at(Aggregate::new("_count", Agg::Rows), call.at);
            folds.counted("_count", count);
            return Some(limit);
        };
        if let Some(Kind::Call(inner)) = function.expr().map(|e| &e.is)
            && inner.name == "groupBy"
        {
            self.depth += 1;
            let inner = self.grouping(inner, cols, keys, folds);
            self.depth -= 1;
            return inner.map(|_| limit);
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
        if of.literal().is_some_and(|name| name == "count") {
            return self.fold(&Call::bare("count", of.at), from, folds);
        }
        match of.expr().map(|e| &e.is) {
            Some(Kind::Array(_)) => of
                .elements()
                .iter()
                .try_for_each(|e| self.items(e, from, folds, false)),
            Some(Kind::Paren(inner)) => self.items(inner, from, folds, alone),
            Some(Kind::Call(call)) => self.fold(call, from, folds),
            Some(Kind::Subquery(sub)) => self.subquery(sub.as_ref()?, from, folds, alone),
            _ => match &of.is {
                Given::Assign(assignment) => {
                    let call = self.assigned(assignment)?;
                    self.fold(&call, from, folds)
                }
                _ => None,
            },
        }
    }

    /// `name := f()` as the call with `as=name`.
    fn assigned(&self, assignment: &Assignment) -> Option<Call> {
        let Kind::Call(call) = &assignment.value.is else {
            return None;
        };
        let mut call = call.clone();
        if call.get("as").is_some() || !call.function()?.parameters.iter().any(|p| p.name == "as") {
            return None;
        }
        let name = (*assignment.field).clone();
        call.args.push(("as".to_owned(), name));
        Some(call)
    }

    /// `{ filters | aggregate | ... }`.
    fn subquery(
        &mut self,
        pipeline: &Pipeline,
        from: &Source<'_>,
        folds: &mut Folds,
        alone: bool,
    ) -> Option<()> {
        let mut conditions = Vec::new();
        let mut steps = pipeline.steps.iter();
        let first = loop {
            let step = steps.next()?;
            match &step.is {
                Stage::Filter(filter) => {
                    let cond = self.condition(filter, from.cols);
                    if !cond.extracts.is_empty() {
                        return None;
                    }
                    conditions.push(cond.test);
                }
                _ => break step,
            }
        };
        if let Some(only) = from.only {
            conditions.push(only.again());
        }
        let only = match conditions.len() {
            0 => None,
            1 => conditions.pop(),
            _ => Some(self.at(Predicate::all(conditions), pipeline.at)),
        };
        let inner = Source {
            cols: from.cols,
            only: only.as_ref(),
        };
        folds.stage = Some(first.at);
        match &first.is {
            Stage::Call(call) => {
                self.fold(call, &inner, folds)?;
            }
            Stage::Stats(elements) => {
                for element in elements {
                    self.items(element, &inner, folds, false)?;
                }
            }
            Stage::Assign(assignment) => {
                let call = self.assigned(assignment)?;
                self.fold(&call, &inner, folds)?;
            }
            _ => return None,
        }
        folds.stage = None;
        let rest: Vec<Step> = steps.cloned().collect();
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
        // `stats()` is the functions it is given.
        if call.name != "stats" {
            folds.functions += 1;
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
        let name = call.output()?;
        let distinct = call.flag("distinct", false)?;
        let aggregate = match call.get("field") {
            None if !distinct => Aggregate::new(&stored(&name), Agg::Rows),
            None => return None,
            Some(field) => {
                let field = field.literal()?;
                if distinct {
                    let of = self.key(&field, from.cols, call.at);
                    // An estimate, within a small relative error.
                    Aggregate::new(&stored(&name), Agg::Distinct(of))
                        .estimate(Some(("typical", int(2))))
                } else {
                    let of = self.read(&field, from.cols, call.at).0;
                    Aggregate::new(&stored(&name), Agg::Count(of))
                }
            }
        };
        self.push(folds, aggregate, from.only, call.at);
        folds.column(&name, true);
        folds.noughts.push(name.clone());
        folds.always.push(name);
        folds.counts = true;
        Some(())
    }

    /// The column named by `field`, as a number, and whether the query computed it: such a
    /// one may be a whole number.
    fn number_of(&mut self, call: &Call, cols: &Columns) -> Option<(Term, bool)> {
        let field = call.literal("field").filter(|field| !field.is_empty())?;
        let (read, numeric) = self.read(&field, cols, call.at);
        let number = if numeric {
            read
        } else {
            self.real_of(&read, call.at)
        };
        Some((number, numeric))
    }

    /// The number that a field holds, as a double. A field that an event sends as `true` or
    /// `false` holds that text ("values are basically strings", syntax-expressions), which
    /// is no number.
    pub(super) fn real_of(&self, read: &Term, at: ByteSpan) -> Term {
        let kind = self.at(Term::call("type_of", vec![read.again()]), at);
        let boolean = self.holds(kind, Op::Eq(None), self.at(Term::text("bool"), at), at);
        let none = self.at(Term::constant(Constant::Missing), at);
        let double = Term::call("cast", vec![read.again()]).with("to", "real");
        let double = self.at(double, at);
        self.at(Term::choose(vec![(boolean, none)], Some(double)), at)
    }

    /// The column `sum`, or `wide` where that is missing, or what a sum of nothing is
    /// where it says that it read none.
    fn of_nothing(&self, sum: &str, wide: Option<&str>, at: ByteSpan) -> Term {
        let read = |of: &Self| of.at(Term::field(sum, None), at);
        let none = self.at(Term::text(NOTHING), at);
        let none = self.holds(read(self), Op::Eq(None), none, at);
        let zero = self.whole(0, at);
        let missing = self.at(Term::constant(Constant::Missing), at);
        let open = Term::open(&self.profile.unknown("sum_empty"), zero, missing);
        let open = self.at(open, at);
        let total = self.or_wide(sum, wide, at);
        self.at(Term::choose(vec![(none, open)], Some(total)), at)
    }

    /// The column `sum`, or the column `wide` where that is missing.
    fn or_wide(&self, sum: &str, wide: Option<&str>, at: ByteSpan) -> Term {
        let read = |name: &str| self.at(Term::field(name, None), at);
        match wide {
            Some(wide) => self.at(Term::call("coalesce", vec![read(sum), read(wide)]), at),
            None => read(sum),
        }
    }

    /// The sum of numbers that the query computed. Whole numbers are added as such, which
    /// keeps every digit, and a sum of them past 64 bits is missing. So they are added as
    /// reals too, as an event's own fields are, for that case: "Calculates the sum for a
    /// field" (functions-sum) names no limit. Gives the column of that other sum.
    fn wide_sum(
        &mut self,
        of: &Term,
        only: Option<&Predicate>,
        folds: &mut Folds,
        at: ByteSpan,
    ) -> String {
        let wide = self.name("sum");
        let real = Term::call("cast", vec![of.again()]).with("to", "real");
        let real = self.at(real, at);
        let stage = folds.stage;
        self.push(folds, Aggregate::new(&wide, Agg::Sum(real)), only, at);
        folds.stage = stage;
        folds.scratch.push(wide.clone());
        wide
    }

    fn numbers(&mut self, call: &Call, from: &Source<'_>, folds: &mut Folds) -> Option<()> {
        if !call.only(&["field", "as"]) {
            return None;
        }
        let name = call.output()?;
        let (of, computed) = self.number_of(call, from.cols)?;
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
                folds.after.push((stored(&name), width));
                folds.scratch.extend([low, high]);
            }
            kind => {
                let wide = (kind == "sum" && computed)
                    .then(|| self.wide_sum(&of, from.only, folds, call.at));
                let wide = wide.as_deref();
                let aggregate = match kind {
                    // In an aggregation of `correlate()` a sum of nothing
                    // is 0.
                    "sum" if folds.a_row => {
                        let sum = wide.map_or_else(|| stored(&name), |_| self.name("sum"));
                        if wide.is_some() {
                            let total = self.or_wide(&sum, wide, call.at);
                            folds.after.push((stored(&name), total));
                            folds.scratch.push(sum.clone());
                        }
                        Aggregate::new(&sum, Agg::Sum(of)).with("empty", int(0))
                    }
                    // What a sum of nothing is, is open. The `empty` of an
                    // aggregate holds a plain value only, so the sum says that
                    // it read none, and a term after it puts the open value
                    // there.
                    "sum" => {
                        let sum = self.name("sum");
                        let of_nothing = self.of_nothing(&sum, wide, call.at);
                        folds.after.push((stored(&name), of_nothing));
                        folds.scratch.push(sum.clone());
                        folds.nothings.push(sum.clone());
                        Aggregate::new(&sum, Agg::Sum(of)).with("empty", NOTHING)
                    }
                    "avg" => Aggregate::new(&stored(&name), Agg::Avg(of)),
                    "min" => Aggregate::new(&stored(&name), Agg::Min(of)),
                    "max" => Aggregate::new(&stored(&name), Agg::Max(of)),
                    _ => Aggregate::new(&stored(&name), Agg::Stdev(of, Over::Sample, OfOne::Zero))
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
        if call.name == "sum" {
            folds.noughts.push(name.clone());
        }
        folds.counts |= !matches!(call.name.as_str(), "min" | "max" | "range");
        Some(())
    }

    fn percentile(&mut self, call: &Call, from: &Source<'_>, folds: &mut Folds) -> Option<()> {
        // An accuracy that is given is not read: no page says what the engine does with it.
        if !call.only(&["field", "percentiles", "as"]) {
            return None;
        }
        // The fields are `_50`, or `name_50` with `as=name`.
        let name = match call.get("as") {
            Some(name) => name.literal()?,
            None => String::new(),
        };
        let mut wanted: Vec<String> = call
            .all("percentiles")
            .iter()
            .map(|p| p.literal())
            .collect::<Option<_>>()?;
        if wanted.is_empty() {
            wanted = ["50", "75", "99"].map(str::to_owned).to_vec();
        }
        for percent in wanted.iter().take(64) {
            // A whole number up to a hundred: one with a fraction has no reading.
            let number = int(whole(percent).filter(|p| *p <= 100)?.into());
            let column = format!("{name}_{percent}");
            let (of, _) = self.number_of(call, from.cols)?;
            let method = Choice::open(
                &self.profile.unknown("percentile_method"),
                Method::Nearest,
                Method::Linear,
            );
            let aggregate = Aggregate::new(&stored(&column), Agg::Percentile(of, number, method))
                .estimate(None);
            self.push(folds, aggregate, from.only, call.at);
            folds.column(&column, true);
        }
        folds.counts = true;
        Some(())
    }

    /// `collect()`: the different values, in one text.
    fn collect(&mut self, call: &Call, from: &Source<'_>, folds: &mut Folds) -> Option<()> {
        if !call.only(&["fields", "limit", "separator", "multival"])
            || !call.flag("multival", true)?
        {
            return None;
        }
        let separator = match call.get("separator") {
            Some(separator) => separator.literal()?,
            None => "\n".to_owned(),
        };
        let fields = call.all("fields");
        if fields.is_empty() {
            return None;
        }
        for field in fields {
            let field = field.literal().filter(|field| !field.is_empty())?;
            let limit = match call.get("limit") {
                None => Limit::by(From::Default, COLLECTED),
                // "at least 1" (functions-collect).
                Some(limit) => Limit::stated(whole(&limit.literal()?).filter(|n| *n >= 1)?),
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
            folds.after.push((stored(&field), joined));
            folds.scratch.push(values);
            folds.column(&field, false);
        }
        folds.counts = true;
        Some(())
    }

    /// The events' own order, oldest first, or by the `@timestamp` that an
    /// earlier stage of the query set.
    fn by_time(&self, cols: &Columns, at: ByteSpan) -> Order {
        let time = if cols.made.contains("@timestamp") {
            let (read, numeric) = self.read("@timestamp", cols, at);
            if numeric {
                read
            } else {
                self.real_of(&read, at)
            }
        } else {
            self.at(Term::field("$time", None), at)
        };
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
            let field = field.literal().filter(|field| !field.is_empty())?;
            let (of, numeric) = self.read(&field, from.cols, call.at);
            let order = self.by_time(from.cols, call.at);
            let aggregate = Aggregate::new(&stored(&field), Agg::Last(of, order.into()));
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
        let by = call.literal("field").filter(|by| !by.is_empty())?;
        let timestamp = by == "@timestamp" && !from.cols.made.contains(&by) && !from.cols.no_time;
        let include = call.all("include");
        if include.is_empty() {
            return None;
        }
        for field in include {
            let field = field.literal().filter(|field| !field.is_empty())?;
            let key = |of: &Self| {
                if timestamp {
                    of.at(Term::field("$time", None), call.at)
                } else {
                    let (read, numeric) = of.read(&by, from.cols, call.at);
                    if numeric {
                        read
                    } else {
                        of.real_of(&read, call.at)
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
            let aggregate = Aggregate::new(&stored(&field), Agg::Last(of, order.into()))
                .with("skip_missing", false);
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
        mut folds: Folds,
    ) {
        // Two keys, or two aggregates, of one name: what the search does with
        // them is not known here.
        let twice = |names: Vec<&String>| {
            let mut seen = std::collections::HashSet::new();
            !names.into_iter().all(|name| seen.insert(name))
        };
        if twice(keys.iter().collect())
            || twice(folds.columns.iter().map(|c| &c.0).collect())
            || twice(folds.lists.iter().collect())
            // A number or an array under the name of a key would take the key's place:
            // `groupBy(_count)` asks for two columns named `_count`, and no page says what
            // the engine then gives.
            || folds.columns.iter().any(|(name, number)| *number && keys.contains(name))
            || folds.lists.iter().any(|name| keys.contains(name))
        {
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
                (stored(name), value)
            })
            .collect();
        let numbers: Vec<bool> = keys
            .iter()
            .map(|name| self.read(name, &flow.cols, at).1)
            .collect();
        // "If any of the subaggregators outputs zero rows, it is taken as it is outputting a
        // single empty row" (functions-stats): of two functions at least, one row of no
        // event too, whatever each of them gives alone. So is the product of no function.
        let empty = if folds.a_row || folds.functions >= 2 || folds.aggs.is_empty() {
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
        let dropped = self.without_noughts(grouped, &mut folds, at);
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
        self.set_columns(flow, at, folds.after);
        self.set_columns(flow, at, dropped);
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
        for name in &folds.lists {
            flow.cols.set_list(name);
        }
        flow.cols.present = Names::of_all(&folds.always);
        let ahead = self.ahead;
        let written = self.as_written();
        self.ahead |= folds
            .then
            .iter()
            .any(|s| written.reads_order(self.query, s));
        if spans {
            // The spans come in the order of time.
            let by = By {
                field: "_bucket".to_owned(),
                descending: false,
                number: true,
            };
            self.order_by(flow, at, vec![by], false);
        }
        flow.aggregated = true;
        self.stages(&folds.then, flow);
        self.ahead = ahead;
    }

    /// `top()`: the values that occur most.
    pub(super) fn top(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let keys: Option<Vec<String>> = call.all("field").iter().map(|a| a.literal()).collect();
        // "at least 1" (functions-top).
        let limit = match call.get("limit") {
            None => Some(Limit::by(From::Default, TOP)),
            Some(limit) => limit
                .literal()
                .and_then(|n| whole(&n))
                .filter(|n| *n >= 1)
                .map(Limit::stated),
        };
        let folded = call
            .get("sum")
            .map(|a| ("_sum", a))
            .or_else(|| call.get("max").map(|a| ("_max", a)));
        let rest = self.top_label(call, folded.is_some(), TOP);
        let (Some(keys), Some(limit), Some(rest), true) = (
            keys.filter(|k| !k.is_empty() && k.iter().all(|name| !name.is_empty())),
            limit,
            rest,
            // `error` only says when a warning is given.
            top_asked(call),
        ) else {
            return self.box_call(call, flow, at);
        };
        let written = match call.get("as") {
            Some(name) => match name.literal() {
                Some(name) => Some(name),
                None => return self.box_call(call, flow, at),
            },
            None => None,
        };
        let named = |default: &str| written.clone().unwrap_or_else(|| default.to_owned());
        let (column, aggregate) = match folded {
            None => {
                let column = named("_count");
                let count = Aggregate::new(&stored(&column), Agg::Rows);
                (column, count)
            }
            Some((column, field)) => {
                let Some(field) = field.literal().filter(|field| !field.is_empty()) else {
                    return self.box_call(call, flow, at);
                };
                let (read, _) = self.read(&field, &flow.cols, at);
                let number = self.real_of(&read, at);
                let agg = if column == "_sum" {
                    Agg::Sum(number)
                } else {
                    Agg::Max(number)
                };
                let column = named(column);
                let aggregate = Aggregate::new(&stored(&column), agg);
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
            .map(|name| (stored(name), self.key(name, &flow.cols, at)))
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
            let greatest = self.at(Term::field(&stored(&column), None), at);
            let order = Order(vec![(greatest, Dir::Desc.into(), Place::Last.into())]);
            self.node(flow, at, |plan| plan.keep(limit, Keys::None, order));
        }
        self.closes(&flow.cols);
        flow.cols = Columns {
            changed: true,
            no_time: true,
            event: Event::Lost,
            ..Columns::default()
        };
        for name in &keys {
            flow.cols.set(name, false);
        }
        flow.cols.set(&column, true);
        if folded.is_none() {
            flow.cols.present.insert(column.clone());
        }
        // No page says where the row of the rest stands.
        if rest.is_none() {
            let by = By {
                field: column,
                descending: true,
                number: true,
            };
            self.order_by(flow, at, vec![by], false);
        }
        flow.aggregated = true;
    }
}
