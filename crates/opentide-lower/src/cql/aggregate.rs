//! `percentage()`, the set functions of arrays over rows, and
//! `appendAggregation()`.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_cql::ast;

use crate::form::{Agg, Aggregate, Frame, Keys, Op, Order, Plan, Predicate, Term};
use crate::words::{DropKeep, Maps, MissingKey, OnEmpty, Truth};

use super::args::{Arg, Call};
use super::array::flat;
use super::stats::{Folds, Source};
use super::{DEPTH, Event, Flow, Lowerer};

/// The column that holds one element of an array, and then the values.
const EACH: &str = "$element";

impl Lowerer<'_> {
    /// The name of an array, written with or without its `[]`.
    fn prefix(&self, written: &str) -> Option<String> {
        flat(written).or_else(|| flat(&format!("{written}[]")))
    }

    /// The array `array:union()` and `array:intersection()` read, and the one
    /// they make.
    fn set_of(&self, call: &Call) -> Option<(String, String)> {
        if !call.only(&["array", "as"]) {
            return None;
        }
        let of = self.prefix(&call.literal(self.query, "array")?)?;
        let out = self.prefix(&call.output(self.query)?)?;
        Some((of, out))
    }

    /// An aggregate that gives an array.
    pub(super) fn list_column(&mut self, folds: &mut Folds, aggregate: Aggregate, name: &str) {
        folds.aggs.push(aggregate);
        folds.columns.push((name.to_owned(), false));
        folds.lists.push(name.to_owned());
        folds.counts = true;
    }

    /// `percentage()`: how many of so many events pass the condition.
    pub(super) fn percentage(
        &mut self,
        call: &Call,
        from: &Source<'_>,
        folds: &mut Folds,
    ) -> Option<()> {
        if !call.only(&["condition", "as"]) {
            return None;
        }
        let name = call.output(self.query)?;
        let condition = call.get("condition")?.clone();
        let condition = self.passes(&condition, from.cols)?;
        let (total, hit) = (self.name("total"), self.name("hit"));
        let at = call.at;
        let all = Aggregate::new(&total, Agg::Rows);
        self.push(folds, all, from.only, at);
        let met = match from.only {
            Some(only) => self.at(Predicate::all(vec![only.again(), condition]), at),
            None => condition,
        };
        let passed = Aggregate::new(&hit, Agg::Rows);
        self.push(folds, passed, Some(&met), at);
        let read = |of: &Self, column: &str| of.at(Term::field(column, None), at);
        let zero = self.whole(0, at);
        let none = self.holds(read(self, &total), Op::Eq(None), zero, at);
        let unknown = Term::any(&self.profile.unknown("percentage_of_none"));
        let unknown = self.at(unknown, at);
        let part = Term::call("divide", vec![read(self, &hit), read(self, &total)]);
        let part = self.at(part.with("result", "real"), at);
        let hundred = self.whole(100, at);
        let percent = self.two("multiply", part, hundred, at);
        let value = Term::choose(vec![(none, unknown)], Some(percent));
        folds.after.push((name.clone(), self.at(value, at)));
        folds.scratch.extend([total, hit]);
        folds.columns.push((name, true));
        folds.counts = true;
        Some(())
    }

    /// The elements of a list as texts: 5 and "5" are one value.
    fn texts_of(&self, list: Term, at: ByteSpan) -> Term {
        let element = self.at(Term::element("value"), at);
        let text = self.text_of(element, at);
        let texts = Term::call("list_map", vec![list])
            .with("as", "value")
            .with("do", text);
        self.at(texts, at)
    }

    /// `array:union()`: the values of the array over all the rows.
    pub(super) fn array_union(
        &mut self,
        call: &Call,
        from: &Source<'_>,
        folds: &mut Folds,
    ) -> Option<()> {
        let (of, out) = self.set_of(call)?;
        let at = call.at;
        let of = self.elements(&of, from.cols, (0, None), at);
        let of = self.texts_of(of, at);
        let aggregate = Aggregate::new(&out, Agg::Set(of))
            .with("elements", "each")
            .with("empty", "missing");
        let aggregate = match from.only {
            Some(only) => aggregate.only(only.again()),
            None => aggregate,
        };
        let aggregate = self.at(aggregate, at);
        self.list_column(folds, aggregate, &out);
        Some(())
    }

    /// `array:intersection()`: the values that every row with a value has.
    pub(super) fn array_intersection(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let Some((of, out)) = self.set_of(call) else {
            return self.box_call(call, flow, at);
        };
        let list = self.elements(&of, &flow.cols, (0, None), at);
        let list = self.texts_of(list, at);
        let list = self.at(Term::call("list_distinct", vec![list]), at);
        self.node(flow, at, |plan| plan.map(vec![(EACH.to_owned(), list)]));
        let each = |of: &Self| of.at(Term::field(EACH, None), at);
        let size = self.at(Term::call("size", vec![each(self)]), at);
        let zero = self.whole(0, at);
        let some = self.holds(size, Op::Gt, zero, at);
        // An event without the array has no value in common with the others,
        // or is not one of them.
        let all = self.at(Predicate::literal(Truth::True), at);
        let some = Predicate::open(&self.profile.unknown("intersection_missing"), some, all);
        let some = self.at(some, at);
        self.node(flow, at, |plan| plan.filter(some));
        let rows = self.name("rows");
        let counted = self.at(Aggregate::new(&rows, Agg::Rows), at);
        self.node(flow, at, |plan| {
            plan.window(Keys::None, Order::default(), Frame::All, vec![counted])
        });
        let pair = vec![(EACH.to_owned(), EACH.to_owned())];
        self.node(flow, at, |plan| {
            plan.expand(pair, DropKeep::Drop, DropKeep::Drop, Maps::One)
        });
        // An element is once in a row's list, so its count is of rows.
        let has = self.name("has");
        let holding = self.at(Aggregate::new(&has, Agg::Rows), at);
        let total = self.at(Term::field(&rows, None), at);
        let total = self.at(Aggregate::new(&rows, Agg::Max(total)), at);
        let by = vec![(EACH.to_owned(), each(self))];
        self.node(flow, at, |plan| {
            let keys = Keys::by(by, MissingKey::Same);
            plan.group(keys, vec![holding, total], OnEmpty::None)
        });
        let has = self.at(Term::field(&has, None), at);
        let rows = self.at(Term::field(&rows, None), at);
        let every = self.at(
            Predicate::test(has, Op::Eq(None), vec![rows], Truth::False),
            at,
        );
        self.node(flow, at, |plan| plan.filter(every));
        let mut folds = Folds::default();
        let values = Aggregate::new(&out, Agg::Set(each(self))).with("empty", "missing");
        let values = self.at(values, at);
        self.list_column(&mut folds, values, &out);
        self.grouped(flow, at, Vec::new(), None, folds);
    }

    /// `appendAggregation()`: the rows, and after them those its function
    /// makes of them.
    pub(super) fn append_aggregation(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        // After a union these are no longer the events' own.
        let own = ["@id", "@ingesttimestamp"];
        let (Some(function), true, false, true) = (
            call.get("function").cloned(),
            call.only(&["function"]),
            !flow.cols.changed && own.iter().any(|name| self.query.contains(name)),
            self.depth < DEPTH,
        ) else {
            return self.box_call(call, flow, at);
        };
        let name = self.name("input");
        let plan = std::mem::replace(&mut flow.plan, Plan::named(""));
        let input = self.s.plan(&name, plan, true);
        flow.plan = self.at(input.again(), at);
        let mut inner = Flow::new(self.at(input, at));
        inner.cols = flow.cols.clone();
        self.depth += 1;
        let done = self.aggregation(&function, &mut inner);
        self.depth -= 1;
        // A column that one side reads in a way of its own cannot be both.
        let new = |name: &&String| !flow.cols.made.contains(*name);
        let alike = !inner
            .cols
            .made
            .iter()
            .filter(new)
            .any(|n| n.starts_with('@'))
            && inner.cols.lists.is_subset(&flow.cols.lists)
            && !flow
                .cols
                .lists
                .iter()
                .any(|n| inner.cols.made.contains(n) && !inner.cols.lists.contains(n));
        if done.is_none() || !inner.aggregated || !alike {
            return self.box_call(call, flow, at);
        }
        let appended = inner.plan;
        self.node(flow, at, |plan| Plan::union(vec![plan, appended]));
        flow.cols.made.extend(inner.cols.made);
        flow.cols.numbers.retain(|n| inner.cols.numbers.contains(n));
        flow.cols.present.retain(|n| inner.cols.present.contains(n));
        flow.cols.sorted.clear();
        flow.cols.changed = true;
        flow.cols.event = Event::Lost;
        flow.aggregated = true;
    }

    /// The `function=` of `appendAggregation()` over the rows of a flow.
    fn aggregation(&mut self, function: &Arg, flow: &mut Flow) -> Option<()> {
        let at = function.at();
        match function.expr.as_ref()? {
            ast::Expr::Subquery(sub) => self.pipeline(&sub.pipeline()?, flow),
            ast::Expr::FunctionCall(call) => {
                let call = Call::read(self.query, call);
                self.run(&call, flow, call.at);
            }
            ast::Expr::Array(_) => {
                let mut folds = Folds::default();
                self.folded(function, &flow.cols, &mut folds)?;
                self.grouped(flow, at, Vec::new(), None, folds);
            }
            _ => return None,
        }
        Some(())
    }
}
