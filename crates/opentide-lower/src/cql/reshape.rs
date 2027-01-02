//! `array:eval()`, `array:sort()` and `array:reduceColumn()`, which make an
//! array of an array.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;
use opentide_cql::reading::{Call, Kind, Stage};

use crate::esql::value::stored;
use crate::form::{
    Agg, Aggregate, Frame, Keys, Op, Order, Plan, Predicate, Term, Value, Why, list, text,
};
use crate::words::{Dir, DropKeep, Maps, MissingKey, OnEmpty, Place};

use super::elements::{ELEMENTS, flat};
use super::names::listed;
use super::stats::Folds;
use super::{Columns, DEPTH, Event, Flow, Lowerer};

/// The column that says which element of its array a row holds.
const INDEX: &str = "$index";

/// The column the sorted elements are in.
const SORTED: &str = "$sorted";

/// The column that holds elements while they are written to an array.
const WRITTEN: &str = "$written";

/// What is written instead of the values, and where.
type Instead = Option<(Predicate, Term)>;
/// The first index that the array read has no element at.
const FIRST: &str = "$first";

/// Where [`Lowerer::write_fields`] puts its values.
#[derive(Clone, Copy)]
pub(super) enum Written {
    /// From the first element on.
    OverStart,
    /// From the first missing index on, this many values at most.
    AtGap(u32),
}

impl Lowerer<'_> {
    /// `array:eval()`: what the function writes for each element, those it
    /// writes nothing for left out.
    pub(super) fn eval_elements(
        &mut self,
        call: &Call,
        name: &str,
        out: &str,
        cols: &Columns,
    ) -> Option<Term> {
        if !call.only(&["array", "asArray", "function", "var"]) || self.depth >= DEPTH {
            return None;
        }
        let at = call.at;
        let var = match call.get("var") {
            Some(var) => var.literal()?,
            None => name.to_owned(),
        };
        let Kind::Subquery(sub) = &call.get("function")?.expr()?.is else {
            return None;
        };
        let element = self.name("element");
        let mut inner = cols.clone();
        inner.stands(var.clone(), element.clone());
        // Free text would search the element, or the event: it is not said.
        inner.event = Event::Lost;
        let (last, steps) = sub.as_ref()?.steps.split_last()?;
        let Stage::Assign(set) = &last.is else {
            return None;
        };
        if set.field.literal().unwrap_or_default() != out {
            return None;
        }
        // All in one test, so that many filters do not nest.
        let mut tests = Vec::new();
        for step in steps {
            let Stage::Filter(filter) = &step.is else {
                return None;
            };
            let cond = self.condition(filter, &inner);
            if !cond.extracts.is_empty() {
                return None;
            }
            tests.push(cond.test);
        }
        let mut values = self.all_elements(name, cols, at);
        if !tests.is_empty() {
            let test = match tests.len() {
                1 => tests.remove(0),
                _ => self.at(Predicate::all(tests), at),
            };
            let settled = self.at(Predicate::settle(test), at);
            let kept = Term::call("list_filter", vec![values])
                .with("as", element.as_str())
                .with("where", settled);
            values = self.at(kept, at);
        }
        self.depth += 1;
        let value = self.value(&set.value, &inner).0;
        self.depth -= 1;
        // As any `:=`, one without a value leaves the field as it was, which
        // under the name of the element is the element.
        let value = if var == out && value.as_constant().is_none() {
            let held = self.at(Term::element(&element), at);
            self.at(Term::call("coalesce", vec![value, held]), at)
        } else {
            value
        };
        let made = Term::call("list_map", vec![values])
            .with("as", element.as_str())
            .with("do", value);
        let made = self.at(made, last.at);
        let there = self.name("element");
        let held = self.at(Term::element(&there), at);
        let present = self.at(Predicate::present(held), at);
        let there_ones = Term::call("list_filter", vec![made])
            .with("as", there.as_str())
            .with("where", present);
        Some(there_ones)
    }

    /// `array:sort()`. The array it writes to keeps the elements past those it
    /// writes.
    pub(super) fn sort_array(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let Some((name, out, order, number)) = self.sorting(call) else {
            return self.box_call(call, flow, at);
        };
        let values = self.all_elements(&name, &flow.cols, at);
        let sorted = self.sorted(values, order, number, at);
        if !flow.cols.lists.contains(&name) && !flow.cols.lists.contains(&out) {
            let asked = self.boxed_term(call.at, "array:sort", Why::Unsupported, &flow.cols);
            let write = (asked, Written::OverStart);
            return self.write_fields(flow, (&name, &out), sorted, write, at);
        }
        if out == name {
            flow.cols.set_list(&out);
            self.node(flow, at, |plan| plan.map(vec![(listed(&out), sorted)]));
            return;
        }
        let lost = self.asked_where_lost(call, &out, flow, at);
        let counted = lost.is_some();
        self.write_over(flow, &out, sorted, (None, lost), at);
        if counted {
            self.drop_counts(flow, at);
        }
    }

    /// Writes values to the fields of an array, for an event's array that is fields
    /// and stays so: each element that no value lands on is left as it is. Where the
    /// array read has more elements than are read, the array as a whole is LogScale's:
    /// `asked`.
    pub(super) fn write_fields(
        &mut self,
        flow: &mut Flow,
        (name, out): (&str, &str),
        values: Term,
        (asked, written_how): (Term, Written),
        at: ByteSpan,
    ) {
        self.bounded();
        let past = ELEMENTS + 1;
        let starts: Vec<_> = (0..=ELEMENTS)
            .map(|k| {
                let value = self.read(&format!("{name}[{k}]"), &flow.cols, at).0;
                let there = self.at(Predicate::present(value), at);
                let missing = self.at(Predicate::not(there), at);
                (missing, self.whole(k.into(), at))
            })
            .collect();
        let first = Term::choose(starts, Some(self.whole(past.into(), at)));
        let first = self.at(first, at);
        self.node(flow, at, |plan| plan.map(vec![(FIRST.to_owned(), first)]));
        let first = self.at(Term::field(FIRST, None), at);
        let more = self.holds(first.again(), Op::Eq(None), self.whole(past.into(), at), at);
        let either = Term::choose(vec![(more, asked)], Some(values));
        let either = self.at(either, at);
        self.node(flow, at, |plan| {
            plan.map(vec![(WRITTEN.to_owned(), either)])
        });
        let written = self.at(Term::field(WRITTEN, None), at);
        let count = self.at(Term::call("size", vec![written.again()]), at);
        let reach = match written_how {
            Written::OverStart => ELEMENTS,
            Written::AtGap(values) => ELEMENTS.saturating_add(values),
        };
        let mut set = Vec::new();
        for k in 0..reach {
            let element = format!("{out}[{k}]");
            let old = self.read(&element, &flow.cols, at).0;
            let place = self.whole(k.into(), at);
            let item =
                |of: &Self, index: Term| of.at(Term::call("get", vec![written.again(), index]), at);
            let (from, under) = match written_how {
                Written::OverStart => {
                    let under = self.holds(place.again(), Op::Lt, count.again(), at);
                    (place.again(), under)
                }
                Written::AtGap(_) => {
                    let from = self.two("subtract", place.again(), first.again(), at);
                    let from = self.at(from, at);
                    let after = self.holds(from.again(), Op::Ge, self.whole(0, at), at);
                    let under = self.holds(from.again(), Op::Lt, count.again(), at);
                    (from, self.at(Predicate::all(vec![after, under]), at))
                }
            };
            let more = self.holds(first.again(), Op::Eq(None), self.whole(past.into(), at), at);
            let value = Term::choose(
                vec![(more, item(self, place)), (under, item(self, from))],
                Some(old),
            );
            let value = self.at(value, at);
            set.push((element, value));
        }
        for (element, _) in &set {
            flow.cols.set(element, false);
        }
        let set = set.into_iter().map(|(name, value)| (stored(&name), value));
        let set = set.collect();
        self.node(flow, at, |plan| plan.map(set));
        let scratch = vec![WRITTEN.to_owned(), FIRST.to_owned()];
        self.node(flow, at, |plan| plan.without(scratch));
    }

    /// Writes values to an array that may have elements: those past the
    /// written ones stay, or, where `gone` names an open value, may be gone.
    /// Where `instead` holds, what it gives is written and nothing else. With
    /// `gone`, what it gives for an array `out` that is fields and has more
    /// elements than are read is `stays`: those further on would be lost.
    pub(super) fn write_over(
        &mut self,
        flow: &mut Flow,
        out: &str,
        values: Term,
        (gone, instead): (Option<(&str, Instead)>, Instead),
        at: ByteSpan,
    ) {
        self.node(flow, at, |plan| {
            plan.map(vec![(WRITTEN.to_owned(), values)])
        });
        let written = self.at(Term::field(WRITTEN, None), at);
        let count = self.at(Term::call("size", vec![written.again()]), at);
        // What the array written to holds past them, up to its first gap.
        let old = if flow.cols.lists.contains(out) {
            self.all_elements(out, &flow.cols, at)
        } else {
            let mut held = Vec::new();
            for index in 0..ELEMENTS {
                let value = self.read(&format!("{out}[{index}]"), &flow.cols, at).0;
                let place = self.whole(index.into(), at);
                let under = self.holds(place, Op::Lt, count.again(), at);
                // Any value: the written elements are in its place.
                let none = self.at(Term::text(""), at);
                held.push(self.at(Term::choose(vec![(under, none)], Some(value)), at));
            }
            self.up_to_gap(held, at)
        };
        let most = self.whole(i64::from(i32::MAX), at);
        let rest = self.at(Term::call("slice", vec![old, count, most]), at);
        let merged = Term::call("list_concat", vec![written.again(), rest]);
        let mut merged = self.at(merged, at);
        if let Some((name, stays)) = gone {
            if let Some((longer, answer)) = stays {
                let either = Term::choose(vec![(longer, answer)], Some(merged));
                merged = self.at(either, at);
            }
            let either = Term::open(&self.profile.unknown(name), merged, written);
            merged = self.at(either, at);
        }
        if let Some((holds, answer)) = instead {
            let either = Term::choose(vec![(holds, answer)], Some(merged));
            merged = self.at(either, at);
        }
        flow.cols.set_list(out);
        let out = listed(out);
        self.node(flow, at, |plan| plan.map(vec![(out, merged)]));
        self.node(flow, at, |plan| plan.without(vec![WRITTEN.to_owned()]));
    }

    /// The arrays `array:sort()` reads and writes, its direction and whether it
    /// sorts numbers.
    fn sorting(&self, call: &Call) -> Option<(String, String, Dir, bool)> {
        if !call.only(&["array", "asArray", "order", "type"]) {
            return None;
        }
        let name = self.array(call, "array")?;
        let out = match call.get("asArray") {
            Some(_) => self.array(call, "asArray")?,
            None => name.clone(),
        };
        let written = |parameter: &str, default: &str| match call.get(parameter) {
            None => Some(default.to_owned()),
            Some(a) => a.literal(),
        };
        let order = match written("order", "asc")?.as_str() {
            "asc" | "ascending" => Dir::Asc,
            "desc" | "descending" => Dir::Desc,
            _ => return None,
        };
        let number = match written("type", "string")?.as_str() {
            "number" => true,
            "string" => false,
            _ => return None,
        };
        Some((name, out, order, number))
    }

    /// The elements of a list in order: texts without regard to case, or
    /// numbers, and after them what is no number as texts.
    fn sorted(&mut self, values: Term, order: Dir, number: bool, at: ByteSpan) -> Term {
        const EACH: &str = "$each";
        let each = |of: &Self| of.at(Term::field(EACH, None), at);
        let string = self.at(
            Term::call("cast", vec![each(self)]).with("to", "string"),
            at,
        );
        let lower = Term::call("lower", vec![string]).with("case", self.folds());
        let lower = self.at(lower, at);
        let by = if number {
            let real = self.number_of_key(&each(self), at);
            let present = self.at(Predicate::present(real.again()), at);
            let none = self.at(Predicate::not(present), at);
            let text = self.at(Term::choose(vec![(none, lower)], None), at);
            vec![
                (real, order.into(), Place::Last.into()),
                (text, order.into(), Place::Last.into()),
            ]
        } else {
            vec![(lower, order.into(), Place::Last.into())]
        };
        let values_of = self.at(Term::param("list"), at);
        let one = self.whole(1, at);
        let rows = Plan::values(vec!["$one".to_owned()], vec![vec![one]]);
        let rows = self.at(rows, at);
        let rows = self.at(rows.map(vec![(EACH.to_owned(), values_of)]), at);
        let pair = vec![(EACH.to_owned(), EACH.to_owned())];
        let rows = rows.expand(pair, DropKeep::Drop, DropKeep::Drop, Maps::One);
        let rows = self.at(rows, at);
        let all = Aggregate::new(SORTED, Agg::List(each(self))).with("order", Order(by));
        let all = self.at(all, at);
        let rows = rows.group(Keys::None, vec![all], OnEmpty::Row);
        let rows = self.at(rows, at);
        let params = list(vec![list(vec![text("list"), values.json()])]);
        Term::scalar(rows, SORTED).with("params", params)
    }

    /// `array:reduceColumn()`: an aggregate of the elements at each place.
    pub(super) fn reduce_column(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let (Some(name), Some(var), Some(out), Some(function), true) = (
            call.literal("array")
                .and_then(|a| flat(&a).or_else(|| flat(&format!("{a}[]")))),
            call.literal("var"),
            call.output()
                .and_then(|a| flat(&a).or_else(|| flat(&format!("{a}[]")))),
            call.get("function").cloned(),
            call.only(&["array", "var", "function", "as"]),
        ) else {
            return self.box_call(call, flow, at);
        };
        let mut inner = flow.cols.clone();
        inner.set(&var, false);
        inner.changed = true;
        let mut folds = Folds::default();
        // One aggregate, which may be in a `{}` after filters.
        if self.folded(&function, &inner, &mut folds).is_none()
            || folds.columns.len() != 1
            || !folds.lists.is_empty()
        {
            return self.box_call(call, flow, at);
        }
        let column = folds.columns[0].0.clone();
        let values = self.all_elements(&name, &flow.cols, at);
        let each = var.clone();
        self.node(flow, at, |plan| plan.map(vec![(each, values)]));
        let pair = vec![(var.clone(), var)];
        self.node(flow, at, |plan| {
            plan.expand(pair, DropKeep::Drop, DropKeep::Drop, Maps::One)
                .with("index", INDEX)
        });
        let index = |of: &Self| of.at(Term::field(INDEX, None), at);
        let by = vec![(INDEX.to_owned(), index(self))];
        let aggs = folds.aggs;
        self.node(flow, at, |plan| {
            plan.group(Keys::by(by, MissingKey::Same), aggs, OnEmpty::None)
        });
        let after = folds.after;
        if !after.is_empty() {
            self.node(flow, at, |plan| plan.map(after));
        }
        // An array ends before the first place that has no value.
        let gap = self.name("gap");
        let value = self.at(Term::field(&column, None), at);
        let present = self.at(Predicate::present(value.again()), at);
        let none = self.at(Predicate::not(present), at);
        let first = Aggregate::new(&gap, Agg::Min(index(self))).only(none);
        let first = self.at(first, at);
        self.node(flow, at, |plan| {
            plan.window(Keys::None, Order::default(), Frame::All, vec![first])
        });
        let gap = self.at(Term::field(&gap, None), at);
        let past = self.at(Predicate::present(gap.again()), at);
        let whole = self.at(Predicate::not(past), at);
        let before = self.holds(index(self), Op::Lt, gap, at);
        let before = self.at(Predicate::some_of(vec![whole, before]), at);
        let present = self.at(Predicate::present(value.again()), at);
        let kept = self.at(Predicate::all(vec![present, before]), at);
        self.node(flow, at, |plan| plan.filter(kept));
        let order = Order(vec![(index(self), Dir::Asc.into(), Place::Last.into())]);
        let all = Aggregate::new(&listed(&out), Agg::List(value))
            .with("order", order)
            .with("empty", "missing");
        let all = self.at(all, at);
        let mut folds = Folds::default();
        self.list_column(&mut folds, all, &out);
        self.grouped(flow, at, Vec::new(), None, folds);
    }
}
