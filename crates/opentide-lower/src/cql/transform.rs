//! Stages that set, rename, drop and order columns and rows.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;

use crate::form::{Choice, From, Keys, Limit, Order, Term, Why};
use crate::words::{Dir, Place};
use vstd::prelude::*;

use super::expr::Ty;
use super::filter::RAW;
use super::names::Names;
use super::values::plain_pattern;
use super::{Event, Flow, KEPT, Lowerer};
use opentide_cql::reading::{Arg, Assignment, Call, Kind};

/// The columns a module keeps through a `project`: the event's own.
pub(super) const EVENT: [&str; 4] = ["$time", "$arrived", "$id", "$source"];

/// The column that orders events.
const TIMESTAMP: &str = "@timestamp";

/// How many rows `sort()`, `head()`, `tail()` and `table()` keep unless told.
const ROWS: u32 = 200;

/// The most they keep, which `limit=max` asks for.
const MOST_ROWS: u32 = 200_000;

/// A column that rows are ordered by.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug)]
pub(super) struct SortKey {
    pub column: String,
    pub descending: bool,
    /// Whether the values are compared as numbers.
    pub number: bool,
}

verus! {

impl SortKey {
    /// The column, whether descending, and whether as numbers.
    pub closed spec fn says(self) -> (Seq<char>, bool, bool) {
        (self.column@, self.descending, self.number)
    }
}

} // verus!

#[verus_verify]
impl Clone for SortKey {
    #[verus_spec(r =>
        ensures
            r.says() == self.says(),
    )]
    fn clone(&self) -> Self {
        Self {
            column: self.column.clone(),
            descending: self.descending,
            number: self.number,
        }
    }
}

impl Lowerer<'_> {
    /// `field := expression`.
    pub(super) fn assignment_step(
        &mut self,
        assignment: &Assignment,
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        let Some(name) = assignment
            .field
            .literal()
            .filter(|name| !flow.cols.in_list(name))
        else {
            return self.opaque(flow, at, ":=", Why::Unsupported);
        };
        // A function that is a stage writes the column itself.
        if let Kind::Call(call) = &assignment.value.is {
            let mut call = call.clone();
            let value = self.function_value(&call, &flow.cols).is_some()
                || self.call_test(&call, &flow.cols).is_some();
            if !value && call.get("as").is_none() {
                let to = (*assignment.field).clone();
                call.stray |= call
                    .function()
                    .is_none_or(|f| !f.parameters.iter().any(|p| p.name == "as"));
                // Its page assigns it to a name, and shows the result under
                // the function's own.
                call.stray |= call.name == "array:reduceColumn";
                call.args.push(("as".to_owned(), to));
                return self.run(&call, flow, at);
            }
        }
        let (value, ty) = self.value(&assignment.value, &flow.cols);
        self.set(flow, at, &name, value, ty);
    }

    /// Sets a column. Where the value is missing, the column stays as it was.
    pub(super) fn set(&mut self, flow: &mut Flow, at: ByteSpan, name: &str, value: Term, ty: Ty) {
        let value = if value.as_constant().is_some() {
            value
        } else {
            let old = self.read(name, &flow.cols, at).0;
            Term::call("coalesce", vec![value, old]).written(":=")
        };
        let value = self.at(value, at);
        flow.cols.set(name, ty == Ty::Num);
        let name = name.to_owned();
        self.node(flow, at, |plan| plan.map(vec![(name, value)]));
    }

    /// `rename()`, of one field or of pairs.
    pub(super) fn rename(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let Some(pairs) = self.renames(call) else {
            return self.box_call(call, flow, at);
        };
        for (old, new) in pairs {
            if old == new {
                self.s
                    .leave_out(at, "a field renamed to its own name stays as it is");
                continue;
            }
            let (value, numeric) = self.read(&old, &flow.cols, at);
            let kept = self.read(&new, &flow.cols, at).0;
            let value = self.at(Term::call("coalesce", vec![value, kept]), at);
            flow.cols.set(&new, numeric);
            let dropped = old.clone();
            self.node(flow, at, |plan| plan.map(vec![(new, value)]));
            self.node(flow, at, |plan| plan.without(vec![dropped]));
            flow.cols.made.remove(&old);
            flow.cols.no_time |= old == TIMESTAMP;
        }
    }

    fn renames(&self, call: &Call) -> Option<Vec<(String, String)>> {
        if !call.only(&["field", "as"]) {
            return None;
        }
        if call.get("as").is_some() {
            let old = match call.all("field").as_slice() {
                [one] => one.literal()?,
                _ => return None,
            };
            let new = call.literal("as")?;
            return Some(vec![(old, new)]);
        }
        let field = call.get("field")?;
        let elements = field.elements();
        let pair = |of: &[Arg]| match of {
            [old, new] => Some((old.literal()?, new.literal()?)),
            _ => None,
        };
        if elements.iter().all(|e| e.literal().is_some()) {
            return pair(&elements).map(|p| vec![p]);
        }
        elements.iter().map(|e| pair(&e.elements())).collect()
    }

    /// The names written for a parameter that takes several, none a pattern.
    fn names(&self, call: &Call, parameter: &str) -> Option<Vec<String>> {
        call.all(parameter)
            .iter()
            .map(|a| a.literal().filter(|n| !n.contains('*')))
            .collect()
    }

    pub(super) fn drop_columns(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let names = self
            .names(call, "fields")
            .filter(|n| !n.is_empty() && call.args.iter().all(|(p, _)| p == "fields"));
        let Some(names) = names else {
            return self.box_call(call, flow, at);
        };
        for name in &names {
            flow.cols.made.remove(name);
            flow.cols.lists.remove(name);
            flow.cols.no_time |= name == TIMESTAMP;
        }
        self.node(flow, at, |plan| plan.without(names));
    }

    /// Only these columns, and the event's own.
    fn only(&mut self, flow: &mut Flow, at: ByteSpan, names: Vec<String>) {
        for name in &names {
            self.wants(name, &flow.cols);
        }
        self.closes(&flow.cols);
        flow.cols.open.clear();
        flow.cols.made.keep(&Names::of_all(&names));
        // An element of an array that is one column becomes a column. The
        // array has no field of its own name.
        let set: Vec<(String, Term)> = names
            .iter()
            .filter(|n| flow.cols.in_list(n))
            .map(|n| (n.clone(), self.read(n, &flow.cols, at).0))
            .collect();
        let names: Vec<String> = names
            .into_iter()
            .filter(|n| !flow.cols.lists.contains(n) && !flow.cols.in_list(n))
            .collect();
        flow.cols.lists = Names::new();
        for (name, _) in &set {
            flow.cols.set(name, false);
        }
        flow.cols.no_time |= !names.iter().any(|n| n == TIMESTAMP);
        flow.cols.changed = true;
        let kept = (flow.cols.event == Event::Kept).then_some(KEPT);
        let keep = names
            .into_iter()
            .chain(EVENT.iter().copied().chain(kept).map(str::to_owned))
            .collect();
        self.node(flow, at, |plan| plan.project(set, keep));
    }

    pub(super) fn select(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let names = self
            .names(call, "fields")
            .filter(|n| !n.is_empty() && call.args.iter().all(|(p, _)| p == "fields"));
        match names {
            Some(names) => self.only(flow, at, names),
            None => self.box_call(call, flow, at),
        }
    }

    /// `default()`: a value for each field that has none.
    pub(super) fn default_value(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let names = self.names(call, "field");
        let empty = call.flag("replaceEmpty", false);
        let value = call.get("value").cloned();
        let (Some(names), Some(empty), Some(value), true) = (
            names,
            empty,
            value,
            call.only(&["field", "value", "replaceEmpty"]),
        ) else {
            return self.box_call(call, flow, at);
        };
        if names.is_empty() {
            return self.box_call(call, flow, at);
        }
        for name in names {
            let (value, ty) = self.arg_value(&value, &flow.cols);
            let (old, numeric) = self.read(&name, &flow.cols, at);
            let term = Term::call("coalesce", vec![old, value]);
            let term = if empty {
                term.with("empty", true)
            } else {
                term
            };
            let term = self.at(term, at);
            flow.cols.set(&name, numeric && ty == Ty::Num);
            self.node(flow, at, |plan| plan.map(vec![(name, term)]));
        }
    }

    /// `splitString()` without `index`: a list, which `split()` may take apart.
    pub(super) fn split_list(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let by = call.literal("by").and_then(|by| plain_pattern(&by));
        let field = match call.get("field") {
            Some(field) => field.literal(),
            None => Some(RAW.to_owned()),
        };
        let column = call.output();
        let (Some(by), Some(field), Some(column), true) =
            (by, field, column, call.only(&["field", "by", "as"]))
        else {
            return self.box_call(call, flow, at);
        };
        let read = self.read(&field, &flow.cols, at).0;
        let by = self.at(Term::text(&by), at);
        let parts = self.at(Term::call("split", vec![read, by]), at);
        flow.cols.set(&column, false);
        flow.cols.lists.insert(column.clone());
        self.node(flow, at, |plan| plan.map(vec![(column, parts)]));
    }

    /// The order an earlier stage left, or the events' own by time.
    pub(super) fn order_of(&mut self, flow: &Flow, at: ByteSpan, reverse: bool) -> Order {
        let keys = flow.cols.sorted.clone();
        let mut order = Vec::new();
        for key in keys {
            self.sort_key(flow, at, &key, reverse, &mut order);
        }
        Order(order)
    }

    fn sort_key(
        &mut self,
        flow: &Flow,
        at: ByteSpan,
        key: &SortKey,
        reverse: bool,
        order: &mut Vec<(Term, Choice<Dir>, Choice<Place>)>,
    ) {
        let timestamp =
            key.column == TIMESTAMP && !flow.cols.made.contains(TIMESTAMP) && !flow.cols.no_time;
        let descending = key.descending != reverse;
        let direction = || if descending { Dir::Desc } else { Dir::Asc };
        let either =
            |name: &str| Choice::open(&self.profile.unknown(name), Place::First, Place::Last);
        let missing = if timestamp || flow.cols.present.contains(&key.column) {
            Place::Last.into()
        } else {
            either("sort_missing")
        };
        if timestamp {
            let time = self.at(Term::field("$time", None), at);
            order.push((time, direction().into(), missing));
            return;
        }
        let (read, numeric) = self.read(&key.column, &flow.cols, at);
        if key.number && numeric {
            order.push((read, direction().into(), missing));
            return;
        }
        if key.number {
            // Values that are no numbers are put in the order of their text.
            let number = Term::call("cast", vec![read.again()]).with("to", "real");
            let number = self.at(number, at);
            order.push((number, direction().into(), either("sort_text")));
        }
        let text = Term::call("cast", vec![read]).with("to", "string");
        let text = Term::call("lower", vec![self.at(text, at)]).with("case", self.folds());
        order.push((self.at(text, at), direction().into(), missing));
    }

    /// The letters that a sort of texts takes for the same.
    pub(super) fn folds(&self) -> Choice<&'static str> {
        Choice::open(&self.profile.unknown("sort_case"), "simple", "ascii")
    }

    /// The `limit` of a function that keeps rows.
    pub(super) fn rows(&self, call: &Call) -> Option<Limit<u32>> {
        match call.get("limit") {
            None => Some(Limit::by(From::Default, ROWS)),
            Some(limit) => match limit.literal()?.as_str() {
                "max" => Some(Limit::stated(MOST_ROWS)),
                n => n.parse().ok().map(Limit::stated),
            },
        }
    }

    /// `head()` and `tail()`.
    pub(super) fn ends(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let Some(rows) = self.rows(call).filter(|_| call.only(&["limit"])) else {
            return self.box_call(call, flow, at);
        };
        let order = self.ends_order(flow, at, call.name == "tail");
        self.node(flow, at, |plan| plan.keep(rows, Keys::None, order));
        flow.aggregated = true;
    }

    /// The order `head()` takes the first rows of, and `tail()` the last. With
    /// no sort before it, it is that of `@timestamp`, while the rows are
    /// events still.
    pub(super) fn ends_order(&mut self, flow: &mut Flow, at: ByteSpan, tail: bool) -> Order {
        if flow.cols.sorted.is_empty() && !flow.cols.changed && !flow.cols.no_time {
            flow.cols.sorted = vec![SortKey {
                column: TIMESTAMP.to_owned(),
                descending: false,
                number: false,
            }];
        }
        self.order_of(flow, at, tail)
    }

    /// The words of a parameter that takes one, or one for each field.
    fn words(&self, call: &Call, parameter: &str, default: &str) -> Option<Vec<String>> {
        let words: Vec<String> = call
            .all(parameter)
            .iter()
            .map(|a| a.literal().map(|w| w.to_ascii_lowercase()))
            .collect::<Option<_>>()?;
        Some(if words.is_empty() {
            vec![default.to_owned()]
        } else {
            words
        })
    }

    /// The keys `sort()` and `table()` order by.
    fn sort_keys(&self, call: &Call, parameter: &str, default: &str) -> Option<Vec<SortKey>> {
        let mut fields: Vec<String> = call
            .all(parameter)
            .iter()
            .map(|a| a.literal())
            .collect::<Option<_>>()?;
        if fields.is_empty() {
            fields.push(default.to_owned());
        }
        let orders = self.words(call, "order", "desc")?;
        let types = self.words(call, "type", "number")?;
        let reverse = call.flag("reverse", false)?;
        fields
            .into_iter()
            .enumerate()
            .map(|(i, column)| {
                let descending = match orders.get(i).or_else(|| orders.first())?.as_str() {
                    "desc" | "descending" => true,
                    "asc" | "ascending" => false,
                    _ => return None,
                };
                let number = match types.get(i).or_else(|| types.first())?.as_str() {
                    "number" => true,
                    "string" => false,
                    _ => return None,
                };
                Some(SortKey {
                    column,
                    descending: descending != reverse,
                    number,
                })
            })
            .collect()
    }

    pub(super) fn sort(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let keys = self.sort_keys(call, "field", "_count");
        let rows = self.rows(call);
        let (Some(keys), Some(rows), true) = (
            keys,
            rows,
            call.only(&["field", "order", "type", "reverse", "limit"]),
        ) else {
            return self.box_call(call, flow, at);
        };
        flow.cols.sorted = keys;
        let order = self.order_of(flow, at, false);
        self.node(flow, at, |plan| plan.keep(rows, Keys::None, order));
        flow.aggregated = true;
    }

    pub(super) fn table(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let names = self
            .names(call, "fields")
            .filter(|n| !n.is_empty() && n.iter().all(|name| !name.is_empty()));
        let keys = self.sort_keys(call, "sortby", TIMESTAMP);
        let rows = self.rows(call);
        let (Some(names), Some(keys), Some(rows), true) = (
            names,
            keys,
            rows,
            call.only(&["fields", "sortby", "order", "type", "reverse", "limit"]),
        ) else {
            return self.box_call(call, flow, at);
        };
        flow.cols.sorted = keys;
        let order = self.order_of(flow, at, false);
        self.node(flow, at, |plan| plan.keep(rows, Keys::None, order));
        self.only(flow, at, names);
        flow.aggregated = true;
    }
}
