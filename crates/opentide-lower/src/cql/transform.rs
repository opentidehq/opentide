//! Stages that set, rename, drop and order columns and rows.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;

use crate::esql::value::stored;
use crate::form::{Choice, Constant, From, Keys, Limit, Order, Predicate, Term, Why};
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

/// The field that stands in for it where an event has none.
const INGESTED: &str = "@ingesttimestamp";

/// The field that orders events, and the column that holds it.
const TIMESTAMP: &str = "@timestamp";
const TIME: &str = "$time";

/// How many rows `sort()`, `head()`, `tail()` and `table()` keep unless told.
const ROWS: u32 = 200;

/// The most they keep, which `limit=max` asks for.
const MOST_ROWS: u32 = 200_000;

/// The functions that read which order the rows stand in, in lower case.
pub(super) const READ_ORDER: [&str; 6] = [
    "head",
    "tail",
    "accumulate",
    "neighbor",
    "partition",
    "sliding",
];

/// A field that a query orders rows by.
#[derive(Debug, Clone)]
pub(super) struct By {
    pub field: String,
    pub descending: bool,
    /// Whether the values are compared as numbers.
    pub number: bool,
}

/// How the values of a column are compared.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Compared {
    /// As texts.
    Texts,
    /// As numbers, and those that are none as texts.
    Mixed,
    /// As the numbers or the times that all of them are.
    AsTheyAre,
}

/// What rows are ordered by: a column of the module's own, which nothing that a
/// query writes or drops can change.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug)]
pub(super) struct SortKey {
    /// The field it was read from.
    pub field: String,
    pub column: String,
    pub descending: bool,
    pub compared: Compared,
    /// Whether every row has it.
    pub present: bool,
}

verus! {

impl SortKey {
    /// The column, whether descending, how it is compared, and whether every row has
    /// it.
    pub closed spec fn says(self) -> (Seq<char>, bool, Compared, bool) {
        (self.column@, self.descending, self.compared, self.present)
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
            field: self.field.clone(),
            column: self.column.clone(),
            descending: self.descending,
            compared: self.compared,
            present: self.present,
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
            .filter(|name| flow.cols.free(name))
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
        self.set(flow, at, &name, value, ty == Ty::Num);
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
            let dropped = stored(&old);
            let new = stored(&new);
            self.node(flow, at, |plan| plan.map(vec![(new, value)]));
            self.node(flow, at, |plan| plan.without(vec![dropped]));
            flow.cols.drop(&old);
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
        let mut dropped = Vec::new();
        for name in &names {
            if flow.cols.lists.contains(name) {
                self.s
                    .leave_out(at, "an array has no field of its own name to drop");
            } else {
                flow.cols.drop(name);
                dropped.push(stored(name));
            }
        }
        if !dropped.is_empty() {
            self.node(flow, at, |plan| plan.without(dropped));
        }
    }

    /// Only these columns, and the event's own.
    fn only(&mut self, flow: &mut Flow, at: ByteSpan, names: Vec<String>) {
        for name in &names {
            self.wants(name, &flow.cols);
        }
        self.closes(&flow.cols);
        flow.cols.open.clear();
        // An element of an array that is one column becomes a column, and so does
        // what is of the event itself. The array has no field of its own name.
        let anew = |n: &String| {
            let of_the_event = matches!(n.as_str(), "@id" | "@ingesttimestamp");
            flow.cols.in_list(n)
                || of_the_event && !flow.cols.changed && !flow.cols.made.contains(n)
        };
        let set: Vec<(String, (Term, bool))> = names
            .iter()
            .filter(|n| anew(n))
            .map(|n| (n.clone(), self.read(n, &flow.cols, at)))
            .collect();
        let names: Vec<String> = names
            .iter()
            .filter(|n| !flow.cols.lists.contains(n) && !anew(n))
            .cloned()
            .collect();
        let kept = Names::of_all(&names);
        flow.cols.made.keep(&kept);
        flow.cols.numbers.keep(&kept);
        flow.cols.present.keep(&kept);
        flow.cols.lists = Names::new();
        for (name, (_, numeric)) in &set {
            flow.cols.set(name, *numeric);
        }
        let set = set
            .into_iter()
            .map(|(name, (term, _))| (stored(&name), term))
            .collect();
        flow.cols.no_time |= !names.iter().any(|n| n == TIMESTAMP);
        flow.cols.changed = true;
        let kept = (flow.cols.event == Event::Kept).then_some(KEPT);
        let sorted = flow.cols.sorted.iter().map(|key| key.column.as_str());
        let own = EVENT.iter().copied().chain(kept);
        let own = own.chain(sorted.filter(|column| *column != TIME));
        let keep = names.iter().map(|name| stored(name));
        let keep = keep.chain(own.map(str::to_owned)).collect();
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
            self.node(flow, at, |plan| plan.map(vec![(stored(&name), term)]));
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
        self.node(flow, at, |plan| plan.map(vec![(stored(&column), parts)]));
    }

    /// The order an earlier stage left, or its reverse. `None` where the rows no
    /// longer have what they were ordered by.
    pub(super) fn order_of(&self, flow: &Flow, at: ByteSpan, reverse: bool) -> Option<Order> {
        if flow.cols.lost {
            return None;
        }
        let mut order = Vec::new();
        for key in &flow.cols.sorted {
            let read = self.at(Term::field(&key.column, None), at);
            self.sort_key(key, read, at, reverse, &mut order);
        }
        Some(Order(order))
    }

    /// Orders the rows by some fields from here on, and says that order. Where a
    /// later stage reads it, the rows keep what the fields hold now in columns of the
    /// module's own.
    pub(super) fn order_by(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        by: Vec<By>,
        reverse: bool,
    ) -> Order {
        let mut order = Vec::new();
        let mut keys = Vec::new();
        let mut set = Vec::new();
        let mut lost = false;
        for by in by {
            let time =
                by.field == TIMESTAMP && !flow.cols.made.contains(TIMESTAMP) && !flow.cols.no_time;
            let (column, read, numeric) = if time {
                let read = self.at(Term::field(TIME, None), at);
                (TIME.to_owned(), read, true)
            } else {
                self.orders += 1;
                let (read, numeric) = self.read(&by.field, &flow.cols, at);
                (format!("$order{}", self.orders), read, numeric)
            };
            let kept = time || self.ahead;
            let key = SortKey {
                column,
                descending: by.descending,
                compared: match (by.number, numeric) {
                    _ if time => Compared::AsTheyAre,
                    (true, true) => Compared::AsTheyAre,
                    (true, false) => Compared::Mixed,
                    (false, _) => Compared::Texts,
                },
                present: time || flow.cols.present.contains(&by.field),
                field: by.field,
            };
            let term = if time || !kept {
                read.again()
            } else {
                self.at(Term::field(&key.column, None), at)
            };
            self.sort_key(&key, term, at, reverse, &mut order);
            if kept && !time {
                set.push((key.column.clone(), read));
            }
            lost |= !kept;
            keys.push(key);
        }
        if lost {
            keys.clear();
        }
        if !set.is_empty() {
            self.node(flow, at, |plan| plan.map(set));
        }
        flow.cols.sorted = keys;
        flow.cols.lost = lost;
        Order(order)
    }

    /// One key of an order, whose column `read` reads.
    fn sort_key(
        &self,
        key: &SortKey,
        read: Term,
        at: ByteSpan,
        reverse: bool,
        order: &mut Vec<(Term, Choice<Dir>, Choice<Place>)>,
    ) {
        let direction = || {
            if key.descending == reverse {
                Dir::Asc
            } else {
                Dir::Desc
            }
        };
        let either =
            |name: &str| Choice::open(&self.profile.unknown(name), Place::First, Place::Last);
        let missing = if key.present {
            Place::Last.into()
        } else {
            either("sort_missing")
        };
        if key.compared == Compared::AsTheyAre {
            order.push((read, direction().into(), missing));
            return;
        }
        if key.compared == Compared::Mixed {
            // A row without the field stands before the numbers and the texts, or
            // behind both, and not between them.
            let there = self.at(Predicate::present(read.again()), at);
            let one = self.at(Term::constant(Constant::Int(1)), at);
            let there = self.at(Term::choose(vec![(there, one)], None), at);
            order.push((there, Dir::Asc.into(), either("sort_missing")));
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
        let Some(order) = self.ends_order(flow, at, call.name == "tail") else {
            return self.box_call(call, flow, at);
        };
        self.node(flow, at, |plan| plan.keep(rows, Keys::None, order));
        flow.aggregated = true;
    }

    /// The order `head()` takes the first rows of, and `tail()` the last: that of
    /// the time of the events, whatever order a `sort()` left. Rows that have no time
    /// are an error of the vendor's; those are taken in the order they stand in.
    pub(super) fn ends_order(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        tail: bool,
    ) -> Option<Order> {
        let cols = &flow.cols;
        let ingested = cols.made.contains(INGESTED) || !cols.changed;
        let field = if !cols.no_time || cols.made.contains(TIMESTAMP) {
            // Which of the two a row goes by is then its own.
            if cols.no_time && ingested {
                return None;
            }
            TIMESTAMP
        } else if ingested {
            INGESTED
        } else {
            return self.order_of(flow, at, tail);
        };
        let by = By {
            field: field.to_owned(),
            descending: false,
            number: true,
        };
        Some(self.order_by(flow, at, vec![by], tail))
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
    fn sort_keys(&self, call: &Call, parameter: &str, default: &str) -> Option<Vec<By>> {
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
                Some(By {
                    field: column,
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
        let order = self.order_by(flow, at, keys, false);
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
        let order = self.order_by(flow, at, keys, false);
        self.node(flow, at, |plan| plan.keep(rows, Keys::None, order));
        self.only(flow, at, names);
        flow.aggregated = true;
    }
}
