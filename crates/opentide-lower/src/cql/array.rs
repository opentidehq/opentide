//! The functions of arrays, which an event holds as the fields `name[0]`,
//! `name[1]` and so on, and `split()`.
//!
//! A module has no way to read the fields of an array whatever their number, so
//! it reads the first [`ELEMENTS`] of them, and a bound says so. An array an
//! earlier stage made is a list in one column.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call, Kind, Pipeline, Stage};

use crate::esql::value::stored;
use crate::form::{Choice, Predicate, Term};
use crate::words::{DropKeep, Maps, Truth};

use super::elements::{ELEMENTS, field_at};
use super::names::listed;
use super::stats::Folds;
use super::{Columns, Flow, Lowerer};

impl Lowerer<'_> {
    /// A pipeline over one element, which goes by the name `var`.
    fn element_test(
        &mut self,
        call: &Call,
        of: &Arg,
        element: &str,
        cols: &Columns,
    ) -> Option<Predicate> {
        let var = call.literal("var")?;
        let mut cols = cols.clone();
        cols.stands(var, element.to_owned());
        // Free text would search the element, or the event: it is not said.
        cols.event = super::Event::Lost;
        self.passes(of, &cols)
    }

    /// Whether a row passes a pipeline of filters, or a function that is one.
    pub(super) fn passes(&mut self, of: &Arg, cols: &Columns) -> Option<Predicate> {
        let test = match &of.expr()?.is {
            Kind::Subquery(pipeline) => {
                let mut tests: Vec<Predicate> = self
                    .filters(pipeline.as_ref()?, cols)?
                    .into_iter()
                    .map(|(test, _)| test)
                    .collect();
                match tests.len() {
                    0 => Predicate::literal(Truth::True),
                    1 => tests.remove(0),
                    _ => Predicate::all(tests),
                }
            }
            Kind::Call(call) => {
                let cond = self.call_test(call, cols)?;
                if !cond.extracts.is_empty() {
                    return None;
                }
                cond.test
            }
            _ => return None,
        };
        Some(self.at(test, of.at))
    }

    /// The filters of a pipeline that has nothing else, each with its place.
    pub(super) fn filters(
        &mut self,
        pipeline: &Pipeline,
        cols: &Columns,
    ) -> Option<Vec<(Predicate, ByteSpan)>> {
        let mut out = Vec::new();
        for step in &pipeline.steps {
            let (cond, at) = match &step.is {
                Stage::Filter(filter) => (self.condition(filter, cols), filter.at),
                Stage::Call(call) => (self.call_test(call, cols)?, step.at),
                Stage::Not(call) => {
                    let at = step.at;
                    let cond = self.call_test(call, cols)?;
                    let settled = self.at(Predicate::settle(cond.test), call.at);
                    let not = self.at(Predicate::not(settled), at);
                    out.push((not, at));
                    continue;
                }
                _ => return None,
            };
            if !cond.extracts.is_empty() {
                return None;
            }
            out.push((cond.test, at));
        }
        Some(out)
    }

    /// The functions that give an array, as its name and its elements.
    fn array_value(&mut self, call: &Call, cols: &Columns) -> Option<(String, Term)> {
        let at = call.at;
        let name = self.array(call, "array")?;
        let out = match call.get("asArray") {
            Some(_) => self.array(call, "asArray")?,
            None => name.clone(),
        };
        let list = match call.name.as_str() {
            "array:filter" => {
                if !call.only(&["array", "asArray", "function", "var"]) {
                    return None;
                }
                let element = self.name("element");
                let of = call.get("function")?.clone();
                let test = self.element_test(call, &of, &element, cols)?;
                let settled = self.at(Predicate::settle(test), at);
                let list = self.all_elements(&name, cols, at);
                Term::call("list_filter", vec![list])
                    .with("as", element.as_str())
                    .with("where", settled)
            }
            "array:eval" => self.eval_elements(call, &name, &out, cols)?,
            _ => {
                if !call.only(&["array", "values"]) {
                    return None;
                }
                let list = self.all_elements(&name, cols, at);
                let values = call.all("values");
                let values = values.iter().map(|v| self.arg_value(v, cols).0).collect();
                // One without a value is skipped, as a list does.
                let more = self.at(Term::call("list", values), at);
                Term::call("list_concat", vec![list, more])
            }
        };
        Some((out, self.at(list, at)))
    }

    /// `array:filter()`, `array:eval()` and `array:append()`.
    pub(super) fn array_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let Some((name, list)) = self.array_value(call, &flow.cols) else {
            return self.box_call(call, flow, at);
        };
        // Another array than the one it reads may have elements already.
        if call.name == "array:eval" && self.array(call, "array").as_ref() != Some(&name) {
            return self.write_over(flow, &name, list, Some("eval_target"), at);
        }
        flow.cols.set_list(&name);
        self.node(flow, at, |plan| plan.map(vec![(listed(&name), list)]));
    }

    /// Whether the query reads the fields of an array's elements, or an array
    /// in it: the elements are then objects, which a list cannot hold.
    fn of_objects(&self, name: &str) -> bool {
        let texts = self.saved.all.iter().map(|one| one.text.as_str());
        std::iter::once(self.whole).chain(texts).any(|text| {
            text.match_indices(name).any(|(start, _)| {
                let after = text.get(start + name.len()..).unwrap_or_default();
                let after = after.strip_prefix('`').unwrap_or(after);
                let after = after
                    .strip_prefix('[')
                    .and_then(|a| a.split_once(']'))
                    .map_or(after, |(_, a)| a);
                after.starts_with('.') || after.starts_with('[')
            })
        })
    }

    /// `split()`: a row for each element, with its place in `_index`.
    pub(super) fn split(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let field = call
            .literal("field")
            .unwrap_or_else(|| "_events".to_owned());
        if !call.only(&["field", "strip"])
            || call.flag("strip", false) != Some(false)
            || field.is_empty()
            // A field that is no name would be read as `_events`.
            || (call.get("field").is_some() && call.literal("field").is_none())
            || self.of_objects(&field)
        {
            return self.box_call(call, flow, at);
        }
        let list = self.all_elements(&field, &flow.cols, at);
        // No page says what order the rows of split() stand in (functions-split),
        // so no later stage may go by one that a `sort()` gave before it.
        flow.cols.unsorted();
        // A row without the array is one that the vendor says nothing of.
        let empty = Choice::open(
            &self.profile.unknown("split_empty"),
            DropKeep::Drop,
            DropKeep::Keep,
        );
        let before = flow.cols.clone();
        let fields = !before.lists.contains(&field);
        if fields {
            self.split_no_longer(flow, at, &field);
        }
        self.expanded(flow, at, &field, list, empty);
        if fields {
            self.without_elements(flow, at, &field);
        } else {
            // Its elements are the rows now.
            let gone = vec![listed(&field)];
            self.node(flow, at, |plan| plan.without(gone));
            flow.cols.no_list(&field);
        }
        if !before.changed && !before.made.contains("@id") && self.mentions("@id") {
            // Each has the event's identity with its place.
            let id = self.at(Term::field("$id", None), at);
            let index = self.at(Term::field("_index", None), at);
            let parts = vec![id, self.at(Term::text("__"), at), index];
            let id = self.at(Term::call("concat", parts), at);
            self.node(flow, at, |plan| plan.map(vec![("@id".to_owned(), id)]));
            flow.cols.set("@id", false);
        }
    }

    /// The module reads [`ELEMENTS`] fields of an array. An event that has one
    /// more has rows that it does not say, so whether it keeps its place is the
    /// vendor's.
    fn split_no_longer(&mut self, flow: &mut Flow, at: ByteSpan, field: &str) {
        let next = self.read(&field_at(field, ELEMENTS), &flow.cols, at).0;
        let there = self.at(Predicate::present(next), at);
        let absent = self.at(Predicate::not(there), at);
        let why = self.profile.unknown("split_longer");
        let every = self.at(Predicate::literal(Truth::True), at);
        let read = self.at(Predicate::open(&why, every, absent), at);
        self.node(flow, at, |plan| plan.filter(read));
    }

    /// "It copies ALL fields, except the array that is split" (functions-split):
    /// the fields of its elements are not in the rows it makes. An event that is
    /// kept as it is, for want of the array, is one without `a[0]`, and keeps them.
    ///
    /// A field inside an element (`a[0].b`) cannot be listed, so a query that
    /// names one is a box ([`Self::of_objects`]).
    fn without_elements(&mut self, flow: &mut Flow, at: ByteSpan, field: &str) {
        let first = stored(&field_at(field, 0));
        let mut set = Vec::new();
        // The first element last: the others ask whether it is there.
        for k in (0..=ELEMENTS).rev() {
            let name = stored(&field_at(field, k));
            let one = self.at(Term::field(&first, None), at);
            let split = self.at(Predicate::present(one), at);
            let kept = self.at(Predicate::not(split), at);
            let held = self.at(Term::field(&name, None), at);
            let value = self.at(Term::choose(vec![(kept, held)], None), at);
            set.push((name, value));
        }
        self.node(flow, at, |plan| plan.map(set));
    }

    /// A row for each element of a list, which goes to a column.
    fn expanded(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        column: &str,
        list: Term,
        empty: Choice<DropKeep>,
    ) {
        let name = stored(column);
        let pair = vec![(name.clone(), name.clone())];
        self.node(flow, at, |plan| plan.map(vec![(name, list)]));
        self.node(flow, at, |plan| {
            plan.expand(pair, DropKeep::Drop, empty, Maps::One)
                .with("index", "_index")
        });
        flow.cols.set(column, false);
        flow.cols.set("_index", true);
        flow.cols.changed = true;
    }

    /// `array:reduceAll()`: aggregates over every element of every event.
    pub(super) fn reduce_all(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let (Some(name), Some(var), Some(function), true) = (
            self.array(call, "array"),
            call.literal("var"),
            call.get("function").cloned(),
            call.only(&["array", "var", "function"]),
        ) else {
            return self.box_call(call, flow, at);
        };
        // A `groupBy()` alone is a stage over the rows of the elements, each
        // of which is still its event.
        if let [one] = function.elements().as_slice()
            && let Some(Kind::Call(group)) = one.expr().map(|e| &e.is)
            && group.name == "groupBy"
        {
            let changed = flow.cols.changed;
            let list = self.all_elements(&name, &flow.cols, at);
            self.expanded(flow, at, &var, list, DropKeep::Drop.into());
            flow.cols.changed = changed;
            return self.group_by(group, flow, at);
        }
        let mut inner = flow.cols.clone();
        inner.set(&var, false);
        inner.changed = true;
        let mut folds = Folds::default();
        if self.folded(&function, &inner, &mut folds).is_none() {
            return self.box_call(call, flow, at);
        }
        let list = self.all_elements(&name, &flow.cols, at);
        self.expanded(flow, at, &var, list, DropKeep::Drop.into());
        self.grouped(flow, at, Vec::new(), None, folds);
    }
}
