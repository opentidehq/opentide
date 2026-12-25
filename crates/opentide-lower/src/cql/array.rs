//! The functions of arrays, which an event holds as the fields `name[0]`,
//! `name[1]` and so on, and `split()`.
//!
//! A module has no way to read the fields of an array whatever their number, so
//! it reads the first [`ELEMENTS`] of them, and a bound says so. An array an
//! earlier stage made is a list in one column.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_cql::ast;
use opentide_parse::ast::AstNode;

use crate::form::{Choice, Constant, From, Limit, Op, Predicate, Term};
use crate::words::{As, DropKeep, Maps, Truth};

use super::args::{Arg, Call};
use super::expr::Ty;
use super::filter::regexp;
use super::stats::Folds;
use super::text;
use super::{Columns, Flow, Lowerer};

/// How many elements of an event's array the module reads.
pub(super) const ELEMENTS: u32 = 16;

/// The name of an array written `name[]`: a flat one.
pub(super) fn flat(written: &str) -> Option<String> {
    let name = written.strip_suffix("[]")?;
    let name = name
        .strip_prefix('`')
        .and_then(|n| n.strip_suffix('`'))
        .unwrap_or(name);
    (!name.is_empty() && !name.contains("[]") && !name.contains('`')).then(|| name.to_owned())
}

impl Lowerer<'_> {
    /// The array a parameter names.
    pub(super) fn array(&self, call: &Call, parameter: &str) -> Option<String> {
        flat(&call.literal(self.query, parameter)?)
    }

    pub(super) fn whole(&self, of: i64, at: ByteSpan) -> Term {
        self.at(Term::constant(Constant::Int(of)), at)
    }

    /// The elements of an array from one place on, up to the first gap, and to
    /// another place where one is given. An event without them has none.
    pub(super) fn elements(
        &mut self,
        name: &str,
        cols: &Columns,
        (from, to): (u32, Option<u32>),
        at: ByteSpan,
    ) -> Term {
        if cols.lists.contains(name) {
            let list = self.at(Term::field(name, None), at);
            let none = self.at(Term::call("list", Vec::new()), at);
            let list = self.at(Term::call("coalesce", vec![list, none]), at);
            if from == 0 && to.is_none() {
                return list;
            }
            let count = to.map_or(i64::from(i32::MAX), |to| {
                i64::from(to.saturating_sub(from)) + 1
            });
            let start = self.whole(from.into(), at);
            let count = self.whole(count, at);
            return self.at(Term::call("slice", vec![list, start, count]), at);
        }
        let past = from.saturating_add(ELEMENTS);
        let end = match to.map(|to| to.saturating_add(1)) {
            Some(end) if end <= past => end,
            _ => {
                if !self.arrays {
                    self.arrays = true;
                    self.s.bound(
                        "array elements",
                        Limit::by(From::Default, ELEMENTS),
                        "An array of an event is a field for each element. The module reads this many of them, and an array may have more.",
                    );
                }
                past
            }
        };
        let values = (from..end)
            .map(|index| self.read(&format!("{name}[{index}]"), cols, at).0)
            .collect();
        self.up_to_gap(values, at)
    }

    /// The values up to the first that is missing, as a list.
    pub(super) fn up_to_gap(&self, values: Vec<Term>, at: ByteSpan) -> Term {
        let mut there = Vec::new();
        for value in &values {
            let present = self.at(Predicate::present(value.again()), at);
            there.push(self.at(Term::bool(present), at));
        }
        there.push(self.at(Term::constant(Constant::Bool(false)), at));
        let no = self.at(Term::constant(Constant::Bool(false)), at);
        let there = self.at(Term::call("list", there), at);
        let gap = self.at(Term::call("index_of", vec![there, no]), at);
        let values = self.at(Term::call("list", values), at);
        let first = self.whole(0, at);
        self.at(Term::call("slice", vec![values, first, gap]), at)
    }

    /// `array:contains()`, `array:regex()` and `array:exists()`.
    pub(super) fn array_test(&mut self, call: &Call, cols: &Columns) -> Option<Predicate> {
        let at = call.at;
        let name = self.array(call, "array")?;
        let element = self.name("element");
        let test = match call.name.as_str() {
            "array:contains" => {
                if !call.only(&["array", "value"]) {
                    return None;
                }
                let value = call.get("value")?;
                // The value is a text, and a parameter's is its answer.
                let value = match value.literal(self.query) {
                    Some(text) => self.at(Term::text(&text), value.at()),
                    None => match &value.expr {
                        Some(ast::Expr::QueryParameter(_)) => {
                            let value = value.clone();
                            self.arg_value(&value, cols).0
                        }
                        _ => return None,
                    },
                };
                let held = self.at(Term::element(&element), at);
                Predicate::test(held, Op::Eq(None), vec![value], Truth::False).converted(As::Str)
            }
            "array:regex" => {
                if !call.only(&["array", "regex", "flags"]) {
                    return None;
                }
                let flags = match call.get("flags") {
                    Some(flags) => flags.literal(self.query)?,
                    None => String::new(),
                };
                let re = regexp(&call.literal(self.query, "regex")?, &flags)?;
                if !re.groups.is_empty() {
                    return None;
                }
                let held = self.at(Term::element(&element), at);
                self.regex_test(held, &re, Truth::False)
            }
            _ => {
                if !call.only(&["array", "condition", "var"]) {
                    return None;
                }
                let of = call.get("condition")?.clone();
                self.element_test(call, &of, &element, cols)?
            }
        };
        let test = self.at(test, at);
        let list = self.elements(&name, cols, (0, None), at);
        Some(Predicate::some(list, &element, test))
    }

    /// A pipeline over one element, which goes by the name `var`.
    fn element_test(
        &mut self,
        call: &Call,
        of: &Arg,
        element: &str,
        cols: &Columns,
    ) -> Option<Predicate> {
        let var = call.literal(self.query, "var")?;
        let mut cols = cols.clone();
        cols.elements.insert(var, element.to_owned());
        // Free text would search the element, or the event: it is not said.
        cols.event = super::Event::Lost;
        self.passes(of, &cols)
    }

    /// Whether a row passes a pipeline of filters, or a function that is one.
    pub(super) fn passes(&mut self, of: &Arg, cols: &Columns) -> Option<Predicate> {
        let test = match of.expr.as_ref()? {
            ast::Expr::Subquery(sub) => {
                let pipeline = sub.pipeline()?;
                let mut tests: Vec<Predicate> = self
                    .filters(&pipeline, cols)?
                    .into_iter()
                    .map(|(test, _)| test)
                    .collect();
                match tests.len() {
                    0 => Predicate::literal(Truth::True),
                    1 => tests.remove(0),
                    _ => Predicate::all(tests),
                }
            }
            ast::Expr::FunctionCall(call) => {
                let call = Call::read(self.query, call);
                let cond = self.call_test(&call, cols)?;
                if !cond.extracts.is_empty() {
                    return None;
                }
                cond.test
            }
            _ => return None,
        };
        Some(self.at(test, of.at()))
    }

    /// The filters of a pipeline that has nothing else, each with its place.
    pub(super) fn filters(
        &mut self,
        pipeline: &ast::Pipeline,
        cols: &Columns,
    ) -> Option<Vec<(Predicate, ByteSpan)>> {
        let mut out = Vec::new();
        for step in pipeline.steps() {
            let (cond, at) = match step {
                ast::Step::Filter(filter) => {
                    let at = text::span(super::filter::unparen(filter.clone()).syntax());
                    (self.condition(&filter, cols), at)
                }
                ast::Step::FunctionCall(call) => {
                    let at = text::span(call.syntax());
                    let call = Call::read(self.query, &call);
                    (self.call_test(&call, cols)?, at)
                }
                ast::Step::NegatedFunctionCall(negated) => {
                    let at = text::span(negated.syntax());
                    let call = Call::read(self.query, &negated.function()?);
                    let cond = self.call_test(&call, cols)?;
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
                let list = self.elements(&name, cols, (0, None), at);
                Term::call("list_filter", vec![list])
                    .with("as", element.as_str())
                    .with("where", settled)
            }
            "array:eval" => self.eval_elements(call, &name, &out, cols)?,
            _ => {
                if !call.only(&["array", "values"]) {
                    return None;
                }
                let list = self.elements(&name, cols, (0, None), at);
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
        flow.cols.set(&name, false);
        flow.cols.lists.insert(name.clone());
        self.node(flow, at, |plan| plan.map(vec![(name, list)]));
    }

    /// `array:length()`, which is 0 for what is no array.
    pub(super) fn array_length(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["array", "as"]) {
            return None;
        }
        let name = self.array(call, "array")?;
        let list = self.elements(&name, cols, (0, None), call.at);
        Some((Term::call("size", vec![list]), Ty::Num))
    }

    /// `concatArray()`: no field where the first element is missing.
    pub(super) fn concat_array(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "from", "to", "separator", "prefix", "suffix", "as"]) {
            return None;
        }
        let at = call.at;
        let name = call.literal(self.query, "field")?;
        let name = flat(&name).unwrap_or(name);
        let place = |parameter: &str| match call.get(parameter) {
            None => Some(None),
            Some(a) => a.literal(self.query)?.parse::<u32>().ok().map(Some),
        };
        let (from, to) = (place("from")?.unwrap_or(0), place("to")?);
        if to.is_some_and(|to| to < from) || from > 1_000_000 {
            return None;
        }
        let written = |parameter: &str| match call.get(parameter) {
            None => Some(String::new()),
            Some(a) => a.literal(self.query),
        };
        let (by, prefix, suffix) = (
            written("separator")?,
            written("prefix")?,
            written("suffix")?,
        );
        let list = self.elements(&name, cols, (from, to), at);
        let count = self.at(Term::call("size", vec![list.again()]), at);
        let zero = self.whole(0, at);
        let some = self.at(Predicate::test(count, Op::Gt, vec![zero], Truth::False), at);
        let by = self.at(Term::text(&by), at);
        let mut text = self.at(Term::call("join", vec![list, by]), at);
        if !prefix.is_empty() || !suffix.is_empty() {
            let prefix = self.at(Term::text(&prefix), at);
            let suffix = self.at(Term::text(&suffix), at);
            text = self.at(Term::call("concat", vec![prefix, text, suffix]), at);
        }
        Some((Term::choose(vec![(some, text)], None), Ty::Str))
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
            .literal(self.query, "field")
            .unwrap_or_else(|| "_events".to_owned());
        if !call.only(&["field", "strip"])
            || call.flag(self.query, "strip", false) != Some(false)
            || field.is_empty()
            // A field that is no name would be read as `_events`.
            || (call.get("field").is_some() && call.literal(self.query, "field").is_none())
            || self.of_objects(&field)
        {
            return self.box_call(call, flow, at);
        }
        let list = self.elements(&field, &flow.cols, (0, None), at);
        // A row without the array is one that the vendor says nothing of.
        let empty = Choice::open(
            &self.profile.unknown("split_empty"),
            DropKeep::Drop,
            DropKeep::Keep,
        );
        let before = flow.cols.clone();
        self.expanded(flow, at, &field, list, empty);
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

    /// A row for each element of a list, which goes to a column.
    fn expanded(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        column: &str,
        list: Term,
        empty: Choice<DropKeep>,
    ) {
        let name = column.to_owned();
        self.node(flow, at, |plan| plan.map(vec![(name, list)]));
        let pair = vec![(column.to_owned(), column.to_owned())];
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
            call.literal(self.query, "var"),
            call.get("function").cloned(),
            call.only(&["array", "var", "function"]),
        ) else {
            return self.box_call(call, flow, at);
        };
        // A `groupBy()` alone is a stage over the rows of the elements, each
        // of which is still its event.
        if let [one] = function.elements().as_slice()
            && let Some(ast::Expr::FunctionCall(of)) = &one.expr
        {
            let group = Call::read(self.query, of);
            if group.name == "groupBy" {
                let changed = flow.cols.changed;
                let list = self.elements(&name, &flow.cols, (0, None), at);
                self.expanded(flow, at, &var, list, DropKeep::Drop.into());
                flow.cols.changed = changed;
                return self.group_by(&group, flow, at);
            }
        }
        let mut inner = flow.cols.clone();
        inner.set(&var, false);
        inner.changed = true;
        let mut folds = Folds::default();
        if self.folded(&function, &inner, &mut folds).is_none() {
            return self.box_call(call, flow, at);
        }
        let list = self.elements(&name, &flow.cols, (0, None), at);
        self.expanded(flow, at, &var, list, DropKeep::Drop.into());
        self.grouped(flow, at, Vec::new(), None, folds);
    }
}
