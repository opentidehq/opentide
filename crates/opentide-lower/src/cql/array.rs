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
use crate::form::{Choice, Constant, Op, Predicate, Term, Why};
use crate::words::{DropKeep, Maps, Truth};

use super::elements::{ELEMENTS, field_at};
use super::expr::Ty;
use super::names::listed;
use super::stats::Folds;
use super::{Columns, Flow, Lowerer};

/// What an event splits into: a list of the elements' values.
const PIECES: &str = "$pieces";

/// One of them.
const PIECE: &str = "$piece";

/// Its place.
const PLACE: &str = "$place";

/// Whether the event has any.
const SPLIT: &str = "$split";

/// What the column of an array of a JSON text is named before the name of the array.
const JSON: &str = "$objects[";

/// The column that a `parseJson()` gives a later `split()`: a list as long as the array in
/// the JSON, where the fields of its elements do not say how many it has.
fn json_objects(array: &str) -> String {
    format!("{JSON}{array}]")
}

/// The array that such a column is of.
pub(super) fn objects_of(column: &str) -> Option<&str> {
    column.strip_prefix(JSON)?.strip_suffix(']')
}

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
            // A pattern has no way to write a `*` of a name.
            || field.contains('*')
            // A field that is no name would be read as `_events`.
            || (call.get("field").is_some() && call.literal("field").is_none())
            || self.of_objects(&field)
        {
            return self.box_call(call, flow, at);
        }
        let before = flow.cols.clone();
        // A row without the array is one that the vendor says nothing of.
        let empty = Choice::open(
            &self.profile.unknown("split_empty"),
            DropKeep::Drop,
            DropKeep::Keep,
        );
        let list = self.all_elements(&field, &before, at);
        // `@id` has the event's identity with the place of the element.
        let id = match before.made.contains("@id") {
            _ if !self.mentions("@id") => None,
            true => Some("@id"),
            false => (!before.changed).then_some("$id"),
        };
        if before.lists.contains(&field) {
            self.expanded(flow, at, &field, list, empty);
            // Its elements are the rows now.
            let gone = vec![listed(&field)];
            self.node(flow, at, |plan| plan.without(gone));
            flow.cols.no_list(&field);
            if let Some(id) = id {
                let place = self.at(Term::field("_index", None), at);
                let id = self.id_of_piece(id, place, at);
                self.node(flow, at, |plan| plan.map(vec![("@id".to_owned(), id)]));
            }
        } else {
            self.split_fields(flow, at, &field, list, empty, id);
        }
        if id.is_some() {
            flow.cols.set("@id", false);
        }
    }

    /// The identity of an event of `split()`: "the @id field is split ... with the string
    /// __ and the index number appended" (functions-split).
    fn id_of_piece(&self, id: &str, place: Term, at: ByteSpan) -> Term {
        let id = || self.at(Term::field(id, None), at);
        let parts = vec![id(), self.at(Term::text("__"), at), place];
        let of = self.at(Term::call("concat", parts), at);
        let there = self.at(Predicate::present(id()), at);
        self.at(Term::choose(vec![(there, of)], None), at)
    }

    /// `split()` of an array that is a field for each element. The module has the values
    /// of an event with `a[0]` and no more than [`ELEMENTS`] of them. An event without
    /// `a[0]` may have elements that are objects, as the fields `a[0].b`, and a module
    /// cannot ask whether a row has a field of an unknown name. What such an event, and
    /// one with more elements, splits into is the vendor's: a list of each element's
    /// value, or a null for an object. After a `parseJson()` the row does not have all
    /// that the vendor would read, and the array of objects is that of the JSON.
    fn split_fields(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        field: &str,
        list: Term,
        empty: Choice<DropKeep>,
        id: Option<&str>,
    ) {
        let of = |of: &Self, name: &str| of.at(Term::field(name, None), at);
        let there = |by: &Self, value: Term| by.at(Predicate::present(value), at);
        let cols = flow.cols.clone();
        let element = |by: &Self, k: u32| by.read(&field_at(field, k), &cols, at).0;
        let first = there(self, element(self, 0));
        let more = there(self, element(self, ELEMENTS));
        let no_more = self.at(Predicate::not(more), at);
        let plain = self.at(Predicate::all(vec![first, no_more]), at);
        let json = (!flow.cols.open.is_empty()).then(|| json_objects(field));
        let (pieces, split) = if let Some(json) = &json {
            self.read_by_name(json, &flow.cols);
            let size = self.at(Term::call("size", vec![of(self, json)]), at);
            let objects = self.holds(size, Op::Gt, self.whole(0, at), at);
            // What the event itself has more than are read is not in the module.
            let longer = there(self, element(self, 0));
            let unsaid = Term::any(&self.profile.unknown("split_longer"));
            let cases = vec![
                (objects.again(), of(self, json)),
                (plain, list),
                (longer.again(), self.at(unsaid, at)),
            ];
            // No list is an empty one: whether the event stays is `split_empty`.
            let none = self.at(Term::call("list", Vec::new()), at);
            let pieces = Term::choose(cases, Some(none));
            (pieces, [objects, longer])
        } else {
            let asked = self.boxed_term(at, "split", Why::Unsupported, &flow.cols);
            let size = self.at(Term::call("size", vec![asked.again()]), at);
            let some = self.holds(size, Op::Gt, self.whole(0, at), at);
            let pieces = Term::choose(vec![(plain.again(), list)], Some(asked));
            (pieces, [plain, some])
        };
        // A column of a list of one null reads as the null, so what has pieces is said here.
        let truth = |truth| self.at(Term::constant(Constant::Bool(truth)), at);
        let split = Vec::from(split.map(|test| (test, truth(true))));
        let split = Term::choose(split, Some(truth(false)));
        let set = vec![
            (PIECES.to_owned(), self.at(pieces, at)),
            (SPLIT.to_owned(), self.at(split, at)),
        ];
        self.node(flow, at, |plan| plan.map(set));
        let pair = vec![(PIECES.to_owned(), PIECE.to_owned())];
        self.node(flow, at, |plan| {
            plan.expand(pair, DropKeep::Drop, empty, Maps::One)
                .with("index", PLACE)
        });

        // An event that is kept as it is, for want of the array, keeps all its fields.
        let if_split = |made: Option<Term>, old: Term| {
            let none = || self.at(Term::constant(Constant::Missing), at);
            let split = self.holds(of(self, SPLIT), Op::Eq(None), truth(true), at);
            let made = made.unwrap_or_else(none);
            self.at(Term::choose(vec![(split, made)], Some(old)), at)
        };
        let name = stored(field);
        let mut set = Vec::new();
        // The place and the identity of an element win over its value.
        if field != "_index" && !(field == "@id" && id.is_some()) {
            // An object has no value of its own, and then `a` is the event's.
            let value = match &json {
                Some(json) => self.piece_of_json(json, element, at),
                None => of(self, PIECE),
            };
            let value = Term::call("coalesce", vec![value, of(self, &name)]);
            set.push((name.clone(), self.at(value, at)));
        }
        let old = of(self, "_index");
        let number = self.numeric(old.again(), Ty::Any, at);
        let old = self.at(Term::call("coalesce", vec![number, old]), at);
        let place = if_split(Some(of(self, PLACE)), old);
        set.push(("_index".to_owned(), place));
        if let Some(id) = id {
            let made = self.id_of_piece(id, of(self, PLACE), at);
            set.push(("@id".to_owned(), if_split(Some(made), of(self, id))));
        }
        for k in 0..=ELEMENTS {
            let element = stored(&field_at(field, k));
            let old = of(self, &element);
            set.push((element, if_split(None, old)));
        }
        // "It copies ALL fields, except the array that is split" (functions-split): no field
        // of an element stays, whatever its name, `a[0].b` and `a[17]` too.
        let mut gone = [PIECES, PIECE, PLACE, SPLIT].map(str::to_owned).to_vec();
        gone.extend(json);
        let like = crate::form::list(vec![crate::form::text(&format!("{name}[*"))]);
        self.node(flow, at, |plan| {
            plan.replace(set, gone).with("drop_like", like)
        });
        flow.cols.set(field, false);
        flow.cols.set("_index", true);
        flow.cols.changed = true;
    }

    /// The value of a piece after a `parseJson()`: where the array has objects, its pieces
    /// say how many there are, and the values are in the fields that the stage gave.
    fn piece_of_json(
        &self,
        json: &str,
        element: impl Fn(&Self, u32) -> Term,
        at: ByteSpan,
    ) -> Term {
        let of = |name: &str| self.at(Term::field(name, None), at);
        let mut cases: Vec<(Predicate, Term)> = (0..ELEMENTS)
            .map(|k| {
                let here = self.holds(of(PLACE), Op::Eq(None), self.whole(i64::from(k), at), at);
                (here, element(self, k))
            })
            .collect();
        let past = self.holds(
            of(PLACE),
            Op::Gt,
            self.whole(i64::from(ELEMENTS) - 1, at),
            at,
        );
        let unsaid = Term::any(&self.profile.unknown("split_longer"));
        cases.push((past, self.at(unsaid, at)));
        let value = self.at(Term::choose(cases, None), at);
        let objects = self.at(Predicate::present(of(json)), at);
        self.at(Term::choose(vec![(objects, value)], Some(of(PIECE))), at)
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
