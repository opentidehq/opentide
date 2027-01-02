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
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Choice, Constant, Frame, Keys, Op, Order, Plan, Predicate,
    Term, Why, list, text,
};
use crate::words::{
    Clash, Depends, DropKeep, JoinKind, Maps, MissingKey, OnFailure, Repeats, Truth,
};

use super::elements::{ELEMENTS, field_at};
use super::expr::Ty;
use super::names::listed;
use super::reshape::Written;
use super::stats::Folds;
use super::{Columns, Flow, Lowerer, wide};

/// The places of an event's elements, as a list.
const PIECES: &str = "$pieces";

/// One of them.
const PIECE: &str = "$piece";

/// Its place.
const PLACE: &str = "$place";

/// How many elements an event has.
const COUNT: &str = "$count";

/// How many elements the array starts with that are values of their own.
const STARTS: &str = "$starts";

/// Whether an element of an event has a field inside.
const INSIDE: &str = "$inside";

/// What the vendor makes of such an event, where all columns are shown.
const FIELDS: &str = "$fields";

/// The number of an event, which tells it from the others.
const NUMBER: &str = "$number";
/// The number of a row, by which the values of an array are joined back to it.
const ROW: &str = "$row";
/// The values of an array's fields.
const HELD: &str = "$held";

/// What the column of an array of a JSON text is named before the name of the array.
const JSON: &str = "$objects[";

/// The column that a `parseJson()` gives a later `split()`: a list as long as the array in
/// the JSON, where the fields of its elements do not say how many it has. Where that is
/// more than are read, the list is the array itself.
fn json_objects(array: &str) -> String {
    format!("{JSON}{array}]")
}

/// The array that such a column is of.
pub(super) fn objects_of(column: &str) -> Option<&str> {
    column.strip_prefix(JSON)?.strip_suffix(']')
}

/// A `map` that loses the columns of a pattern too.
fn losing(map: Plan, pattern: &str) -> Plan {
    map.with("drop_like", list(vec![text(pattern)]))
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

    /// For an array that is fields: whether the event has more elements than are read,
    /// and what LogScale makes of the call then.
    fn asked_if_longer(
        &mut self,
        call: &Call,
        name: &str,
        cols: &Columns,
        at: ByteSpan,
    ) -> Option<(Predicate, Term)> {
        if cols.lists.contains(name) {
            return None;
        }
        self.bounded();
        let there: Vec<Predicate> = (0..=ELEMENTS)
            .map(|k| {
                let value = self.read(&format!("{name}[{k}]"), cols, at).0;
                self.at(Predicate::present(value), at)
            })
            .collect();
        let longer = self.at(Predicate::all(there), at);
        let asked = self.boxed_term(call.at, &call.name, Why::Unsupported, cols);
        Some((longer, asked))
    }

    /// For an array written to that is fields, where its old elements may stay: whether
    /// some would be lost, and what LogScale makes of the call then. A list holds the
    /// values from the array's start, and no more than are read: so one is lost where all
    /// that are read are there, or where the event has more fields of the array than it
    /// has such values, past what is read, behind a missing one or inside an element.
    pub(super) fn asked_where_lost(
        &mut self,
        call: &Call,
        name: &str,
        flow: &mut Flow,
        at: ByteSpan,
    ) -> Option<(Predicate, Term)> {
        let (longer, asked) = self.asked_if_longer(call, name, &flow.cols, at)?;
        self.array_values(flow, at, (name, HELD));
        let held = self.at(Term::field(HELD, None), at);
        let fields = self.at(Term::call("size", vec![held]), at);
        let cols = &flow.cols;
        // How many values the array starts with.
        let starts: Vec<_> = (0..=ELEMENTS)
            .map(|k| {
                let value = self.read(&format!("{name}[{k}]"), cols, at).0;
                let there = self.at(Predicate::present(value), at);
                let missing = self.at(Predicate::not(there), at);
                (missing, self.whole(k.into(), at))
            })
            .collect();
        let past = self.whole(i64::from(ELEMENTS) + 1, at);
        let starts = self.at(Term::choose(starts, Some(past)), at);
        let more = self.holds(fields, Op::Gt, starts, at);
        Some((self.at(Predicate::some_of(vec![longer, more]), at), asked))
    }

    /// The values of the fields that each event has of an array, as a list in `column`.
    /// No term names the fields of a row, so a copy of it keeps those of the array alone
    /// and is joined back by the row's number, which [`ROW`] holds.
    fn array_values(&mut self, flow: &mut Flow, at: ByteSpan, (name, column): (&str, &str)) {
        let number = self.at(Aggregate::new(ROW, Agg::RowNumber), at);
        self.node(flow, at, |plan| {
            plan.window(Keys::None, Order::default(), Frame::All, vec![number])
        });
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        let named = self.name("array");
        flow.plan = self.s.plan(&named, input, true);
        let mut copy = Flow::new(flow.plan.again());
        let like = format!("{}[*", stored(name));
        self.node(&mut copy, at, |plan| {
            plan.keeping(Vec::new(), vec![ROW.to_owned()], vec![like])
        });
        let row = self.at(Term::row(), at);
        self.node(&mut copy, at, |plan| {
            plan.project(vec![(column.to_owned(), row)], vec![ROW.to_owned()])
        });
        let number = self.at(Term::field(ROW, None), at);
        let keys = Keys::by(vec![(number.again(), number)], MissingKey::Drop);
        self.node(flow, at, |plan| {
            Plan::join(JoinKind::Left, plan, copy.plan, keys).clash(Clash::Right)
        });
    }

    /// The columns that [`Lowerer::asked_where_lost`] counts with, which go.
    pub(super) fn drop_counts(&mut self, flow: &mut Flow, at: ByteSpan) {
        let counts = vec![ROW.to_owned(), HELD.to_owned()];
        self.node(flow, at, |plan| plan.without(counts));
    }

    /// `array:filter()`, `array:eval()` and `array:append()`.
    pub(super) fn array_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if call.name == "array:append"
            && call.only(&["array", "values"])
            && let Some(name) = self.array(call, "array")
            && !flow.cols.lists.contains(&name)
        {
            let values: Vec<Term> = call
                .all("values")
                .iter()
                .map(|v| self.arg_value(v, &flow.cols).0)
                .collect();
            let many = u32::try_from(values.len()).unwrap_or(u32::MAX);
            // One without a value is skipped, as a list does.
            let list = self.at(Term::call("list", values), at);
            let asked = self.boxed_term(call.at, "array:append", Why::Unsupported, &flow.cols);
            let write = (asked, Written::AtGap(many));
            return self.write_fields(flow, (&name, &name), list, write, at);
        }
        let Some((name, list)) = self.array_value(call, &flow.cols) else {
            return self.box_call(call, flow, at);
        };
        if let Some(of) = self.array(call, "array")
            && call.name != "array:append"
        {
            let asked = self.asked_if_longer(call, &of, &flow.cols, at);
            if of != name {
                // Another array than the one it reads may have elements already.
                let stays = self.asked_where_lost(call, &name, flow, at);
                let counted = stays.is_some();
                let gone = Some(("eval_target", stays));
                self.write_over(flow, &name, list, (gone, asked), at);
                if counted {
                    self.drop_counts(flow, at);
                }
                return;
            }
            if let Some((longer, answer)) = asked {
                let either = Term::choose(vec![(longer, answer)], Some(list));
                let either = self.at(either, at);
                flow.cols.set_list(&name);
                return self.node(flow, at, |plan| plan.map(vec![(listed(&name), either)]));
            }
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
            // No page says that the brackets, which other functions ask for, are left out.
            || field.ends_with("[]")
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
        // `@id` has the event's identity with the place of the element.
        let id = match before.made.contains("@id") {
            _ if !self.mentions("@id") => None,
            true => Some("@id"),
            false => (!before.changed).then_some("$id"),
        };
        // So does the time that an event came in, which is read of the event itself only
        // until a stage makes a row of it.
        let came = "@ingesttimestamp";
        let ingest = (!before.changed
            && field != came
            && !before.made.contains(came)
            && self.mentions(came))
        .then(|| self.read(came, &before, at));
        let (ingest, number) = ingest.unzip();
        if before.lists.contains(&field) {
            self.split_column(flow, at, empty, (&field, id), ingest);
        } else {
            self.split_fields(flow, at, empty, (&field, id), ingest);
        }
        if let Some(number) = number {
            flow.cols.set(came, number);
        }
        if id.is_some() {
            flow.cols.set("@id", false);
        }
    }

    /// `split()` of an array that is one column. Where the list is empty, the event may be
    /// kept, and then as it is: the expand gives such a row a place, so the place and the
    /// elements are in columns of the module's own until the row is known to have one.
    /// No field of an element that the event had beside the column stays.
    fn split_column(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        empty: Choice<DropKeep>,
        (field, id): (&str, Option<&str>),
        ingest: Option<Term>,
    ) {
        let elements = self.all_elements(field, &flow.cols, at);
        self.node(flow, at, |plan| {
            plan.map(vec![(PIECES.to_owned(), elements)])
        });
        let pair = vec![(PIECES.to_owned(), PIECE.to_owned())];
        self.node(flow, at, |plan| {
            plan.expand(pair, DropKeep::Drop, empty, Maps::One)
                .with("index", PLACE)
        });
        let of = |name: &str| self.at(Term::field(name, None), at);
        let if_split = |made: Term, old: Term| {
            let size = self.at(Term::call("size", vec![of(PIECES)]), at);
            let some = self.holds(size, Op::Gt, self.whole(0, at), at);
            self.at(Term::choose(vec![(some, made)], Some(old)), at)
        };
        let name = stored(field);
        let mut set = Vec::new();
        // The place and the identity of an element win over its value.
        if field != "_index" && !(field == "@id" && id.is_some()) {
            set.push((name.clone(), if_split(of(PIECE), of(&name))));
        }
        set.push(("_index".to_owned(), if_split(of(PLACE), of("_index"))));
        if let Some(id) = id {
            let made = self.id_of_piece(id, of(PLACE), at);
            set.push(("@id".to_owned(), if_split(made, of(id))));
        }
        set.extend(ingest.map(|time| ("@ingesttimestamp".to_owned(), time)));
        let gone = [PIECES, PIECE, PLACE].map(str::to_owned).into_iter();
        let gone = gone.chain([listed(field)]).collect();
        let like = format!("{name}[*");
        self.node(flow, at, |plan| losing(plan.replace(set, gone), &like));
        flow.cols.set(field, false);
        // An event that is kept as it is has the `_index` that it had.
        let number = flow.cols.numbers.contains("_index");
        flow.cols.set("_index", number);
        flow.cols.changed = true;
        flow.cols.no_list(field);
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

    /// `split()` of an array that is a field for each element, `a[0]` or, where that is an
    /// object, `a[0].b` and so on. Where all columns of a row are shown, an event with a
    /// field inside an element is the vendor's too: its rows have that field as `a.b`, and
    /// no module can name it.
    fn split_fields(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        empty: Choice<DropKeep>,
        (field, id): (&str, Option<&str>),
        ingest: Option<Term>,
    ) {
        let json = wide::parses(&flow.cols.open).then(|| json_objects(field));
        let shown = self.shows_all(self.stage_key(at));
        self.counted(flow, at, (field, shown), json.as_deref());
        if shown {
            let inside = self.at(Term::field(INSIDE, None), at);
            let inside = self.holds(inside, Op::Eq(None), self.yes(at), at);
            let asked = self.boxed_term(at, "split", Why::Unsupported, &flow.cols);
            let asked = self.at(Term::choose(vec![(inside, asked)], None), at);
            self.node(flow, at, |plan| plan.map(vec![(FIELDS.to_owned(), asked)]));
        }
        self.array_values(flow, at, (field, HELD));
        self.split_counted(flow, at, empty, (field, id), (json, ingest));
        wide::open_split(&mut flow.cols.open, self.stage_key(at), field);
    }

    /// `true`, as a value.
    fn yes(&self, at: ByteSpan) -> Term {
        self.at(Term::constant(Constant::Bool(true)), at)
    }

    /// Counts the elements of an array in each event. A module can't ask whether a row has
    /// a field of an unknown name, but it can count the values of a row. So a copy of the
    /// row keeps the array's fields alone and loses those of one element after another:
    /// the event has the element where that leaves fewer. Where `shown`, says also whether an
    /// element has a field inside.
    fn counted(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        (field, shown): (&str, bool),
        json: Option<&str>,
    ) {
        let name = self.name("split");
        if let Some(json) = json {
            self.read_by_name(json, &flow.cols);
        }
        let plain: Vec<Term> = (0..=ELEMENTS)
            .map(|k| self.read(&field_at(field, k), &flow.cols, at).0)
            .collect();
        let number = self.at(Aggregate::new(NUMBER, Agg::RowNumber), at);
        self.node(flow, at, |plan| {
            plan.window(Keys::None, Order::default(), Frame::All, vec![number])
        });
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        flow.plan = self.s.plan(&name, input, true);

        let of = |name: &str| self.at(Term::field(name, None), at);
        let left = |k: u32| format!("$left{k}");
        let values = || {
            let row = self.at(Term::row(), at);
            self.at(Term::call("size", vec![row]), at)
        };
        let array = stored(field);
        let mut kept = vec![NUMBER.to_owned()];
        kept.extend(json.map(str::to_owned));
        let mut count = Flow::new(flow.plan.again());
        self.node(&mut count, at, |plan| {
            plan.keeping(Vec::new(), kept, vec![format!("{array}[*")])
        });
        // How many values the array starts with.
        let starts = plain.into_iter().zip(0..).map(|(value, k)| {
            let there = self.at(Predicate::present(value), at);
            (self.at(Predicate::not(there), at), self.whole(k, at))
        });
        let starts = Term::choose(
            starts.collect(),
            Some(self.whole(i64::from(ELEMENTS) + 1, at)),
        );
        let starts = (STARTS.to_owned(), self.at(starts, at));
        let mut set: Vec<_> = shown.then_some(starts).into_iter().collect();
        for k in 0..=ELEMENTS {
            set.push((left(k), values()));
            let gone = format!("{array}[{k}]*");
            self.node(&mut count, at, |plan| losing(plan.map(set), &gone));
            set = Vec::new();
        }
        self.node(&mut count, at, |plan| {
            plan.map(vec![(left(ELEMENTS + 1), values())])
        });
        let gaps = (0..=ELEMENTS).map(|k| {
            let own = self.holds(of(&left(k)), Op::Gt, of(&left(k + 1)), at);
            let mut there = vec![own];
            if let Some(json) = json {
                let size = self.at(Term::call("size", vec![of(json)]), at);
                there.push(self.holds(size, Op::Gt, self.whole(i64::from(k), at), at));
            }
            let there = self.at(Predicate::some_of(there), at);
            (
                self.at(Predicate::not(there), at),
                self.whole(i64::from(k), at),
            )
        });
        let past = self.whole(i64::from(ELEMENTS) + 1, at);
        let elements = self.at(Term::choose(gaps.collect(), Some(past)), at);
        let mut kept = vec![NUMBER.to_owned()];
        if shown {
            self.node(&mut count, at, |plan| {
                plan.map(vec![(COUNT.to_owned(), elements)])
            });
            // None has where each is a value of its own, and the event has as many values of
            // the elements as it has elements.
            let rest = (0..=ELEMENTS).map(|k| {
                let here = self.holds(of(COUNT), Op::Eq(None), self.whole(i64::from(k), at), at);
                (here, of(&left(k)))
            });
            let rest = Term::choose(rest.collect(), Some(of(&left(ELEMENTS + 1))));
            let size = self.two("subtract", of(&left(0)), self.at(rest, at), at);
            // An event without the array is kept as it is, and of its other fields such as
            // `a[1].b` only the vendor can say the names.
            let none = self.holds(of(&left(0)), Op::Eq(None), self.whole(0, at), at);
            let some = self.holds(of(COUNT), Op::Gt, self.whole(0, at), at);
            let plain = Predicate::all(vec![
                self.at(Predicate::some_of(vec![some, none]), at),
                self.holds(of(STARTS), Op::Eq(None), of(COUNT), at),
                self.holds(size, Op::Eq(None), of(COUNT), at),
            ]);
            let plain = self.at(plain, at);
            let no = self.at(Term::constant(Constant::Bool(false)), at);
            let inside = Term::choose(vec![(plain, no)], Some(self.yes(at)));
            let inside = self.at(inside, at);
            kept.push(COUNT.to_owned());
            self.node(&mut count, at, |plan| {
                plan.project(vec![(INSIDE.to_owned(), inside)], kept)
            });
        } else {
            self.node(&mut count, at, |plan| {
                plan.project(vec![(COUNT.to_owned(), elements)], kept)
            });
        }
        let keys = Keys::by(vec![(of(NUMBER), of(NUMBER))], MissingKey::Drop);
        self.node(flow, at, |plan| {
            Plan::join(JoinKind::Left, plan, count.plan, keys).clash(Clash::Right)
        });
    }

    /// A row for each element of an event that [`Self::counted`] has counted them of.
    fn split_counted(
        &self,
        flow: &mut Flow,
        at: ByteSpan,
        empty: Choice<DropKeep>,
        (field, id): (&str, Option<&str>),
        (json, ingest): (Option<String>, Option<Term>),
    ) {
        let of = |name: &str| self.at(Term::field(name, None), at);
        let count = |op, than| self.holds(of(COUNT), op, self.whole(than, at), at);
        // What an event with more elements than are read splits into is not in the module:
        // LogScale says the values, from the event.
        let longer = || count(Op::Gt, i64::from(ELEMENTS));
        // The box reads the array and no other field: one that reads the row would make the
        // parser before it ask too. An array of a JSON text may be longer than the fields
        // it wrote, so the box is given what `parseJson()` kept of it as well.
        let of_json = match json.as_deref() {
            Some(json) => of(json),
            None => self.at(Term::constant(Constant::Missing), at),
        };
        let read = vec![Argument::Of(of(HELD)), Argument::Of(of_json)];
        let mut asked = Boxed::new("split", Why::Unsupported, read);
        asked.reads = Some(Depends::Args);
        asked.same_answer = Some(Repeats::Always);
        asked.on_failure = Some(OnFailure::Missing);
        let unsaid = self.at(Term::boxed(asked), at);
        let places = (0..ELEMENTS)
            .map(|k| self.whole(i64::from(k), at))
            .collect();
        let places = self.at(Term::call("list", places), at);
        let places = vec![places, self.whole(0, at), of(COUNT)];
        let places = self.at(Term::call("slice", places), at);
        let pieces = self.at(Term::choose(vec![(longer(), unsaid)], Some(places)), at);
        self.node(flow, at, |plan| plan.map(vec![(PIECES.to_owned(), pieces)]));
        let pair = vec![(PIECES.to_owned(), PIECE.to_owned())];
        self.node(flow, at, |plan| {
            plan.expand(pair, DropKeep::Drop, empty, Maps::One)
                .with("index", PLACE)
        });

        // An event that is kept as it is, for want of the array, keeps all its fields.
        let if_split = |made: Option<Term>, old: Term| {
            let none = || self.at(Term::constant(Constant::Missing), at);
            let made = made.unwrap_or_else(none);
            self.at(Term::choose(vec![(count(Op::Gt, 0), made)], Some(old)), at)
        };
        let name = stored(field);
        let mut set = Vec::new();
        // The place and the identity of an element win over its value.
        if field != "_index" && !(field == "@id" && id.is_some()) {
            let mut values = vec![(longer(), of(PIECE))];
            for k in 0..ELEMENTS {
                let here = self.holds(of(PLACE), Op::Eq(None), self.whole(i64::from(k), at), at);
                values.push((here, self.read(&field_at(field, k), &flow.cols, at).0));
            }
            let value = self.at(Term::choose(values, None), at);
            // An object has no value of its own, and then `a` is the event's.
            let value = self.at(Term::call("coalesce", vec![value, of(&name)]), at);
            set.push((name.clone(), if_split(Some(value), of(&name))));
        }
        let old = of("_index");
        let number = self.numeric(old.again(), Ty::Any, at);
        let old = self.at(Term::call("coalesce", vec![number, old]), at);
        set.push(("_index".to_owned(), if_split(Some(of(PLACE)), old)));
        if let Some(id) = id {
            let made = self.id_of_piece(id, of(PLACE), at);
            set.push(("@id".to_owned(), if_split(Some(made), of(id))));
        }
        set.extend(ingest.map(|time| ("@ingesttimestamp".to_owned(), time)));
        for k in 0..=ELEMENTS {
            let element = stored(&field_at(field, k));
            let old = of(&element);
            set.push((element, if_split(None, old)));
        }
        // "It copies ALL fields, except the array that is split" (functions-split): no field
        // of an element stays, whatever its name, `a[0].b` and `a[17]` too.
        let mut gone = [
            PIECES, PIECE, PLACE, COUNT, INSIDE, FIELDS, NUMBER, ROW, HELD,
        ]
        .map(str::to_owned)
        .to_vec();
        gone.extend(json);
        let like = format!("{name}[*");
        self.node(flow, at, |plan| losing(plan.replace(set, gone), &like));
        flow.cols.set(field, false);
        flow.cols.set("_index", true);
        flow.cols.changed = true;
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
