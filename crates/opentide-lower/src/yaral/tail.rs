//! What comes after the rows of a query: `dedup`, `order`, `limit`, `select`,
//! `export` and the options.
//!
//! Verus: pending #5246

use std::collections::{BTreeMap, BTreeSet};

use opentide_core::ByteSpan;
use opentide_yaral::reading::{Kind, Line, Part, Query, Says};

use super::clauses::written_of;
use super::compare::one_of_reference;
use super::fields::{self, Raw, Source, Step};
use super::{Ctx, Lowering};
use crate::form::{Argument, Boxed, Choice, Constant, Keys, Limit, Order, Plan, Term, Why};
use crate::session::Session;
use crate::words::{BoxRows, Dir, MissingKey, Place};

/// A step after the rows of a query, with what it reads.
pub(super) enum After {
    /// The first rows of each group, in an order.
    Keep(u32, Keys<Term>, Order),
    /// These columns alone.
    Select(Vec<(String, Term)>),
    /// All columns but these.
    Unselect(Vec<String>),
    /// The rows sent to a table, which gets these columns beside theirs. The
    /// rows after it do not have them. The last are the columns of that name
    /// that a join with the table made, which they still have.
    Write(String, Vec<(String, Term)>, Vec<String>),
    /// A statement of `export` that is no write.
    Export(Boxed),
    /// An option that no page has.
    Option(Boxed),
    /// The option that holds back detections.
    Suppression(Boxed),
}

impl After {
    /// The rows of `plan` after this step.
    // unproved(pending #5246)
    pub(super) fn over(self, plan: Plan, at: ByteSpan) -> Plan {
        match self {
            Self::Keep(n, per, order) => plan.keep(Limit::stated(n), per, order),
            Self::Select(set) => {
                let names = set.iter().map(|(name, _)| name.clone()).collect();
                plan.project(set, names)
            }
            Self::Unselect(names) => plan.without(names),
            Self::Write(table, set, _) if set.is_empty() => plan.write(&table),
            Self::Write(table, mut set, joined) => {
                let field = |name: &str| Term::field(name, None).at(at, &[]);
                let aside = |name: &str| format!("$joined.{name}");
                let mut names: Vec<String> = set.iter().map(|(name, _)| name.clone()).collect();
                names.retain(|name| !joined.contains(name));
                names.extend(joined.iter().map(|name| aside(name)));
                set.extend(joined.iter().map(|name| (aside(name), field(name))));
                let plan = plan.map(set).at(at, &[]).write(&table).at(at, &[]);
                if joined.is_empty() {
                    return plan.without(names).at(at, &[]);
                }
                let back = joined
                    .iter()
                    .map(|name| (name.clone(), field(&aside(name))));
                plan.map(back.collect()).at(at, &[]).without(names)
            }
            Self::Export(of) => Plan::boxed(of, vec![plan], BoxRows::Each).sets(Vec::new()),
            Self::Option(of) => Plan::boxed(of, vec![plan], BoxRows::Any),
            Self::Suppression(of) => Plan::boxed(of, vec![plan], BoxRows::Some).sets(Vec::new()),
        }
        .at(at, &[])
    }
}

/// A literal `true` of an option.
pub(super) fn is_true((_, value): &(ByteSpan, String)) -> bool {
    value.eq_ignore_ascii_case("true")
}

impl Lowering<'_, '_> {
    // unproved(pending #5246)
    pub(super) fn option<'p>(
        &self,
        parts: &'p Query,
        name: &str,
    ) -> Option<&'p (ByteSpan, String)> {
        parts
            .options
            .iter()
            .filter(|o| o.name == name)
            .filter_map(|o| o.value.as_ref())
            .next_back()
    }

    /// `dedup`, `order`, `limit`, `select`, `export` and the options, each with
    /// what it reads. The plan of the rows is made after this, so that they have
    /// the columns read here.
    // unproved(pending #5246)
    pub(super) fn tail(&mut self, parts: &Query, grouped: bool) -> Vec<(After, ByteSpan)> {
        let ctx = if grouped { Ctx::Grouped } else { Ctx::Above };
        let mut steps = Vec::new();
        for section in &parts.dedup {
            let place = self.session.place(section.at);
            let per: Vec<Term> = section
                .of
                .iter()
                .map(|e| {
                    let typed = self.typed(e);
                    let key = self.value(e, ctx, 0);
                    self.search_key(key, typed, place)
                })
                .collect();
            if per.is_empty() {
                continue;
            }
            self.session.stage(section.at);
            let per = Keys::by(per, MissingKey::Same);
            steps.push((After::Keep(1, per, Order::default()), place));
        }
        let deduplicated = steps.len();
        let order = self.sorted(parts, ctx, &mut steps);
        // Before `select`, which may leave out what is sent to a table.
        for statement in &parts.export {
            self.session.stage(statement.at);
            let write = self.exported(statement, ctx);
            steps.push((write, self.session.place(statement.at)));
        }
        self.columns(parts, ctx, &mut steps);
        self.options(parts, &mut steps);
        // The page: the copies of an event are transient, and the event matches
        // as a whole. `dedup` reads the copies, and `limit` counts what is left
        // of them, each where the first sorts of those that `dedup` left.
        if self.copies() {
            let place = self.session.place(parts.at);
            let mut per: Vec<Term> = (0..self.inputs.len())
                .map(|input| self.identity(input).at(place, &[]))
                .collect();
            per.append(&mut self.shown_of_a_copy(parts, ctx, place));
            let once = After::Keep(1, Keys::by(per, MissingKey::Same), order);
            steps.insert(deduplicated, (once, place));
        }
        if ctx == Ctx::Above {
            self.keep_joined(&mut steps);
        }
        steps
    }

    /// What a row shows or writes that its event does not decide alone: its
    /// outcomes, what `export` sends, and what `select` shows, but for a list,
    /// which it shows whole. A page has a search that "captures unique
    /// combinations" of a repeated field's variable with others, so copies that
    /// show different values are a row each. An outcome counts also where
    /// `select` leaves it out, as `select` only changes what is displayed.
    // unproved(pending #5246)
    fn shown_of_a_copy(&mut self, parts: &Query, ctx: Ctx, place: ByteSpan) -> Vec<Term> {
        let mut per: Vec<Term> = (self.defined.iter())
            .map(|(name, _)| Term::field(name, None).at(place, &[]))
            .collect();
        // What a stage shows changes no row of it.
        let staged = self.staged;
        let selected = parts.select.iter().filter(|_| !staged);
        let selected: Vec<&Part> = selected
            .flat_map(|section| &section.of)
            .filter(|part| self.container(part).is_none())
            .collect();
        let sent = parts.export.iter().filter_map(|line| match &line.says {
            Says::Part(Part {
                is: Kind::Write(call),
                ..
            }) => Some(call.args.iter().filter_map(|a| a.value.as_ref())),
            _ => None,
        });
        for part in selected.into_iter().chain(sent.flatten()) {
            per.push(self.value(part, ctx, 0));
        }
        per
    }

    /// Says of each write which of its columns a join has made: after all that
    /// the query reads is read.
    // unproved(pending #5246)
    fn keep_joined(&self, steps: &mut [(After, ByteSpan)]) {
        let made: BTreeSet<String> = (self.inputs.iter().enumerate())
            .flat_map(|(input, one)| {
                let columns = one.columns().into_iter();
                columns.map(move |name| self.carried(input, &name))
            })
            .collect();
        for (step, _) in steps {
            if let After::Write(_, set, joined) = step {
                let names = set.iter().map(|(name, _)| name);
                joined.extend(names.filter(|name| made.contains(*name)).cloned());
            }
        }
    }

    /// `select` and `unselect`.
    // unproved(pending #5246)
    fn columns(&mut self, parts: &Query, ctx: Ctx, steps: &mut Vec<(After, ByteSpan)>) {
        for section in parts.select.iter().chain(&parts.unselect) {
            self.session.stage(section.at);
            if self.staged {
                self.session.leave_out(
                    section.at,
                    "what a stage shows changes no row and no variable of it",
                );
            }
        }
        if self.staged {
            return;
        }
        for section in &parts.select {
            let mut shown = BTreeSet::new();
            let mut set: Vec<(String, Term)> = Vec::new();
            for e in &section.of {
                let (name, value) = self.shown(e, ctx);
                // Two keys of one map show the map once.
                if shown.insert(name.clone()) {
                    set.push((name, value));
                }
            }
            steps.push((After::Select(set), self.session.place(section.at)));
        }
        for section in &parts.unselect {
            let names = self.left_out(&section.of, ctx);
            steps.push((After::Unselect(names), self.session.place(section.at)));
        }
    }

    /// The columns that `unselect` names. Of a map or a repeated field they are
    /// the whole and those that the query made of its keys and elements.
    // unproved(pending #5246)
    fn left_out(&mut self, of: &[Part], ctx: Ctx) -> Vec<String> {
        let mut names = Vec::new();
        let mut fields = BTreeSet::new();
        for e in of {
            let whole = self.container(e).or_else(|| self.locate(e));
            match (whole, &e.is) {
                (Some((input, path)), _) if ctx == Ctx::Above => {
                    fields.insert((input, fields::written(&path.steps)));
                }
                // A field that no group has is no column of theirs, and one of an
                // event that nothing reads is none at all.
                (_, Kind::Field(path)) => {
                    names.extend(self.grouped_by(path).map(str::to_owned));
                }
                _ => names.push(self.column_name(e)),
            }
        }
        for (input, one) in self.inputs.iter().enumerate() {
            for name in one.columns() {
                let whole = (input, fields::without_places(&name));
                if name != whole.1 && fields.contains(&whole) {
                    names.push(self.carried(input, &name));
                }
            }
        }
        names.extend(
            fields
                .iter()
                .map(|(input, name)| self.carried(*input, name)),
        );
        names
    }

    /// Whether `select` has a column twice: one it writes twice, or one path of
    /// two events, which would have one name.
    // unproved(pending #5246)
    pub(super) fn selects_twice(&mut self, of: &[Part], grouped: bool) -> bool {
        let mut columns = BTreeSet::new();
        let mut owners: BTreeMap<String, Option<&str>> = BTreeMap::new();
        for e in of {
            let written = self.column_name(e);
            let shown = match self.container(e).filter(|_| !grouped) {
                Some((_, path)) => fields::written(&path.steps),
                None => written.clone(),
            };
            // What is no field, such as an outcome variable, is of no event.
            let owner = match &e.is {
                Kind::Field(path) => Some(path.of.as_str()),
                _ => None,
            };
            if !columns.insert(written) || *owners.entry(shown).or_insert(owner) != owner {
                return true;
            }
        }
        false
    }

    /// `order` and `limit`. Gives the order that a `limit` cuts, or none.
    // unproved(pending #5246)
    fn sorted(&mut self, parts: &Query, ctx: Ctx, steps: &mut Vec<(After, ByteSpan)>) -> Order {
        let mut order = Vec::new();
        let mut cut = Vec::new();
        for section in &parts.order {
            // Nothing is read for a sort that is left out: a repeated field
            // read here is a row for each of its values.
            if parts.limit.is_empty() {
                if !parts.limit_unsaid {
                    self.session.stage(section.at);
                    self.session
                        .leave_out(section.at, "a sort that nothing cuts changes no row");
                }
                continue;
            }
            for (value, down) in &section.by {
                let term = self.value(value, ctx, 0);
                let dir = if *down { Dir::Desc } else { Dir::Asc };
                cut.push((term.again(), Choice::of(dir), Choice::of(Place::Last)));
                order.push((term, Choice::of(dir), Choice::of(Place::Last)));
            }
        }
        for section in &parts.limit {
            // More rows than a module can say is all of them.
            self.session.stage(section.at);
            let sort = Order(std::mem::take(&mut order));
            let place = self.session.place(section.at);
            steps.push((After::Keep(section.most, Keys::None, sort), place));
        }
        Order(cut)
    }

    /// The options that a module says something of.
    // unproved(pending #5246)
    fn options(&mut self, parts: &Query, steps: &mut Vec<(After, ByteSpan)>) {
        // One the page does not have may do anything.
        for option in &parts.options {
            if matches!(
                option.name.as_str(),
                "allow_zero_values" | "suppression_window"
            ) {
                continue;
            }
            self.session.stage(option.at);
            let at = self.session.place(option.at);
            let text = self.session.written(option.at);
            let args = vec![Argument::Of(Term::text(text).at(at, &[]))];
            let of = Boxed::new("options", Why::Unresolved, args);
            steps.push((After::Option(of), at));
        }
        if let Some((at, value)) = self.option(parts, "suppression_window") {
            self.session.stage(*at);
            let at = self.session.place(*at);
            let of = Boxed::new(
                "options.suppression_window",
                Why::Unsupported,
                vec![Argument::Of(Term::text(value).at(at, &[]))],
            );
            steps.push((After::Suppression(of), at));
        }
    }

    /// A column that `select` shows, and its value.
    ///
    /// Of a map and of a repeated field the page returns the whole, also where
    /// one key or place is written, and what is shown changes no search. So it
    /// is read of the event itself and not of a copy with one element.
    // unproved(pending #5246)
    fn shown(&mut self, e: &Part, ctx: Ctx) -> (String, Term) {
        let name = self.column_name(e);
        let Some((input, path)) = self.container(e).filter(|_| ctx == Ctx::Above) else {
            return (name, self.value(e, ctx, 0));
        };
        let place = self.session.place(e.at);
        let value = match self.inputs.get_mut(input) {
            Some(one) => {
                if one.source == Source::Graph {
                    one.table.insert(one_of_reference(&path));
                }
                let column = one.whole(&path, place);
                self.named(input, &column, ctx)
            }
            None => Term::constant(Constant::Missing),
        };
        (fields::written(&path.steps), value.at(place, &[]))
    }

    /// The input and the path of the whole map or repeated field that a field
    /// of an event or an entity reads a part of, or nothing where it reads none.
    // unproved(pending #5246)
    fn container(&mut self, e: &Part) -> Option<(usize, fields::Path)> {
        let (input, path) = self.locate(e)?;
        let source = &self.inputs.get(input)?.source;
        // A column of a stage or a table is no list, whatever an event has by
        // that name.
        if matches!(source, Source::Stage(_) | Source::Table(_)) {
            return None;
        }
        let names: Vec<Raw> = path
            .steps
            .iter()
            .take_while(|s| !matches!(s, Step::Label(_) | Step::Key(_)))
            .filter_map(|s| match s {
                Step::Field { name, .. } => Some(Raw::Name(name.clone())),
                _ => None,
            })
            .collect();
        let root = match source {
            Source::Graph => fields::Root::Entity,
            Source::Detections => fields::Root::Detection,
            _ => fields::Root::Event,
        };
        let whole = fields::walk(root, &names);
        let part = whole.steps.len() != path.steps.len() || whole.repeats();
        part.then_some((input, whole))
    }

    /// The column that `select` and `unselect` name.
    // unproved(pending #5246)
    pub(super) fn column_name(&self, e: &Part) -> String {
        match &e.is {
            Kind::Field(path) => self
                .grouped_by(path)
                .map_or_else(|| written_of(path), str::to_owned),
            _ => written_alone(self.session, e),
        }
    }

    /// `%table.write_row(column: value)`: the rows, with the values beside them
    /// under the table's names while they are sent.
    // unproved(pending #5246)
    fn exported(&mut self, statement: &Line, ctx: Ctx) -> After {
        // A call in parentheses is no write.
        let call = match &statement.says {
            Says::Part(Part {
                at,
                is: Kind::Write(call),
            }) if *at == statement.at => Some(call),
            _ => None,
        };
        let writes = call.is_some_and(|c| c.function.eq_ignore_ascii_case("write_row"));
        let (Some(call), true) = (call, writes) else {
            let at = self.session.place(statement.at);
            let text = self.session.written(statement.at);
            let args = vec![Argument::Of(Term::text(text).at(at, &[]))];
            return After::Export(Boxed::new("export", Why::Unsupported, args));
        };
        let table = &call.table;
        let set: Vec<(String, Term)> = call
            .args
            .iter()
            .filter_map(|argument| Some((argument.name.as_ref(), argument.value.as_ref()?)))
            .map(|(name, value)| {
                let name = name.cloned().unwrap_or_else(|| self.column_name(value));
                (format!("%{table}.{name}"), self.value(value, ctx, 0))
            })
            .collect();
        After::Write(table.clone(), set, Vec::new())
    }
}

/// The text of what is no field, as a column's name.
fn written_alone(session: &Session<'_>, e: &Part) -> String {
    session.written(e.at).trim_start_matches('$').to_owned()
}
