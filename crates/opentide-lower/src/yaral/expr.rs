//! Values and tests of an expression, over one variable's input, over a join,
//! or over the groups.
//!
//! Verus: pending #5246

use std::slice;

use opentide_core::ByteSpan;
use opentide_yaral::reading::{Call, Kind, Operator, Part, Path, Sign, Write};

use super::aggs::AGGREGATES;
use super::compare::one_of_reference;
use super::fields::{self, Raw, Source, Zero};
use super::shape::{HIGH, height};
use super::{Ctx, Lowering, NEST, walk};
use crate::form::{Argument, Boxed, Constant, Duration, Op, Predicate, Term, Why};
use crate::profile::Lowers;
use crate::seal::Connective;
use crate::words::Truth;

/// The most items of an array that is lowered.
const ITEMS: usize = 1000;

/// The parts of a chain of `and`, or the part itself where it is none.
// unproved(pending #5246)
pub(super) fn conjuncts_of(part: &Part) -> &[Part] {
    match &part.is {
        Kind::And(parts) => parts,
        _ => slice::from_ref(part),
    }
}

/// A field or a variable as itself, where the reader gives it as
/// [`Kind::Deep`] for being in [`opentide_yaral::reading::DEEPEST`] others: that has it alone,
/// where the query writes it. The path of an `any` can be so deep where the
/// `any` is not.
// unproved(pending #5246)
pub(super) fn itself(part: &Part) -> &Part {
    match &part.is {
        Kind::Deep(parts, _) => parts
            .first()
            .filter(|p| p.at == part.at && matches!(p.is, Kind::Field(_) | Kind::Variable(_)))
            .unwrap_or(part),
        _ => part,
    }
}

// unproved(pending #5246)
pub(super) fn regex_literal(part: &Part) -> Option<&String> {
    match &part.is {
        Kind::Regex(pattern) => Some(pattern),
        _ => None,
    }
}

/// Whether the text of `part` is a constant.
// unproved(pending #5246)
pub(super) fn is_literal(part: &Part) -> bool {
    match &part.is {
        Kind::Text(_)
        | Kind::Regex(_)
        | Kind::Int(_)
        | Kind::Real(_)
        | Kind::Duration(_)
        | Kind::Bool(_) => true,
        // A number past what the pages have, which has no parts.
        Kind::Broken(parts) => parts.is_empty(),
        _ => false,
    }
}

impl Lowering<'_, '_> {
    /// Says of every `and`, `or` and `not` in an expression where it is and
    /// where its parts are, before anything is made of it.
    // unproved(pending #5246)
    pub(super) fn tell(&mut self, expr: &Part, depth: u32) {
        if depth >= NEST {
            return;
        }
        let at = expr.at;
        match &expr.is {
            Kind::And(parts) | Kind::Or(parts) => {
                let what = match expr.is {
                    Kind::And(_) => Connective::All,
                    _ => Connective::Any,
                };
                let places: Vec<ByteSpan> = parts.iter().map(|p| p.at).collect();
                self.session.connective(at, what, &places);
                for part in parts {
                    self.tell(part, depth + 1);
                }
            }
            Kind::Not(of) => {
                self.session.connective(at, Connective::Not, &[of.at]);
                self.tell(of, depth + 1);
            }
            // Parts of a call or of an `if` may hold connectives too. An
            // argument is a level below the list of arguments, and a named one
            // a level below its name and value.
            Kind::Call(Call { args, .. }) | Kind::Write(Write { args, .. }) => {
                for argument in args {
                    if let Some(value) = &argument.value {
                        let below = if argument.name.is_some() { 3 } else { 2 };
                        self.tell(value, depth + below);
                    }
                }
            }
            // The list of `any of [..]` is a level of its own.
            Kind::Of(_, parts) => {
                for part in parts {
                    self.tell(part, depth + 2);
                }
            }
            Kind::If(parts) | Kind::Array(parts) | Kind::Broken(parts) | Kind::Deep(parts, _) => {
                for part in parts {
                    self.tell(part, depth + 1);
                }
            }
            Kind::Compare(left, _, right, _) | Kind::In(left, _, right, _) => {
                self.tell(left, depth + 1);
                self.tell(right, depth + 1);
            }
            Kind::Math(first, rest) => {
                self.tell(first, depth + 1);
                for (_, part) in rest {
                    self.tell(part, depth + 1);
                }
            }
            Kind::Minus(of) | Kind::Each(_, of) => self.tell(of, depth + 1),
            Kind::Field(_)
            | Kind::Column(..)
            | Kind::Variable(_)
            | Kind::Count(_)
            | Kind::Bound(_)
            | Kind::Word(_)
            | Kind::List(_)
            | Kind::Text(_)
            | Kind::Regex(_)
            | Kind::Int(_)
            | Kind::Real(_)
            | Kind::Duration(_)
            | Kind::Bool(_) => {}
        }
    }

    /// A predicate.
    // unproved(pending #5246)
    pub(super) fn truth(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let at = expr.at;
        if depth >= NEST {
            let term = self.boxed_deep(expr, ctx);
            return Predicate::truth(term).at(self.session.place(at), self.session.via());
        }
        if !matches!(ctx, Ctx::Below(_) | Ctx::Where { .. })
            && let Some(made) = self.existence(expr, ctx)
        {
            return made;
        }
        let made = match &expr.is {
            Kind::And(parts) => {
                let parts = parts
                    .iter()
                    .map(|p| self.truth(p, ctx, depth + 1))
                    .collect();
                Predicate::all(parts)
            }
            Kind::Or(parts) => {
                let parts = parts
                    .iter()
                    .map(|p| self.truth(p, ctx, depth + 1))
                    .collect();
                Predicate::some_of(parts)
            }
            Kind::Not(of) => {
                // Every value has a zero, so `not` is two-valued.
                let of = self.truth(of, ctx, depth + 1);
                let settled = Predicate::settle(of).at(self.session.place(at), self.session.via());
                Predicate::not(settled)
            }
            Kind::Compare(..) => self.comparison(expr, ctx, depth),
            Kind::In(..) => self.within_list(expr, ctx, depth),
            Kind::Call(call) => self.call_truth(expr, call, ctx, depth),
            Kind::Bool(true) => Predicate::literal(Truth::True),
            Kind::Bool(false) => Predicate::literal(Truth::False),
            Kind::Of(..) => self.of_truth(expr, ctx, depth),
            _ => {
                let value = self.value(expr, ctx, depth + 1);
                Predicate::truth(value)
            }
        };
        made.at(self.session.place(at), self.session.via())
    }

    /// A test nobody here lowers.
    pub(super) fn boxed_truth(&mut self, expr: &Part, ctx: Ctx) -> Predicate {
        self.boxed_as(expr, "yaral", ctx)
    }

    /// A test nobody here lowers, whose reason has a name.
    // unproved(pending #5246)
    pub(super) fn boxed_as(&mut self, expr: &Part, name: &str, ctx: Ctx) -> Predicate {
        let at = expr.at;
        let term = self.boxed_term(expr, name, Why::Unsupported, ctx);
        Predicate::truth(term).at(self.session.place(at), self.session.via())
    }

    /// A value.
    // unproved(pending #5246)
    pub(super) fn value(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Term {
        let at = expr.at;
        if depth >= NEST {
            return self.boxed_deep(expr, ctx);
        }
        if let Some((found, element)) = &self.quantified
            && *found == at
        {
            return element.again();
        }
        let made = match &expr.is {
            Kind::Text(_)
            | Kind::Regex(_)
            | Kind::Int(_)
            | Kind::Real(_)
            | Kind::Duration(_)
            | Kind::Bool(_) => return self.literal(expr, ctx),
            Kind::Field(_) | Kind::Column(..) => {
                return self.field(expr, ctx, false);
            }
            Kind::Variable(name) => return self.variable(expr, name, ctx),
            Kind::Count(name) => {
                return self.count_of(name, at, ctx);
            }
            Kind::Call(call) => return self.call_value(expr, call, ctx, depth),
            Kind::Math(first, rest) => return self.arithmetic(expr, first, rest, ctx, depth),
            Kind::Minus(of) => {
                let of = self.value(of, ctx, depth + 1);
                Term::call(
                    "subtract",
                    vec![
                        Term::constant(Constant::Int(0))
                            .at(self.session.place(at), self.session.via()),
                        of,
                    ],
                )
            }
            // `!a` is no value, as `not a` is.
            Kind::Not(_) if self.session.written(at).starts_with('!') => {
                return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
            }
            Kind::If(parts) => return self.conditional(expr, parts, ctx, depth),
            Kind::And(_) | Kind::Or(_) | Kind::Not(_) | Kind::Compare(..) | Kind::In(..) => {
                let of = self.truth(expr, ctx, depth + 1);
                Term::bool(of)
            }
            Kind::Bound(start) => {
                let name = if *start { "window_start" } else { "window_end" };
                Term::field(name, None)
            }
            // One of more items is a box as a whole, with its text: never a
            // list of the first of them.
            Kind::Array(items) if items.len() <= ITEMS => {
                let items = items
                    .iter()
                    .map(|i| self.value(i, ctx, depth + 1))
                    .collect();
                Term::call("list", items)
            }
            _ => return self.boxed_term(expr, "yaral", Why::Unsupported, ctx),
        };
        made.at(self.session.place(at), self.session.via())
    }

    // unproved(pending #5246)
    pub(super) fn literal(&mut self, expr: &Part, ctx: Ctx) -> Term {
        let at = expr.at;
        let constant = match &expr.is {
            Kind::Text(texts) => return self.text_of(texts, at),
            Kind::Int(n) => Some(Constant::Int(*n)),
            Kind::Real(x) => Some(Constant::Real(*x)),
            Kind::Regex(pattern) => Some(Constant::Text(pattern.clone())),
            Kind::Duration(s) => Some(Constant::Duration(Duration::seconds(*s))),
            Kind::Bool(b) => Some(Constant::Bool(*b)),
            _ => None,
        };
        match constant {
            Some(constant) => {
                Term::constant(constant).at(self.session.place(at), self.session.via())
            }
            None => self.boxed_term(expr, "yaral", Why::Unsupported, ctx),
        }
    }

    /// A field read, or a data table's column.
    // unproved(pending #5246)
    pub(super) fn field(&mut self, expr: &Part, ctx: Ctx, whole: bool) -> Term {
        let at = expr.at;
        if ctx == Ctx::Grouped {
            // A group has the fields that `match` names and no other, and one
            // value of each, not a list.
            return match &expr.is {
                Kind::Field(path) if !whole && let Some(column) = self.grouped_by(path) => {
                    Term::field(column, None).at(self.session.place(at), self.session.via())
                }
                _ => self.boxed_term(expr, "yaral.grouped_field", Why::Unsupported, ctx),
            };
        }
        match self.locate(expr) {
            Some((input, path)) => self.column(input, &path, whole, at, ctx),
            None => self.boxed_term(expr, "yaral", Why::Unsupported, ctx),
        }
    }

    /// The input and the typed path a field expression reads.
    // unproved(pending #5246)
    pub(super) fn locate(&mut self, expr: &Part) -> Option<(usize, fields::Path)> {
        match &expr.is {
            Kind::Field(Path { of, steps, known }) => {
                // A key with an escape that no page has names no field.
                if !known {
                    return None;
                }
                if of.is_empty() {
                    let (root, raw) = fields::root_of(steps);
                    let input = self.input_named("")?;
                    let path = fields::walk(root, raw);
                    Some((input, path))
                } else {
                    let input = self.input_named(of)?;
                    let (root, raw) = fields::root_of(steps);
                    let raw = self.strip_graph(input, raw);
                    let path = fields::walk(root, &raw);
                    Some((input, path))
                }
            }
            Kind::Column(table, column) => {
                let input = self.input_named(&format!("%{table}"))?;
                Some((
                    input,
                    fields::Path {
                        steps: vec![fields::Step::Field {
                            name: column.clone(),
                            repeated: false,
                        }],
                        zero: Zero::Open,
                        list: false,
                    },
                ))
            }
            _ => None,
        }
    }

    /// `graph.` is the source, not a field of the entity.
    pub(super) fn strip_graph(&self, input: usize, raw: &[Raw]) -> Vec<Raw> {
        let graph = self
            .inputs
            .get(input)
            .is_some_and(|i| i.source == Source::Graph);
        match raw.first() {
            Some(Raw::Name(n)) if graph && n == "graph" && raw.len() > 1 => {
                raw.get(1..).unwrap_or_default().to_vec()
            }
            _ => raw.to_vec(),
        }
    }

    /// The column of a path of an input.
    pub(super) fn column(
        &mut self,
        input: usize,
        path: &fields::Path,
        whole: bool,
        at: ByteSpan,
        ctx: Ctx,
    ) -> Term {
        let place = self.session.place(at);
        let Some(one) = self.inputs.get(input) else {
            return Term::constant(Constant::Missing).at(place, self.session.via());
        };
        // The event's own id and time are module columns.
        let own = one.source == Source::Events || one.source == Source::Detections;
        let written = fields::written(&path.steps);
        if own {
            let special = match written.as_str() {
                "metadata.id" => Some(("$id", false)),
                "metadata.event_timestamp" => Some(("$time", false)),
                "metadata.event_timestamp.seconds" => Some(("$time", true)),
                _ => None,
            };
            if let Some((name, seconds)) = special {
                let mut column = self.named(input, name, ctx).at(place, self.session.via());
                if seconds {
                    column = epoch_seconds(column).at(place, self.session.via());
                }
                // A field of an event that is not there reads as its zero.
                let zero = match (seconds, name) {
                    _ if !self.optional.contains(&input) || !matches!(ctx, Ctx::Above) => None,
                    (true, _) => Some(Term::constant(Constant::Int(0))),
                    (false, "$id") => Some(Term::text("")),
                    _ => None,
                };
                return match zero {
                    Some(zero) => Term::call("coalesce", vec![column, zero.at(place, &[])])
                        .at(place, self.session.via()),
                    None => column,
                };
            }
        }
        if let Source::Stage(stage) = &one.source {
            let bound = matches!(written.as_str(), "window_start" | "window_end");
            let windowed = self.stage_window(one).is_some();
            // The page: a stage has its match and outcome variables, and its
            // window. One that groups by a path of two events has a column of
            // each, and the path alone names neither.
            let columns = self.stages.get(stage).map(|s| &s.columns);
            let there = columns.is_some_and(|c| c.contains_key(&written));
            if !(there || bound && windowed) {
                let what = vec![Argument::Of(Term::text(&written))];
                let of = Boxed::new("yaral.stage_field", Why::Unresolved, what);
                return Term::boxed(of).at(place, self.session.via());
            }
            self.inputs[input].table.insert(written.clone());
            let column = self
                .named(input, &written, ctx)
                .at(place, self.session.via());
            return if bound && windowed {
                // The page: whole seconds since the epoch.
                epoch_seconds(column).at(place, self.session.via())
            } else {
                column
            };
        }
        let name = match one.source {
            // A reference has the columns the query reads.
            Source::Graph | Source::Table(_) => {
                let column = one_of_reference(path);
                let one = &mut self.inputs[input];
                one.table.insert(column);
                one.read(self.profile, path, whole, place)
            }
            _ => self.inputs[input].read(self.profile, path, whole, place),
        };
        self.named(input, &name, ctx).at(place, self.session.via())
    }

    /// The column `name` of an input, where `ctx` reads it from.
    pub(super) fn named(&self, input: usize, name: &str, ctx: Ctx) -> Term {
        let prefixed = match ctx {
            Ctx::Below(_) => name.to_owned(),
            _ => self.carried(input, name),
        };
        let side = match ctx {
            Ctx::Where { right } => Some(if input == right { "right" } else { "left" }),
            _ => None,
        };
        Term::field(&prefixed, side)
    }

    /// What the column `name` of an input is named above the join, if there is
    /// one.
    // unproved(pending #5246)
    pub(super) fn carried(&self, input: usize, name: &str) -> String {
        match self.inputs.get(input) {
            Some(one) if self.inputs.len() > 1 && !name.starts_with("$ph.") => {
                format!("{}.{name}", one.shown)
            }
            _ => name.to_owned(),
        }
    }

    // unproved(pending #5246)
    pub(super) fn variable(&mut self, expr: &Part, name: &str, ctx: Ctx) -> Term {
        let at = expr.at;
        let place = self.session.place(at);
        if self.outcomes.contains(name)
            && (matches!(ctx, Ctx::Grouped) || (self.rows && self.defined.contains_key(name)))
        {
            return Term::field(name, None).at(place, self.session.via());
        }
        if let Some(found) = self.placeholders.get(name) {
            if matches!(ctx, Ctx::Grouped) {
                if self.keys.contains(name) {
                    return Term::field(name, None).at(place, self.session.via());
                }
            } else {
                let input = match ctx {
                    Ctx::Below(one) => one,
                    // Another one that has it may be joined later than this.
                    Ctx::Where { right } if found.inputs.contains(&right) => right,
                    Ctx::Where { .. } | Ctx::Above | Ctx::Grouped => {
                        found.inputs.first().copied().unwrap_or(0)
                    }
                };
                let column = format!("$ph.{name}");
                return self
                    .named(input, &column, ctx)
                    .at(place, self.session.via());
            }
        }
        self.boxed_term(expr, "yaral", Why::Unresolved, ctx)
    }

    // unproved(pending #5246)
    pub(super) fn conditional(
        &mut self,
        expr: &Part,
        parts: &[Part],
        ctx: Ctx,
        depth: u32,
    ) -> Term {
        let at = expr.at;
        let [when, then, rest @ ..] = parts else {
            return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
        };
        if rest.len() > 1 {
            return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
        }
        let when = self.truth(when, ctx, depth + 1);
        let then = self.value(then, ctx, depth + 1);
        let otherwise = match rest.first() {
            Some(other) => self.value(other, ctx, depth + 1),
            // The default is the zero value: 0 for a number.
            None => Term::constant(Constant::Int(0)).at(self.session.place(at), self.session.via()),
        };
        Term::choose(vec![(when, then)], Some(otherwise))
            .at(self.session.place(at), self.session.via())
    }

    // unproved(pending #5246)
    pub(super) fn arithmetic(
        &mut self,
        expr: &Part,
        first: &Part,
        rest: &[(Operator, Part)],
        ctx: Ctx,
        depth: u32,
    ) -> Term {
        let at = expr.at;
        // Forty operands: the first and what follows each operator.
        if rest.len() >= 40 {
            return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
        }
        let mut all = self.value(first, ctx, depth + 1);
        for (operator, part) in rest {
            let part = self.value(part, ctx, depth + 1);
            let name = match operator {
                Operator::Add => "add",
                Operator::Subtract => "subtract",
                Operator::Multiply => "multiply",
                Operator::Divide => "divide",
                Operator::Modulo => "modulo",
            };
            all = Term::call(name, vec![all, part]);
            all = match name {
                // A quotient is a float: `(2/1)` is how the page makes one.
                "divide" => all.with("result", "real"),
                "modulo" => all.with("result", "truncate"),
                _ => all,
            };
            all = all.at(self.session.place(at), self.session.via());
        }
        if height(all.draft()) > HIGH {
            return self.boxed_term(expr, "yaral.nesting", Why::Unsupported, ctx);
        }
        all
    }

    /// `any` or `all` of a path around the test that reads it, over every
    /// repeated level.
    // unproved(pending #5246)
    pub(super) fn quantify(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Option<Predicate> {
        if self.quantified_inside(expr) {
            return None;
        }
        let (at, all, path) = walk(expr).find_map(|p| match &p.is {
            Kind::Each(all, path) => Some((p.at, *all, path)),
            _ => None,
        })?;
        let path = itself(path);
        if !matches!(path.is, Kind::Field(_)) {
            return None;
        }
        let (input, path) = self.locate(path)?;
        let place = self.session.place(at);
        let made = self.levels(input, &path, place, ctx)?;
        let levels = made.levels;
        let saved = self.quantified.replace((at, made.leaf));
        let body = self.test_of(expr, ctx, depth);
        self.quantified = saved;
        // The outermost level is the test as the query writes it.
        let whole = self.session.place(expr.at);
        let over = |levels: &[(Term, String)], body: Predicate, padded: bool| {
            let mut body = body;
            for (level, (list_term, element)) in levels.iter().enumerate().rev() {
                let list_term = if padded {
                    let zero = made
                        .zero
                        .term(self.profile)
                        .unwrap_or_else(|| Term::constant(Constant::Missing));
                    let empty = Predicate::test(
                        Term::call("size", vec![list_term.again()]).at(place, &[]),
                        Op::Eq(None),
                        vec![Term::constant(Constant::Int(0)).at(place, &[])],
                        Truth::False,
                    )
                    .at(place, &[]);
                    Term::choose(
                        vec![(
                            empty,
                            Term::call("list", vec![zero.at(place, &[])]).at(place, &[]),
                        )],
                        Some(list_term.again()),
                    )
                    .at(place, &[])
                } else {
                    list_term.again()
                };
                body = if all {
                    Predicate::every(list_term, element, body)
                } else {
                    Predicate::some(list_term, element, body)
                }
                .at(if level == 0 { whole } else { place }, &[]);
            }
            body
        };
        // Where the path itself is beside a text, an empty one that is not that
        // text changes neither: `any` finds nothing in it, and `all` nothing
        // against it.
        if matches!(made.zero, Zero::Text) && asks_for_a_text(expr, all) {
            return Some(over(&levels, body, false));
        }
        let again = body.again();
        let plain = over(&levels, body, false);
        let padded = over(&levels, again, true);
        Some(Predicate::open(
            &self.profile.unknown("empty_list"),
            plain,
            padded,
        ))
    }

    /// The repeated levels of a path, or nothing where it has none or there are
    /// groups, which have no lists of an event.
    pub(super) fn levels(
        &mut self,
        input: usize,
        path: &fields::Path,
        place: ByteSpan,
        ctx: Ctx,
    ) -> Option<fields::Quantified> {
        if ctx == Ctx::Grouped {
            return None;
        }
        let one = self.inputs.get_mut(input)?;
        let mut made = one.quantified(self.profile, path, place);
        // The column of the outermost list is where the join reads it.
        let (list_term, _) = made.levels.first_mut()?;
        let outer = crate::form::under(list_term.draft(), "field").and_then(|f| match &f.kind {
            opentide_mir::Kind::Str(name) => Some(name.clone()),
            _ => None,
        });
        if let Some(outer) = outer {
            *list_term = self.named(input, &outer, ctx).at(place, self.session.via());
        }
        Some(made)
    }

    /// The test a comparison, a list test or a call makes, with the quantified
    /// path standing for one element.
    // unproved(pending #5246)
    pub(super) fn test_of(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        match &expr.is {
            Kind::Compare(..) => self.comparison_of(expr, ctx, depth),
            Kind::In(..) => self.within_of(expr, ctx, depth),
            Kind::Call(call) => self.call_truth_of(expr, call, ctx, depth),
            _ => self.boxed_truth(expr, ctx),
        }
    }

    // unproved(pending #5246)
    pub(super) fn has_quantifier(expr: &Part) -> bool {
        walk(expr).any(|p| matches!(p.is, Kind::Each(..)))
    }

    /// Whether an `any` or `all` in a test is not one the test itself reads: it
    /// is of a test inside it, which what is around can turn round, or of what
    /// an aggregate reads, over the rows of a group where no element stands.
    /// A quantifier around this test would then say something else.
    // unproved(pending #5246)
    fn quantified_inside(&self, expr: &Part) -> bool {
        walk(expr).enumerate().any(|(n, part)| match &part.is {
            Kind::Call(call) if AGGREGATES.contains(&call.name.as_str()) => {
                Self::has_quantifier(part)
            }
            // The first part is the test itself.
            Kind::Call(call) => {
                let row = self.profile.row("function", &call.name);
                n > 0
                    && row.is_some_and(|row| matches!(row.lowers, Lowers::Test(_)))
                    && Self::has_quantifier(part)
                    && !only_asks_whether(expr, part)
            }
            Kind::Compare(..) | Kind::In(..) => {
                n > 0 && Self::has_quantifier(part) && !only_asks_whether(expr, part)
            }
            Kind::And(_) | Kind::Or(_) | Kind::Not(_) | Kind::Of(..) => {
                n > 0 && Self::has_quantifier(part)
            }
            Kind::If(of) => of.first().is_some_and(Self::has_quantifier),
            _ => false,
        })
    }
}

/// Whether a test is `inside = true` or `inside != false`, which says what
/// `inside` alone does.
// unproved(pending #5246)
fn only_asks_whether(test: &Part, inside: &Part) -> bool {
    let Kind::Compare(left, sign, right, _) = &test.is else {
        return false;
    };
    let same = match sign {
        Sign::Eq => true,
        Sign::Ne => false,
        _ => return false,
    };
    let is_inside = |side: &Part| itself(side).at == inside.at;
    let says = |side: &Part| matches!(side.is, Kind::Bool(truth) if truth == same);
    is_inside(left) && says(right) || is_inside(right) && says(left)
}

/// A time as whole seconds since the epoch.
fn epoch_seconds(time: Term) -> Term {
    Term::call("cast", vec![time])
        .with("to", "int")
        .with("unit", "1s")
}

/// Whether a quantified test is `any … = "text"` or `all … != "text"`, of a
/// text that is not empty, with the `any` or `all` itself as the other side.
/// Around the path, a call can make a text of its own from an empty one, such
/// as `strings.coalesce(any $e.a, "x")`, so the empty list is open there.
// unproved(pending #5246)
fn asks_for_a_text(expr: &Part, all: bool) -> bool {
    let Kind::Compare(left, sign, right, _) = &expr.is else {
        return false;
    };
    let wanted = if all { Sign::Ne } else { Sign::Eq };
    let each = |side: &Part| matches!(side.is, Kind::Each(..));
    let text = |side: &Part| super::funcs::string_of(side).is_some_and(|t| !t.is_empty());
    *sign == wanted && (each(left) && text(right) || each(right) && text(left))
}
