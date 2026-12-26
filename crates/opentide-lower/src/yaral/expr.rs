//! Values and tests of an expression, over one variable's input, over a join,
//! or over the groups.
//!
//! Verus: pending #5246

use std::slice;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
use opentide_yaral::reading::{Call, Kind, Operator, Part, Path, Sign, Write};
use vstd::prelude::*;

use super::compare::one_of_reference;
use super::fields::{self, Raw, Source, Zero};
#[cfg(verus_keep_ghost)]
use super::fields::{column_name, has, input_extends, lemma_placed};
use super::kinds::{behind, is_aggregate};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, Read};
use super::shape::{HIGH, height};
#[cfg(verus_keep_ghost)]
use super::stands::{
    among, among_inputs, binding, cell, column_told, entity_again, extends, field_told,
    graph_input, lemma_extends_itself, lemma_extends_twice, lemma_field_told, lemma_field_worth,
    lemma_kept, lemma_nowhere_told, lemma_own_told, lemma_read_told, lemma_stage_told, located,
    nowhere, one_step, other_than, row_cell, shown_name, side_of, stands, typed_here,
    variable_stands, windowed,
};
use super::{Ctx, Lowering, NEST, walk};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Duration, Op, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
use crate::seal::Connective;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::Truth;

/// The most items of an array that is lowered.
const ITEMS: usize = 1000;

/// The parts of a chain of `and`, or the part itself where it is none.
// unproved(library): vstd has no specification of `slice::from_ref`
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
#[verus_spec(r =>
    ensures
        *r == itself_of(*part),
)]
#[expect(clippy::collapsible_if, reason = "the prover takes no let chain")]
pub(super) fn itself(part: &Part) -> &Part {
    if let Kind::Deep(parts, _) = &part.is {
        if !parts.is_empty() {
            let one = &parts[0];
            if one.at.start == part.at.start
                && one.at.end == part.at.end
                && matches!(one.is, Kind::Field(_) | Kind::Variable(_))
            {
                return one;
            }
        }
    }
    part
}

#[verus_spec(r =>
    ensures
        match r {
            Some(pattern) => meaning::as_regex(part.is) == Some(pattern@),
            None => meaning::as_regex(part.is) is None,
        },
)]
pub(super) fn regex_literal(part: &Part) -> Option<&String> {
    match &part.is {
        Kind::Regex(pattern) => Some(pattern),
        _ => None,
    }
}

/// Whether the text of `part` is a constant.
#[verus_spec(r =>
    ensures
        r == constant(*part),
)]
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

verus! {

/// What [`itself`] gives.
pub open spec fn itself_of(part: Part) -> Part {
    match part.is {
        Kind::Deep(parts, _) => if parts@.len() > 0 && parts@[0].at == part.at && (
        parts@[0].is is Field || parts@[0].is is Variable) {
            parts@[0]
        } else {
            part
        },
        _ => part,
    }
}

/// Whether a part is a constant.
pub(super) open spec fn constant(part: Part) -> bool {
    match part.is {
        Kind::Text(_) | Kind::Regex(_) | Kind::Int(_) | Kind::Real(_) => true,
        Kind::Duration(_) | Kind::Bool(_) => true,
        Kind::Broken(parts) => parts@.len() == 0,
        _ => false,
    }
}

/// The path that the meaning quantifies is that of the field as itself.
pub(super) proof fn lemma_quantifier(part: Part)
    requires
        meaning::eaches(part).len() > 0,
        meaning::eaches(part)[0].is is Each,
    ensures
        match meaning::eaches(part)[0].is {
            Kind::Each(all, of) => meaning::quantifier(part) == (
                all,
                meaning::as_field(itself_of(*of).is),
            ),
            _ => true,
        },
{
}

} // verus!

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
    #[verus_spec(r =>
        requires
            expr.is is Field || expr.is is Column,
        ensures
            extends(*old(self), *final(self)),
            forall|at_: Scope, q: Asked| #[trigger]
                stands(*final(self), ctx, at_, q) ==> field_told(
                    *final(self),
                    ctx,
                    q,
                    at_,
                    r,
                    *expr,
                    whole,
                ),
    )]
    pub(super) fn field(&mut self, expr: &Part, ctx: Ctx, whole: bool) -> Term {
        let at = expr.at;
        match self.locate(expr) {
            Some((input, path)) => {
                proof_decl! {
                    let ghost before = *self;
                    let ghost steps = fields::steps_of(path.steps@);
                }
                let r = self.column(input, &path, whole, at, ctx);
                proof! {
                    assert forall|at_: Scope, q: Asked| #[trigger]
                        stands(*self, ctx, at_, q) implies field_told(
                        *self,
                        ctx,
                        q,
                        at_,
                        r,
                        *expr,
                        whole,
                    ) by {
                        lemma_field_told(before, *self, ctx, q, at_, r, *expr, whole, input, steps);
                    }
                }
                r
            }
            None => {
                let r = self.lone_box(expr, "yaral", Why::Unsupported, !self.reads_more(expr));
                proof! {
                    lemma_extends_itself(*self);
                    assert forall|at_: Scope, q: Asked| #[trigger]
                        stands(*self, ctx, at_, q) implies field_told(
                        *self,
                        ctx,
                        q,
                        at_,
                        r,
                        *expr,
                        whole,
                    ) by {
                        lemma_nowhere_told(*self, ctx, q, at_, r, *expr, whole);
                    }
                }
                r
            }
        }
    }

    /// The input and the typed path a field expression reads.
    #[verus_spec(r =>
        ensures
            match r {
                Some(found) => located(*self, *expr, found.0, fields::steps_of(found.1.steps@)),
                None => nowhere(*self, *expr),
            },
    )]
    pub(super) fn locate(&self, expr: &Part) -> Option<(usize, fields::Path)> {
        match &expr.is {
            Kind::Field(Path { of, steps, known }) => {
                // A key with an escape that no page has names no field.
                if !*known {
                    return None;
                }
                let of_one = !of.as_str().is_empty();
                let input = self.input_named(of)?;
                let (root, raw) = fields::root_of(steps);
                let raw = if of_one {
                    self.strip_graph(input, raw)
                } else {
                    raw
                };
                let path = fields::walk(root, raw);
                Some((input, path))
            }
            Kind::Column(table, column) => {
                proof! { reveal_strlit("%"); }
                let input = self.input_named(&fields::joined("%", table))?;
                let steps = vec![fields::Step::Field {
                    name: column.clone(),
                    repeated: false,
                }];
                proof! { assert(fields::steps_of(steps@) =~= one_step(column@)); }
                Some((
                    input,
                    fields::Path {
                        steps,
                        zero: Zero::Open,
                        list: false,
                    },
                ))
            }
            _ => None,
        }
    }

    /// `graph.` is the source, not a field of the entity.
    #[verus_spec(r =>
        ensures
            fields::raw_of(r@) == if graph_input(*self, input) && entity_again(
                fields::raw_of(raw@),
            ) {
                fields::raw_of(raw@).drop_first()
            } else {
                fields::raw_of(raw@)
            },
    )]
    pub(super) fn strip_graph<'r>(&self, input: usize, raw: &'r [Raw]) -> &'r [Raw] {
        let graph = input < self.inputs.len() && matches!(self.inputs[input].source, Source::Graph);
        proof! { reveal_strlit("graph"); }
        if raw.len() > 1 {
            match &raw[0] {
                Raw::Name(n) if graph && n.as_str() == "graph" => {
                    let r = &raw[1..];
                    proof! { assert(fields::raw_of(r@) =~= fields::raw_of(raw@).drop_first()); }
                    return r;
                }
                _ => {}
            }
        }
        raw
    }

    /// Whether the event of an input may not be there.
    // unproved(library): vstd says nothing of the order of `usize` in a set
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r == among_inputs(self.optional, input),
    )]
    fn is_optional(&self, input: usize) -> bool {
        self.optional.contains(&input)
    }

    /// Whether an input reads a stage that has a window.
    // unproved(library): the stages are in a `BTreeMap` of `String`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r == windowed(*self.stages, one.source),
    )]
    fn has_window(&self, one: &fields::Input) -> bool {
        self.stage_window(one).is_some()
    }

    /// The column of a path of an input.
    #[verus_spec(r =>
        ensures
            extends(*old(self), *final(self)),
            forall|at_: Scope, q: Asked| #[trigger]
                stands(*final(self), ctx, at_, q) ==> column_told(
                    *final(self),
                    ctx,
                    q,
                    at_,
                    r,
                    input,
                    fields::steps_of(path.steps@),
                    whole,
                ),
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is its proof")]
    pub(super) fn column(
        &mut self,
        input: usize,
        path: &fields::Path,
        whole: bool,
        at: ByteSpan,
        ctx: Ctx,
    ) -> Term {
        proof_decl! { let ghost steps = fields::steps_of(path.steps@); }
        proof! {
            lemma_extends_itself(*self);
            fields::lemma_spelled_steps(path.steps@);
        }
        let place = self.session.place(at);
        if input >= self.inputs.len() {
            return Term::constant(Constant::Missing).at(place, self.session.via());
        }
        // The event's own id and time are module columns.
        let own = matches!(
            self.inputs[input].source,
            Source::Events | Source::Detections
        );
        let written = fields::written(&path.steps);
        if own {
            proof! {
                reveal_strlit("metadata.id");
                reveal_strlit("metadata.event_timestamp");
                reveal_strlit("metadata.event_timestamp.seconds");
            }
            let special = if written.as_str() == "metadata.id" {
                Some(("$id", false))
            } else if written.as_str() == "metadata.event_timestamp" {
                Some(("$time", false))
            } else if written.as_str() == "metadata.event_timestamp.seconds" {
                Some(("$time", true))
            } else {
                None
            };
            if let Some((name, seconds)) = special {
                let column = self.named(input, name, ctx);
                proof_decl! { let ghost unplaced = column; }
                let mut column = column.at(place, self.session.via());
                proof! { lemma_placed(column, unplaced); }
                if seconds {
                    column = epoch_seconds(column).at(place, self.session.via());
                }
                // A field of an event that is not there reads as its zero.
                let above = matches!(ctx, Ctx::Above);
                let zero = if !self.is_optional(input) || !above {
                    None
                } else if seconds {
                    Some(Term::constant(Constant::Int(0)))
                } else if name == "$id" {
                    Some(Term::text(""))
                } else {
                    None
                };
                return match zero {
                    Some(zero) => Term::call("coalesce", vec![column, zero.at(place, &[])])
                        .at(place, self.session.via()),
                    None => {
                        proof! {
                            assert forall|at_: Scope, q: Asked| #[trigger]
                                stands(*self, ctx, at_, q) implies column_told(
                                *self,
                                ctx,
                                q,
                                at_,
                                column,
                                input,
                                steps,
                                whole,
                            ) by {
                                if !seconds {
                                    assert(worth(
                                        q.world,
                                        unplaced,
                                        at_,
                                        cell(*self, ctx, at_, input, name@),
                                    ));
                                }
                                lemma_own_told(*self, ctx, q, at_, column, input, steps, whole);
                            }
                        }
                        column
                    }
                };
            }
        }
        let stage = matches!(self.inputs[input].source, Source::Stage(_));
        if stage {
            proof! {
                reveal_strlit("window_start");
                reveal_strlit("window_end");
            }
            let bound = written.as_str() == "window_start" || written.as_str() == "window_end";
            let windowed_ = self.has_window(&self.inputs[input]);
            self.carry(input, written.clone());
            let column = self.named(input, &written, ctx);
            proof_decl! { let ghost unplaced = column; }
            let column = column.at(place, self.session.via());
            proof! { lemma_placed(column, unplaced); }
            return if bound && windowed_ {
                // The page: whole seconds since the epoch.
                epoch_seconds(column).at(place, self.session.via())
            } else {
                proof! {
                    assert forall|at_: Scope, q: Asked| #[trigger]
                        stands(*self, ctx, at_, q) implies column_told(
                        *self,
                        ctx,
                        q,
                        at_,
                        column,
                        input,
                        steps,
                        whole,
                    ) by {
                        assert(worth(q.world, unplaced, at_, cell(*self, ctx, at_, input, written@)));
                        lemma_stage_told(*self, ctx, q, at_, column, input, steps, whole);
                    }
                }
                column
            };
        }
        let reference = matches!(self.inputs[input].source, Source::Graph | Source::Table(_));
        if reference {
            self.carry(input, reference_column(path));
        }
        proof_decl! { let ghost middle = *self; }
        let name = self.read_into(input, path, whole, place);
        let column = self.named(input, &name, ctx);
        proof_decl! { let ghost unplaced = column; }
        let column = column.at(place, self.session.via());
        proof! {
            lemma_placed(column, unplaced);
            lemma_extends_twice(*old(self), middle, *self);
            assert forall|at_: Scope, q: Asked| #[trigger]
                stands(*self, ctx, at_, q) implies column_told(
                *self,
                ctx,
                q,
                at_,
                column,
                input,
                steps,
                whole,
            ) by {
                assert(worth(q.world, unplaced, at_, cell(*self, ctx, at_, input, name@)));
                lemma_read_told(*self, ctx, q, at_, column, input, steps, whole);
            }
        }
        column
    }

    /// Keeps a column for the reference to carry.
    #[verus_spec(
        requires
            input < old(self).inputs@.len(),
        ensures
            extends(*old(self), *final(self)),
            final(self).inputs@[input as int].source == old(self).inputs@[input as int].source,
            final(self).inputs@[input as int].var == old(self).inputs@[input as int].var,
    )]
    fn carry(&mut self, input: usize, column: String) {
        proof! { lemma_extends_itself(*self); }
        self.inputs[input].table.insert(column);
        proof! { lemma_kept(*old(self), *self, input); }
    }

    /// [`fields::Input::read`] of one input.
    #[verus_spec(r =>
        requires
            input < old(self).inputs@.len(),
        ensures
            extends(*old(self), *final(self)),
            final(self).inputs@[input as int].source == old(self).inputs@[input as int].source,
            r@ == column_name(fields::steps_of(path.steps@), whole),
            has(final(self).inputs@[input as int], r@),
    )]
    fn read_into(
        &mut self,
        input: usize,
        path: &fields::Path,
        whole: bool,
        place: ByteSpan,
    ) -> String {
        let name = self.inputs[input].read(self.profile, path, whole, place);
        proof! {
            assert forall|i: int| 0 <= i < old(self).inputs@.len() implies input_extends(
                #[trigger] old(self).inputs@[i],
                self.inputs@[i],
            ) by {
                if i != input {
                    fields::lemma_extends_refl(old(self).inputs@[i]);
                }
            }
        }
        name
    }

    /// The column `name` of an input, where `ctx` reads it from.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|w: World, at_: Scope| #[trigger]
                worth(w, r, at_, cell(*self, ctx, at_, input, name@)),
    )]
    pub(super) fn named(&self, input: usize, name: &str, ctx: Ctx) -> Term {
        let multi = self.inputs.len() > 1;
        let below = matches!(ctx, Ctx::Below(_));
        proof! { reveal_strlit("$ph."); }
        let prefixed =
            if multi && !below && input < self.inputs.len() && behind(name, "$ph.").is_none() {
                proof! { reveal_strlit("."); }
                let dotted = fields::joined(&self.inputs[input].shown, ".");
                fields::joined(&dotted, name)
            } else {
                name.to_owned()
            };
        proof! { assert(prefixed@ == shown_name(*self, ctx, input, name@)); }
        let side = match ctx {
            Ctx::Where { right } => Some(if input == right { "right" } else { "left" }),
            _ => None,
        };
        proof! {
            reveal_strlit("right");
            reveal_strlit("left");
        }
        let r = Term::field(&prefixed, side);
        proof! {
            assert forall|w: World, at_: Scope| #[trigger]
                worth(w, r, at_, cell(*self, ctx, at_, input, name@)) by {
                lemma_field_worth(w, r, prefixed@, side_of(ctx, input), at_);
            }
        }
        r
    }

    /// Whether a name is one of the outcome section.
    // unproved(library): vstd says nothing of the order of `String` in a set
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r == among(self.outcomes, name@),
    )]
    fn is_outcome(&self, name: &str) -> bool {
        self.outcomes.contains(name)
    }

    /// Whether an outcome is lowered so far.
    // unproved(library): as `is_outcome`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r == typed_here(self.defined, name@),
    )]
    fn is_defined(&self, name: &str) -> bool {
        self.defined.contains_key(name)
    }

    /// Whether a variable is one that the query groups by.
    // unproved(library): as `is_outcome`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r == among(self.keys, name@),
    )]
    fn is_key(&self, name: &str) -> bool {
        self.keys.contains(name)
    }

    /// The inputs that bind a placeholder, where it is one.
    // unproved(library): as `is_outcome`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            match r {
                Some(inputs) => binding(self.placeholders, name@) == Some(inputs@),
                None => binding(self.placeholders, name@) is None,
            },
    )]
    fn bound_to(&self, name: &str) -> Option<&Vec<usize>> {
        self.placeholders.get(name).map(|found| &found.inputs)
    }

    /// A `$variable`: an outcome's column, a placeholder's, or a box.
    #[verus_spec(r =>
        ensures
            extends(*old(self), *final(self)),
            forall|at_: Scope, q: Asked| #[trigger]
                stands(*final(self), ctx, at_, q) ==> (q.unread)(Read::Variable(name@)) || worth(
                    q.world,
                    r,
                    at_,
                    (q.read)(Read::Variable(name@)),
                ),
    )]
    pub(super) fn variable(&mut self, expr: &Part, name: &str, ctx: Ctx) -> Term {
        let at = expr.at;
        let place = self.session.place(at);
        proof! { lemma_extends_itself(*self); }
        let grouped = matches!(ctx, Ctx::Grouped);
        if self.is_outcome(name) && (grouped || (self.rows && self.is_defined(name))) {
            let column = Term::field(name, None);
            proof_decl! { let ghost unplaced = column; }
            let r = column.at(place, self.session.via());
            proof! {
                lemma_placed(r, unplaced);
                assert forall|at_: Scope, q: Asked| #[trigger]
                    stands(*self, ctx, at_, q) implies worth(
                    q.world,
                    r,
                    at_,
                    (q.read)(Read::Variable(name@)),
                ) by {
                    assert(variable_stands(*self, ctx, at_, q, name@));
                    lemma_field_worth(q.world, unplaced, name@, None, at_);
                    assert(worth(q.world, unplaced, at_, row_cell(at_, name@)));
                }
            }
            return r;
        }
        if let Some(inputs) = self.bound_to(name) {
            if grouped {
                if self.is_key(name) {
                    let column = Term::field(name, None);
                    proof_decl! { let ghost unplaced = column; }
                    let r = column.at(place, self.session.via());
                    proof! {
                        lemma_placed(r, unplaced);
                        assert forall|at_: Scope, q: Asked| #[trigger]
                            stands(*self, ctx, at_, q) implies worth(
                            q.world,
                            r,
                            at_,
                            (q.read)(Read::Variable(name@)),
                        ) || (q.unread)(Read::Variable(name@)) by {
                            assert(variable_stands(*self, ctx, at_, q, name@));
                            lemma_field_worth(q.world, unplaced, name@, None, at_);
                            assert(worth(q.world, unplaced, at_, row_cell(at_, name@)));
                        }
                    }
                    return r;
                }
            } else {
                let input = match ctx {
                    Ctx::Below(one) => one,
                    Ctx::Where { right } => first_other(inputs, right),
                    Ctx::Above | Ctx::Grouped => {
                        if inputs.is_empty() {
                            0
                        } else {
                            inputs[0]
                        }
                    }
                };
                proof! { reveal_strlit("$ph."); }
                let column = fields::joined("$ph.", name);
                let read = self.named(input, &column, ctx);
                proof_decl! { let ghost unplaced = read; }
                let r = read.at(place, self.session.via());
                proof! {
                    lemma_placed(r, unplaced);
                    assert forall|at_: Scope, q: Asked| #[trigger]
                        stands(*self, ctx, at_, q) implies worth(
                        q.world,
                        r,
                        at_,
                        (q.read)(Read::Variable(name@)),
                    ) || (q.unread)(Read::Variable(name@)) by {
                        assert(variable_stands(*self, ctx, at_, q, name@));
                        assert(worth(
                            q.world,
                            unplaced,
                            at_,
                            cell(*self, ctx, at_, input, column@),
                        ));
                    }
                }
                return r;
            }
        }
        // As `boxed_term` makes of a variable: it has nothing but its text.
        let r = self.lone_box(expr, "yaral", Why::Unresolved, true);
        proof! {
            assert forall|at_: Scope, q: Asked| #[trigger]
                stands(*self, ctx, at_, q) implies (q.unread)(Read::Variable(name@)) by {
                assert(variable_stands(*self, ctx, at_, q, name@));
            }
        }
        r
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
        if Self::quantified_inside(expr) {
            return None;
        }
        let (at, all, path) = walk(expr).into_iter().find_map(|p| match &p.is {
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

    /// The repeated levels of a path, or nothing where it has none.
    pub(super) fn levels(
        &mut self,
        input: usize,
        path: &fields::Path,
        place: ByteSpan,
        ctx: Ctx,
    ) -> Option<fields::Quantified> {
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
}

#[verus_verify]
impl Lowering<'_, '_> {
    #[verus_spec(r =>
        ensures
            r == (meaning::eaches(*expr).len() > 0),
    )]
    pub(super) fn has_quantifier(expr: &Part) -> bool {
        let parts = walk(expr);
        proof_decl! { let ghost all = meaning::pre_order(*expr); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts@.len(),
                parts@.map_values(|p: &Part| *p) == all,
                all == meaning::pre_order(*expr),
                forall|i: int| 0 <= i < n ==> !(#[trigger] all[i].is is Each),
            decreases parts@.len() - n,
        ))]
        while n < parts.len() {
            proof! { assert(all[n as int] == *parts@[n as int]); }
            if matches!(parts[n].is, Kind::Each(..)) {
                proof! {
                    let each = meaning::an_each();
                    assert(all.len() == parts@.len());
                    all.lemma_filter_contains(each, n as int);
                    assert(meaning::eaches(*expr).contains(all[n as int]));
                }
                return true;
            }
            n += 1;
        }
        proof! {
            if meaning::eaches(*expr).len() > 0 {
                let each = meaning::an_each();
                let found = all.filter(each)[0];
                all.lemma_filter_pred(each, 0);
                assert(all.filter(each).contains(found));
                all.lemma_filter_contains_rev(each, found);
                let i = choose|i: int| 0 <= i < all.len() && all[i] == found;
                assert(all[i].is is Each);
            }
        }
        false
    }

    /// Whether an `any` or `all` in a test is not one the test itself reads: it
    /// is of a test inside it, which what is around can turn round, or of what
    /// an aggregate reads, over the rows of a group where no element stands.
    /// A quantifier around this test would then say something else.
    #[verus_spec(r =>
        ensures
            r == meaning::hides_each(*expr),
    )]
    fn quantified_inside(expr: &Part) -> bool {
        let parts = walk(expr);
        proof_decl! { let ghost all = meaning::pre_order(*expr); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts@.len(),
                parts@.map_values(|p: &Part| *p) == all,
                all == meaning::pre_order(*expr),
                forall|i: int| 0 <= i < n ==> !#[trigger] hides_at(all, i),
            decreases parts@.len() - n,
        ))]
        while n < parts.len() {
            proof! { assert(all[n as int] == *parts@[n as int]); }
            let part = parts[n];
            let hides = match &part.is {
                Kind::Call(call) if is_aggregate(&call.name) => Self::has_quantifier(part),
                // The first part is the test itself.
                Kind::And(_)
                | Kind::Or(_)
                | Kind::Not(_)
                | Kind::Compare(..)
                | Kind::In(..)
                | Kind::Of(..) => n > 0 && Self::has_quantifier(part),
                Kind::If(of) => !of.is_empty() && Self::has_quantifier(&of[0]),
                _ => false,
            };
            proof! { assert(hides == hides_at(all, n as int)); }
            if hides {
                proof! { lemma_hides(*expr, n as int); }
                return true;
            }
            n += 1;
        }
        proof! { lemma_hides_none(*expr); }
        false
    }
}

verus! {

/// Whether the part at `i` of a walk hides an `any` or `all` from the test.
spec fn hides_at(all: Seq<Part>, i: int) -> bool {
    match all[i].is {
        Kind::And(_)
        | Kind::Or(_)
        | Kind::Not(_)
        | Kind::Compare(..)
        | Kind::In(..)
        | Kind::Of(..) => i > 0 && meaning::eaches(all[i]).len() > 0,
        Kind::Call(c) => meaning::aggregate(c.name@) && meaning::eaches(all[i]).len() > 0,
        Kind::If(of) => of@.len() > 0 && meaning::eaches(of@[0]).len() > 0,
        _ => false,
    }
}

proof fn lemma_hides(part: Part, n: int)
    requires
        0 <= n < meaning::pre_order(part).len(),
        hides_at(meaning::pre_order(part), n),
    ensures
        meaning::hides_each(part),
{
    let all = meaning::pre_order(part);
    assert(match (#[trigger] all[n]).is {
        Kind::And(_)
        | Kind::Or(_)
        | Kind::Not(_)
        | Kind::Compare(..)
        | Kind::In(..)
        | Kind::Of(..) => n > 0 && meaning::eaches(all[n]).len() > 0,
        Kind::Call(c) => meaning::aggregate(c.name@) && meaning::eaches(all[n]).len() > 0,
        Kind::If(of) => of@.len() > 0 && meaning::eaches(of@[0]).len() > 0,
        _ => false,
    });
}

proof fn lemma_hides_none(part: Part)
    requires
        forall|i: int|
            0 <= i < meaning::pre_order(part).len() ==> !#[trigger] hides_at(
                meaning::pre_order(part),
                i,
            ),
    ensures
        !meaning::hides_each(part),
{
    let all = meaning::pre_order(part);
    if meaning::hides_each(part) {
        let i = choose|i: int|
            0 <= i < all.len() && match (#[trigger] all[i]).is {
                Kind::And(_)
                | Kind::Or(_)
                | Kind::Not(_)
                | Kind::Compare(..)
                | Kind::In(..)
                | Kind::Of(..) => i > 0 && meaning::eaches(all[i]).len() > 0,
                Kind::Call(c) => meaning::aggregate(c.name@) && meaning::eaches(all[i]).len() > 0,
                Kind::If(of) => of@.len() > 0 && meaning::eaches(of@[0]).len() > 0,
                _ => false,
            };
        assert(hides_at(all, i));
    }
}

} // verus!

/// The first of some inputs that is not `right`, or `right` where none is.
#[verus_spec(r =>
    ensures
        r == other_than(inputs@, right),
)]
fn first_other(inputs: &[usize], right: usize) -> usize {
    let mut i = 0;
    proof! { assert(inputs@.skip(0) =~= inputs@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= inputs@.len(),
            other_than(inputs@, right) == other_than(inputs@.skip(i as int), right),
        decreases
            inputs@.len() - i,
    ))]
    while i < inputs.len() {
        proof! { assert(inputs@.skip(i as int).drop_first() =~= inputs@.skip(i + 1)); }
        if inputs[i] != right {
            return inputs[i];
        }
        i += 1;
    }
    right
}

/// [`super::compare::one_of_reference`], which claims nothing here.
// unproved(pending #5246)
#[verus_verify(external_body)]
fn reference_column(path: &fields::Path) -> String {
    one_of_reference(path)
}

/// A time as whole seconds since the epoch.
// unproved(no-promise): no theorem speaks of a time's whole seconds yet
#[verus_verify(external_body)]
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
