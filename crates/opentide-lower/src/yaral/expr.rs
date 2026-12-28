//! Values and tests of an expression, over one variable's input, over a join,
//! or over the groups: the connectives, the literals and the variables.
//!
//! Verus: pending #5246

use std::slice;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
use opentide_yaral::reading::{Call, Kind, Operator, Part, Write};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::boxes::{box_value, readable, simple};
#[cfg(verus_keep_ghost)]
use super::columns::reads;
#[cfg(verus_keep_ghost)]
use super::fits::{fits, grows, placeholder_column, placeholder_input, read_term, result_column};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::{held, leaf};
use super::shape::{HIGH, height};
use super::{Ctx, Lowering, NEST};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::lemma_dressed;
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed_term, plainly, says, says_term, term_opens};
use crate::seal::Connective;
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_term_taken;
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_constant_worth, lemma_plain_gives, lemma_text_worth, lemma_truth_tells, second,
    tells, true_when, value_in, worth,
};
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
#[verus_spec(r =>
    ensures
        r.is is Field ==> fieldish(*part),
)]
pub(super) fn itself(part: &Part) -> &Part {
    match &part.is {
        Kind::Deep(parts, _) if !parts.is_empty() => {
            let first = &parts[0];
            if first.at.start == part.at.start
                && first.at.end == part.at.end
                && matches!(first.is, Kind::Field(_) | Kind::Variable(_))
            {
                first
            } else {
                part
            }
        }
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
            Kind::Variable(name) => return self.variable(expr, name.as_str(), ctx),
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
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// A test nobody here lowers. Where the host answers boxes as the meaning
    /// says, it holds as the meaning's box of the part does (`box_holds`).
    #[verus_spec(r =>
        ensures
            simple(*expr) ==> grows(*old(self), *final(self)),
            forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*final(self), ctx, q, w, s), box_value(q, "yaral"@, *expr, false)]
                fits(*final(self), ctx, q, w, s) && simple(*expr) && readable(
                    *old(self),
                    ctx,
                    q,
                    *expr,
                    false,
                ) ==> true_when(
                    w,
                    r,
                    s,
                    one(box_value(q, "yaral"@, *expr, false)) == Value::Bool(true),
                ),
    )]
    pub(super) fn boxed_truth(&mut self, expr: &Part, ctx: Ctx) -> Predicate {
        self.boxed_as(expr, "yaral", ctx)
    }

    /// A test nobody here lowers, whose reason has a name.
    #[verus_spec(r =>
        ensures
            simple(*expr) ==> grows(*old(self), *final(self)),
            forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*final(self), ctx, q, w, s), box_value(q, name@, *expr, false)]
                fits(*final(self), ctx, q, w, s) && simple(*expr) && readable(
                    *old(self),
                    ctx,
                    q,
                    *expr,
                    false,
                ) ==> true_when(
                    w,
                    r,
                    s,
                    one(box_value(q, name@, *expr, false)) == Value::Bool(true),
                ),
    )]
    pub(super) fn boxed_as(&mut self, expr: &Part, name: &str, ctx: Ctx) -> Predicate {
        let at = expr.at;
        let term = self.boxed_term(expr, name, Why::Unsupported, ctx);
        proof_decl! { let ghost asked = term; }
        let made = Predicate::truth(term);
        proof_decl! { let ghost first = made; }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            assert forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*self, ctx, q, w, s), box_value(q, name@, *expr, false)]
                fits(*self, ctx, q, w, s) && simple(*expr) && readable(
                    *old(self),
                    ctx,
                    q,
                    *expr,
                    false,
                ) implies true_when(
                w,
                r,
                s,
                one(box_value(q, name@, *expr, false)) == Value::Bool(true),
            ) by {
                let v = box_value(q, name@, *expr, false);
                assert(worth(w, asked, s, v));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                    w,
                    p,
                    s,
                    one(v) == Value::Bool(true),
                ) by {
                    lemma_dressed(r.formal(), first.formal(), p);
                    let x = p->Truth_0;
                    lemma_truth_tells(w, x, s, v);
                }
            }
        }
        r
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// A literal. No page has a duration in an expression, so one here is a
    /// box.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, depth: nat, bound: Option<Value>|
                #![trigger worth(w, r, s, leaf(q, *expr, depth, bound))]
                q.env == w.env && old(self).profile.says().language == "yaral"@ && plain_literal(
                    *expr,
                ) ==> worth(w, r, s, leaf(q, *expr, depth, bound)),
    )]
    pub(super) fn literal(&mut self, expr: &Part, ctx: Ctx) -> Term {
        // What the meaning of a literal is, is in the lemmas.
        verus_exec_expr! { { hide(leaf); } };
        let at = expr.at;
        let constant = match &expr.is {
            Kind::Text(texts) => {
                let r = self.text_of(texts.as_slice(), at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope, depth: nat, bound: Option<Value>|
                        #![trigger worth(w, r, s, leaf(q, *expr, depth, bound))]
                        q.env == w.env && self.profile.says().language == "yaral"@ && plain_literal(
                            *expr,
                        ) implies worth(w, r, s, leaf(q, *expr, depth, bound)) by {
                        lemma_text_leaf(q, *expr, *texts, depth, bound);
                        if texts@.len() == 1 {
                            assert(worth(w, r, s, Value::Str(texts@[0]@)));
                        } else {
                            assert(worth(w, r, s, taken_reading(texts@, w)));
                        }
                    }
                }
                return r;
            }
            Kind::Int(n) => Some(Constant::Int(*n)),
            Kind::Real(x) => Some(Constant::Real(*x)),
            Kind::Regex(pattern) => Some(Constant::Text(pattern.as_str().to_owned())),
            Kind::Bool(b) => Some(Constant::Bool(*b)),
            _ => None,
        };
        match constant {
            Some(constant) => {
                proof_decl! { let ghost of = constant; }
                let made = Term::constant(constant);
                proof_decl! { let ghost first = made; }
                let r = made.at(self.session.place(at), self.session.via());
                proof! {
                    assert forall|q: Asked, w: World, s: Scope, depth: nat, bound: Option<Value>|
                        #![trigger worth(w, r, s, leaf(q, *expr, depth, bound))]
                        plain_literal(*expr) implies worth(w, r, s, leaf(q, *expr, depth, bound)) by {
                        lemma_constant_leaf(q, *expr, of, depth, bound);
                        lemma_constant_worth(w, of, first, s);
                        lemma_placed_worth(w, r, first, s, leaf(q, *expr, depth, bound));
                    }
                }
                r
            }
            None => self.boxed_term(expr, "yaral", Why::Unsupported, ctx),
        }
    }

    /// A text, which is one of two where the literal has an unknown escape.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope|
                readings@.len() == 1 ==> #[trigger] worth(w, r, s, Value::Str(readings@[0]@)),
            forall|w: World, s: Scope|
                readings@.len() == 2 && self.profile.says().language == "yaral"@ ==> #[trigger] worth(
                    w,
                    r,
                    s,
                    taken_reading(readings@, w),
                ),
    )]
    pub(super) fn text_of(&self, readings: &[String], at: ByteSpan) -> Term {
        let place = self.session.place(at);
        if readings.len() == 2 {
            let why = self.profile.unknown("string_escape");
            let short = self.placed_text(readings[0].as_str(), place);
            let long = self.placed_text(readings[1].as_str(), place);
            proof_decl! { let ghost (one, other) = (short, long); }
            let made = Term::open(&why, short, long);
            proof_decl! { let ghost first = made; }
            let r = made.at(place, self.session.via());
            proof! {
                reveal_strlit("string_escape");
                reveal_strlit("yaral");
                reveal_strlit("yaral:string_escape");
                assert forall|w: World, s: Scope|
                    self.profile.says().language == "yaral"@ implies #[trigger] worth(
                    w,
                    r,
                    s,
                    taken_reading(readings@, w),
                ) by {
                    assert(why.name() =~= "yaral:string_escape"@);
                    let n = if second(w.env, "yaral:string_escape"@) {
                        1int
                    } else {
                        0int
                    };
                    let v = Value::Str(readings@[n]@);
                    assert(v == taken_reading(readings@, w));
                    assert forall|x: means::Term| #[trigger] says_term(first.formal(), x) implies gives(
                        w,
                        x,
                        s,
                        v,
                    ) by {
                        let open = x->Open_0;
                        let of = open.candidates->0;
                        assert(term_opens(open, why, one.formal(), other.formal()));
                        let chosen = if n == 0 { one } else { other };
                        assert(says_term(chosen.formal(), of[n]));
                        lemma_plain_gives(w, of[n], s, v);
                        lemma_open_term_taken(w, open, s, v);
                    }
                    lemma_placed_worth(w, r, first, s, v);
                }
            }
            r
        } else if !readings.is_empty() {
            let r = self.placed_text(readings[0].as_str(), place);
            proof! {
                assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(readings@[0]@)) by {
                    lemma_text_worth(w, r, s, readings@[0]@);
                }
            }
            r
        } else {
            self.placed_text("", place)
        }
    }

    /// A text at a place of the query.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x == means::Term::Const(
                Value::Str(text@),
            ),
    )]
    pub(super) fn placed_text(&self, text: &str, place: ByteSpan) -> Term {
        let made = Term::text(text);
        proof_decl! { let ghost first = made; }
        let r = made.at(place, self.session.via());
        proof! {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies x
                == means::Term::Const(Value::Str(text@)) by {
                lemma_dressed_term(r.formal(), first.formal(), x);
            }
        }
        r
    }

    /// A variable that is no event: a column where it has one, else a box.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            expr.is is Variable ==> grows(*old(self), *final(self)),
            result_column(*old(self), name@, ctx) || placeholder_column(*old(self), name@, ctx) ==> {
                &&& *final(self) == *old(self)
                &&& forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*old(self), ctx, q, w, s)]
                    fits(*old(self), ctx, q, w, s) ==> worth(w, r, s, held(q, name@))
            },
        decreases *expr, 2nat,
    )]
    pub(super) fn variable(&mut self, expr: &Part, name: &str, ctx: Ctx) -> Term {
        let at = expr.at;
        let place = self.session.place(at);
        if self.outcomes.contains(name)
            && (matches!(ctx, Ctx::Grouped) || (self.rows && self.defined.contains_key(name)))
        {
            let made = Term::field(name, None);
            proof_decl! { let ghost first = made; }
            let r = made.at(place, self.session.via());
            proof! {
                assert(result_column(*self, name@, ctx));
                assert forall|q: Asked, w: World, s: Scope| #![trigger fits(*self, ctx, q, w, s)]
                    fits(*self, ctx, q, w, s) implies worth(w, r, s, held(q, name@)) by {
                    lemma_result_worth(*self, ctx, q, w, s, name@, first);
                    lemma_placed_worth(w, r, first, s, held(q, name@));
                }
            }
            return r;
        }
        if let Some(found) = self.placeholders.get(name) {
            if matches!(ctx, Ctx::Grouped) {
                if self.keys.contains(name) {
                    let made = Term::field(name, None);
                    proof_decl! { let ghost first = made; }
                    let r = made.at(place, self.session.via());
                    proof! {
                        assert(result_column(*self, name@, ctx));
                        assert forall|q: Asked, w: World, s: Scope|
                            #![trigger fits(*self, ctx, q, w, s)]
                            fits(*self, ctx, q, w, s) implies worth(w, r, s, held(q, name@)) by {
                            lemma_result_worth(*self, ctx, q, w, s, name@, first);
                            lemma_placed_worth(w, r, first, s, held(q, name@));
                        }
                    }
                    return r;
                }
            } else {
                let input = match ctx {
                    Ctx::Below(one) => one,
                    // Another one that has it may be joined later than this.
                    Ctx::Where { right } if has_input(found.inputs.as_slice(), right) => right,
                    Ctx::Where { .. } | Ctx::Above | Ctx::Grouped => {
                        if found.inputs.is_empty() {
                            0
                        } else {
                            found.inputs[0]
                        }
                    }
                };
                proof! { assert(input == placeholder_input(*found, ctx)); }
                proof_decl! { let ghost found_is = *found; }
                let mut column = "$ph.".to_owned();
                column.push_str(name);
                let made = self.named(input, column.as_str(), ctx);
                let r = made.again().at(place, self.session.via());
                proof! {
                    reveal_strlit("$ph.");
                    assert(column@ == "$ph."@ + name@);
                    assert forall|q: Asked, w: World, s: Scope| #![trigger fits(*self, ctx, q, w, s)]
                        fits(*self, ctx, q, w, s) && placeholder_column(*self, name@, ctx) implies worth(
                        w,
                        r,
                        s,
                        held(q, name@),
                    ) by {
                        lemma_placeholder_worth(*self, ctx, q, w, s, name@, made);
                        lemma_placed_worth(w, r, made, s, held(q, name@));
                    }
                }
                return r;
            }
        }
        self.boxed_term(expr, "yaral", Why::Unresolved, ctx)
    }
}

/// Whether an input is one of these.
#[verus_spec(r =>
    ensures
        r == inputs@.contains(input),
)]
pub(super) fn has_input(inputs: &[usize], input: usize) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= inputs@.len(),
            forall|k: int| 0 <= k < i ==> inputs@[k] != input,
        decreases inputs@.len() - i,
    ))]
    while i < inputs.len() {
        if inputs[i] == input {
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// Whether a part is a field, or one that the reader gives as a part too deep
/// ([`Kind::Deep`]) that is the field alone.
pub(super) open spec fn fieldish(part: Part) -> bool {
    ||| part.is is Field
    ||| part.is matches Kind::Deep(parts, _) && parts@.len() > 0 && parts@[0].at == part.at
        && parts@[0].is is Field
}

/// The one of two readings of a text that the environment takes.
pub(super) open spec fn taken_reading(readings: Seq<String>, w: World) -> Value {
    Value::Str(
        readings[if second(w.env, "yaral:string_escape"@) {
            1int
        } else {
            0int
        }]@,
    )
}

/// Whether a part is a literal whose value the module writes as the meaning
/// says it: no duration, and a text with one or two readings.
pub(super) open spec fn plain_literal(part: Part) -> bool {
    match part.is {
        Kind::Text(texts) => texts@.len() == 1 || texts@.len() == 2,
        Kind::Regex(_) | Kind::Int(_) | Kind::Real(_) | Kind::Bool(_) => true,
        _ => false,
    }
}

/// The meaning of a literal that is no text is the constant written for it.
proof fn lemma_constant_leaf(q: Asked, part: Part, of: Constant, depth: nat, bound: Option<Value>)
    requires
        plain_literal(part),
        match part.is {
            Kind::Regex(pattern) => of matches Constant::Text(text) && text@ == pattern@,
            Kind::Int(n) => of == Constant::Int(n),
            Kind::Real(x) => of == Constant::Real(x),
            Kind::Bool(b) => of == Constant::Bool(b),
            _ => false,
        },
    ensures
        value_in(of) == Some(leaf(q, part, depth, bound)),
{
}

/// The meaning of a text is one of its readings.
proof fn lemma_text_leaf(q: Asked, part: Part, texts: Vec<String>, depth: nat, bound: Option<Value>)
    requires
        part.is == Kind::Text(texts),
        texts@.len() == 1 || texts@.len() == 2,
    ensures
        leaf(q, part, depth, bound) == if texts@.len() == 1 {
            Value::Str(texts@[0]@)
        } else {
            Value::Str(
                texts@[if second(q.env, "yaral:string_escape"@) {
                    1int
                } else {
                    0int
                }]@,
            )
        },
{
}

/// A term at its place is worth what the term is.
pub(super) proof fn lemma_placed_worth(w: World, placed: Term, of: Term, at: Scope, v: Value)
    requires
        dressed(placed.formal(), of.formal()),
        plainly(of.formal()),
        worth(w, of, at, v),
    ensures
        worth(w, placed, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(placed.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        lemma_dressed_term(placed.formal(), of.formal(), x);
    }
}

/// An outcome or a key that is read by its name is worth what is held.
proof fn lemma_result_worth(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    s: Scope,
    name: Text,
    of: Term,
)
    requires
        fits(l, ctx, q, w, s),
        result_column(l, name, ctx),
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field(name, None),
    ensures
        worth(w, of, s, held(q, name)),
{
    assert(gives(w, means::Term::Field(name, None), s, held(q, name)));
}

/// The column of a placeholder is worth what is held.
proof fn lemma_placeholder_worth(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    s: Scope,
    name: Text,
    of: Term,
)
    requires
        fits(l, ctx, q, w, s),
        placeholder_column(l, name, ctx),
        reads(
            of,
            read_term(l, placeholder_input(l.placeholders.at(name)->0, ctx), "$ph."@ + name, ctx),
        ),
    ensures
        worth(w, of, s, held(q, name)),
{
}

} // verus!

impl Lowering<'_, '_> {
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
}
