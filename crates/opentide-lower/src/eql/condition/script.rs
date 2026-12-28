//! What a script computes: the values of expressions.
//!
//! Verus: pending #5241

#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{Asked, column_of, kind, read_as, value_of};
use crate::eql::value::{Literal, literally};
use crate::esql::value::Ty;
use crate::form::{Constant, Op, Predicate, Term};
use crate::index::{Val, pure, test};
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_term};
use crate::profile::{Given, Lowers};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_plain_gives, lemma_present_tells, tells, there, worth};
use crate::words::{Case, Dialect};
use opentide_eql::reading::{Calc, Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::chain;
#[cfg(verus_keep_ghost)]
use super::renamed;
use super::{Bound, Lower, calculation, element, is_minus_zero, literal_of};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;

verus! {

/// The texts of some strings.
pub(super) open spec fn views(of: Seq<String>) -> Seq<Seq<char>> {
    of.map_values(|s: String| s@)
}

/// The optional fields after one more is read.
pub(super) open spec fn with_field(of: Seq<Seq<char>>, name: Seq<char>, optional: bool) -> Seq<
    Seq<char>,
> {
    if optional && !of.contains(name) {
        of.push(name)
    } else {
        of
    }
}

/// An element where a column has a value, and nothing where it has none.
pub(super) open spec fn element_or_none(
    x: means::Term,
    column: Seq<char>,
    name: Seq<char>,
) -> bool {
    x matches means::Term::Choose(cases, other) && cases.len() == 1 && cases[0].0
        == means::Predicate::Present(means::Term::Field(column, None), means::Choice::Set(false))
        && cases[0].1 == means::Term::Element(name) && other is None
}

/// It gives the element or nothing.
proof fn lemma_element_or_none(
    w: World,
    x: means::Term,
    column: Seq<char>,
    name: Seq<char>,
    at: Scope,
)
    requires
        element_or_none(x, column, name),
        at.elements.contains_key(name),
    ensures
        gives(
            w,
            x,
            at,
            if there(chain::column_in(at, column)) {
                at.elements[name]
            } else {
                Value::Missing
            },
        ),
{
    let of = chain::column_in(at, column);
    let field = means::Term::Field(column, None);
    let element = means::Term::Element(name);
    let cases = x->Choose_0;
    let other = x->Choose_1;
    let v = if there(of) {
        at.elements[name]
    } else {
        Value::Missing
    };
    assert forall|here: Scope| #[trigger] alike(here, at) implies (
    opentide_semantics::meaning::term(w, x, here) matches Ok(u) && u == v) by {
        opentide_semantics::spelled::lemma_choose(w, cases, other, here);
        let first = here.part(0);
        assert(alike(first, at));
        assert(chain::column_in(first, column) == of);
        lemma_plain_gives(w, field, first, of);
        lemma_present_tells(w, field, first, of);
        lemma_plain_gives(w, element, first, at.elements[name]);
        reveal(tells);
        reveal(gives);
        assert(alike(first, first));
        reveal_with_fuel(opentide_semantics::meaning::first_case, 3);
    }
    reveal(gives);
}

} // verus!

/// Whether a name is among some.
#[verus_spec(r =>
    ensures
        r == views(of@).contains(name@),
)]
fn is_among(of: &[String], name: &str) -> bool {
    let mut n: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= of@.len(),
            forall|i: int| 0 <= i < n ==> (#[trigger] of@[i])@ != name@,
        decreases of@.len() - n,
    ))]
    while n < of.len() {
        if of[n].as_str() == name {
            proof! { assert(views(of@)[n as int] == name@); }
            return true;
        }
        n += 1;
    }
    proof! {
        if views(of@).contains(name@) {
            let i = choose|i: int| 0 <= i < views(of@).len() && views(of@)[i] == name@;
            assert(of@[i]@ == name@);
        }
    }
    false
}

/// Gives a script one more name, for a value of a column, and reads it.
#[verus_spec(r =>
    ensures
        final(bounds)@ == old(bounds)@.push(
            if or_null {
                Bound::OrNull(column)
            } else {
                Bound::Value(column)
            },
        ),
        chain::columns(final(bounds)@) == chain::columns(old(bounds)@).push(column@),
        forall|w: World, at: Scope, all: Seq<Bound>, picks: Seq<Value>, here: Scope|
            #![trigger chain::named(w, at, all, picks, here), worth(w, r, here, picks[chain::columns(old(bounds)@).len() as int])]
            all.len() >= final(bounds)@.len() && all.take(final(bounds)@.len() as int) == final(bounds)@ && chain::named(
                w,
                at,
                all,
                picks,
                here,
            ) ==> worth(w, r, here, picks[chain::columns(old(bounds)@).len() as int]),
)]
fn bind(bounds: &mut Vec<Bound>, column: String, or_null: bool) -> Term {
    proof_decl! { let ghost (before, asked) = (bounds@, column@); }
    let bound = if or_null {
        Bound::OrNull(column.clone())
    } else {
        Bound::Value(column.clone())
    };
    proof_decl! { let ghost made = bound; }
    bounds.push(bound);
    // The place of the name, once there is one more: it is below `usize::MAX`.
    let n = bounds.len() - 1;
    let name = element(n);
    let term = if or_null {
        let there = Predicate::present(Term::field(&column, None));
        let read = Term::element(&name);
        proof_decl! { let ghost (when, then) = (there, read); }
        let term = Term::choose(vec![(there, read)], None);
        proof! {
            assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies element_or_none(x, asked, name@) by {
                let cases = x->Choose_0;
                assert(says(when.formal(), cases[0].0) && says_term(then.formal(), cases[0].1));
            }
        }
        term
    } else {
        Term::element(&name)
    };
    proof! {
        let after = bounds@;
        assert(after.drop_last() =~= before);
        assert forall|w: World, at: Scope, all: Seq<Bound>, picks: Seq<Value>, here: Scope|
            #![trigger chain::named(w, at, all, picks, here), worth(w, term, here, picks[chain::columns(before).len() as int])]
            all.len() >= after.len() && all.take(after.len() as int) == after && chain::named(
                w,
                at,
                all,
                picks,
                here,
            ) implies worth(w, term, here, picks[chain::columns(before).len() as int]) by {
            let k = n as int;
            assert(all[k] == all.take(after.len() as int)[k]);
            assert(all.take(k) =~= before) by {
                assert(all.take(k) =~= all.take(after.len() as int).take(k));
            }
            chain::lemma_element(w, at, all, picks, here, k);
            let pick = picks[chain::columns(before).len() as int];
            assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies gives(w, x, here, pick) by {
                if or_null {
                    lemma_element_or_none(w, x, asked, name@, here);
                    chain::lemma_named_picked(w, at, all, picks, here, k);
                } else {
                    lemma_plain_gives(w, x, here, pick);
                }
            }
        }
    }
    term
}

/// The most terms of a run of `+` or `*`: each is a level in the module, which
/// nests no deeper than 64.
const LONGEST: usize = 32;

/// A script reads each value as a level of its own, and each step of a run is
/// two more. A run of more steps than this names what it has come to every
/// [`NAMED`] steps, so that a long one stays within what a module nests.
const SHORT: usize = 8;

/// How many steps of a long run stand between two names.
const NAMED: usize = 4;

fn utf16(of: Term) -> Term {
    Term::call("length", vec![of]).with("unit", "utf16")
}

pub(super) fn whole(n: i64) -> Term {
    Term::constant(Constant::Int(n))
}

/// The node of a function that this lowering makes itself. `None` where the
/// function's row or a box says it.
// unproved(pending #5241)
fn made(name: &str, given: &[Val], literals: &[Option<Literal>], case: Case) -> Option<Term> {
    if name == "string" {
        return match given {
            [of] => printed(of),
            _ => None,
        };
    }
    if name == "concat" {
        if given.is_empty() {
            return Some(Term::text(""));
        }
        let all: Option<Vec<_>> = given.iter().map(printed).collect();
        return all.map(|all| Term::call("concat", all));
    }
    let [of, ..] = given else {
        return None;
    };
    if name == "substring" {
        return match literals {
            [_, from] => Some(cut(&of.term, place(from.as_ref())?, None)),
            [_, from, to] => {
                let (from, to) = (place(from.as_ref())?, place(to.as_ref())?);
                Some(cut(&of.term, from, Some(to)))
            }
            _ => None,
        };
    }
    if name == "indexOf" {
        return found_at(&of.term, literals, case);
    }
    if name == "between" {
        return taken_between(&of.term, literals, case);
    }
    None
}

/// A place of a text that the query writes. Elasticsearch keeps 32 bits of one,
/// so a longer number is left to a box.
// unproved(pending #5241)
fn place(literal: Option<&Literal>) -> Option<i64> {
    match literal {
        Some(Literal::Int(n)) if i32::try_from(*n).is_ok() => Some(*n),
        _ => None,
    }
}

/// `indexOf`, from the start or from a place.
// unproved(pending #5241)
fn found_at(of: &Term, literals: &[Option<Literal>], case: Case) -> Option<Term> {
    let [_, Some(Literal::Text(what)), rest @ ..] = literals else {
        return None;
    };
    if what.is_empty() {
        return None;
    }
    let from = match rest {
        [] => 0,
        [from] => place(from.as_ref())?,
        _ => return None,
    };
    if from <= 0 {
        return Some(place_of(of.again(), what, case));
    }
    let rest = cut(of, from, None);
    let found = place_of(rest, what, case);
    Some(Term::call("add", vec![found, whole(from)]))
}

/// `between`: what stands between two texts.
// unproved(pending #5241)
fn taken_between(of: &Term, literals: &[Option<Literal>], case: Case) -> Option<Term> {
    let [
        _,
        Some(Literal::Text(left)),
        Some(Literal::Text(right)),
        rest @ ..,
    ] = literals
    else {
        return None;
    };
    if left.is_empty() || right.is_empty() {
        return None;
    }
    let greedy = match rest {
        [] => false,
        [Some(Literal::Bool(greedy))] => *greedy,
        _ => return None,
    };
    let run = if greedy { ".*" } else { ".*?" };
    let (left, right) = (literally(left), literally(right));
    let of = captured(of.again(), &format!("{left}({run}){right}"), case);
    Some(of.with("no_match", "empty"))
}

/// The name of the function an operator is.
// unproved(pending #5241)
const fn calc_name(calc: Calc) -> &'static str {
    match calc {
        Calc::Add => "add",
        Calc::Subtract => "subtract",
        Calc::Multiply => "multiply",
        Calc::Divide => "divide",
        Calc::Modulo => "modulo",
    }
}

/// A value as `string` writes it. `None` where how it does is not one of the
/// module's own ways.
fn printed(of: &Val) -> Option<Term> {
    let text = || Term::call("cast", vec![of.term.again()]).with("to", "string");
    match of.ty {
        Ty::Text | Ty::Null => Some(of.term.again()),
        Ty::Int | Ty::Long | Ty::Bool | Ty::Ip => Some(text()),
        // A `double` and a date are written in Java's form.
        Ty::Unknown => {
            let kind = Term::call("type_of", vec![of.term.again()]);
            let own = vec![Term::text("real"), Term::text("time")];
            let java = pure("string", vec![of.term.again()]);
            let own = test(kind, Op::Eq(None), own);
            Some(Term::choose(vec![(own, java)], Some(text())))
        }
        _ => None,
    }
}

/// `substring`: a place before 0 counts from the end, and both are cut at the
/// ends.
fn cut(of: &Term, from: i64, to: Option<i64>) -> Term {
    let part = |from: Term, count: Term| {
        Term::call("substring", vec![of.again(), from, count]).with("unit", "utf16")
    };
    let length = || utf16(of.again());
    if from >= 0 {
        match to {
            None => return part(whole(from), length()),
            Some(to) if to >= 0 => return part(whole(from), whole((to - from).max(0))),
            Some(_) => {}
        }
    }
    let place = |n: i64| {
        if n >= 0 {
            whole(n)
        } else {
            let from_end = Term::call("add", vec![length(), whole(n)]);
            Term::call("greatest", vec![from_end, whole(0)])
        }
    };
    let end = to.map_or_else(length, place);
    let count = Term::call("subtract", vec![end, place(from)]);
    part(place(from), Term::call("greatest", vec![count, whole(0)]))
}

fn captured(of: Term, pattern: &str, case: Case) -> Term {
    Term::call("capture", vec![of])
        .with("pattern", pattern)
        .with("dialect", Dialect::Re2)
        .with("flags", "s")
        .with("case", case)
        .with("group", crate::form::int(1))
}

/// Where a text is in another, from 0; missing where it is not.
fn place_of(of: Term, what: &str, case: Case) -> Term {
    let pattern = format!("^(.*?){}", literally(what));
    utf16(captured(of, &pattern, case))
}

/// A value, and the sign of the zero it may be.
pub(super) struct Number {
    pub(super) val: Val,
    /// 1 or -1, also for a zero, which has no sign in a module. `None` where it is
    /// never minus zero, and where nobody asks. A field is taken to hold none.
    pub(super) sign: Option<Term>,
}

/// Whether a number has a sign.
// unproved(pending #5241)
pub(super) fn signed(sign: Term, minus: bool) -> Predicate {
    test(sign, Op::Eq(None), vec![whole(if minus { -1 } else { 1 })])
}

/// -1 where a predicate holds, and else 1.
fn minus_where(holds: Predicate) -> Term {
    Term::choose(vec![(holds, whole(-1))], Some(whole(1)))
}

fn below_zero(of: &Val) -> Predicate {
    test(of.term.again(), Op::Lt, vec![whole(0)])
}

impl Number {
    const fn plain(val: Val) -> Self {
        Self { val, sign: None }
    }

    /// Its sign, whatever it is.
    // unproved(pending #5241)
    fn signs(&self, literal: Option<&Literal>) -> Term {
        match (&self.sign, literal) {
            (Some(sign), _) => sign.again(),
            (None, Some(Literal::Int(n))) => whole(if *n < 0 { -1 } else { 1 }),
            (None, Some(Literal::Real(x, _))) => whole(if *x < 0.0 { -1 } else { 1 }),
            _ => minus_where(below_zero(&self.val)),
        }
    }
}

#[verus_verify]
impl Lower<'_> {
    /// A field, or in a script the value of it that is read.
    ///
    /// In a script the name it is read by stands for the next pick, also where
    /// more names come after it.
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).s == old(self).s,
            final(self).merged == old(self).merged,
            r.ty == kind(name@, old(self).of_ecs()),
            final(self).reads.signs == old(self).reads.signs,
            final(self).reads.places == old(self).reads.places,
            final(self).reads.sure == (old(self).reads.sure || !optional),
            views(final(self).reads.optional@) == with_field(
                views(old(self).reads.optional@),
                name@,
                optional,
            ),
            old(self).reads.script is None ==> final(self).reads.script is None,
            old(self).reads.script is None ==> forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> worth(w, r.term, at, value_of(q, name@)),
            old(self).reads.script matches Some(before) ==> (final(self).reads.script matches Some(
                after,
            ) && after@ == before@.push(after@.last()) && chain::columns(after@)
                == chain::columns(before@).push(
                column_of(read_as(renamed(old(self).renamed), name@)),
            ) && (after@.last() is OrNull <==> old(self).reads.places) && !(after@.last() is SoFar)
                && forall|w: World, at: Scope, all: Seq<Bound>, picks: Seq<Value>, here: Scope|
                #![trigger chain::named(w, at, all, picks, here), worth(w, r.term, here, picks[chain::columns(before@).len() as int])]
                all.len() >= after@.len() && all.take(after@.len() as int) == after@ && chain::named(
                    w,
                    at,
                    all,
                    picks,
                    here,
                ) ==> worth(w, r.term, here, picks[chain::columns(before@).len() as int])),
    )]
    fn read(&mut self, name: &str, optional: bool) -> Val {
        if !optional {
            self.reads.sure = true;
        } else if !is_among(self.reads.optional.as_slice(), name) {
            proof_decl! { let ghost before = self.reads.optional@; }
            self.reads.optional.push(name.to_owned());
            proof! { assert(views(self.reads.optional@) =~= views(before).push(name@)); }
        }
        let ty = self.ty(name);
        let column = self.stored(name);
        let term = match self.reads.script.take() {
            Some(mut bounds) => {
                let term = bind(&mut bounds, column, self.reads.places);
                self.reads.script = Some(bounds);
                term
            }
            None => {
                let r = Term::field(&column, None);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope|
                        #![trigger old(self).fits(q, w, at)]
                        old(self).fits(q, w, at) implies worth(w, r, at, value_of(q, name@)) by {
                        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, value_of(q, name@)) by {
                            lemma_plain_gives(w, x, at, value_of(q, name@));
                        }
                    }
                }
                r
            }
        };
        Val::new(term, ty)
    }
}

impl Lower<'_> {
    /// An expression as a value.
    // unproved(pending #5241)
    pub(super) fn value(&mut self, node: &Expr) -> Val {
        self.number(node).val
    }

    /// The same, with the sign of a zero.
    // unproved(pending #5241)
    pub(super) fn number(&mut self, node: &Expr) -> Number {
        let Number { val, sign } = self.number_of(node);
        let at = self.s.place(node.at);
        let val = Val::new(val.term.at(at, self.s.via()), val.ty);
        Number { val, sign }
    }

    // unproved(pending #5241)
    fn number_of(&mut self, node: &Expr) -> Number {
        if let Some(literal) = literal_of(node) {
            let minus = self.reads.signs && is_minus_zero(&literal);
            return Number {
                val: Val::new(literal.term(), literal.ty()),
                sign: minus.then(|| whole(-1)),
            };
        }
        let val = match &node.says {
            Says::Signed { minus, of } => {
                let of = self.number(of);
                if !minus {
                    return of;
                }
                let term = Term::call("multiply", vec![of.val.term.again(), whole(-1)]);
                let val = Val::new(term, of.val.ty);
                let sign = Term::call("multiply", vec![of.signs(None), whole(-1)]);
                return self.with_sign(val, Some(sign));
            }
            Says::Math(first, rest) => return self.computed(node, first, rest),
            Says::Call { name, folded, args } => return self.call(name, *folded, args),
            Says::Field { name, optional } => self.read(name, *optional),
            _ => Val::new(self.unread_value(node), Ty::Unknown),
        };
        Number::plain(val)
    }

    /// A computed number with the sign of its zero, which a whole number has not.
    // unproved(pending #5241)
    fn with_sign(&self, val: Val, sign: Option<Term>) -> Number {
        let sign = sign.filter(|_| self.reads.signs && !matches!(val.ty, Ty::Int | Ty::Long));
        let sign = sign.map(|sign| {
            if val.ty == Ty::Double {
                return sign;
            }
            let why = self.unknown("whole_numbers", None);
            Term::open(&why, minus_where(below_zero(&val)), sign)
        });
        Number { val, sign }
    }

    /// A run of `+` and `-`, or of `*`, `/` and `%`, from the left.
    // unproved(pending #5241)
    fn computed(&mut self, node: &Expr, first: &Expr, rest: &[(Calc, Expr)]) -> Number {
        if rest.len() >= LONGEST {
            return Number::plain(Val::new(self.unread_value(node), Ty::Unknown));
        }
        let long = rest.len() > SHORT;
        let mut so_far = self.number(first);
        let mut by = literal_of(first);
        for (n, (calc, next)) in rest.iter().enumerate() {
            let literals = [by.take(), literal_of(next)];
            let right = self.number(next);
            so_far = self.arithmetic(*calc, &so_far, &right, &literals);
            if long && n % NAMED == NAMED - 1 && n + 1 < rest.len() {
                so_far = Number {
                    val: self.named(so_far.val),
                    sign: so_far
                        .sign
                        .map(|sign| self.named(Val::new(sign, Ty::Long)).term),
                };
            }
        }
        so_far
    }

    /// What a run has come to, by a name that a script gives it.
    // unproved(pending #5241)
    fn named(&mut self, so_far: Val) -> Val {
        let Some(bound) = &mut self.reads.script else {
            return so_far;
        };
        bound.push(Bound::SoFar(so_far.term));
        Val::new(Term::element(&element(bound.len() - 1)), so_far.ty)
    }

    /// What an operator gives of two numbers, and of the literals they are.
    // unproved(pending #5241)
    fn arithmetic(
        &self,
        calc: Calc,
        left: &Number,
        right: &Number,
        literals: &[Option<Literal>; 2],
    ) -> Number {
        let val = self.result(calc, &left.val, &right.val, literals[1].as_ref());
        if !self.reads.signs {
            return Number::plain(val);
        }
        let [a, b] = literals.each_ref().map(Option::as_ref);
        let sign = match calc {
            // A number above 0 leaves the sign as it is.
            Calc::Multiply | Calc::Divide if b.is_some_and(Literal::is_above_zero) => {
                left.sign.as_ref().map(Term::again)
            }
            Calc::Multiply if a.is_some_and(Literal::is_above_zero) => {
                right.sign.as_ref().map(Term::again)
            }
            Calc::Multiply | Calc::Divide => {
                Some(Term::call("multiply", vec![left.signs(a), right.signs(b)]))
            }
            Calc::Modulo => Some(left.signs(a)),
            // Two minus zeros make one, and so does one without a zero.
            Calc::Add | Calc::Subtract => {
                let adds = matches!(calc, Calc::Add);
                (left.sign.is_some() && (!adds || right.sign.is_some())).then(|| {
                    let both = Predicate::all(vec![
                        signed(left.signs(a), true),
                        signed(right.signs(b), adds),
                    ]);
                    minus_where(Predicate::some_of(vec![below_zero(&val), both]))
                })
            }
        };
        self.with_sign(val, sign)
    }

    // unproved(pending #5241)
    fn result(&self, calc: Calc, left: &Val, right: &Val, divisor: Option<&Literal>) -> Val {
        let name = calc_name(calc);
        let ty = match (left.ty, right.ty) {
            (Ty::Double, _) | (_, Ty::Double) => Ty::Double,
            (Ty::Int | Ty::Long, Ty::Int | Ty::Long) => Ty::Long,
            _ => Ty::Unknown,
        };
        let args = || vec![left.term.again(), right.term.again()];
        if matches!(calc, Calc::Divide | Calc::Modulo) {
            // The query fails where it divides by zero.
            if divisor.is_none_or(Literal::is_zero) {
                return Val::new(pure(name, args()), ty);
            }
            let cut = || Term::call(name, args()).with("result", "truncate");
            let term = if matches!(calc, Calc::Modulo) || ty == Ty::Long {
                cut()
            } else if ty == Ty::Double {
                Term::call(name, args()).with("result", "real")
            } else {
                let why = self.unknown("whole_numbers", None);
                let exact = Term::call(name, args()).with("result", "real");
                Term::open(&why, cut(), exact)
            };
            return Val::new(term, ty);
        }
        let both = vec![
            Val::new(left.term.again(), left.ty),
            Val::new(right.term.again(), right.ty),
        ];
        Val::new(self.by_row(name, both).term, ty)
    }

    /// A function whose row is an expression, or a box.
    fn by_row(&self, name: &str, args: Vec<Val>) -> Val {
        let row = self.s.profile.row("function", name);
        let given: Vec<Given> = args
            .iter()
            .map(|arg| Given {
                term: arg.term.again(),
                test: None,
            })
            .collect();
        let made = row
            .filter(|row| matches!(row.lowers, Lowers::Term(_)))
            .and_then(|row| row.fill(&given));
        let ty = row
            .and_then(|row| row.gives.as_deref())
            .map_or(Ty::Unknown, Ty::read);
        let term = made.map_or_else(
            || pure(name, args.into_iter().map(|a| a.term).collect()),
            Term::from_json,
        );
        Val::new(term, ty)
    }

    // unproved(pending #5241)
    fn call(&mut self, name: &str, folded: bool, args: &[Expr]) -> Number {
        if let (Some(calc), [left, right]) = (calculation(name), args) {
            let literals = [literal_of(left), literal_of(right)];
            let (left, right) = (self.number(left), self.number(right));
            return self.arithmetic(calc, &left, &right, &literals);
        }
        let literals: Vec<_> = args.iter().map(literal_of).collect();
        // A place that has no value reads as a default: a script runs also where
        // a field of one has none.
        let places = match name {
            "substring" => 1,
            "indexOf" => 2,
            _ => args.len(),
        };
        let mut given = Vec::new();
        for (n, arg) in args.iter().enumerate() {
            let outer = self.reads.places;
            self.reads.places = outer || n >= places;
            given.push(self.value(arg));
            self.reads.places = outer;
        }
        let case = if folded { Case::Simple } else { Case::Exact };
        Number::plain(match made(name, &given, &literals, case) {
            Some(term) => Val::new(term, self.gives(name)),
            None => self.by_row(name, given),
        })
    }

    pub(super) fn gives(&self, name: &str) -> Ty {
        let row = self.s.profile.row("function", name);
        row.and_then(|row| row.gives.as_deref())
            .map_or(Ty::Unknown, Ty::read)
    }
}
