//! The operators of an expression: `+`, `.`, arithmetic, comparisons, `IN` and `LIKE`.

#[cfg(verus_keep_ghost)]
use super::{Meant, cut_free, like_holds, told_val};
use super::{Val, constant, is, parts};
use crate::form::{Argument, Boxed, Choice, Op, Predicate, Term, Why};
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::{among, compared, joined_by, negated};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{column, join_column};
use crate::spl::plain::{Expr, Join, Sign};
use crate::spl::table::{Kind, seconds, whole};
use crate::spl::time;
#[cfg(verus_keep_ghost)]
use crate::told::true_when;
use crate::words::{As, Case, Elements, Truth, Wildcards};
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

/// How large a term may be to be written twice.
const TWICE: usize = 400;

#[verus_verify]
impl Lowering<'_> {
    // TEMP(spl): proved by T4a
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            r.kind == join_column(join, column(left.kind, left.list), column(right.kind, right.list)).kind,
            r.list == join_column(join, column(left.kind, left.list), column(right.kind, right.list)).list,
            cut_free(*final(self), *old(self)) ==> forall|w: World, at: Scope, a: Meant, b: Meant|
                told_val(left, w, at, a) && told_val(right, w, at, b) ==> #[trigger] told_val(
                    r,
                    w,
                    at,
                    joined_by(join, a, b),
                ),
    )]
    pub(super) fn operate(&mut self, at: ByteSpan, join: Join, left: Val, right: Val) -> Val {
        let concat =
            |left: &Val, right: &Val| Term::call("concat", vec![left.plain(), right.plain()]);
        match join {
            Join::Point => Val::made(concat(&left, &right), Kind::Str),
            Join::Plus => {
                let numeric = |v: &Val| matches!(v.kind, Kind::Num | Kind::Time);
                if numeric(&left) && numeric(&right) {
                    self.arithmetic("add", left, right)
                } else if numeric(&left) || numeric(&right) {
                    // A number and what is none give nothing.
                    self.arithmetic("add", left, right)
                } else if left.wants_text() || right.wants_text() {
                    Val::made(concat(&left, &right), Kind::Str)
                } else if parts(left.term.draft()) + parts(right.term.draft()) > TWICE {
                    // Each side is written twice below, and that is too large.
                    self.session.cut(at, "a sum too large for a module");
                    Val::made(
                        Term::boxed(Boxed::new(
                            "+",
                            Why::Unsupported,
                            vec![Argument::Of(left.plain()), Argument::Of(right.plain())],
                        )),
                        Kind::Text,
                    )
                } else {
                    // Two numbers are added, and anything else is put together.
                    let texts = concat(&left, &right);
                    let sum = self.arithmetic("add", left, right);
                    let either = Term::call("coalesce", vec![sum.plain(), texts]);
                    Val::made(either, Kind::Text)
                }
            }
            Join::Minus => self.arithmetic("subtract", left, right),
            Join::Times => self.arithmetic("multiply", left, right),
            Join::Over => self.arithmetic("divide", left, right),
            Join::Modulo => self.arithmetic("modulo", left, right),
        }
    }

    // TEMP(spl): proved by T4a
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            r.kind is Num || r.kind is Time,
    )]
    pub(super) fn arithmetic(&mut self, what: &str, left: Val, right: Val) -> Val {
        let add = matches!(what, "add" | "subtract");
        match (left.kind, right.kind) {
            (Kind::Time, Kind::Time) if what == "subtract" => {
                let between = Term::call(what, vec![left.term, right.term]);
                return Val::made(seconds(between), Kind::Num);
            }
            (Kind::Time, Kind::Num) if add => {
                let by = match right.integer() {
                    Some(n) => time::length(n),
                    None => time::lasting(right.term),
                };
                return Val::made(Term::call(what, vec![left.term, by]), Kind::Time);
            }
            (Kind::Num, Kind::Time) if what == "add" => {
                return self.arithmetic(what, right, left);
            }
            _ => {}
        }
        // A time has whole seconds here, or as many digits as it needs.
        let exact = |v: &Val| v.whole || v.kind == Kind::Time;
        if !(exact(&left) && exact(&right)) {
            self.digits();
        }
        let of = Term::call(what, vec![left.plain(), right.plain()]);
        let of = match what {
            "divide" => of.with("result", "real"),
            "modulo" => of.with("result", "floor"),
            _ => of,
        };
        Val {
            whole: left.whole && right.whole && what != "divide",
            ..Val::made(of, Kind::Num)
        }
    }

    /// `-a`: the number that is `0` less than it.
    // TEMP(spl): proved by T4a
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            r.kind is Num && !r.list,
            cut_free(*final(self), *old(self)) ==> forall|w: World, at: Scope, a: Meant|
                told_val(value, w, at, a) ==> #[trigger] told_val(r, w, at, negated(a)),
    )]
    pub(super) fn negate(&mut self, value: Val) -> Val {
        self.arithmetic("subtract", constant("0"), value)
    }

    /// Two values compared.
    // TEMP(spl): proved by T4a
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> forall|w: World, at: Scope, a: Meant, b: Meant|
                told_val(*left, w, at, a) && told_val(right, w, at, b) ==> #[trigger] true_when(
                    w,
                    r,
                    at,
                    compared(sign, a, b) == Value::Bool(true),
                ),
    )]
    pub(super) fn compare(&mut self, sign: Sign, left: &Val, right: Val) -> Predicate {
        let not = sign == Sign::Ne;
        let equal = not || sign == Sign::Eq;
        let op = || match sign {
            Sign::Lt => Op::Lt,
            Sign::Le => Op::Le,
            Sign::Gt => Op::Gt,
            Sign::Ge => Op::Ge,
            Sign::Eq | Sign::Ne => Op::Eq(None),
        };
        let negated = |p: Predicate| if not { p.negated() } else { p };
        if left.kind == Kind::Time && right.kind == Kind::Time {
            return negated(is(left.term.again(), op(), right.term));
        }
        let timed = left.kind == Kind::Time || right.kind == Kind::Time;
        if left.wants_text() || right.wants_text() {
            let how = if equal {
                Elements::Any
            } else {
                Elements::Single
            };
            let of = is(left.plain(), op(), right.plain()).converted(As::Str);
            return negated(of.elements(how));
        }
        if timed || left.wants_number() || right.wants_number() {
            let of = is(left.plain(), op(), right.plain()).converted(As::Number);
            return negated(of.elements(Elements::Single));
        }
        let of = |how: Elements| {
            is(left.plain(), op(), right.plain())
                .converted(As::Auto)
                .elements(how)
        };
        if !equal {
            return of(Elements::Single);
        }
        if !(left.list && right.list) {
            return negated(of(Elements::Any));
        }
        // One value is equal to a list that has it; two lists, when they are the
        // same.
        let several = |v: &Val| is(Term::call("size", vec![v.plain()]), Op::Gt, whole(1));
        let both = Predicate::all(vec![several(left), several(&right)]);
        let same = Term::bool(negated(
            is(left.plain(), Op::Eq(None), right.plain()).elements(Elements::Whole),
        ));
        let shared = Term::bool(negated(of(Elements::Any)));
        Predicate::truth(Term::choose(vec![(both, same)], Some(shared)))
    }

    /// `x IN (a, b)`, which is `x=a OR x=b`: one test where its values are of one
    /// type.
    // TEMP(spl): proved by T4a
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> forall|
                w: World,
                at: Scope,
                a: Meant,
                bs: Seq<Meant>,
            |
                told_val(*tested, w, at, a) && bs.len() == values@.len() && (forall|i: int|
                    0 <= i < bs.len() ==> told_val(values@[i], w, at, #[trigger] bs[i]))
                    ==> #[trigger] true_when(w, r, at, among(a, bs) == Value::Bool(true)),
    )]
    pub(super) fn one_of(&mut self, tested: &Val, values: Vec<Val>) -> Predicate {
        let texts = values.iter().all(Val::wants_text);
        let numbers = values.iter().all(|v| v.integer().is_some());
        if texts && tested.kind != Kind::Time {
            let values = values.into_iter().map(|v| v.term).collect();
            return Predicate::test(tested.plain(), Op::Eq(None), values, Truth::False)
                .converted(As::Str);
        }
        if numbers {
            let values = values.into_iter().map(|v| v.term).collect();
            return Predicate::test(tested.plain(), Op::Eq(None), values, Truth::False)
                .converted(As::Number)
                .elements(Elements::Single);
        }
        let of = values
            .into_iter()
            .map(|v| self.compare(Sign::Eq, tested, v))
            .collect();
        Predicate::some_of(of)
    }

    // TEMP(spl): proved by T4a
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r matches Some(p) ==> forall|
                on: meaning::On,
                w: World,
                at: Scope,
                a: Meant,
                b: Meant,
            |
                self.asked_as(on, w, at) && told_val(*tested, w, at, a) && told_val(
                    *pattern,
                    w,
                    at,
                    b,
                ) ==> #[trigger] true_when(w, p, at, like_holds(on, a, b, *tested_of, *pattern_of)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the expression")
    )]
    pub(super) fn like(
        &self,
        tested: &Val,
        pattern: &Val,
        tested_of: &Expr,
        pattern_of: &Expr,
    ) -> Option<Predicate> {
        // A backslash escapes nothing here, as it would in the module.
        let written = pattern.literal()?.replace('\\', "\\\\");
        Some(is(
            tested.plain(),
            Op::Glob(Choice::of(Case::Exact), Wildcards::Sql),
            Term::text(&written),
        ))
    }
}
