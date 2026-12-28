//! The operators of an expression: `+`, `.`, arithmetic, comparisons, `IN` and `LIKE`.

use super::{Val, is, parts};
use crate::form::{Argument, Boxed, Choice, Op, Predicate, Term, Why};
use crate::spl::Lowering;
use crate::spl::plain::{Join, Sign};
use crate::spl::table::{Kind, seconds, whole};
use crate::spl::time;
use crate::words::{As, Case, Elements, Truth, Wildcards};

/// How large a term may be to be written twice.
const TWICE: usize = 400;

impl Lowering<'_> {
    // unproved(pending #5244)
    pub(super) fn operate(&mut self, join: Join, left: Val, right: Val) -> Val {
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

    // unproved(pending #5244)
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

    /// Two values compared.
    // unproved(pending #5244)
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
    // unproved(pending #5244)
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

    // unproved(pending #5244)
    pub(super) fn like(&self, tested: &Val, pattern: &Val) -> Option<Predicate> {
        // A backslash escapes nothing here, as it would in the module.
        let written = pattern.literal()?.replace('\\', "\\\\");
        Some(is(
            tested.plain(),
            Op::Glob(Choice::of(Case::Exact), Wildcards::Sql),
            Term::text(&written),
        ))
    }
}
