//! What a script computes: the values of expressions.
//!
//! Verus: pending #5241

use crate::eql::value::{Literal, literally};
use crate::esql::value::Ty;
use crate::form::{Constant, Op, Term};
use crate::index::{Val, pure, test};
use crate::profile::{Given, Lowers};
use crate::words::{Case, Dialect};
use opentide_eql::reading::{Calc, Expr, Says};

use super::{Bound, Lower, element, is_arithmetic, literal_of};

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

fn whole(n: i64) -> Term {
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
            [_, Some(Literal::Int(from))] => Some(cut(&of.term, *from, None)),
            [_, Some(Literal::Int(from)), Some(Literal::Int(to))] => {
                Some(cut(&of.term, *from, Some(*to)))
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

/// `indexOf`, from the start or from a place.
// unproved(pending #5241)
fn found_at(of: &Term, literals: &[Option<Literal>], case: Case) -> Option<Term> {
    let [_, Some(Literal::Text(what)), rest @ ..] = literals else {
        return None;
    };
    if what.is_empty() {
        return None;
    }
    match rest {
        [] => Some(place_of(of.again(), what, case)),
        [Some(Literal::Int(from))] if *from <= 0 => Some(place_of(of.again(), what, case)),
        [Some(Literal::Int(from))] => {
            let rest = cut(of, *from, None);
            let place = place_of(rest, what, case);
            Some(Term::call("add", vec![place, whole(*from)]))
        }
        _ => None,
    }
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

impl Lower<'_> {
    /// An expression as a value.
    // unproved(pending #5241)
    pub(super) fn value(&mut self, node: &Expr) -> Val {
        let val = self.value_of(node);
        let at = self.s.place(node.at);
        Val::new(val.term.at(at, self.s.via()), val.ty)
    }

    // unproved(pending #5241)
    fn value_of(&mut self, node: &Expr) -> Val {
        if let Some(literal) = literal_of(node) {
            return Val::new(literal.term(), literal.ty());
        }
        match &node.says {
            Says::Field { name, optional } => self.read(name, *optional),
            Says::Signed { minus, of } => {
                let of = self.value(of);
                if *minus {
                    let term = Term::call("multiply", vec![of.term, whole(-1)]);
                    Val::new(term, of.ty)
                } else {
                    of
                }
            }
            Says::Math(first, rest) => self.computed(node, first, rest),
            Says::Call { name, folded, args } => self.call(name, *folded, args),
            _ => Val::new(self.unread_value(node), Ty::Unknown),
        }
    }

    /// A field, or in a script the value of it that is read.
    // unproved(pending #5241)
    fn read(&mut self, name: &str, optional: bool) -> Val {
        if !optional {
            self.reads.sure = true;
        } else if !self.reads.optional.iter().any(|n| n == name) {
            self.reads.optional.push(name.to_owned());
        }
        let ty = self.ty(name);
        let column = self.stored(name);
        let term = match &mut self.reads.script {
            Some(bound) => {
                bound.push(Bound::Value(column));
                Term::element(&element(bound.len() - 1))
            }
            None => Term::field(&column, None),
        };
        Val::new(term, ty)
    }

    /// A run of `+` and `-`, or of `*`, `/` and `%`, from the left.
    // unproved(pending #5241)
    fn computed(&mut self, node: &Expr, first: &Expr, rest: &[(Calc, Expr)]) -> Val {
        if rest.len() >= LONGEST {
            return Val::new(self.unread_value(node), Ty::Unknown);
        }
        let long = rest.len() > SHORT;
        let mut so_far = self.value(first);
        for (n, (calc, next)) in rest.iter().enumerate() {
            let divisor = literal_of(next);
            let right = self.value(next);
            so_far = self.arithmetic(calc_name(*calc), so_far, right, divisor.as_ref());
            if long && n % NAMED == NAMED - 1 && n + 1 < rest.len() {
                so_far = self.named(so_far);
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

    // unproved(pending #5241)
    fn arithmetic(&mut self, name: &str, left: Val, right: Val, divisor: Option<&Literal>) -> Val {
        let ty = match (left.ty, right.ty) {
            (Ty::Double, _) | (_, Ty::Double) => Ty::Double,
            (Ty::Int | Ty::Long, Ty::Int | Ty::Long) => Ty::Long,
            _ => Ty::Unknown,
        };
        let args = || vec![left.term.again(), right.term.again()];
        if name == "divide" || name == "modulo" {
            // The query fails where it divides by zero.
            let zero = match divisor {
                Some(Literal::Int(n)) => *n == 0,
                Some(Literal::Real(x, _)) => *x == 0.0,
                _ => true,
            };
            if zero {
                return Val::new(pure(name, args()), ty);
            }
            let cut = || Term::call(name, args()).with("result", "truncate");
            let term = if name == "modulo" || ty == Ty::Long {
                cut()
            } else if ty == Ty::Double {
                Term::call(name, args()).with("result", "real")
            } else {
                let why = self.unknown("whole_numbers", None);
                let real = Term::call(name, args()).with("result", "real");
                Term::open(&why, cut(), real)
            };
            return Val::new(term, ty);
        }
        Val::new(self.by_row(name, vec![left, right]).term, ty)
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
    pub(super) fn call(&mut self, name: &str, folded: bool, args: &[Expr]) -> Val {
        let literals: Vec<_> = args.iter().map(literal_of).collect();
        let mut given = Vec::new();
        for arg in args {
            given.push(self.value(arg));
        }
        let case = if folded { Case::Simple } else { Case::Exact };
        if is_arithmetic(name)
            && let ([_, divisor], [_, _]) = (literals.as_slice(), given.as_slice())
            && let (Some(right), Some(left)) = (given.pop(), given.pop())
        {
            return self.arithmetic(name, left, right, divisor.as_ref());
        }
        match made(name, &given, &literals, case) {
            Some(term) => Val::new(term, self.gives(name)),
            None => self.by_row(name, given),
        }
    }

    fn gives(&self, name: &str) -> Ty {
        let row = self.s.profile.row("function", name);
        row.and_then(|row| row.gives.as_deref())
            .map_or(Ty::Unknown, Ty::read)
    }
}
