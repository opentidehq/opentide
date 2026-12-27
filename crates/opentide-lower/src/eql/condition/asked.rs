//! What the index is asked: comparisons, lookups, patterns and functions that
//! hold or not.
//!
//! Verus: pending #5241

use crate::eql::value::{Folded, Literal, Reading, expression, folded, glob, java_double, wild};
use crate::esql::value::Ty;
use crate::form::{Op, Predicate, Term};
use crate::index::{Order, Val, any_of, equal, in_networks, negated, ordered, pure_of_event, test};
use crate::texts::address::{addressed, as_own};
use crate::words::{Case, Dialect, Span, Truth, Wildcards};
use opentide_eql::reading::{Calc, Expr, How, Says, Sign};
use opentide_lucene::regexp::collapse_quantifiers;

use std::cmp::Ordering;

use super::script::{Number, signed, whole};
use super::{
    Cond, Left, Lower, Nulls, calculation, constant, fields_in, has_null, is_arithmetic, is_field,
    is_minus_zero, is_one_text, literal_of, mirrored, nulls_in, numbers_in_order, reads_a_field,
    real, written,
};

/// What Elasticsearch compares instead, where it takes a factor over.
enum Over<'e> {
    /// An expression, in an order to a literal.
    Compared(&'e Expr, Sign, Literal),
    /// What this lowering does not say.
    Unsaid,
}

/// Whether an expression is the number 0.
// unproved(pending #5241)
fn is_zero(node: &Expr) -> bool {
    literal_of(node).is_some_and(|literal| literal.is_zero())
}

/// Whether what a query writes comes to a number above 0: one, or a sum or a
/// product of some.
// unproved(pending #5241)
fn is_above_zero(node: &Expr) -> bool {
    match &node.says {
        Says::Math(first, rest) => {
            is_above_zero(first)
                && rest.iter().all(|(calc, next)| {
                    matches!(calc, Calc::Add | Calc::Multiply) && is_above_zero(next)
                })
        }
        _ => literal_of(node).is_some_and(|literal| literal.is_above_zero()),
    }
}

/// Whether a literal is a number that is not whole.
// unproved(pending #5241)
fn is_fraction(literal: &Literal) -> bool {
    matches!(literal, Literal::Real(x, _) if x.fract() != 0.0)
}

/// What kind of number an expression gives.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Whole,
    Float,
    Double,
    /// The mapping of a field would say.
    Unknown,
}

/// The operator of a function that multiplies or divides.
// unproved(pending #5241)
fn factor(name: &str) -> Option<Calc> {
    calculation(name).filter(|calc| matches!(calc, Calc::Multiply | Calc::Divide))
}

/// The kind of what is computed from two numbers.
// unproved(pending #5241)
fn common(a: Kind, b: Kind) -> Kind {
    [Kind::Double, Kind::Unknown, Kind::Float]
        .into_iter()
        .find(|kind| a == *kind || b == *kind)
        .unwrap_or(Kind::Whole)
}

/// A literal as the index has it beside a field: a `float` field holds the nearest
/// of that type, and one of whole numbers has no minus zero.
// unproved(pending #5241)
fn as_indexed(kind: Kind, literal: Literal) -> Literal {
    match (kind, &literal) {
        (Kind::Whole, Literal::Real(x, _)) if *x == 0.0 => Literal::Int(0),
        (Kind::Float, Literal::Text(text)) => match text.parse::<f32>() {
            Ok(x) if x.is_finite() => real_of(f64::from(x)),
            _ => literal,
        },
        (Kind::Float | Kind::Double, _) => converted(kind, literal),
        _ => literal,
    }
}

/// A literal in a list, as the kind of number that is looked up there.
// unproved(pending #5241)
fn converted(kind: Kind, literal: Literal) -> Literal {
    let x = match &literal {
        Literal::Int(n) => real(*n),
        Literal::Real(x, _) => *x,
        _ => return literal,
    };
    match kind {
        Kind::Whole => rounded(x).map_or(literal, Literal::Int),
        // No value is as large as one that is none of the type.
        Kind::Float if nearest(x).is_finite() && nearest(x).total_cmp(&x).is_ne() => {
            real_of(nearest(x))
        }
        // One past 2^53 may be none of the doubles.
        Kind::Double if x.abs() >= 9_007_199_254_740_992.0 => real_of(x),
        _ => literal,
    }
}

fn real_of(x: f64) -> Literal {
    Literal::Real(x, x.to_string())
}

/// The nearest whole number, and the larger of two. `None` for one so large that
/// it is whole.
// unproved(pending #5241)
#[expect(
    clippy::cast_possible_truncation,
    reason = "every number between the bounds is an `i64`"
)]
fn rounded(x: f64) -> Option<i64> {
    let bound = 4_503_599_627_370_496.0;
    let below = x.floor();
    // `x + 0.5` may be rounded itself.
    let up = if x - below < 0.5 { 0.0 } else { 1.0 };
    (-bound < x && x < bound).then_some((below + up) as i64)
}

/// An expression without the signs before it.
// unproved(pending #5241)
fn unsigned(node: &Expr) -> &Expr {
    match &node.says {
        Says::Signed { of, .. } => unsigned(of),
        _ => node,
    }
}

/// The nearest `float`.
// unproved(pending #5241)
#[expect(
    clippy::cast_possible_truncation,
    reason = "the index rounds in the same way"
)]
fn nearest(x: f64) -> f64 {
    f64::from(x as f32)
}

/// Whether it compares.
// unproved(pending #5241)
fn has_comparison(node: &Expr) -> bool {
    matches!(node.says, Says::Compare(..)) || node.parts().into_iter().any(has_comparison)
}

/// Whether it has `and`, `or` or `not`.
// unproved(pending #5241)
fn has_connective(node: &Expr) -> bool {
    matches!(node.says, Says::And(_) | Says::Or(_) | Says::Not(_))
        || node.parts().into_iter().any(has_connective)
}

// unproved(pending #5241)
const fn order(sign: Sign) -> Order {
    match sign {
        Sign::Lt => Order::Lt,
        Sign::Le => Order::Le,
        Sign::Gt => Order::Gt,
        _ => Order::Ge,
    }
}

// unproved(pending #5241)
const fn how_text(how: How) -> &'static str {
    match how {
        How::In => "in",
        How::InFold => "in~",
        How::Is => ":",
        How::Like => "like",
        How::LikeFold => "like~",
        How::Regex => "regex",
        How::RegexFold => "regex~",
    }
}

/// Whether a script's regular expression is one of Java's. The operators only
/// Lucene has mean something else there, and flags in the pattern have no place
/// in a node.
fn in_java(pattern: &str) -> bool {
    !pattern.contains(['@', '~', '&', '<', '>', '#', '"']) && !pattern.contains("(?")
}

/// A pattern of the index as the module writes one: `\` before any character is
/// that character, and at the end itself.
fn escapes(pattern: &str) -> String {
    let mut out = String::new();
    let mut chars = pattern.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => match chars.next() {
                Some(c @ ('*' | '?' | '\\')) => out.extend(['\\', c]),
                Some(c) => out.push(c),
                None => out.push_str(r"\\"),
            },
            c => out.push(c),
        }
    }
    out
}

impl Lower<'_> {
    /// The key of another step and that of this one, where its condition is
    /// asked of this step: a box reads the one for the other.
    // unproved(pending #5241)
    pub(super) fn renaming(&self) -> Vec<Term> {
        let pair = self.renamed.iter();
        pair.flat_map(|(from, to)| [Term::text(from), Term::text(to)])
            .collect()
    }

    /// A box of the part that is asked: it is given the event and what the query
    /// writes of it, so that no other question shares its answer.
    // unproved(pending #5241)
    pub(super) fn boxed_part(&self, name: &str) -> Predicate {
        let written = self.source.get(self.asking.start..self.asking.end);
        let written = written.unwrap_or_default();
        let mut args = vec![Term::text(written)];
        args.extend(self.renaming());
        let of = pure_of_event(name, args);
        // Its place says that what stands within the part is kept in it.
        let of = of.at(self.s.place(self.asking), self.s.via());
        Predicate::settle(Predicate::truth(of))
    }

    // unproved(pending #5241)
    pub(super) fn compared(
        &mut self,
        left: &Expr,
        right: &Expr,
        sign: Sign,
        literal: Option<Literal>,
    ) -> Cond {
        // A sign before what reads a field goes over to the literal.
        if let Says::Signed { minus, of } = &left.says
            && reads_a_field(of)
        {
            if !minus {
                return self.compared(of, right, sign, literal);
            }
            if let Some(literal) = literal.as_ref().and_then(Literal::negative) {
                return self.compared(of, right, mirrored(sign), Some(literal));
            }
        }
        match self.taken_over(left, sign, right, literal.as_ref()) {
            Some(Over::Compared(of, sign, to)) => return self.compared(of, right, sign, Some(to)),
            Some(Over::Unsaid) => return self.not_followed(left, right, sign),
            None => {}
        }
        let Some(literal) = literal else {
            return self.beside_constant(left, right, sign);
        };
        let kind = self.kind(left);
        if is_minus_zero(&literal) && is_field(left) && kind == Kind::Unknown {
            return self.not_followed(left, right, sign);
        }
        let literal = if is_field(left) {
            as_indexed(kind, literal)
        } else {
            literal
        };
        // Beside a whole number of the index -0.0 is 0, and beside a `float` a number just
        // below 0 is -0.0.
        let minus = is_minus_zero(&literal);
        let literal = if minus {
            Literal::Real(0.0, "0.0".to_owned())
        } else {
            literal
        };
        self.start(!is_field(left));
        self.reads.signs = literal.is_zero();
        let Number {
            val: of,
            sign: zeros,
        } = self.number(left);
        let readings = self.readings(&of, &literal);
        if matches!(sign, Sign::Eq | Sign::Ne) {
            let is = equal(&of, &literal, readings);
            let holds = match zeros {
                Some(zeros) => Predicate::all(vec![is, signed(zeros, minus)]),
                None if minus => self.never(left),
                None => is,
            };
            let is = self.answered(holds, false);
            return Self::turned(is, sign == Sign::Ne);
        }
        // Java puts minus zero before zero, and a module takes them for one.
        let parted = matches!(
            (sign, minus),
            (Sign::Lt | Sign::Ge, false) | (Sign::Le | Sign::Gt, true)
        );
        let below = matches!(sign, Sign::Lt | Sign::Le);
        let zeros = zeros.filter(|_| parted);
        let order = match (parted, below) {
            (false, _) => order(sign),
            (true, true) if zeros.is_some() => Order::Le,
            (true, true) => Order::Lt,
            (true, false) => Order::Ge,
        };
        let version = self.unknown("version", None);
        let is = ordered(&of, order, &literal, readings, &version);
        let holds = match zeros {
            Some(zeros) => Predicate::all(vec![is, signed(zeros, below)]),
            None => is,
        };
        let of = self.answered(holds, true);
        self.of_constants(of, &[left, right], false)
    }

    /// Whether a list with a literal finds another number of what a script computes than
    /// `==` does, which rounds none and takes a sign and a factor over: `-x == 0.0` is
    /// `x == -0.0`.
    // unproved(pending #5241)
    pub(super) fn is_another_in_a_list(&self, left: &Expr, value: &Expr) -> bool {
        let Some(literal) = literal_of(value) else {
            return false;
        };
        let turned = matches!(left.says, Says::Signed { minus: true, .. });
        // A whole 0 has no sign, beside whole numbers.
        let whole = matches!(literal, Literal::Int(_)) && self.kind(left) == Kind::Whole;
        if turned && literal.is_zero() && !whole {
            return true;
        }
        let over = self.taken_over(left, Sign::Eq, value, Some(&literal));
        if over.is_some() {
            return true;
        }
        let kind = self.kind(left);
        let to = converted(kind, literal.clone());
        kind == Kind::Unknown && (is_fraction(&literal) || is_minus_zero(&literal))
            || numbers_in_order(&literal, &to).is_some_and(Ordering::is_ne)
    }

    /// Whether a value that is never minus zero is that.
    // unproved(pending #5241)
    fn never(&mut self, of: &Expr) -> Predicate {
        self.s
            .leave_out(of.at, "a whole number and a field are never minus zero");
        Predicate::literal(Truth::False)
    }

    /// A comparison with what the query computes from literals.
    // unproved(pending #5241)
    fn beside_constant(&mut self, left: &Expr, right: &Expr, sign: Sign) -> Cond {
        // The index reads it as a `float`, and Elasticsearch takes a sign over.
        let rounded = is_field(unsigned(left)) && self.kind(left) == Kind::Float;
        let turned = matches!(left.says, Says::Signed { minus: true, .. });
        let turned = turned && !is_above_zero(right);
        if (rounded || turned) && self.kind(right) != Kind::Whole {
            return self.not_followed(left, right, sign);
        }
        self.start(!is_field(left));
        self.reads.signs = true;
        let of = self.number(left);
        let to = self.number(right);
        // Which zero it is beside is not followed.
        if to.sign.is_some() || (of.sign.is_some() && !is_above_zero(right)) {
            return self.not_followed(left, right, sign);
        }
        if matches!(sign, Sign::Eq | Sign::Ne) {
            let is = test(of.val.term, Op::Eq(None), vec![to.val.term]);
            let is = self.answered(is, false);
            return Self::turned(is, sign == Sign::Ne);
        }
        let holds = test(of.val.term, order(sign).op(), vec![to.val.term]);
        let of = self.answered(holds, true);
        self.of_constants(of, &[left, right], false)
    }

    /// Elasticsearch takes a whole number that multiplies or divides a `double`
    /// to the other side of a comparison with a whole number: `d * 49 == 1` is
    /// `d == 1.0 / 49`, which holds where the product is not 1.
    // unproved(pending #5241)
    fn taken_over<'e>(
        &self,
        left: &'e Expr,
        sign: Sign,
        right: &Expr,
        literal: Option<&Literal>,
    ) -> Option<Over<'e>> {
        match &left.says {
            Says::Math(first, rest) => match rest.as_slice() {
                [(calc, next)] => self.scaled(*calc, first, next, sign, right, literal),
                _ => None,
            },
            Says::Call { name, args, .. } => match (factor(name), args.as_slice()) {
                (Some(calc), [first, next]) => self.scaled(calc, first, next, sign, right, literal),
                _ => None,
            },
            _ => None,
        }
    }

    /// The same of one `*` or `/`.
    // unproved(pending #5241)
    fn scaled<'e>(
        &self,
        calc: Calc,
        first: &'e Expr,
        next: &'e Expr,
        sign: Sign,
        right: &Expr,
        literal: Option<&Literal>,
    ) -> Option<Over<'e>> {
        if !matches!(calc, Calc::Multiply | Calc::Divide) {
            return None;
        }
        // A number that is not whole is not taken over.
        if self.double_typed(right) {
            return None;
        }
        let (of, by) = if !reads_a_field(next) {
            (first, next)
        } else if !reads_a_field(first) {
            (next, first)
        } else {
            return None;
        };
        if !self.double_typed(of) || self.double_typed(by) {
            return None;
        }
        // `2 / d < 4` is taken for `2 < 4 * d`, whatever the sign of `d`.
        if calc == Calc::Divide && !reads_a_field(first) {
            return Some(Over::Unsaid);
        }
        if is_zero(by) {
            return None;
        }
        let (Some(Literal::Int(k)), Some(Literal::Int(n))) = (literal_of(by), literal) else {
            // Elasticsearch works out what reads no field before it does this.
            return Some(Over::Unsaid);
        };
        let sign = if k < 0 { mirrored(sign) } else { sign };
        let to = if calc == Calc::Multiply {
            real(*n) / real(k)
        } else {
            real(*n) * real(k)
        };
        Some(Over::Compared(of, sign, Literal::Real(to, java_double(to))))
    }

    /// The kind of number an expression gives.
    // unproved(pending #5241)
    fn kind(&self, node: &Expr) -> Kind {
        let of = |ty| match ty {
            Ty::Int | Ty::Long => Kind::Whole,
            Ty::Double => Kind::Double,
            _ => Kind::Unknown,
        };
        match &node.says {
            Says::Number(raw) => written(raw).map_or(Kind::Unknown, |n| of(n.ty())),
            Says::Field { name, .. } if self.is_float(name) => Kind::Float,
            Says::Field { name, .. } => of(self.ty(name)),
            Says::Signed { of, .. } => self.kind(of),
            Says::Math(first, rest) => {
                let rest = rest.iter().map(|(_, next)| self.kind(next));
                rest.fold(self.kind(first), common)
            }
            Says::Call { name, args, .. } if is_arithmetic(name) => {
                let kinds = args.iter().map(|arg| self.kind(arg));
                kinds.reduce(common).unwrap_or(Kind::Unknown)
            }
            Says::Call { name, .. } => of(self.gives(name)),
            _ => Kind::Unknown,
        }
    }

    /// Whether the mapping or the writing of a number says it is no whole one.
    // unproved(pending #5241)
    fn double_typed(&self, node: &Expr) -> bool {
        match &node.says {
            Says::Number(raw) => matches!(written(raw), Some(Literal::Real(..))),
            Says::Field { name, .. } => self.ty(name) == Ty::Double,
            Says::Signed { of, .. } => self.double_typed(of),
            Says::Math(first, rest) => self.double_run(first, rest),
            Says::Call { name, args, .. } => {
                is_arithmetic(name) && args.iter().any(|arg| self.double_typed(arg))
            }
            _ => false,
        }
    }

    // unproved(pending #5241)
    fn double_run(&self, first: &Expr, rest: &[(Calc, Expr)]) -> bool {
        self.double_typed(first) || rest.iter().any(|(_, next)| self.double_typed(next))
    }

    /// `x == null` asks whether `x` has no value and `x != null` whether it has one.
    // unproved(pending #5241)
    pub(super) fn with_null(&mut self, of: &Expr, sign: Sign, null: &Expr) -> Cond {
        if !matches!(sign, Sign::Eq | Sign::Ne) {
            return self.before_null(of, sign, null);
        }
        let negate = sign == Sign::Ne;
        if is_field(of) {
            let has = Predicate::present(self.value(of).term);
            return Cond::sure(if negate { has } else { Predicate::not(has) });
        }
        // A script gives null for a missing field, and where it computes none.
        let mut none = Vec::new();
        for (name, _) in fields_in(of) {
            none.push(Predicate::not(Predicate::present(self.column(&name))));
        }
        self.start(true);
        let computed = Predicate::not(Predicate::present(self.value(of).term));
        none.push(self.answered(computed, false).holds);
        let is = any_of(none);
        Cond::sure(if negate { negated(is) } else { is })
    }

    /// `x < null` and its like ask of a field whether it has a value, for the
    /// index is asked for a range without an end. Elasticsearch takes the whole
    /// numbers of a sum to the other side first, and fails the query where it
    /// would take a factor there. What else is computed is not before or after
    /// `null`.
    // unproved(pending #5241)
    fn before_null(&mut self, of: &Expr, sign: Sign, null: &Expr) -> Cond {
        if !reads_a_field(of) {
            self.unasked(of);
            return Cond::none();
        }
        // A sum with an optional field beside another goes by the mapping.
        if matches!(nulls_in(of), Nulls::Field(_)) {
            return self.not_followed(of, null, sign);
        }
        let left = self.moved(Left::One(of));
        if let Left::One(one) = left
            && let Some(field) = self.asked_field(one, Ty::Text)
        {
            if !is_field(of) {
                self.unasked(of);
            }
            self.start(false);
            let has = Predicate::present(self.value(field).term);
            return self.answered(has, true);
        }
        // Of `string(f)` it goes by the type of `f`.
        let open = matches!(left, Left::One(one) if self.asked_field(one, Ty::Unknown).is_some());
        if open || self.fails_with_null(left) {
            return self.not_followed(of, null, sign);
        }
        self.unasked(of);
        self.start(true);
        self.value(of);
        self.answered(Predicate::literal(Truth::False), true)
    }

    /// The field that the index is asked about, where an expression is one: also
    /// `+f`, and `string(f)` of a field of one type.
    // unproved(pending #5241)
    fn asked_field<'e>(&self, node: &'e Expr, texts: Ty) -> Option<&'e Expr> {
        match &node.says {
            Says::Field { .. } | Says::Unnamed(_) => Some(node),
            Says::Signed { minus: false, of } => self.asked_field(of, texts),
            Says::Call { name, args, .. } if name == "string" => match args.as_slice() {
                [only] => self.asked_field(only, texts).filter(
                    |f| matches!(&f.says, Says::Field { name, .. } if self.ty(name) == texts),
                ),
                _ => None,
            },
            _ => None,
        }
    }

    /// What is left of a side compared with `null` once Elasticsearch has taken
    /// the whole numbers it adds or takes away to the other side.
    // unproved(pending #5241)
    fn moved<'e>(&self, left: Left<'e>) -> Left<'e> {
        match left {
            Left::One(node) => match &node.says {
                Says::Signed { of, .. } if self.asked_field(node, Ty::Text).is_none() => {
                    self.moved(Left::One(of))
                }
                Says::Math(first, rest) => self.moved(Left::Run(first, rest)),
                Says::Call { name, args, .. }
                    if (name == "add" || name == "subtract") && !self.double_typed(node) =>
                {
                    match args.as_slice() {
                        [a, b] if !reads_a_field(b) => self.moved(Left::One(a)),
                        [a, b] if !reads_a_field(a) => self.moved(Left::One(b)),
                        _ => left,
                    }
                }
                _ => left,
            },
            Left::Run(first, rest) => match rest.split_last() {
                None => self.moved(Left::One(first)),
                Some(((Calc::Add | Calc::Subtract, last), before))
                    if !self.double_run(first, rest) =>
                {
                    if !reads_a_field(last) {
                        self.moved(Left::Run(first, before))
                    } else if constant(Left::Run(first, before)) {
                        self.moved(Left::One(last))
                    } else {
                        left
                    }
                }
                Some(_) => left,
            },
        }
    }

    /// Whether Elasticsearch would take a factor of it to the other side.
    // unproved(pending #5241)
    fn fails_with_null(&self, left: Left<'_>) -> bool {
        match left {
            Left::Run(first, rest) => rest.split_last().is_some_and(|((calc, last), before)| {
                self.moves_factor(*calc, Left::Run(first, before), last)
            }),
            Left::One(node) => match &node.says {
                Says::Call { name, args, .. } => match (factor(name), args.as_slice()) {
                    (Some(calc), [a, b]) => self.moves_factor(calc, Left::One(a), b),
                    _ => false,
                },
                _ => false,
            },
        }
    }

    /// Whether one operator has a factor that Elasticsearch takes over: a whole
    /// number that is not 0, and of `/` only where the quotient is no whole one.
    // unproved(pending #5241)
    fn moves_factor(&self, calc: Calc, first: Left<'_>, next: &Expr) -> bool {
        let rational = match first {
            Left::One(node) => self.double_typed(node),
            Left::Run(first, rest) => self.double_run(first, rest),
        };
        let double = rational || self.double_typed(next);
        if !reads_a_field(next) {
            let whole = !self.double_typed(next) && !is_zero(next);
            match calc {
                Calc::Multiply => whole,
                Calc::Divide => whole && double,
                _ => false,
            }
        } else if constant(first) {
            let zero = matches!(first, Left::One(node) | Left::Run(node, []) if is_zero(node));
            match calc {
                Calc::Multiply => !rational && !zero,
                Calc::Divide => !rational && double,
                _ => false,
            }
        } else {
            false
        }
    }

    /// A condition compared with a literal.
    // unproved(pending #5241)
    pub(super) fn against_truth(&mut self, node: &Expr, literal: &Literal, negate: bool) -> Cond {
        let at = node.at;
        // Whether it computes a truth that is not another's turned around, from
        // parts without `null`, comparisons and connectives.
        let plain = match &node.says {
            Says::Call { .. } => true,
            Says::Compare(_, sign, _) => *sign != Sign::Ne,
            Says::Among { negated, .. } => !negated,
            _ => false,
        } && !node
            .parts()
            .into_iter()
            .any(|part| has_null(part) || has_comparison(part) || has_connective(part));
        let whether = match literal {
            Literal::Bool(whether) => *whether,
            Literal::Null if plain => {
                // It is null where a field it reads has no value; but `==` is
                // false, not null, where no index has the field.
                let definite = match &node.says {
                    Says::Compare(_, sign, _) => *sign == Sign::Eq,
                    Says::Among { how, values, .. } => is_one_text(*how, values),
                    _ => false,
                };
                let mut each = Vec::new();
                for (name, optional) in fields_in(node) {
                    let lacks = Predicate::not(Predicate::present(self.column(&name)));
                    each.push(if definite && optional {
                        Predicate::all(vec![lacks, self.mapped(&[name])])
                    } else {
                        lacks
                    });
                }
                let is = any_of(each);
                return Cond::sure(if negate { negated(is) } else { is });
            }
            _ => {
                let asking = self.asking;
                self.condition(node);
                self.asking = asking;
                let operator = if negate { "!=" } else { "==" };
                return Cond::sure(self.boxed_part(operator));
            }
        };
        let of = self.condition(node);
        // A node of its own, since the comparison has another place.
        let holds = Predicate::settle(self.placed(of.holds, at));
        if matches!(node.says, Says::And(_)) {
            // Without an answer to one of its parts there is none to the whole.
            return Cond {
                holds: if whether == negate {
                    negated(holds)
                } else {
                    holds
                },
                has: of.has,
                safe: false,
            };
        }
        // Without an answer it is neither, so `== false` does not hold.
        let is = if whether {
            Cond {
                holds,
                has: of.has,
                safe: of.safe,
            }
            .selects()
        } else {
            Cond {
                holds: negated(holds),
                safe: of.has.is_none(),
                has: of.has,
            }
            .selects()
        };
        Cond::sure(if negate { negated(is) } else { is })
    }

    /// What a literal stands for beside a value. Beside one that is computed it is
    /// only itself.
    fn readings(&self, of: &Val, literal: &Literal) -> Vec<Reading> {
        if self.reads.script.is_some() {
            vec![Reading::Value(literal.term())]
        } else {
            literal.beside(of.ty)
        }
    }

    /// Whether a value is among some, by an operator.
    // unproved(pending #5241)
    pub(super) fn looked_up(
        &mut self,
        left: &Expr,
        how: How,
        values: &[Expr],
        literals: Option<Vec<Literal>>,
        texts: Option<Vec<String>>,
    ) -> Predicate {
        let script = !is_field(left);
        let folded = matches!(how, How::InFold | How::Is | How::LikeFold | How::RegexFold);
        let kind = self.kind(left);
        self.reads.signs = how == How::In
            && values
                .iter()
                .filter_map(literal_of)
                .any(|literal| literal.is_zero() || script && converted(kind, literal).is_zero());
        let Number {
            val: of,
            sign: zeros,
        } = self.number(left);
        // What reads no field is compared as it is, but with a plain text.
        let constant = !reads_a_field(left);
        let case = if folded { self.folds() } else { Case::Exact };
        match (how, literals, texts) {
            (How::In, Some(all), _) => {
                // In an `or` it makes `==` of one value.
                let mut each = all.iter();
                let one = each
                    .next()
                    .is_some_and(|first| each.all(|other| first == other));
                let other = |value: &Expr| self.is_another_in_a_list(left, value);
                if script && one && self.merged.ored && values.iter().any(other) {
                    return self.boxed_lookup(how, values);
                }
                let all = all.into_iter().filter(|l| *l != Literal::Null);
                let mut all: Vec<_> = if script {
                    all.map(|l| converted(kind, l)).collect()
                } else {
                    all.map(|l| as_indexed(kind, l)).collect()
                };
                let minus = all.iter().any(is_minus_zero);
                // A list is read as the type of the value, which rounds a fraction.
                let rounded = script && all.iter().any(is_fraction);
                if kind == Kind::Unknown && (rounded || (minus && !script)) {
                    return self.boxed_lookup(how, values);
                }
                if zeros.is_none() {
                    all.retain(|l| !is_minus_zero(l));
                }
                if all.is_empty() {
                    return self.never(left);
                }
                let plus = all.iter().any(|l| l.is_zero() && !is_minus_zero(l));
                let all = all.iter().map(Literal::term).collect();
                let is = test(of.term.again(), Op::Eq(None), all);
                match zeros {
                    Some(zeros) if minus != plus => {
                        let zero = test(of.term, Op::Eq(None), vec![whole(0)]);
                        let other = Predicate::all(vec![zero, signed(zeros, plus)]);
                        Predicate::all(vec![is, negated(other)])
                    }
                    _ => is,
                }
            }
            (How::InFold, _, Some(texts)) => {
                let texts = texts.iter().map(|t| Term::text(t)).collect();
                test(of.term, Op::Eq(Some(case.into())), texts)
            }
            (How::Is | How::Like | How::LikeFold, _, Some(texts)) => {
                // `like` finds no empty text in the index.
                let empty = script || how == How::Is;
                let texts: Vec<_> = texts
                    .into_iter()
                    .filter(|t| empty || !t.is_empty())
                    .collect();
                self.patterns(&of.term, folded, constant, &texts)
            }
            // An empty pattern among others is read in its own way.
            (How::Regex | How::RegexFold, _, Some(texts))
                if texts.len() == 1 || texts.iter().all(|t| !t.is_empty()) =>
            {
                let case = if folded && !constant {
                    Case::Ascii
                } else {
                    Case::Exact
                };
                match self.expressions(&of.term, case, &texts) {
                    Some(made) => made,
                    None => self.boxed_lookup(how, values),
                }
            }
            _ => self.boxed_lookup(how, values),
        }
    }

    /// A lookup that a box says.
    // unproved(pending #5241)
    pub(super) fn boxed_lookup(&mut self, how: How, values: &[Expr]) -> Predicate {
        for value in values {
            self.value(value);
        }
        self.boxed_part(how_text(how))
    }

    /// Whether a value matches one of some regular expressions. `None` where no
    /// node says it.
    // unproved(pending #5241)
    fn expressions(&self, of: &Term, case: Case, texts: &[String]) -> Option<Predicate> {
        let terms = |texts: &[String]| texts.iter().map(|t| Term::text(t)).collect();
        if self.reads.script.is_none() {
            // One text alone is compared with it, in either case of ASCII.
            let one =
                matches!(texts, [only] if opentide_lucene::regexp::the_one_text(only).is_some());
            // It makes one operator of a run of `*`, `+` and `?` before it reads
            // the pattern, so that `**` is the text `*`, but not where it asks for one text.
            let read: Vec<_> = if one {
                texts.to_vec()
            } else {
                texts.iter().map(|t| collapse_quantifiers(t)).collect()
            };
            let (case, texts) = if matches!(case, Case::Exact) || one {
                (case, read)
            } else {
                match folded(&read)? {
                    Folded::Every(texts) => (Case::Simple, texts),
                    Folded::Written(texts) => (Case::Exact, texts),
                }
            };
            let op = Op::Regex(case.into(), Dialect::Lucene, "s", Span::Whole);
            return Some(test(of.again(), op, terms(&texts)));
        }
        // A script compares with a text where only that one matches, and else has
        // Java read the pattern.
        if let [only] = texts
            && let Some(text) = opentide_lucene::regexp::the_one_text(only)
        {
            let case = (!matches!(case, Case::Exact)).then(|| Case::Simple.into());
            return Some(test(of.again(), Op::Eq(case), vec![Term::text(&text)]));
        }
        texts.iter().all(|t| in_java(t)).then(|| {
            let op = Op::Regex(case.into(), Dialect::Java, "", Span::Whole);
            test(of.again(), op, terms(texts))
        })
    }

    /// Whether a value matches one of some patterns, or is one of the texts among
    /// them. A wildcard beside a constant minds the letter case, whatever the
    /// operator.
    // unproved(pending #5241)
    fn patterns(&self, of: &Term, folded: bool, constant: bool, texts: &[String]) -> Predicate {
        let (wild, plain): (Vec<_>, Vec<_>) = texts.iter().partition(|t| wild(t));
        let mut found = Vec::new();
        if !plain.is_empty() {
            let op = Op::Eq(folded.then(|| self.folds().into()));
            let plain = plain.iter().map(|t| Term::text(t)).collect();
            found.push(test(of.again(), op, plain));
        }
        if !wild.is_empty() {
            let case = if folded && !constant {
                Case::Ascii
            } else {
                Case::Exact
            };
            // A script makes a regular expression of the pattern.
            let script = self.reads.script.is_some();
            let op = if script {
                Op::Regex(case.into(), Dialect::Re2, "", Span::Whole)
            } else {
                Op::Glob(case.into(), Wildcards::StarMark)
            };
            let wild = wild.iter().map(|t| {
                let made = if script { expression(t) } else { glob(t) };
                Term::text(&made)
            });
            found.push(test(of.again(), op, wild.collect()));
        }
        any_of(found)
    }

    /// Whether what a call asks holds. `texts` has the arguments after the first,
    /// where each is a text.
    // unproved(pending #5241)
    pub(super) fn call_holds(
        &mut self,
        name: &str,
        folded: bool,
        args: &[Expr],
        texts: Option<&[String]>,
    ) -> Predicate {
        let script = self.reads.script.is_some();
        let case = if folded { self.folds() } else { Case::Exact };
        // The index reads the text that comes of a call, as a pattern too.
        if texts.is_none() && !script {
            return self.boxed_call(name, args);
        }
        // A script finds an empty text in none.
        if name == "stringContains"
            && script
            && let ([of, ..], Some(texts)) = (args, texts)
            && !texts.is_empty()
            && texts.iter().all(String::is_empty)
        {
            self.s
                .leave_out(of.at, "a script finds an empty text in none");
            return Predicate::literal(Truth::False);
        }
        // The index reads more networks than a module, `fe80::1%eth0`, and is asked.
        if name == "cidrMatch"
            && let ([of, ..], Some(networks)) = (args, texts)
            && !networks.is_empty()
            && networks.iter().all(|n| addressed(&as_own(n)))
        {
            let of = self.value(of).term;
            return in_networks(&of, networks.to_vec(), true);
        }
        if (name == "startsWith" || name == "endsWith" || name == "stringContains")
            && let [of, what] = args
        {
            let of = self.value(of).term;
            // The index is asked for a pattern with the text in it, whose
            // wildcards it reads.
            if name != "startsWith"
                && !script
                && let Some([text]) = texts
                && text.contains(['*', '?', '\\'])
            {
                let end = if name == "endsWith" { "" } else { "*" };
                let pattern = escapes(&format!("*{text}{end}"));
                let op = Op::Glob(case.into(), Wildcards::StarMark);
                return test(of, op, vec![Term::text(&pattern)]);
            }
            let op = if name == "startsWith" {
                Op::Prefix(case.into())
            } else if name == "endsWith" {
                Op::Suffix(case.into())
            } else {
                Op::Contains(case.into())
            };
            let what = self.value(what).term;
            return test(of, op, vec![what]);
        }
        self.boxed_call(name, args)
    }

    /// A call as a condition that a box says.
    // unproved(pending #5241)
    fn boxed_call(&mut self, name: &str, args: &[Expr]) -> Predicate {
        for arg in args {
            self.value(arg);
        }
        self.boxed_part(name)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_backslash_in_a_pattern_takes_the_next_character() {
        assert_eq!(escapes(r"*y\z"), "*yz");
        assert_eq!(escapes(r"*y\\z\*"), r"*y\\z\*");
        assert_eq!(escapes(r"*y\"), r"*y\\");
    }

    #[test]
    fn a_pattern_with_an_operator_of_lucene_is_not_javas() {
        assert!(in_java(r"foo\s.*[0-9]"));
        for not in ["@", "~x", "a&b", "<1-5>", "a#", "\"a\"", "(?i)a"] {
            assert!(!in_java(not), "{not}");
        }
    }
}
