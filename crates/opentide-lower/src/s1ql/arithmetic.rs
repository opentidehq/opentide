//! Arithmetic, which gives `NaN` where a side is no number, and `+` of texts.
//!
//! Verus: out of scope (rule 4): driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_s1ql::{SyntaxKind, ast};

use crate::form::{Choice, Constant, Op, Predicate, Term, Why, under};
use crate::words::Truth;

use super::expr::{DEEPEST_EXPR, Kind, Lower, MOST_COPIED, size, spanned, strip};

impl Lower<'_> {
    /// `+ - * / %`, from the left: `NaN` where one side is no number.
    pub(super) fn arithmetic(&mut self, of: &ast::Expr, at: ByteSpan) -> Term {
        let (made, kind) = self.computed(of, at);
        // A box and a text are not a number that was not found.
        if kind == Some(Kind::Text) || under(made.draft(), "box").is_some() {
            made
        } else {
            self.or_nan(made, at)
        }
    }

    /// An operand of arithmetic. What is itself arithmetic gives no `NaN` here,
    /// since what is made of it does.
    pub(super) fn number(&mut self, of: &ast::Expr) -> Term {
        let of = strip(of.clone());
        if !matches!(of, ast::Expr::AddExpr(_) | ast::Expr::MulExpr(_))
            || self.depth >= DEEPEST_EXPR
        {
            return self.value(&of);
        }
        self.depth += 1;
        let (made, _) = self.computed(&of, spanned(of.syntax()));
        self.depth -= 1;
        made
    }

    /// Arithmetic, missing where it is `NaN`, and what it is known to give.
    fn computed(&mut self, of: &ast::Expr, at: ByteSpan) -> (Term, Option<Kind>) {
        let parts: Vec<ast::Expr> = match of {
            ast::Expr::AddExpr(add) => add.exprs().collect(),
            ast::Expr::MulExpr(mul) => mul.exprs().collect(),
            _ => Vec::new(),
        };
        let operators: Vec<SyntaxKind> = of
            .syntax()
            .children_with_tokens()
            .filter_map(|child| child.into_token())
            .map(|token| token.kind())
            .filter(|kind| {
                matches!(
                    kind,
                    SyntaxKind::PLUS
                        | SyntaxKind::MINUS
                        | SyntaxKind::STAR
                        | SyntaxKind::SLASH
                        | SyntaxKind::PERCENT
                )
            })
            .collect();
        // Each operator is a level of the module.
        let levels = u32::try_from(parts.len()).unwrap_or(u32::MAX);
        let Some((first, rest)) = parts.split_first() else {
            return (self.box_term("arithmetic", Why::Unsupported, at), None);
        };
        if levels.saturating_add(self.depth) > DEEPEST_EXPR || rest.len() != operators.len() {
            return (self.box_term("arithmetic", Why::Unsupported, at), None);
        }
        let mut kind = self.number_kind(first);
        let mut made = self.number(first);
        let mut rest = rest.iter().zip(operators).peekable();
        while let Some((part, operator)) = rest.next() {
            let next = self.number_kind(part);
            let value = self.number(part);
            if operator == SyntaxKind::PLUS {
                let mut values = vec![(made, kind), (value, next)];
                while let Some((part, _)) = rest.next_if(|(_, then)| *then == SyntaxKind::PLUS) {
                    values.push((self.number(part), self.number_kind(part)));
                }
                match self.sums(values, at) {
                    Some(sum) => (made, kind) = sum,
                    None => return (self.box_term("+", Why::Unsupported, at), None),
                }
                continue;
            }
            // A text is no number, though its digits may be ones.
            let made_number = self.only_number(made, kind, at);
            let value = self.only_number(value, next, at);
            let (Some(left), Some(value)) = (made_number, value) else {
                return (self.box_term("arithmetic", Why::Unsupported, at), None);
            };
            made = match operator {
                SyntaxKind::MINUS => Term::call("subtract", vec![left, value]),
                SyntaxKind::STAR => Term::call("multiply", vec![left, value]),
                SyntaxKind::PERCENT => {
                    // No page says which way a negative number divides.
                    let why = self.session.profile.unknown("remainder-sign");
                    let result = Choice::open(&why, "truncate", "floor");
                    Term::call("modulo", vec![left, value]).with("result", result)
                }
                _ => self.divide(left, value, at),
            };
            made = self.term_at(made, at);
            kind = Some(Kind::Number);
        }
        (made, kind)
    }

    /// An operand that has to be a number: missing where it is something else.
    pub(super) fn only_number(
        &mut self,
        of: Term,
        kind: Option<Kind>,
        at: ByteSpan,
    ) -> Option<Term> {
        if kind == Some(Kind::Number) {
            return Some(of);
        }
        if size(of.draft()) > MOST_COPIED {
            return None;
        }
        let read = self.term_at(Term::call("type_of", vec![of.again()]), at);
        let kinds = ["int", "real"].map(|of| self.term_at(Term::text(of), at));
        let number = Predicate::test(read, Op::Eq(None), kinds.into(), Truth::False);
        let number = self.pred_at(number, at);
        Some(self.term_at(Term::choose(vec![(number, of)], None), at))
    }

    /// `a + b + c`, from the left: a sum up to the first that is a text, and
    /// from there the texts put together. Where the types are not known, the
    /// first text is looked for on each row.
    fn sums(
        &mut self,
        values: Vec<(Term, Option<Kind>)>,
        at: ByteSpan,
    ) -> Option<(Term, Option<Kind>)> {
        let known = values
            .iter()
            .position(|(_, kind)| *kind == Some(Kind::Text));
        // Past the first two, what comes after a text is joined whatever it is.
        let before = known.unwrap_or(values.len());
        let unknown = if known.is_some_and(|text| text < 2) {
            Vec::new()
        } else {
            (0..before)
                .filter(|place| values[*place].1 != Some(Kind::Number))
                .collect()
        };
        let copied = values.iter().map(|(of, _)| size(of.draft()));
        if !unknown.is_empty() && copied.sum::<usize>() > MOST_COPIED {
            return None;
        }
        let mut cases = Vec::new();
        // The first two are put together when either is a text.
        for first in 1..before {
            let mut texts = Vec::new();
            for place in &unknown {
                if *place == first || first == 1 && *place == 0 {
                    texts.push(self.is_text(values[*place].0.again(), at));
                }
            }
            let text = match texts.len() {
                0 => continue,
                1 => texts.remove(0),
                _ => self.pred_at(Predicate::some_of(texts), at),
            };
            cases.push((text, self.joined(&values, first, at)));
        }
        let otherwise = match known {
            Some(text) => self.joined(&values, text.max(1), at),
            None => self.added(&values, at),
        };
        if cases.is_empty() {
            let kind = if known.is_some() {
                Kind::Text
            } else {
                Kind::Number
            };
            return Some((otherwise, Some(kind)));
        }
        let made = self.term_at(Term::choose(cases, Some(otherwise)), at);
        Some((made, known.map(|_| Kind::Text)))
    }

    fn is_text(&mut self, of: Term, at: ByteSpan) -> Predicate {
        let string = self.term_at(Term::text("string"), at);
        let kind = self.term_at(Term::call("type_of", vec![of]), at);
        let text = Predicate::test(kind, Op::Eq(None), vec![string], Truth::False);
        self.pred_at(text, at)
    }

    /// The sum of the first values, and every other joined to it.
    fn joined(&mut self, of: &[(Term, Option<Kind>)], first: usize, at: ByteSpan) -> Term {
        let (sum, rest) = of.split_at(first);
        let mut made = self.added(sum, at);
        for (value, _) in rest {
            made = self.term_at(Term::call("concat", vec![made, value.again()]), at);
        }
        made
    }

    fn added(&mut self, of: &[(Term, Option<Kind>)], at: ByteSpan) -> Term {
        let mut values = of.iter().map(|(value, _)| value.again());
        let first = values.next();
        let mut made = first.unwrap_or_else(|| Term::constant(Constant::Missing));
        for value in values {
            made = self.term_at(Term::call("add", vec![made, value]), at);
        }
        made
    }

    /// What an operand is known to be, a time being a number.
    pub(super) fn number_kind(&self, of: &ast::Expr) -> Option<Kind> {
        self.kind_of(of).map(|kind| match kind {
            Kind::Time => Kind::Number,
            other => other,
        })
    }

    /// Dividing a number by zero gives the text `Infinity`.
    // unproved(pending #5247): a hunt's stages come next, with the proved `numbers`
    fn divide(&mut self, left: Term, right: Term, at: ByteSpan) -> Term {
        let infinity = self.term_at(Term::text("Infinity"), at);
        let constant = right.as_constant().map(|(value, _)| match value.kind {
            opentide_mir::Kind::Int(0) => true,
            opentide_mir::Kind::Real(bits) => f64::from_bits(bits) == 0.0,
            _ => false,
        });
        match constant {
            Some(true) => {
                let number = self.term_at(Term::call("abs", vec![left]), at);
                let number = self.pred_at(Predicate::present(number), at);
                Term::choose(vec![(number, infinity)], None)
            }
            Some(false) => Term::call("divide", vec![left, right]).with("result", "real"),
            None if size(right.draft()) <= MOST_COPIED => {
                let zero = self.term_at(Term::constant(Constant::Int(0)), at);
                let is_zero =
                    Predicate::test(right.again(), Op::Eq(None), vec![zero], Truth::False);
                let is_zero = self.pred_at(is_zero, at);
                let quotient = Term::call("divide", vec![left, right]).with("result", "real");
                let quotient = self.term_at(quotient, at);
                Term::choose(vec![(is_zero, infinity)], Some(quotient))
            }
            None => self.box_term("/", Why::Unsupported, at),
        }
    }
}
