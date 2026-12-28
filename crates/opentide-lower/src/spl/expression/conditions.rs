//! The functions that are conditions, `nullif`, and the patterns they read: `isnum`, `isstr`,
//! `isint`, `match`, `like`, `cidrmatch` and `in`.

use super::{Made, Val, is, plain_kind};
#[cfg(verus_keep_ghost)]
use super::{cut_free, is_call, made_said};
use crate::form::{Choice, Constant, Op, Predicate, Term, under};
use crate::spl::Lowering;
use crate::spl::plain::{Expr, Sign};
use crate::spl::table::{Kind, Table, number};
use crate::words::{Case, Dialect, Elements, Span, Truth};
use vstd::prelude::*;

#[verus_verify]
impl Lowering<'_> {
    // TEMP(spl): proved by T4e
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            is_call(*of, name@, args@),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> (r matches Some(m) ==> made_said(*old(self), *table, *of, m)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the expression")
    )]
    pub(super) fn coded_conditions(
        &mut self,
        of: &Expr,
        name: &str,
        args: &[Expr],
        table: &Table,
    ) -> Option<Made> {
        let made: Made = match (name, args) {
            ("nullif", [a, b]) => {
                let a = self.value(a, table);
                let b = self.value(b, table);
                let same = self.compare(Sign::Eq, &a, b);
                let none = Term::constant(Constant::Missing);
                let of = Term::choose(vec![(same, none)], Some(a.plain()));
                Val::made(of, plain_kind(a.kind)).listed(a.list).into()
            }
            ("cidrmatch", [net, ip]) => {
                let net = self.value(net, table);
                if net.literal().is_some_and(|n| !n.contains('/')) {
                    self.needless(ip, "no address is in what is no network");
                    return Some(Made::Test(Predicate::literal(Truth::False)));
                }
                net.literal()?;
                let ip = self.value(ip, table);
                Made::Test(is(ip.plain(), Op::Cidr, net.term).elements(Elements::Single))
            }
            ("match", [of, regex]) => {
                let of = self.value(of, table);
                let regex = self.value(regex, table);
                Made::Test(matches(of.plain(), regex.literal()?))
            }
            ("like", [left, right]) => {
                let tested = self.value(left, table);
                let pattern = self.value(right, table);
                Made::Test(self.like(&tested, &pattern, left, right)?)
            }
            ("in", [of, values @ ..]) if !values.is_empty() => {
                let of = self.value(of, table);
                let values = values.iter().map(|v| self.value(v, table)).collect();
                Made::Test(self.one_of(&of, values))
            }
            ("isnum" | "isstr" | "isint", [of]) => {
                let made = self.value(of, table);
                let test = typed(name, &made)?;
                if under(test.draft(), "lit").is_some() {
                    self.needless(of, "what is no field has one type, whatever it says");
                }
                Made::Test(test)
            }
            _ => return None,
        };
        Some(made)
    }
}

/// A pattern without a leading `(?i)`, and the letter case that says.
// unproved(pending #5244)
pub(in crate::spl) fn pattern(of: &str) -> (&str, Case) {
    of.strip_prefix("(?i)")
        .map_or((of, Case::Exact), |rest| (rest, Case::Simple))
}

/// Whether a text matches a regular expression somewhere, as `match` and
/// `regex` ask.
// unproved(pending #5244)
pub(in crate::spl) fn matches(of: Term, regex: &str) -> Predicate {
    let (regex, case) = pattern(regex);
    is(
        of,
        Op::Regex(Choice::of(case), Dialect::Pcre, "", Span::Part),
        Term::text(regex),
    )
}

/// `isnum`, `isstr` and `isint`: a field's text is a number when it reads as
/// one, and what a function made is what the function makes.
// unproved(pending #5244)
fn typed(name: &str, of: &Val) -> Option<Predicate> {
    let there = Predicate::present(Term::call("cast", vec![of.plain()]).with("to", "string"));
    Some(match (name, of.kind) {
        ("isnum", Kind::Str) if !of.types.field => Predicate::literal(Truth::False),
        ("isnum", Kind::Num | Kind::Time) => there,
        ("isnum", _) => Predicate::present(number(of.plain())),
        ("isstr", Kind::Num | Kind::Time) if !of.types.field => Predicate::literal(Truth::False),
        ("isstr", _) => there,
        ("isint", Kind::Num) if of.whole => there,
        ("isint", Kind::Str) if !of.types.field => Predicate::literal(Truth::False),
        ("isint", Kind::Str | Kind::Text) => matches(of.plain(), r"^[+-]?\d+$"),
        // `2.5*2` is `5.0` to Splunk, and no whole number.
        _ => return None,
    })
}
