//! The functions that are conditions and not proved yet, and the patterns they read: `isint`,
//! `match`, `cidrmatch`, `in`, and `like` with a pattern that a call gives. The others are
//! [`called`](super::called)'s.

use super::{Made, Val, is};
#[cfg(verus_keep_ghost)]
use super::{cut_free, is_call, made_said};
use crate::form::{Choice, Op, Predicate, Term, under};
use crate::spl::Lowering;
use crate::spl::plain::Expr;
use crate::spl::table::{Kind, Table};
use crate::words::{Case, Dialect, Elements, Span, Truth};
use vstd::prelude::*;

#[verus_verify]
impl Lowering<'_> {
    // unproved(pending #5244)
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            is_call(*of, name@, args@),
        ensures
            final(self).stays_but_aside(*old(self)),
    )]
    pub(super) fn coded_conditions(
        &mut self,
        of: &Expr,
        name: &str,
        args: &[Expr],
        table: &Table,
    ) -> Option<Made> {
        let made: Made = match (name, args) {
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
                Made::Test(tested.like(pattern.literal()?))
            }
            ("in", [tested, values @ ..]) if !values.is_empty() => {
                let tested = self.value(tested, table);
                let values: Vec<Val> = values.iter().map(|v| self.value(v, table)).collect();
                Made::Test(self.one_of(of.at.span, &tested, &values))
            }
            ("isint", [of]) => {
                let made = self.value(of, table);
                let test = whole_number(&made)?;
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

/// `isint`: a field's text is a whole number when it has digits alone, and what a function
/// made is what the function makes.
// unproved(pending #5244)
fn whole_number(of: &Val) -> Option<Predicate> {
    match of.kind {
        Kind::Num if of.whole => Some(Predicate::present(
            Term::call("cast", vec![of.plain()]).with("to", "string"),
        )),
        Kind::Str if !of.types.field => Some(Predicate::literal(Truth::False)),
        Kind::Str | Kind::Text => Some(matches(of.plain(), r"^[+-]?\d+$")),
        // `2.5*2` is `5.0` to Splunk, and no whole number.
        _ => None,
    }
}
