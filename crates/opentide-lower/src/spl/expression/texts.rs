//! The functions of texts that are not proved yet: `urldecode` and `replace`.

use super::{Made, Val, is, matches, pattern};
#[cfg(verus_keep_ghost)]
use super::{cut_free, is_call, made_said};
use crate::form::{Argument, Op, Term};
use crate::spl::Lowering;
use crate::spl::plain::Expr;
use crate::spl::table::{Kind, Table};
use crate::words::Dialect;
use vstd::prelude::*;

/// A `%` that two hexadecimal digits do not follow.
const BROKEN: &str = "%([^0-9A-Fa-f]|[0-9A-Fa-f][^0-9A-Fa-f]|[0-9A-Fa-f]?$)";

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
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the expression")
    )]
    pub(super) fn coded_texts(
        &mut self,
        of: &Expr,
        name: &str,
        args: &[Expr],
        table: &Table,
    ) -> Option<Made> {
        let made: Made = match (name, args) {
            ("urldecode", [of]) => {
                // What is broken stays and the rest is decoded, which no
                // function of the module does.
                let of = self.value(of, table).plain();
                let broken = matches(of.again(), BROKEN);
                let stays = self.boxed("eval", name, vec![Argument::Of(of.again())]);
                let decoded = Term::call("url_decode", vec![of])
                    .with("plus", "space")
                    .with("on_fail", "missing");
                let of = Term::choose(vec![(broken, Term::boxed(stays))], Some(decoded));
                Val::made(of, Kind::Str).into()
            }
            ("replace", [of, what, new]) => {
                let of = self.value(of, table);
                let what = self.value(what, table);
                let new = self.value(new, table);
                let term = swapped(of.plain(), what.literal()?, &groups(new.literal()?), false);
                Val::made(term, Kind::Str).into()
            }
            _ => return None,
        };
        Some(made)
    }
}

/// `\1` as the module writes a group, and a dollar sign as it writes one.
// unproved(pending #5244)
pub(in crate::spl) fn groups(of: &str) -> String {
    let mut out = String::new();
    let mut rest = of.chars().peekable();
    while let Some(c) = rest.next() {
        match (c, rest.peek().copied()) {
            ('$', _) => out.push_str("$$"),
            ('\\', Some(digit)) if digit.is_ascii_digit() => {
                out.push_str("${");
                out.push(digit);
                out.push('}');
                rest.next();
            }
            _ => out.push(c),
        }
    }
    out
}

/// A text with what a pattern matches replaced. An empty text stays, also where
/// the pattern would match it.
// unproved(pending #5244)
pub(in crate::spl) fn swapped(of: Term, regex: &str, new: &str, first: bool) -> Term {
    let (what, case) = pattern(regex);
    let swap = Term::call(
        "replace",
        vec![of.again(), Term::text(what), Term::text(new)],
    )
    .with("dialect", Dialect::Pcre)
    .with("case", case);
    let swap = if first {
        swap.with("first", true)
    } else {
        swap
    };
    if !what.contains(['*', '?', '|', '^', '$', '{', '(']) && !what.is_empty() {
        return swap;
    }
    let empty = is(of.again(), Op::Eq(None), Term::text(""));
    Term::choose(vec![(empty, of)], Some(swap))
}
