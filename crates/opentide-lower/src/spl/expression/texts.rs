//! The functions of texts: `urldecode`, `trim`, `substr`, `replace` and `tostring`.

use super::{Made, Val, is, matches, pattern};
#[cfg(verus_keep_ghost)]
use super::{cut_free, is_call, made_said};
use crate::form::{Argument, Constant, Op, Term};
use crate::spl::Lowering;
use crate::spl::plain::Expr;
use crate::spl::table::{Kind, Table, whole};
use crate::words::Dialect;
use vstd::prelude::*;

/// A `%` that two hexadecimal digits do not follow.
const BROKEN: &str = "%([^0-9A-Fa-f]|[0-9A-Fa-f][^0-9A-Fa-f]|[0-9A-Fa-f]?$)";

#[verus_verify]
impl Lowering<'_> {
    // TEMP(spl): proved by T4b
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
            ("trim" | "ltrim" | "rtrim", [of, rest @ ..]) if rest.len() < 2 => {
                let of = self.value(of, table);
                let chars = match rest {
                    [chars] => self.value(chars, table).literal()?.to_owned(),
                    _ => " \t".to_owned(),
                };
                let side = match name {
                    "ltrim" => "start",
                    "rtrim" => "end",
                    _ => "both",
                };
                let term = Term::call("trim", vec![of.plain()])
                    .with("chars", chars.as_str())
                    .with("side", side)
                    .with("lists", "each");
                Val::made(term, Kind::Str).listed(of.list).into()
            }
            ("substr", [of, start, rest @ ..]) if rest.len() < 2 => {
                let start = self.value(start, table).integer()?;
                let many = match rest {
                    [many] => Some(self.value(many, table).integer()?),
                    _ => None,
                };
                if many.is_some_and(|n| n < 0) {
                    self.needless(of, "a negative length gives null, whatever the text is");
                }
                let of = self.value(of, table);
                Val::made(cut(&of.plain(), start, many), Kind::Str).into()
            }
            ("replace", [of, what, new]) => {
                let of = self.value(of, table);
                let what = self.value(what, table);
                let new = self.value(new, table);
                let term = swapped(of.plain(), what.literal()?, &groups(new.literal()?), false);
                Val::made(term, Kind::Str).into()
            }
            ("tostring", [of]) => match self.made(of, table) {
                Made::Test(_) => return None,
                Made::Value(of) => {
                    let one = if of.list {
                        Term::call("join", vec![of.plain(), Term::text(" ")])
                    } else {
                        Term::call("cast", vec![of.plain()]).with("to", "string")
                    };
                    let of = Term::call("coalesce", vec![one, Term::text("Null")]);
                    Val::made(of, Kind::Str).into()
                }
            },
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

/// `substr`, from 1, or from the end.
// unproved(pending #5244)
fn cut(of: &Term, start: i64, many: Option<i64>) -> Term {
    let none = || Term::constant(Constant::Missing);
    if many.is_some_and(|n| n < 0) {
        return none();
    }
    let length = || Term::call("length", vec![of.again()]).with("unit", "char");
    let (from, reaches) = if start < 0 {
        let back = start.saturating_neg();
        (
            Term::call("subtract", vec![length(), whole(back)]),
            is(length(), Op::Ge, whole(back)),
        )
    } else {
        let from = (start - 1).max(0);
        (whole(from), is(length(), Op::Ge, whole(from)))
    };
    let mut args = vec![of.again(), from];
    args.extend(many.map(whole));
    let piece = Term::call("substring", args).with("unit", "char");
    Term::choose(vec![(reaches, piece)], None)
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
