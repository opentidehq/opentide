//! The functions of numbers that are not proved yet: `min` and `max`, and `round` to fewer
//! than no digits or more than 18. The others are [`number_calls`](super::number_calls)'s.

use super::{Made, Val};
#[cfg(verus_keep_ghost)]
use super::{cut_free, is_call, made_said};
use crate::form::Term;
use crate::spl::Lowering;
use crate::spl::plain::Expr;
use crate::spl::table::{Kind, Table, element, number};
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
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the expression")
    )]
    pub(super) fn coded_numbers(
        &mut self,
        of: &Expr,
        name: &str,
        args: &[Expr],
        table: &Table,
    ) -> Option<Made> {
        let made: Made = match (name, args) {
            ("round", [of, digits]) => {
                // Fewer than none, or more than a whole number of a module has zeros.
                let digits = self.value(digits, table).integer()?;
                let of = self.value(of, table);
                let of = Term::call("round", vec![of.plain()])
                    .with("digits", crate::form::int(digits))
                    .with("half", "up");
                Val {
                    whole: digits <= 0,
                    ..Val::made(of, Kind::Num)
                }
                .into()
            }
            ("min" | "max", _) if !args.is_empty() => {
                let all = args.iter().map(|a| self.value(a, table).plain()).collect();
                let each = Term::call("list_map", vec![Term::call("list_concat", all)])
                    .with("as", "it")
                    .with(
                        "do",
                        Term::call(
                            "coalesce",
                            vec![number(Term::element("it")), Term::element("it")],
                        ),
                    );
                let sorted = Term::call("list_sort", vec![each]);
                let of = element(sorted, if name == "min" { 0 } else { -1 });
                Val::made(of, Kind::Text).into()
            }
            _ => return None,
        };
        Some(made)
    }
}
