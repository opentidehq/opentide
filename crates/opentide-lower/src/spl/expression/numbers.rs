//! The functions of numbers: `tonumber`, `round`, `log`, `min` and `max`.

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
    // TEMP(spl): proved by T4c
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
    pub(super) fn coded_numbers(
        &mut self,
        of: &Expr,
        name: &str,
        args: &[Expr],
        table: &Table,
    ) -> Option<Made> {
        let made: Made = match (name, args) {
            ("tonumber", [of]) => {
                let of = self.value(of, table);
                Val::made(number(of.plain()), Kind::Num).into()
            }
            ("round", [of, rest @ ..]) if rest.len() < 2 => {
                let of = self.value(of, table);
                let digits = match rest {
                    [digits] => self.value(digits, table).integer()?,
                    _ => 0,
                };
                let of = Term::call("round", vec![of.plain()])
                    .with("digits", crate::form::int(digits))
                    .with("half", "up");
                Val {
                    whole: digits <= 0,
                    ..Val::made(of, Kind::Num)
                }
                .into()
            }
            ("log", [of, rest @ ..]) if rest.len() < 2 => {
                let of = self.value(of, table);
                let base = match rest {
                    [base] => self.value(base, table).integer().filter(|n| *n > 1)?,
                    _ => 10,
                };
                self.digits();
                let of = Term::call("log", vec![of.plain()]).with("base", crate::form::int(base));
                Val::made(of, Kind::Num).into()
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
