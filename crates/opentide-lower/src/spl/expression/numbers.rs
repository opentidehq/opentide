//! The functions of numbers: `tonumber`, `round`, `log`, `min` and `max`.

use super::{Made, Val};
use crate::form::Term;
use crate::spl::Lowering;
use crate::spl::plain::Expr;
use crate::spl::table::{Kind, Table, element, number};

impl Lowering<'_> {
    // unproved(pending #5244)
    pub(super) fn coded_numbers(
        &mut self,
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
