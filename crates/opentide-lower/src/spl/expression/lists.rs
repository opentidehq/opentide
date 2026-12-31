//! The functions of several values that are not proved: `mvfilter`, `mvmap` and `mvzip`, and
//! what `mvindex` and `mvjoin` do with what is not written plainly.

use super::listed_calls::{Of, is_in_line, made_by, one_or};
use super::{Made, Val};
#[cfg(verus_keep_ghost)]
use super::{cut_free, is_call, made_said};
use crate::called::join;
use crate::form::{Predicate, Term};
use crate::spl::Lowering;
use crate::spl::plain::Expr;
use crate::spl::plain::Says;
use crate::spl::table::{Kind, Table, full};
use crate::worked::only_where;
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
    pub(super) fn coded_lists(
        &mut self,
        of: &Expr,
        name: &str,
        args: &[Expr],
        table: &Table,
    ) -> Option<Made> {
        let list = |of: Term| Val::made(full(of), Kind::Text).listed(true);
        let made: Made = match (name, args) {
            // A place that is written with a sign, as `+1`.
            ("mvindex", [of, at]) => {
                let of = self.value(of, table);
                let at = self.value(at, table).integer()?;
                made_by(Of::At(at), &of, self.emptied).into()
            }
            ("mvindex", [of, from, to]) => {
                let of = self.value(of, table);
                let from = self.value(from, table).integer()?;
                let to = self.value(to, table).integer()?;
                if !is_in_line(from, to) || from == i64::MIN || to == i64::MIN {
                    return None;
                }
                made_by(Of::Part(from, to), &of, self.emptied).into()
            }
            // What is between the values is read in the row; without one there is nothing.
            ("mvjoin", [of, by]) => {
                let of = self.value(of, table);
                let by = self.value(by, table).plain();
                let made = made_by(Of::Joined(""), &of, self.emptied);
                let term = if of.list {
                    one_or(of.plain(), join(of.plain(), by.again()))
                } else {
                    of.term
                };
                Val {
                    term: only_where(Predicate::present(by), term),
                    ..made
                }
                .into()
            }
            ("mvfilter", [test]) => {
                let (name, of) = self.only_field(test, table)?;
                let inner = self.element.replace((name, "it".to_owned()));
                let test = self.test(test, table);
                self.element = inner;
                let of = Term::call("list_filter", vec![of.plain()])
                    .with("as", "it")
                    .with("where", test);
                list(of).into()
            }
            ("mvmap", [field, each]) => {
                // The element is read by the name, with quotes or without.
                let (Says::Name(name) | Says::Field(name)) = &field.says else {
                    return None;
                };
                let of = self.value(field, table);
                if !of.types.only_field() {
                    return None;
                }
                let inner = self.element.replace((name.clone(), "it".to_owned()));
                let each = self.value(each, table);
                self.element = inner;
                let of = Term::call("list_map", vec![of.plain()])
                    .with("as", "it")
                    .with("do", each.plain());
                list(of).into()
            }
            ("mvzip", [a, b, rest @ ..]) if rest.len() < 2 => {
                let a = self.value(a, table);
                let b = self.value(b, table);
                let by = match rest {
                    [by] => self.value(by, table).literal()?.to_owned(),
                    _ => ",".to_owned(),
                };
                let pairs = Term::call("list_zip", vec![a.plain(), b.plain()]);
                let one = Term::call("join", vec![Term::element("it"), Term::text(&by)]);
                let of = Term::call("list_map", vec![pairs])
                    .with("as", "it")
                    .with("do", one);
                Val::made(of, Kind::Text).listed(true).into()
            }
            _ => return None,
        };
        Some(made)
    }
}
