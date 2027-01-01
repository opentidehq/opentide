//! What `mvindex` and `mvjoin` do with what is not written plainly, which is not proved.

use super::listed_calls::{Of, is_in_line, made_by, one_or};
use super::{Made, Val};
#[cfg(verus_keep_ghost)]
use super::{cut_free, is_call, made_said};
use crate::called::join;
use crate::spl::Lowering;
use crate::spl::plain::Expr;
use crate::spl::table::Table;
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
            // What is between the values is read in the row; where that is none or several,
            // there is nothing.
            ("mvjoin", [of, by]) => {
                let of = self.value(of, table);
                let by = self.value(by, table);
                let single = by.is_single(true);
                let made = made_by(Of::Joined(""), &of, self.emptied);
                let term = if of.list {
                    one_or(of.plain(), join(of.plain(), by.plain()))
                } else {
                    of.term
                };
                Val {
                    term: only_where(single, term),
                    ..made
                }
                .into()
            }
            _ => return None,
        };
        Some(made)
    }
}
