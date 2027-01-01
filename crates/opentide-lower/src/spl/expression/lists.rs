//! What `mvindex` does with what is not written plainly, which is not proved.

use super::Made;
use super::listed_calls::{Of, is_in_line, made_by};
#[cfg(verus_keep_ghost)]
use super::{cut_free, is_call, made_said};
use crate::spl::Lowering;
use crate::spl::plain::Expr;
use crate::spl::table::Table;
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
            _ => return None,
        };
        Some(made)
    }
}
