//! The functions of times: `strftime` and `relative_time`.

use super::{Made, Val};
#[cfg(verus_keep_ghost)]
use super::{cut_free, is_call, made_said};
use crate::form::{Term, under};
use crate::spl::Lowering;
use crate::spl::plain::Expr;
use crate::spl::table::{Kind, Table};
use crate::spl::time;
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
    pub(super) fn coded_times(
        &mut self,
        of: &Expr,
        name: &str,
        args: &[Expr],
        table: &Table,
    ) -> Option<Made> {
        let made: Made = match (name, args) {
            ("strftime", [of, format]) => {
                let of = self.value(of, table);
                let format = self.value(format, table);
                let format = time::format(format.literal()?)?;
                let of = timed(of);
                let call = Term::call("format_time", vec![of]).with("format", format.as_str());
                Val::made(self.zoned(call), Kind::Str).into()
            }
            ("relative_time", [of, modifier]) => {
                let of = self.value(of, table);
                let modifier = self.value(modifier, table);
                let now = under(of.term.draft(), "run").is_some();
                let at = timed(of);
                // The answer has whole seconds, as `now()` has.
                let at = if now {
                    at
                } else {
                    Term::call("bin", vec![at]).with("width", "1s")
                };
                let at = self.relative(at, modifier.literal()?.trim())?;
                Val::made(at, Kind::Time).into()
            }
            _ => return None,
        };
        Some(made)
    }
}

/// A value as a time of the module's.
// unproved(pending #5244)
pub(in crate::spl) fn timed(of: Val) -> Term {
    if of.kind == Kind::Time {
        of.term
    } else {
        crate::spl::table::moment(of.term)
    }
}
