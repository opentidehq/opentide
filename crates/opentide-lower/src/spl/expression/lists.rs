//! What `mvindex` does with what is not written plainly.
//!
//! The proof says nothing of what these give (`is_covered` leaves the calls out). What is
//! proved is that each ends, and that the lowering stays as it was but for what is left out.

use super::Made;
#[cfg(verus_keep_ghost)]
use super::called_said::lemma_argument_smaller;
#[cfg(verus_keep_ghost)]
use super::is_call;
use super::listed_calls::{Of, is_in_line, made_by};
use crate::spl::Lowering;
use crate::spl::plain::Expr;
use crate::spl::table::Table;
use vstd::prelude::*;

#[verus_verify]
impl Lowering<'_> {
    #[verus_spec(
        requires
            is_call(*of, name@, args@),
        ensures
            final(self).stays_but_aside(*old(self)),
        decreases *of, 0int,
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
        proof! { old(self).lemma_aside_self(); }
        // A place that is written with a sign, as `+1`.
        if name != "mvindex" || args.len() != 2 && args.len() != 3 {
            return None;
        }
        proof! {
            lemma_argument_smaller(*of, 0);
            lemma_argument_smaller(*of, 1);
        }
        let values = self.value(&args[0], table);
        proof_decl! { let ghost first = *self; }
        let from = self.value(&args[1], table).integer()?;
        proof! { self.lemma_aside_trans(first, *old(self)); }
        if args.len() == 2 {
            return Some(Made::Value(made_by(Of::At(from), &values, self.emptied)));
        }
        proof! { lemma_argument_smaller(*of, 2); }
        proof_decl! { let ghost second = *self; }
        let to = self.value(&args[2], table).integer()?;
        proof! { self.lemma_aside_trans(second, *old(self)); }
        if !is_in_line(from, to) || from == i64::MIN || to == i64::MIN {
            return None;
        }
        Some(Made::Value(made_by(
            Of::Part(from, to),
            &values,
            self.emptied,
        )))
    }
}
