//! `round` to fewer than no digits or to more than 18. The other functions of numbers are
//! [`number_calls`](super::number_calls)'s.
//!
//! The proof says nothing of what these give (`is_covered` leaves the calls out). What is
//! proved is that each ends, and that the lowering stays as it was but for what is left out.

#[cfg(verus_keep_ghost)]
use super::called_said::lemma_argument_smaller;
#[cfg(verus_keep_ghost)]
use super::is_call;
use super::{Made, Val};
use crate::form::Term;
use crate::spl::Lowering;
use crate::spl::plain::Expr;
use crate::spl::table::{Kind, Table};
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
    pub(super) fn coded_numbers(
        &mut self,
        of: &Expr,
        name: &str,
        args: &[Expr],
        table: &Table,
    ) -> Option<Made> {
        proof! { old(self).lemma_aside_self(); }
        if name != "round" || args.len() != 2 {
            return None;
        }
        proof! {
            lemma_argument_smaller(*of, 0);
            lemma_argument_smaller(*of, 1);
        }
        // Fewer than none, or more than a whole number of a module has zeros.
        let digits = self.value(&args[1], table).integer()?;
        proof_decl! { let ghost between = *self; }
        let of = self.value(&args[0], table);
        proof! { self.lemma_aside_trans(between, *old(self)); }
        let of = Term::call("round", vec![of.plain()])
            .with("digits", crate::form::int(digits))
            .with("half", "up");
        Some(Made::Value(Val {
            whole: digits <= 0,
            ..Val::made(of, Kind::Num)
        }))
    }
}
