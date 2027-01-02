//! The functions that are conditions and of whose meaning nothing is proved, and the patterns
//! they read: `match`, `cidrmatch` and `like` with a pattern that a call gives. The others are
//! [`called`](super::called)'s.
//!
//! The proof says nothing of what these give (`is_covered` leaves the calls out). What is
//! proved is that each ends, and that the lowering stays as it was but for what is left out.

#[cfg(verus_keep_ghost)]
use super::called_said::lemma_argument_smaller;
use super::finds::matches;
#[cfg(verus_keep_ghost)]
use super::is_call;
use super::{Made, is};
use crate::form::{Op, Predicate};
use crate::kuery::has_char;
use crate::spl::Lowering;
use crate::spl::plain::Expr;
use crate::spl::table::Table;
use crate::words::{Elements, Truth};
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
    pub(super) fn coded_conditions(
        &mut self,
        of: &Expr,
        name: &str,
        args: &[Expr],
        table: &Table,
    ) -> Option<Made> {
        proof! { old(self).lemma_aside_self(); }
        if args.len() != 2 {
            return None;
        }
        proof! {
            lemma_argument_smaller(*of, 0);
            lemma_argument_smaller(*of, 1);
        }
        let first = self.value(&args[0], table);
        proof_decl! { let ghost between = *self; }
        if name == "cidrmatch" {
            let net = first;
            let none = match net.literal() {
                Some(written) => !has_char(written, '/'),
                None => false,
            };
            if none {
                self.needless(&args[1], "no address is in what is no network");
                proof! { self.lemma_aside_trans(between, *old(self)); }
                return Some(Made::Test(Predicate::literal(Truth::False)));
            }
            net.literal()?;
            let ip = self.value(&args[1], table);
            proof! { self.lemma_aside_trans(between, *old(self)); }
            Some(Made::Test(
                is(ip.plain(), Op::Cidr, net.term).elements(Elements::Single),
            ))
        } else if name == "match" {
            let regex = self.value(&args[1], table);
            proof! { self.lemma_aside_trans(between, *old(self)); }
            Some(Made::Test(matches(first.plain(), regex.literal()?)))
        } else if name == "like" {
            let pattern = self.value(&args[1], table);
            proof! { self.lemma_aside_trans(between, *old(self)); }
            Some(Made::Test(first.like(pattern.literal()?)))
        } else {
            None
        }
    }
}
