//! The functions that are conditions and not proved yet, and the patterns they read: `match`,
//! `cidrmatch`, and `like` with a pattern that a call gives. The others are
//! [`called`](super::called)'s.

use super::finds::matches;
use super::{Made, is};
#[cfg(verus_keep_ghost)]
use super::{cut_free, is_call, made_said};
use crate::form::{Op, Predicate};
use crate::spl::Lowering;
use crate::spl::plain::Expr;
use crate::spl::table::Table;
use crate::words::{Elements, Truth};
use vstd::prelude::*;

#[verus_verify]
impl Lowering<'_> {
    // unproved(pending #5244)
    #[verus_verify(external_body)]
    #[verus_spec(
        ensures
            final(self).stays_but_aside(*old(self)),
    )]
    pub(super) fn coded_conditions(
        &mut self,
        name: &str,
        args: &[Expr],
        table: &Table,
    ) -> Option<Made> {
        let made: Made = match (name, args) {
            ("cidrmatch", [net, ip]) => {
                let net = self.value(net, table);
                if net.literal().is_some_and(|n| !n.contains('/')) {
                    self.needless(ip, "no address is in what is no network");
                    return Some(Made::Test(Predicate::literal(Truth::False)));
                }
                net.literal()?;
                let ip = self.value(ip, table);
                Made::Test(is(ip.plain(), Op::Cidr, net.term).elements(Elements::Single))
            }
            ("match", [of, regex]) => {
                let of = self.value(of, table);
                let regex = self.value(regex, table);
                Made::Test(matches(of.plain(), regex.literal()?))
            }
            ("like", [left, right]) => {
                let tested = self.value(left, table);
                let pattern = self.value(right, table);
                Made::Test(tested.like(pattern.literal()?))
            }
            _ => return None,
        };
        Some(made)
    }
}
