//! Conditions: the connectives, `IN`, `IS NULL`, and what one `AND` or `OR`
//! says of the comparisons in it.
//!
//! Verus: proved in #5242

use std::cmp::Ordering;
use std::net::{IpAddr, Ipv6Addr};

use opentide_esql::reading::{Compare, Expr, Says, Sign};
use opentide_mir::Kind as Is;

#[cfg(verus_keep_ghost)]
use super::among_proof::{in_handled, lemma_proved_among, one_casing, tests_casing};
use super::cased::is_plain;
use super::compared::boolean_written;
#[cfg(verus_keep_ghost)]
use super::condition_proof::{
    joins, lemma_asked_at, lemma_asked_push, lemma_core, lemma_core_dressed, lemma_core_listed,
    lemma_false_beside, lemma_gather_all, lemma_in_waits, lemma_joined_core, lemma_lone_left_out,
    lemma_part_gone, lemma_part_read, lemma_proved_part, lemma_read_step, lemma_read_stops,
    lemma_side_none, lemma_side_read, lemma_side_value, lemma_sides_none, lemma_sides_push,
    lemma_stays_literal, lemma_stays_not, lemma_stays_truth_of, lemma_truth_as_value,
    lemma_truth_dressed, lemma_truth_is_null, lemma_truth_kept, lemma_truth_matched,
    lemma_truth_negated, lemma_truth_same, lemma_truth_twice, lemma_unknown, lemma_within_parts,
    part_read, side_known, sides_read,
};
use super::expr::{Lower, Stands, pure_of};
#[cfg(verus_keep_ghost)]
use super::fits::{
    Literal, address_written, asked_parts, can_read, cols_of, const_agrees, double_negated,
    double_written, doubles_order, held, is_a_condition, keeps, literal_of, numbers_order,
    order_holds, proved, read_at, says_true, seen_ask_one, seen_asks, seen_beside,
    seen_cannot_stand, seen_constant, seen_constant_of, seen_contradiction, seen_gather_one,
    seen_gather_parts, seen_gone, seen_holds, seen_is_null_constant, seen_lone, seen_neutral,
    seen_null, seen_number, seen_one_text, seen_order, seen_plain, seen_read, seen_read_as,
    seen_ruled_out, seen_same, seen_settled, seen_shares, seen_shares_with, seen_simplified,
    seen_tested, seen_with_true, seen_within, texts_order, truth_of, truths_order, whole_written,
    written_literal,
};
#[cfg(verus_keep_ghost)]
use super::like_proof::lemma_like_ready;
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::same::{lowered, same};
use super::value::{Ty, Val, version_ordered};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Predicate, Term, copy, under};
use crate::texts::time::instant;
#[cfg(verus_keep_ghost)]
use crate::told::filled::{stays_truth, stays_worth};
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};
use vstd::prelude::*;

/// A literal beside an operand.
#[verus_verify]
pub(super) enum Written {
    Text(String),
    /// A text beside an operand of no known type, or of versions.
    Open(String),
    Number(Number),
    /// An address, an IPv4 one as the IPv6 one it maps to.
    Address(Ipv6Addr),
}

/// A number that a query writes: a `double`, and the whole number where it is one.
#[verus_verify]
#[derive(Clone, Copy)]
pub(super) struct Number {
    pub(super) real: f64,
    pub(super) whole: Option<i128>,
}

#[cfg(verus_keep_ghost)]
verus! {

/// An address, of which the proof reads nothing.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIpv6Addr(Ipv6Addr);

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// An expression as a condition.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            proved(*expr) ==> truth_of(*old(self), r, *expr, stands),
            tests_casing(*expr) && !stands.several ==> truth_of(*old(self), r, *expr, stands),
    )]
    #[expect(clippy::too_many_lines, reason = "one arm for each kind of condition")]
    pub(super) fn condition(&mut self, expr: &Expr, stands: Stands) -> Predicate {
        proof_decl! {
            let ghost before = *self;
            let ghost whole = stands;
        }
        let under_not = stands.under_not;
        // Only the condition right under a `NOT` stands there.
        let stands = Stands {
            choosing: stands.choosing,
            several: stands.several,
            under_not: false,
        };
        let of = match &expr.says {
            Says::All(parts) => {
                let of = self.joined(expr, parts, true, stands);
                proof! {
                    if proved(*expr) {
                        lemma_truth_same(before, of, *expr, stands, whole);
                    }
                }
                of
            }
            Says::Any(parts) => {
                let of = self.joined(expr, parts, false, stands);
                proof! {
                    if proved(*expr) {
                        lemma_truth_same(before, of, *expr, stands, whole);
                    }
                }
                of
            }
            Says::Not(part) => {
                let of = self.negated(part, stands);
                proof! {
                    if proved(*expr) || (tests_casing(*expr) && !stands.several) {
                        assert(truth_of(before, of, *expr, Stands { under_not: false, ..stands }));
                        lemma_truth_same(before, of, *expr, stands, whole);
                    }
                }
                of
            }
            Says::Compare(operator, left, right) => {
                self.comparison(expr, *operator, left, right, under_not, stands)
            }
            Says::In(..) | Says::InQuery(..) | Says::InTuples(..) => {
                let of = self.one_of(expr, under_not, stands);
                proof! {
                    if proved(*expr) {
                        lemma_proved_among(*expr, Stands { under_not, ..stands });
                    }
                    if one_casing(*expr) && !stands.several {
                        assert(in_handled(*expr, stands));
                    }
                }
                of
            }
            Says::IsNull(operand, not) => {
                let of = self.value(operand, stands);
                proof_decl! { let ghost asked = of; }
                let there = Predicate::present(of.term);
                proof_decl! { let ghost present = there; }
                let of = if *not { there } else { Predicate::not(there) };
                proof! {
                    if proved(*expr) {
                        lemma_truth_is_null(before, asked, present, of, *expr, **operand, *not, stands, whole);
                    }
                }
                of
            }
            Says::Like(like) => {
                let of = self.like(expr, like, under_not, stands);
                proof! {
                    if proved(*expr) {
                        lemma_like_ready(*expr, *like);
                    }
                }
                of
            }
            Says::Match(field, query) => {
                let of = self.matches(field, query, false, stands);
                proof! {
                    if proved(*expr) {
                        reveal_with_fuel(super::fits::everywhere, 2);
                        lemma_truth_matched(before, of, *expr, **field, **query, stands, whole);
                    }
                }
                of
            }
            _ => {
                let of = self.value(expr, stands);
                proof_decl! { let ghost asked = of; }
                let of = as_condition(of);
                proof! {
                    if proved(*expr) {
                        lemma_truth_as_value(before, asked, of, *expr, stands, whole);
                    }
                }
                of
            }
        };
        proof_decl! { let ghost made = of; }
        let of = of.at(self.s.place(expr.at), self.s.via());
        proof! {
            if proved(*expr) || (tests_casing(*expr) && !stands.several) {
                lemma_truth_dressed(before, of, made, *expr, whole);
            }
        }
        of
    }

    /// A part of an `AND` or `OR`, and its value where that may be a list.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            !stands.under_not,
        ensures
            keeps(*old(self), *final(self)),
            proved(*expr) ==> truth_of(*old(self), r.0, *expr, stands) && side_known(*old(self), r.1, *expr, stands),
    )]
    fn side(&mut self, expr: &Expr, stands: Stands) -> (Predicate, Option<Val>) {
        proof_decl! { let ghost before = *self; }
        if matches!(
            expr.says,
            Says::All(_)
                | Says::Any(_)
                | Says::Not(_)
                | Says::Compare(..)
                | Says::In(..)
                | Says::InQuery(..)
                | Says::InTuples(..)
                | Says::IsNull(..)
                | Says::Like(_)
                | Says::Match(..)
        ) {
            proof! { lemma_side_none(before, *expr, stands); }
            return (self.part(expr, stands), None);
        }
        let value = self.value(expr, stands);
        proof_decl! { let ghost asked = value; }
        let side = if value.one { None } else { Some(value.again()) };
        let of = as_condition(value);
        proof_decl! { let ghost made = of; }
        let of = of.at(self.s.place(expr.at), self.s.via());
        proof! {
            if proved(*expr) {
                lemma_truth_as_value(before, asked, made, *expr, stands, stands);
                lemma_truth_dressed(before, of, made, *expr, stands);
                lemma_side_value(before, asked, side, *expr, stands);
            }
        }
        (of, side)
    }

    /// `AND` and `OR` of a chain. In a `WHERE`, the engine takes an `AND` with a
    /// part that is null before a row is read for null, and drops such a part of
    /// an `OR`.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            (if and {
                    expr.says matches Says::All(list) && list@ == parts@
                } else {
                    expr.says matches Says::Any(list) && list@ == parts@
                }) && !stands.under_not && proved(*expr) ==> truth_of(*old(self), r, *expr, stands),
    )]
    #[expect(clippy::too_many_lines, reason = "the proof stands between the lines")]
    fn joined(&mut self, expr: &Expr, parts: &[Expr], and: bool, stands: Stands) -> Predicate {
        proof_decl! {
            let ghost before = *self;
            let ghost shaped = joins(*expr, parts@, and) && !stands.under_not && proved(*expr);
        }
        let mut read: Vec<Predicate> = Vec::new();
        let mut sides: Vec<Option<Val>> = Vec::new();
        let mut dropped: Vec<bool> = Vec::new();
        let mut listed = false;
        let mut i = 0;
        proof! { lemma_sides_none(before, *expr, and, stands); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                read@.len() == i,
                sides@.len() == i,
                dropped@.len() == i,
                keeps(before, *self),
                shaped == (joins(*expr, parts@, and) && !stands.under_not && proved(*expr)),
                shaped ==> forall|j: int|
                    0 <= j < i ==> part_read(before, #[trigger] read@[j], *expr, j, and, stands),
                shaped ==> sides_read(before, sides@, dropped@, listed, *expr, and, stands),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            let among = Stands {
                choosing: stands.choosing,
                several: !and && self.shares(&parts[i], parts),
                under_not: false,
            };
            proof_decl! { let ghost held = *self; }
            let (of, side) = self.side(&parts[i], among);
            proof_decl! {
                let ghost asked = of;
                let ghost n = i as int;
                if shaped {
                    lemma_proved_part(*expr, parts@, n);
                    lemma_truth_kept(before, held, asked, parts@[n], among);
                    lemma_side_read(before, held, side, *expr, parts@, and, n, stands, among);
                }
            }
            // False is to an `OR` what a part that is gone is.
            let gone = !and && stands.choosing && self.always_null(&parts[i]);
            let kept = if gone {
                let no = Predicate::literal(Truth::False);
                proof_decl! { let ghost nothing = no; }
                let both = vec![of, no];
                proof_decl! { let ghost list = both@; }
                let none = Predicate::all(both);
                proof_decl! { let ghost whole = none; }
                let none = none.at(self.s.place(parts[i].at), self.s.via());
                proof! {
                    if shaped {
                        lemma_part_gone(before, none, whole, asked, nothing, list, *expr, parts@, n, stands, among);
                    }
                }
                none
            } else {
                proof! {
                    if shaped {
                        lemma_part_read(before, asked, *expr, parts@, and, n, stands, among);
                    }
                }
                of
            };
            let drops = gone || self.settled(&parts[i], and);
            proof! {
                if shaped {
                    lemma_sides_push(before, sides@, dropped@, listed, side, drops, *expr, and, stands);
                }
            }
            listed = listed || side.is_some();
            sides.push(side);
            dropped.push(drops);
            read.push(kept);
            i += 1;
        }
        let null = stands.choosing && self.some_null(parts);
        proof_decl! { let ghost made = read@; let ghost all_sides = sides@; }
        // A side that holds a list makes null of the other, but where a constant decides.
        let apart = listed && !self.some_settled(parts, !and);
        let core = if apart {
            self.together(expr, parts, &read, &sides, &dropped, and)
        } else if and {
            Predicate::all(read)
        } else {
            Predicate::some_of(read)
        };
        proof! {
            if shaped {
                if apart {
                    lemma_core_listed(before, core, made, all_sides, dropped@, *expr, parts@, and, stands);
                } else {
                    lemma_core(before, core, made, all_sides, dropped@, listed, *expr, parts@, and, stands);
                }
            }
        }
        if !and {
            let any = core;
            proof_decl! { let ghost core = any; }
            // Null where nothing is left but parts that are false.
            return if null && self.all_gone(parts) {
                let any = any.at(self.s.place(expr.at), self.s.via());
                proof_decl! { let ghost placed = any; }
                let r = unknown(any);
                proof! {
                    if shaped {
                        lemma_core_dressed(before, placed, core, *expr, and, stands);
                        lemma_joined_core(before, r, placed, *expr, parts@, and, stands, Some(Truth::Unknown));
                    }
                }
                r
            } else {
                proof! {
                    if shaped {
                        lemma_joined_core(before, any, core, *expr, parts@, and, stands, None);
                    }
                }
                any
            };
        }
        let all = core;
        proof_decl! { let ghost core = all; }
        let all = all.at(self.s.place(expr.at), self.s.via());
        proof_decl! { let ghost placed = all; }
        proof! {
            if shaped {
                lemma_core_dressed(before, placed, core, *expr, and, stands);
            }
        }
        // False also where an operand is missing, and before it is null.
        if self.contradict(parts) || (null && self.some_settled(parts, false)) {
            let no = Predicate::literal(Truth::False);
            proof_decl! { let ghost nothing = no; }
            let both = vec![all, no];
            proof_decl! { let ghost list = both@; }
            let r = Predicate::all(both);
            proof! {
                if shaped {
                    lemma_false_beside(r, placed, nothing, list);
                    lemma_joined_core(before, r, placed, *expr, parts@, and, stands, Some(Truth::False));
                }
            }
            r
        } else if null {
            let r = unknown(all);
            proof! {
                if shaped {
                    lemma_joined_core(before, r, placed, *expr, parts@, and, stands, Some(Truth::Unknown));
                }
            }
            r
        } else {
            proof! {
                if shaped {
                    lemma_joined_core(before, all, placed, *expr, parts@, and, stands, None);
                }
            }
            all
        }
    }

    /// Whether a condition is null before a row is read, as far as that is seen
    /// of what it is made of: `null`, a column that is nothing but null, what is
    /// computed of one, an `AND` with such a part that nothing decides, and an
    /// `OR` of such parts and false ones.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            r == seen_null(self.text@, cols_of(self.env), *of),
    )]
    fn always_null(&self, of: &Expr) -> bool {
        match &of.says {
            Says::Null => true,
            Says::Name(Some(name)) => matches!(self.env.column(name).ty, Ty::Null),
            Says::Minus(of) | Says::Cast(of, _) | Says::Not(of) | Says::In(of, _, _) => {
                self.always_null(of)
            }
            Says::Like(like) => self.always_null(&like.of),
            Says::Compare(_, left, right) => self.always_null(left) || self.always_null(right),
            Says::Chain(first, rest) => self.always_null(first) || self.null_step(rest),
            Says::All(parts) => self.some_null(parts) && !self.settled(of, false),
            Says::Any(parts) => self.some_null(parts) && self.all_gone(parts),
            _ => false,
        }
    }

    /// Whether the operand of a step of a chain is null before a row is read.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            r == exists|i: int|
                0 <= i < rest@.len() && seen_null(self.text@, cols_of(self.env), (#[trigger] rest@[i]).1),
    )]
    fn null_step(&self, rest: &[(Sign, Expr)]) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= rest@.len(),
                forall|j: int|
                    0 <= j < i ==> !seen_null(self.text@, cols_of(self.env), (#[trigger] rest@[j]).1),
            decreases rest@.len() - i,
        ))]
        while i < rest.len() {
            if self.always_null(&rest[i].1) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether one of some parts is null before a row is read.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            r == exists|i: int|
                0 <= i < parts@.len() && seen_null(self.text@, cols_of(self.env), #[trigger] parts@[i]),
    )]
    fn some_null(&self, parts: &[Expr]) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                forall|j: int|
                    0 <= j < i ==> !seen_null(self.text@, cols_of(self.env), #[trigger] parts@[j]),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            if self.always_null(&parts[i]) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether each of some parts is null before a row is read, or false.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            r == forall|i: int|
                0 <= i < parts@.len() ==> seen_null(self.text@, cols_of(self.env), #[trigger] parts@[i])
                    || seen_settled(self.text@, cols_of(self.env), parts@[i], false),
    )]
    fn all_gone(&self, parts: &[Expr]) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                forall|j: int|
                    0 <= j < i ==> seen_null(self.text@, cols_of(self.env), #[trigger] parts@[j])
                        || seen_settled(self.text@, cols_of(self.env), parts@[j], false),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            if !self.always_null(&parts[i]) && !self.settled(&parts[i], false) {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Whether a condition is worked out to `to` before a row is read, as far as
    /// that is seen of `true`, `false`, the connectives, and what [`Self::constant`]
    /// reads of literals.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            r == seen_settled(self.text@, cols_of(self.env), *of, to),
    )]
    fn settled(&self, of: &Expr, to: bool) -> bool {
        proof! { reveal(seen_constant); }
        match &of.says {
            Says::Bool(of) => *of == to,
            Says::Not(of) => self.settled(of, !to),
            Says::All(parts) if to => self.all_settled(parts, true),
            Says::All(parts) => self.contradict(parts) || self.some_settled(parts, false),
            Says::Any(parts) if to => self.some_settled(parts, true),
            Says::Any(parts) => self.all_settled(parts, false),
            _ => self.constant_is(of, to),
        }
    }

    /// Whether a condition is made `to` before a row is read by what
    /// `BooleanSimplification.java` and `ConstantFolding.java` do alone: `true`,
    /// `false`, the connectives and what [`Self::constant`] reads of literals. What
    /// two parts of an `AND` say of one operand is not counted: the rule that
    /// finds that runs after the one that rewrites a letter case
    /// (`PropagateEquals.java`), so `TO_LOWER(s) == "A" OR (c == 1 AND c == 2)` is
    /// still two parts when the letter case is read.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            r == seen_simplified(self.text@, cols_of(self.env), *of, to),
    )]
    fn simplified(&self, of: &Expr, to: bool) -> bool {
        match &of.says {
            Says::Bool(of) => *of == to,
            Says::Not(of) => self.simplified(of, !to),
            Says::All(parts) if to => self.all_simplified(parts, true),
            Says::All(parts) => self.some_simplified(parts, false),
            Says::Any(parts) if to => self.some_simplified(parts, true),
            Says::Any(parts) => self.all_simplified(parts, false),
            _ => self.constant_is(of, to),
        }
    }

    /// Whether each of some parts is made `to` ([`Self::simplified`]).
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            r == forall|i: int| 0 <= i < parts@.len() ==> seen_simplified(self.text@, cols_of(self.env), #[trigger] parts@[i], to),
    )]
    fn all_simplified(&self, parts: &[Expr], to: bool) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                forall|j: int| 0 <= j < i ==> seen_simplified(self.text@, cols_of(self.env), #[trigger] parts@[j], to),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            if !self.simplified(&parts[i], to) {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Whether one of some parts is made `to` ([`Self::simplified`]).
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            r == exists|i: int| 0 <= i < parts@.len() && seen_simplified(self.text@, cols_of(self.env), #[trigger] parts@[i], to),
    )]
    fn some_simplified(&self, parts: &[Expr], to: bool) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                forall|j: int| 0 <= j < i ==> !seen_simplified(self.text@, cols_of(self.env), #[trigger] parts@[j], to),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            if self.simplified(&parts[i], to) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether [`Self::constant`] reads `to`.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            r == seen_constant(self.text@, cols_of(self.env), *of, to),
    )]
    fn constant_is(&self, of: &Expr, to: bool) -> bool {
        proof! {
            reveal(seen_constant);
            reveal(seen_constant_of);
        }
        match self.constant(of) {
            Some(read) => read == to,
            None => false,
        }
    }

    /// What a comparison, an `IN`, an `IS NULL` or a `LIKE` of literals gives.
    /// `None` for anything else, for null, and for what is not read here.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            r == seen_constant_of(self.text@, cols_of(self.env), *of),
    )]
    #[expect(clippy::manual_map, reason = "Verus reads no closure")]
    #[expect(clippy::question_mark, reason = "Verus reads no `?`")]
    fn constant(&self, of: &Expr) -> Option<bool> {
        proof! { reveal(seen_constant_of); }
        match &of.says {
            Says::Compare(operator, left, right) => match self.literal_order(left, right) {
                Some(order) => Some(order_holds_of(*operator, order)),
                None => None,
            },
            Says::In(left, negated, values) => {
                let mut found = false;
                let mut every_read = true;
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= values@.len(),
                        found == exists|j: int| 0 <= j < i && seen_order(self.text@, **left, #[trigger] values@[j]) == Some(Ordering::Equal),
                        every_read == forall|j: int| 0 <= j < i ==> seen_order(self.text@, **left, #[trigger] values@[j]) is Some,
                    decreases values@.len() - i,
                ))]
                while i < values.len() {
                    match self.literal_order(left, &values[i]) {
                        Some(Ordering::Equal) => found = true,
                        Some(_) => {}
                        None => every_read = false,
                    }
                    i += 1;
                }
                if found {
                    Some(!*negated)
                } else if every_read {
                    Some(*negated)
                } else {
                    None
                }
            }
            Says::IsNull(operand, not) => self.constant_null(of, operand, *not),
            Says::Like(like) => {
                let Some(says) = self.string(&like.of) else {
                    return None;
                };
                let mut matched = false;
                let mut read = true;
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= like.patterns@.len(),
                        read == forall|j: int| 0 <= j < i ==> meaning::text_literal(#[trigger] like.patterns@[j]) is Some
                            && seen_plain(meaning::text_literal(like.patterns@[j])->0, like.is_regex),
                        matched == exists|j: int| 0 <= j < i && meaning::text_literal(#[trigger] like.patterns@[j]) == Some(says@),
                    decreases like.patterns@.len() - i,
                ))]
                while i < like.patterns.len() {
                    // A pattern of plain characters matches itself alone.
                    match self.string(&like.patterns[i]) {
                        Some(pattern) => {
                            if !plain_pattern(pattern.as_str(), like.is_regex) {
                                read = false;
                            }
                            matched = matched || pattern.as_str() == says.as_str();
                        }
                        None => read = false,
                    }
                    i += 1;
                }
                if read {
                    Some(matched != like.is_not)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// What an `IS NULL` of literals gives: `not` where the operand is null before
    /// a row is read, and `not` negated where it is a literal that stands beside
    /// itself.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            of.says matches Says::IsNull(x, negated) && *x == *operand && negated == not,
        ensures
            r == seen_is_null_constant(self.text@, cols_of(self.env), *of),
    )]
    fn constant_null(&self, of: &Expr, operand: &Expr, not: bool) -> Option<bool> {
        let _ = of;
        if self.always_null(operand) {
            Some(!not)
        } else if let Some(Ordering::Equal) = self.literal_order(operand, operand) {
            Some(not)
        } else {
            None
        }
    }

    /// How one literal stands to another: two texts, two numbers, or two
    /// booleans, a text beside a boolean being one.
    #[verus_spec(r =>
        ensures
            r == seen_order(self.text@, *left, *right),
    )]
    fn literal_order(&self, left: &Expr, right: &Expr) -> Option<Ordering> {
        match (self.string(left), self.string(right)) {
            (Some(left), Some(right)) => Some(in_order(left.as_str(), right.as_str())),
            (Some(left), None) => match right.says {
                Says::Bool(right) => Some(truths_in_order(is_true(left.as_str()), right)),
                _ => None,
            },
            (None, Some(right)) => match left.says {
                Says::Bool(left) => Some(truths_in_order(left, is_true(right.as_str()))),
                _ => None,
            },
            (None, None) => match left.says {
                Says::Bool(left) => match right.says {
                    Says::Bool(right) => Some(truths_in_order(left, right)),
                    _ => None,
                },
                _ => match (number_of(left), number_of(right)) {
                    (Some(left), Some(right)) => literals_order(left, right),
                    _ => None,
                },
            },
        }
    }

    /// Whether each of some parts is worked out to `to` before a row is read.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            r == forall|i: int| 0 <= i < parts@.len() ==> seen_settled(self.text@, cols_of(self.env), #[trigger] parts@[i], to),
    )]
    fn all_settled(&self, parts: &[Expr], to: bool) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                forall|j: int| 0 <= j < i ==> seen_settled(self.text@, cols_of(self.env), #[trigger] parts@[j], to),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            if !self.settled(&parts[i], to) {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Whether one of some parts is worked out to `to` before a row is read.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            r == exists|i: int| 0 <= i < parts@.len() && seen_settled(self.text@, cols_of(self.env), #[trigger] parts@[i], to),
    )]
    fn some_settled(&self, parts: &[Expr], to: bool) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                forall|j: int| 0 <= j < i ==> !seen_settled(self.text@, cols_of(self.env), #[trigger] parts@[j], to),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            if self.settled(&parts[i], to) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// `NOT` of a condition. The engine turns `NOT a == b` into `a != b` first,
    /// and drops `NOT NOT` before it reads anything under the two, so what is
    /// there is read as where no `NOT` stands.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            forall|whole: Expr|
                    (whole.says matches Says::Not(x) && *x == *of) && (proved(whole) || (one_casing(*of) && !stands.several)) ==> #[trigger] truth_of(*old(self), r, whole, Stands { under_not: false, ..stands }),
    )]
    fn negated(&mut self, of: &Expr, stands: Stands) -> Predicate {
        proof_decl! { let ghost before = *self; }
        if self.lone(of, stands) {
            let asked = self.beneath(of, stands);
            let r = Predicate::not(asked);
            proof! {
                lemma_lone_left_out(before, r, *of, stands);
            }
            return r;
        }
        if let Says::Not(twice) = &of.says {
            let plain = Stands {
                choosing: stands.choosing,
                several: false,
                under_not: false,
            };
            let asked = self.part(twice, plain);
            proof_decl! { let ghost given = asked; }
            let once = Predicate::not(asked);
            proof_decl! { let ghost first = once; }
            let once = once.at(self.s.place(of.at), self.s.via());
            proof_decl! { let ghost placed = once; }
            let r = Predicate::not(once);
            proof! {
                if proved(*of) {
                    lemma_truth_twice(before, r, placed, first, given, *of, **twice, stands);
                }
            }
            return r;
        }
        let under = Stands {
            choosing: stands.choosing,
            several: stands.several,
            under_not: true,
        };
        let asked = self.part(of, under);
        proof_decl! { let ghost given = asked; }
        let r = Predicate::not(asked);
        proof! {
            if proved(*of) || (one_casing(*of) && !stands.several) {
                lemma_truth_negated(before, r, given, *of, stands);
            }
        }
        r
    }

    /// The one part of a condition that is read, where the engine drops the rest
    /// before it looks at a letter case: beside parts that are `true` in an
    /// `AND`, or `false` or null in an `OR`, under `NOT NOT` or `NOT`, and in
    /// `== true` (`BooleanSimplification.java`,
    /// `BooleanFunctionEqualsElimination.java`).
    #[verus_spec(r =>
        ensures
            match r {
                Some(x) => seen_within(self.text@, cols_of(self.env), stands.choosing, *of) == Some(*x),
                None => seen_within(self.text@, cols_of(self.env), stands.choosing, *of) is None,
            },
    )]
    fn within<'e>(&self, of: &'e Expr, stands: Stands) -> Option<&'e Expr> {
        match &of.says {
            Says::All(parts) => {
                let r = self.read_index(parts, true, stands);
                proof! {
                    lemma_within_parts(self.text@, cols_of(self.env), stands.choosing, *of, true, parts@, r);
                }
                match r {
                    Some(k) => Some(&parts[k]),
                    None => None,
                }
            }
            Says::Any(parts) => {
                let r = self.read_index(parts, false, stands);
                proof! {
                    lemma_within_parts(self.text@, cols_of(self.env), stands.choosing, *of, false, parts@, r);
                }
                match r {
                    Some(k) => Some(&parts[k]),
                    None => None,
                }
            }
            Says::Not(part) => Some(part),
            Says::Compare(..) => compared_with_true(of),
            _ => None,
        }
    }

    /// The first of some parts of an `AND` or an `OR` that is read, where every
    /// other goes away beside it: the engine drops what is `true` in an `AND`
    /// and `false` in an `OR`, a part written again, and what holds the one that
    /// is read and is absorbed by it (`BooleanSimplification.java`).
    #[verus_spec(r =>
        ensures
            match r {
                Some(k) => k < parts@.len()
                    && read_at(self.text@, cols_of(self.env), stands.choosing, and, parts@, k as int),
                None => !exists|k: int|
                    read_at(self.text@, cols_of(self.env), stands.choosing, and, parts@, k),
            },
    )]
    fn read_index(&self, parts: &[Expr], and: bool, stands: Stands) -> Option<usize> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                forall|k: int| 0 <= k < i ==> !can_read(self.text@, cols_of(self.env), stands.choosing, and, parts@, k),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            if !self.neutral(&parts[i], and, stands) && self.others_gone(parts, i, and, stands) {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// Whether every part but the one at `i` goes away beside it.
    #[verus_spec(r =>
        requires
            i < parts@.len(),
        ensures
            r == forall|j: int|
                0 <= j < parts@.len() && j != i ==> #[trigger] seen_gone(
                    self.text@,
                    cols_of(self.env),
                    stands.choosing,
                    and,
                    parts@[i as int],
                    parts@[j],
                ),
    )]
    fn others_gone(&self, parts: &[Expr], i: usize, and: bool, stands: Stands) -> bool {
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= parts@.len(),
                i < parts@.len(),
                forall|k: int|
                    0 <= k < j && k != i ==> #[trigger] seen_gone(
                        self.text@,
                        cols_of(self.env),
                        stands.choosing,
                        and,
                        parts@[i as int],
                        parts@[k],
                    ),
            decreases parts@.len() - j,
        ))]
        while j < parts.len() {
            if j != i && !self.gone(&parts[j], &parts[i], and, stands) {
                return false;
            }
            j += 1;
        }
        true
    }

    /// Whether a part of an `AND` or an `OR` goes away beside the one that is read.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            r == seen_gone(self.text@, cols_of(self.env), stands.choosing, and, *read, *part),
    )]
    fn gone(&self, part: &Expr, read: &Expr, and: bool, stands: Stands) -> bool {
        if self.neutral(part, and, stands) || self.the_same(part, read) {
            return true;
        }
        match &part.says {
            Says::All(parts) if !and => self.some_hold(parts, read, true),
            Says::Any(parts) if and => self.some_hold(parts, read, false),
            _ => false,
        }
    }

    /// Whether a part, or one that it joins as `and` says, is the one that is read
    /// written again.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            r == seen_holds(self.text@, *of, *read, and),
    )]
    fn holds(&self, of: &Expr, read: &Expr, and: bool) -> bool {
        if self.the_same(of, read) {
            return true;
        }
        match &of.says {
            Says::All(parts) if and => self.some_hold(parts, read, and),
            Says::Any(parts) if !and => self.some_hold(parts, read, and),
            _ => false,
        }
    }

    /// Whether one of some parts holds the one that is read ([`Self::holds`]).
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            r == exists|k: int| 0 <= k < parts@.len() && seen_holds(self.text@, #[trigger] parts@[k], *read, and),
    )]
    fn some_hold(&self, parts: &[Expr], read: &Expr, and: bool) -> bool {
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= parts@.len(),
                forall|j: int| 0 <= j < k ==> !seen_holds(self.text@, #[trigger] parts@[j], *read, and),
            decreases parts@.len() - k,
        ))]
        while k < parts.len() {
            if self.holds(&parts[k], read, and) {
                return true;
            }
            k += 1;
        }
        false
    }

    /// Whether two parts of the query are the same but for where they are written.
    #[verus_spec(r =>
        ensures
            r == seen_same(self.text@, *a, *b),
    )]
    fn the_same(&self, a: &Expr, b: &Expr) -> bool {
        one_part(self.text, a, b)
    }

    /// Whether a part changes nothing of the chain it is in.
    #[verus_spec(r =>
        ensures
            r == seen_neutral(self.text@, cols_of(self.env), stands.choosing, and, *part),
    )]
    fn neutral(&self, part: &Expr, and: bool, stands: Stands) -> bool {
        if and {
            self.simplified(part, true)
        } else {
            self.simplified(part, false) || (stands.choosing && self.always_null(part))
        }
    }

    /// Whether what a `NOT` stands over is one comparison, `IN` or `LIKE` of a
    /// casing with more around it that the engine drops first.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            r == seen_lone(self.text@, cols_of(self.env), stands.choosing, *of),
    )]
    #[expect(clippy::while_let_loop, reason = "the proof takes what ends the loop")]
    fn lone(&self, of: &Expr, stands: Stands) -> bool {
        proof! { reveal(seen_lone); }
        // `NOT` of `NOT NOT` is read where the two `NOT`s are.
        if matches!(of.says, Says::Not(_)) {
            return false;
        }
        let Some(mut read) = self.within(of, stands) else {
            return false;
        };
        proof_decl! { let ghost first = *read; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant_except_break
                seen_within(self.text@, cols_of(self.env), stands.choosing, *of) == Some(first),
                seen_read(self.text@, cols_of(self.env), stands.choosing, first)
                    == seen_read(self.text@, cols_of(self.env), stands.choosing, *read),
            ensures
                seen_within(self.text@, cols_of(self.env), stands.choosing, *of) == Some(first),
                seen_read(self.text@, cols_of(self.env), stands.choosing, first) == *read,
        ))]
        loop {
            let Some(part) = self.within(read, stands) else {
                proof! { lemma_read_stops(self.text@, cols_of(self.env), stands.choosing, *read); }
                break;
            };
            proof! { lemma_read_step(self.text@, cols_of(self.env), stands.choosing, *read, *part); }
            read = part;
        }
        match &read.says {
            Says::Compare(Compare::Eq | Compare::Ne, left, right) => {
                self.cased(left).is_some() || self.cased(right).is_some()
            }
            Says::In(operand, _, values) => values.len() == 1 && self.cased(operand).is_some(),
            Says::Like(like) => self.cased(&like.of).is_some(),
            _ => false,
        }
    }

    /// A condition that stands right under a `NOT` once the engine has dropped
    /// what changes nothing: the one test in it is read as right under that
    /// `NOT`. What is dropped is in the module as it is.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn beneath(&mut self, expr: &Expr, stands: Stands) -> Predicate {
        let plain = Stands {
            choosing: stands.choosing,
            several: false,
            under_not: false,
        };
        let of = match &expr.says {
            Says::All(parts) | Says::Any(parts) => {
                let and = matches!(expr.says, Says::All(_));
                let mut read = Vec::with_capacity(parts.len());
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= parts@.len(),
                        keeps(*old(self), *self),
                    decreases parts@.len() - i,
                ))]
                while i < parts.len() {
                    let part = &parts[i];
                    let of = if self.neutral(part, and, stands) {
                        self.part(part, plain)
                    } else {
                        self.beneath(part, stands)
                    };
                    // As in [`Self::joined`], a null part of an `OR` is gone.
                    let of = if !and && stands.choosing && self.always_null(part) {
                        let none = Predicate::all(vec![of, Predicate::literal(Truth::False)]);
                        none.at(self.s.place(part.at), self.s.via())
                    } else {
                        of
                    };
                    read.push(of);
                    i += 1;
                }
                let of = if and {
                    Predicate::all(read)
                } else {
                    Predicate::some_of(read)
                };
                if stands.choosing && self.always_null(expr) {
                    unknown(of)
                } else {
                    of
                }
            }
            Says::Not(part) => match &part.says {
                Says::Not(twice) => {
                    let of = Predicate::not(self.beneath(twice, stands));
                    Predicate::not(of.at(self.s.place(part.at), self.s.via()))
                }
                // The two `NOT`s cancel.
                _ => Predicate::not(self.part(part, plain)),
            },
            _ => match compared_with_true(expr) {
                // The comparison with `true` is in the module as it is.
                Some(of) => Predicate::truth(Term::bool(self.beneath(of, stands))),
                None => {
                    let under = Stands {
                        under_not: true,
                        ..plain
                    };
                    return self.part(expr, under);
                }
            },
        };
        of.at(self.s.place(expr.at), self.s.via())
    }

    /// Whether a part of an `OR` tests a casing for one text and another part
    /// tests it for another: the engine makes one `IN` of the two
    /// (`CombineDisjunctions.java`), and computes the casing.
    #[verus_spec(r =>
        ensures
            r == seen_shares(self.text@, *part, parts@),
    )]
    fn shares(&self, part: &Expr, parts: &[Expr]) -> bool {
        proof! { reveal(seen_shares); }
        let Some((own, text)) = self.tested(part) else {
            return false;
        };
        if text.len() != 1 {
            return false;
        }
        let mut found = false;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                text.len() == 1,
                seen_tested(self.text@, *part) matches Some((e, texts)) && e == *own && texts.len() == 1
                    && texts[0] == text@[0]@,
                found == exists|j: int| 0 <= j < i && #[trigger] seen_shares_with(self.text@, *own, text@[0]@, parts@[j]),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            if let Some((other, texts)) = self.tested(&parts[i]) {
                {
                    let alike = self.the_same(own, other);
                    let has = has_other(&texts, text[0].as_str());
                    proof! {
                        let n = i as int;
                        let said = text@[0]@;
                        let kinds = (seen_tested(self.text@, parts@[n])->0).1;
                        assert(kinds.len() == texts@.len());
                        assert(has == exists|k: int| 0 <= k < kinds.len() && kinds[k] != said) by {
                            if has {
                                let k = choose|k: int| 0 <= k < texts@.len() && (#[trigger] texts@[k])@ != said;
                                assert(kinds[k] == texts@[k]@);
                            }
                            if exists|k: int| 0 <= k < kinds.len() && kinds[k] != said {
                                let k = choose|k: int| 0 <= k < kinds.len() && kinds[k] != said;
                                assert(kinds[k] == texts@[k]@);
                                assert(0 <= k < texts@.len() && texts@[k]@ != said);
                            }
                        }
                        assert(seen_shares_with(self.text@, *own, said, parts@[n]) == (alike && has));
                    }
                    if alike && has {
                        found = true;
                    }
                }
            }
            i += 1;
        }
        found
    }

    /// The operand and the literal of an `IN` of one value, and of a `LIKE` or
    /// `RLIKE` that one plain text alone matches: the engine makes `==` of each. It
    /// does not of `LIKE ""`, nor `!=` of a `NOT LIKE`. A pattern with an escape is
    /// left as it is, and so is `1 IN (n)`.
    #[verus_spec(r =>
        ensures
            match r {
                Some(a) => seen_one_text(*part) == Some((*a.0, *a.1)),
                None => seen_one_text(*part) is None,
            },
    )]
    #[expect(clippy::collapsible_if, reason = "the proof reads no let chains")]
    fn asks_one_text<'a>(&self, part: &'a Expr) -> Option<(&'a Expr, &'a Expr)> {
        let (test, under_not) = match &part.says {
            Says::Not(of) => (&**of, true),
            _ => (part, false),
        };
        match &test.says {
            Says::In(of, is_not, values) => {
                if *is_not == under_not
                    && values.len() == 1
                    && is_literal(&values[0])
                    && !is_literal(of)
                {
                    return Some((of, &values[0]));
                }
                None
            }
            Says::Like(like) => {
                if like.is_not == under_not && !is_literal(&like.of) {
                    if let Some(text) = self.one_plain_of(like) {
                        if like.is_regex || !text.is_empty() {
                            return Some((&like.of, &like.patterns[0]));
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// What a part asks of an operand: it, the operator and the literal, read
    /// as the type of the operand's column. Of a date the engine asks nothing.
    #[verus_spec(r =>
        ensures
            match r {
                Some(a) => seen_asks(self.text@, cols_of(self.env), *part) == Some((*a.0, a.1, literal_of(a.2))),
                None => seen_asks(self.text@, cols_of(self.env), *part) is None,
            },
    )]
    #[expect(
        clippy::manual_map,
        clippy::question_mark,
        reason = "Verus reads neither a closure nor `?`"
    )]
    fn asks<'a>(&self, part: &'a Expr) -> Option<(&'a Expr, Compare, Written)> {
        let (of, operator, literal) = match self.asks_one_text(part) {
            Some((of, text)) => (of, Compare::Eq, text),
            None => match against(part) {
                Some(of) => of,
                None => return None,
            },
        };
        let ty = match &of.says {
            Says::Name(Some(name)) => self.env.column(name).ty,
            _ => Ty::Unknown,
        };
        if matches!(ty, Ty::Time) {
            return None;
        }
        let written = match self.string(literal) {
            Some(text) => read_as(text, ty),
            None => match &literal.says {
                Says::Bool(of) => Some(Written::Text(truth_written(*of))),
                _ => match number_of(literal) {
                    Some(number) => Some(Written::Number(number)),
                    None => None,
                },
            },
        };
        // Only a text has a `LIKE` or a letter case.
        let open = matches!(ty, Ty::Unknown | Ty::Version)
            && !matches!(part.says, Says::Like(_))
            && self.cased(of).is_none();
        match written {
            Some(Written::Text(text)) => Some((
                of,
                operator,
                if open {
                    Written::Open(text)
                } else {
                    Written::Text(text)
                },
            )),
            Some(other) => Some((of, operator, other)),
            None => None,
        }
    }

    /// What a part asks, added to what is asked.
    #[verus_spec(
        ensures
            asked_parts(final(asked)@) == asked_parts(old(asked)@) + seen_ask_one(self.text@, cols_of(self.env), *part),
    )]
    fn ask_one<'a>(&self, part: &'a Expr, asked: &mut Vec<(&'a Expr, Compare, Written)>) {
        proof_decl! { let ghost before = asked@; }
        if let Some(of) = self.asks(part) {
            asked.push(of);
            proof! { lemma_asked_push(before, asked@.last()); }
        }
        proof! {
            if asked@ == before {
                assert(asked_parts(asked@) =~= asked_parts(before) + Seq::<(Expr, Compare, Literal)>::empty());
            }
        }
    }

    /// What a part of an `AND` asks: `NOT NOT` dropped first, and an `AND` within it
    /// asked part by part.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(
        ensures
            asked_parts(final(asked)@) == asked_parts(old(asked)@) + seen_gather_one(self.text@, cols_of(self.env), *part),
    )]
    fn gather_one<'a>(&self, part: &'a Expr, asked: &mut Vec<(&'a Expr, Compare, Written)>) {
        match &part.says {
            Says::Not(once) => match &once.says {
                Says::Not(twice) => self.gather_one(twice, asked),
                _ => self.ask_one(part, asked),
            },
            Says::All(within) => {
                proof! {
                    lemma_gather_all(self.text@, cols_of(self.env), *part, within@, within@.len());
                }
                self.gather(within, asked);
            }
            _ => self.ask_one(part, asked),
        }
    }

    /// What the parts of an `AND` ask, those of an `AND` within it among them.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(
        ensures
            asked_parts(final(asked)@) == asked_parts(old(asked)@) + seen_gather_parts(self.text@, cols_of(self.env), parts@, parts@.len()),
    )]
    fn gather<'a>(&self, parts: &'a [Expr], asked: &mut Vec<(&'a Expr, Compare, Written)>) {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                asked_parts(asked@) == asked_parts(old(asked)@) + seen_gather_parts(self.text@, cols_of(self.env), parts@, i as nat),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            proof_decl! { let ghost before = asked_parts(asked@); }
            self.gather_one(&parts[i], asked);
            proof! {
                let n = i as int;
                let left = asked_parts(old(asked)@);
                let so_far = seen_gather_parts(self.text@, cols_of(self.env), parts@, i as nat);
                let one = seen_gather_one(self.text@, cols_of(self.env), parts@[n]);
                assert((left + so_far) + one =~= left + (so_far + one));
            }
            i += 1;
        }
    }

    /// Whether the parts of an `AND` ask one operand for two values, or for one
    /// that another part rules out. The engine sees that without reading a row,
    /// so a missing operand gives false too.
    #[verus_spec(r =>
        ensures
            r == seen_contradiction(self.text@, cols_of(self.env), parts@),
    )]
    fn contradict(&self, parts: &[Expr]) -> bool {
        proof! { reveal(seen_contradiction); }
        let mut asked: Vec<(&Expr, Compare, Written)> = Vec::new();
        self.gather(parts, &mut asked);
        let mut found = false;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= asked@.len(),
                asked_parts(asked@) == seen_gather_parts(self.text@, cols_of(self.env), parts@, parts@.len()),
                found == exists|j: int| 0 <= j < i && (#[trigger] asked_parts(asked@)[j]).1 is Eq && seen_ruled_out(self.text@, asked_parts(asked@)[j], asked_parts(asked@)),
            decreases asked@.len() - i,
        ))]
        while i < asked.len() {
            proof! { lemma_asked_at(asked@, i as int); }
            if matches!(asked[i].1, Compare::Eq)
                && ruled_out(self.text, &asked[i], asked.as_slice())
            {
                found = true;
            }
            i += 1;
        }
        found
    }

    /// A part of an `AND`, `OR` or `NOT`: a condition, and an `IN` of a casing
    /// that says one text twice (or one compared with `true`) is the box
    /// [`Self::open_in`].
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            proved(*expr) ==> truth_of(*old(self), r, *expr, stands),
            one_casing(*expr) && !stands.several ==> truth_of(*old(self), r, *expr, stands),
    )]
    #[expect(clippy::collapsible_if, reason = "the form the proof reads")]
    fn part(&mut self, expr: &Expr, stands: Stands) -> Predicate {
        let has_in = match &expr.says {
            Says::In(..) => true,
            Says::Compare(_, left, right) => {
                matches!(left.says, Says::In(..)) || matches!(right.says, Says::In(..))
            }
            _ => false,
        };
        if has_in && !stands.several {
            if let Some(of) = self.open_in(expr, stands) {
                proof! {
                    lemma_in_waits(*expr);
                }
                return of;
            }
        }
        self.condition(expr, stands)
    }

    /// An `IN` or `NOT IN` of a casing that says one text twice or more, or one
    /// compared with `true` or `false` by `==` or `!=` (the `IN` or its `NOT`:
    /// `BooleanFunctionEqualsElimination.java`), where it stands under `AND`, `OR`
    /// or `NOT`. The engine may take away what stands around it and make `==` of
    /// it (`CombineDisjunctions.java`), which ignores the case of ASCII, or
    /// compute it, and the module does not follow which: it asks the engine `"IN
    /// in any case"`, or `"NOT IN in any case"` for a `NOT IN`, of the value the
    /// casing is of and the text (`open_in` of `meaning`). `None` where it is not
    /// one.
    ///
    /// The contract says which expressions are one, and not what the box answers: such an
    /// `IN` waits (`fits::waits`).
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            r is Some ==> meaning::lone_in(*expr),
    )]
    #[expect(clippy::question_mark, reason = "the form the proof reads")]
    fn open_in(&mut self, expr: &Expr, stands: Stands) -> Option<Predicate> {
        let (inner, negated) = match &expr.says {
            Says::In(..) => (expr, false),
            Says::Compare(operator, left, right) => {
                if !matches!(operator, Compare::Eq | Compare::Ne) {
                    return None;
                }
                let (inner, said): (&Expr, bool) = match (&left.says, &right.says) {
                    (Says::In(..), Says::Bool(said)) => (left, *said),
                    (Says::Bool(said), Says::In(..)) => (right, *said),
                    _ => return None,
                };
                (inner, matches!(operator, Compare::Eq) != said)
            }
            _ => return None,
        };
        let Says::In(left, is_not, values) = &inner.says else {
            return None;
        };
        if values.len() < 2 {
            return None;
        }
        let Some((read, _)) = self.cased(left) else {
            return None;
        };
        let Some(texts) = self.strings(values) else {
            return None;
        };
        let mut i = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= i <= texts@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] texts@[k])@ == texts@[0]@,
            decreases texts@.len() - i,
        ))]
        while i < texts.len() {
            if texts[i].as_str() != texts[0].as_str() {
                return None;
            }
            i += 1;
        }
        proof! {
            assert forall|k: int| 0 <= k < values@.len() implies meaning::text_literal(#[trigger] values@[k])
                == meaning::text_literal(values@[0]) by {
                assert(texts@[k]@ == texts@[0]@);
            }
            assert(meaning::twice_in(*inner));
            assert(meaning::lone_in(*expr));
        }
        let read = self.value(read, stands);
        let args = vec![Argument::Of(read.term), Argument::Of(Term::text(&texts[0]))];
        let is_not = *is_not != negated;
        let name = if is_not {
            "NOT IN in any case"
        } else {
            "IN in any case"
        };
        let of = Predicate::truth(Term::boxed(pure_of(name, args)));
        Some(of.at(self.s.place(expr.at), self.s.via()))
    }
}

/// Whether an expression is a condition: what `x == true` can stand over.
#[verus_spec(r =>
    ensures
        r == is_a_condition(*of),
)]
fn reads_as_condition(of: &Expr) -> bool {
    matches!(
        of.says,
        Says::Compare(..)
            | Says::In(..)
            | Says::Like(_)
            | Says::All(_)
            | Says::Any(_)
            | Says::Not(_)
            | Says::IsNull(..)
    )
}

/// `x` of `x == true` and `x != false`, where `x` is a condition.
#[verus_spec(r =>
    ensures
        match r {
            Some(x) => seen_with_true(*of) == Some(*x),
            None => seen_with_true(*of) is None,
        },
)]
#[expect(clippy::collapsible_if, reason = "the proof reads no let chains")]
fn compared_with_true(of: &Expr) -> Option<&Expr> {
    let Says::Compare(operator, left, right) = &of.says else {
        return None;
    };
    let kept = match operator {
        Compare::Eq => true,
        Compare::Ne => false,
        _ => return None,
    };
    if let Says::Bool(with) = &right.says {
        if *with == kept && reads_as_condition(left) {
            return Some(left);
        }
    }
    if let Says::Bool(with) = &left.says {
        if *with == kept && reads_as_condition(right) {
            return Some(right);
        }
    }
    None
}

/// Whether a comparison that stands in this order holds.
#[verus_spec(r =>
    ensures
        r == order_holds(operator, order),
)]
fn order_holds_of(operator: Compare, order: Ordering) -> bool {
    match operator {
        Compare::Eq => matches!(order, Ordering::Equal),
        Compare::Ne => !matches!(order, Ordering::Equal),
        Compare::Lt => matches!(order, Ordering::Less),
        Compare::Le => !matches!(order, Ordering::Greater),
        Compare::Gt => matches!(order, Ordering::Greater),
        Compare::Ge => !matches!(order, Ordering::Less),
    }
}

/// Whether a pattern is a text of itself.
#[verus_spec(r =>
    ensures
        r == seen_plain(pattern@, regex),
)]
fn plain_pattern(pattern: &str, regex: bool) -> bool {
    is_plain(pattern, regex)
}

/// A predicate, or its `not`.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, t: opentide_semantics::truth::Truth|
            #[trigger] stays_truth(w, of, at, t) ==> stays_truth(w, r, at, meaning::negate_if(negated, t)),
)]
pub(super) fn negated_if(negated: bool, of: Predicate) -> Predicate {
    proof_decl! { let ghost given = of; }
    let r = if negated { Predicate::not(of) } else { of };
    proof! {
        assert forall|w: World, at: Scope, t: opentide_semantics::truth::Truth|
            #[trigger] stays_truth(w, given, at, t) implies stays_truth(w, r, at, meaning::negate_if(negated, t)) by {
            if negated {
                lemma_stays_not(w, r, given, at, t);
            }
        }
    }
    r
}

/// A condition that is null in a `WHERE`, whatever the parts of this one are.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, t: opentide_semantics::truth::Truth|
            #[trigger] stays_truth(w, of, at, t)
                ==> stays_truth(w, r, at, opentide_semantics::truth::Truth::Unknown),
)]
fn unknown(of: Predicate) -> Predicate {
    proof_decl! { let ghost given = of; }
    let yes = Predicate::literal(Truth::True);
    proof_decl! { let ghost truth = yes; }
    let either = vec![of, yes];
    proof_decl! { let ghost first = either@; }
    let either = Predicate::some_of(either);
    proof_decl! { let ghost one = either; }
    let null = Predicate::literal(Truth::Unknown);
    proof_decl! { let ghost nothing = null; }
    let both = vec![either, null];
    proof_decl! { let ghost second = both@; }
    let r = Predicate::all(both);
    proof! { lemma_unknown(r, one, given, truth, nothing, first, second); }
    r
}

/// Whether an expression is a literal of a comparison.
#[verus_spec(r =>
    ensures
        r == written_literal(*of),
)]
fn is_literal(of: &Expr) -> bool {
    matches!(
        of.says,
        Says::Text(_) | Says::Number(_) | Says::Bool(_) | Says::Minus(_)
    ) && !of.has_name
}

/// The operand, the operator and the literal of a comparison with one.
#[verus_spec(r =>
    ensures
        r matches Some((of, operator, literal)) ==> (expr.says matches Says::Compare(written, left, right)
            && written_literal(*literal) && !written_literal(*of) && if *literal == *right {
            *of == *left && operator == written
        } else {
            *of == *right && *literal == *left && operator == meaning::turned(written)
        }),
        r is None ==> !(expr.says matches Says::Compare(_, left, right)
            && written_literal(*left) != written_literal(*right)),
        match r {
            Some(a) => seen_beside(*expr) == Some((*a.0, a.1, *a.2)),
            None => seen_beside(*expr) is None,
        },
)]
fn against(expr: &Expr) -> Option<(&Expr, Compare, &Expr)> {
    let Says::Compare(operator, left, right) = &expr.says else {
        return None;
    };
    match (is_literal(left), is_literal(right)) {
        (false, true) => Some((left, *operator, right)),
        (true, false) => Some((right, turned(*operator), left)),
        _ => None,
    }
}

/// The operator of the same comparison from the other side.
#[verus_spec(r =>
    ensures
        r == meaning::turned(operator),
)]
pub(super) fn turned(operator: Compare) -> Compare {
    match operator {
        Compare::Lt => Compare::Gt,
        Compare::Le => Compare::Ge,
        Compare::Gt => Compare::Lt,
        Compare::Ge => Compare::Le,
        Compare::Eq => Compare::Eq,
        Compare::Ne => Compare::Ne,
    }
}

/// Whether one of some texts is not this one.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < texts@.len() && (#[trigger] texts@[i])@ != text@,
)]
fn has_other(texts: &[String], text: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] texts@[j])@ == text@,
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        if texts[i].as_str() != text {
            return true;
        }
        i += 1;
    }
    false
}

/// A text beside a column of this type: an address is one however it is
/// written, and so is a boolean.
#[verus_spec(r =>
    ensures
        match r {
            Some(of) => seen_read_as(text@, ty) == Some(literal_of(of)),
            None => seen_read_as(text@, ty) is None,
        },
)]
#[expect(clippy::manual_map, reason = "Verus reads no closure")]
fn read_as(text: String, ty: Ty) -> Option<Written> {
    match ty {
        Ty::Ip => match address_in(text.as_str()) {
            Some(at) => Some(Written::Address(at)),
            None => None,
        },
        Ty::Bool => Some(Written::Text(truth_written(is_true(text.as_str())))),
        _ => Some(Written::Text(text)),
    }
}

/// The address that a text writes, an IPv4 one as the IPv6 one it maps to.
// unproved(library): std's reading of an address.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == address_written(text@),
)]
fn address_in(text: &str) -> Option<Ipv6Addr> {
    match text.parse::<IpAddr>().ok()? {
        IpAddr::V4(at) => Some(at.to_ipv6_mapped()),
        IpAddr::V6(at) => Some(at),
    }
}

/// Whether a text is `true`, in any case.
#[verus_spec(r =>
    ensures
        r == says_true(text@),
)]
fn is_true(text: &str) -> bool {
    lowered(text).as_str() == "true"
}

/// How two texts stand to one another.
// unproved(library): std's order of two texts.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == texts_order(a@, b@),
)]
fn in_order(a: &str, b: &str) -> Ordering {
    a.cmp(b)
}

/// How two booleans stand to one another.
#[verus_spec(r =>
    ensures
        r == truths_order(a, b),
)]
fn truths_in_order(a: bool, b: bool) -> Ordering {
    if a == b {
        Ordering::Equal
    } else if b {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

/// `true` or `false`, as a literal that others follow.
#[verus_spec(r =>
    ensures
        r@ == if of { "true"@ } else { "false"@ },
)]
fn truth_written(of: bool) -> String {
    if of {
        "true".to_owned()
    } else {
        "false".to_owned()
    }
}

/// The number a literal writes, with its signs.
#[verus_spec(r =>
    ensures
        r == seen_number(*literal),
        r matches Some(n) ==> (n.whole matches Some(w) ==> i64::MIN <= w <= u64::MAX),
    decreases literal,
)]
#[expect(clippy::manual_map, reason = "Verus reads no closure")]
fn number_of(literal: &Expr) -> Option<Number> {
    match &literal.says {
        Says::Number(written) => match number_written(written.as_str()) {
            Some(read) => Some(Number {
                real: read,
                whole: match whole_in(written.as_str()) {
                    Some(whole) => if_held(whole),
                    None => None,
                },
            }),
            None => None,
        },
        Says::Minus(of) => match number_of(of) {
            Some(of) => Some(Number {
                real: negative(of.real),
                whole: match of.whole {
                    Some(whole) => if_held(-whole),
                    None => None,
                },
            }),
            None => None,
        },
        _ => None,
    }
}

/// A whole number that a `long` or an `unsigned_long` holds: any other is a
/// `double` to the engine.
#[verus_spec(r =>
    ensures
        r == held(Some(whole as int)),
)]
fn if_held(whole: i128) -> Option<i128> {
    if i128::from(i64::MIN) <= whole && whole <= i128::from(u64::MAX) {
        Some(whole)
    } else {
        None
    }
}

/// The number a text writes.
// unproved(library): std's reading of a double.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == double_written(text@),
)]
fn number_written(text: &str) -> Option<f64> {
    text.parse().ok()
}

/// The whole number a text writes.
// unproved(library): std's reading of a whole number.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == whole_written(text@),
)]
fn whole_in(text: &str) -> Option<i128> {
    text.parse().ok()
}

/// A double with the other sign.
// unproved(library): the sign of a double.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == double_negated(of),
)]
fn negative(of: f64) -> f64 {
    -of
}

/// How two doubles stand to one another.
// unproved(library): std's order of doubles.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == doubles_order(a, b),
)]
fn doubles_in_order(a: f64, b: f64) -> Option<Ordering> {
    a.partial_cmp(&b)
}

/// How one number that the query writes stands to another: two whole ones as they
/// are, past 2^53 too, and any others as doubles.
#[verus_spec(r =>
    ensures
        r == numbers_order(a, b),
)]
#[expect(clippy::comparison_chain, reason = "the order of std has no proof")]
fn literals_order(a: Number, b: Number) -> Option<Ordering> {
    match (a.whole, b.whole) {
        (Some(a), Some(b)) => Some(if a < b {
            Ordering::Less
        } else if a == b {
            Ordering::Equal
        } else {
            Ordering::Greater
        }),
        _ => doubles_in_order(a.real, b.real),
    }
}

/// Whether a value fails a comparison with a limit, whatever the type of the
/// operand may be. Where only the mapping says it, that is an address, a time, a
/// boolean and a version as well as a text; and a number may be a `long` or a
/// `double`, which holds no whole number past 2^53. One type that lets the value
/// stand is enough: a contradiction that the engine does not find would lose rows.
/// Of a boolean only its own words are read so. The engine takes every other text for
/// `false` beside one, and `b == "x" AND b == "y"` is a contradiction here.
// unproved(library): std's reading of an address, and the order of doubles.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == seen_cannot_stand(literal_of(*value), operator, literal_of(*limit)),
)]
fn cannot_stand(value: &Written, operator: Compare, limit: &Written) -> bool {
    match (value, limit) {
        (Written::Number(a), Written::Number(b)) => {
            literals_order(*a, *b).is_some_and(|order| fails(operator, order))
                && a.real
                    .partial_cmp(&b.real)
                    .is_some_and(|order| fails(operator, order))
        }
        (Written::Address(a), Written::Address(b)) => fails(operator, a.cmp(b)),
        (Written::Text(a), Written::Text(b) | Written::Open(b))
        | (Written::Open(a), Written::Text(b)) => fails(operator, a.cmp(b)),
        (Written::Open(a), Written::Open(b)) if a == b && instant(a).is_none() => {
            fails(operator, Ordering::Equal)
        }
        (Written::Open(a), Written::Open(b)) => {
            let ordered = !matches!(operator, Compare::Eq | Compare::Ne);
            // The engine finds no contradiction between two times.
            let times = instant(a).is_some() && instant(b).is_some();
            fails(operator, a.cmp(b))
                && !times
                && !(ordered && (version_ordered(a) || version_ordered(b)))
                && fails_as(operator, address_in(a), address_in(b))
                && fails_as(operator, boolean_written(a), boolean_written(b))
        }
        _ => false,
    }
}

/// Whether two values of a type fail a comparison, or the texts are not both of it.
// unproved(library): the order of any type, which its `Ord` gives. `cannot_stand` alone
// reads it, whose answer the proof takes as it is.
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn fails_as<T: Ord>(operator: Compare, a: Option<T>, b: Option<T>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => fails(operator, a.cmp(&b)),
        _ => true,
    }
}

/// Whether a value that compares so with a limit fails the comparison.
#[verus_spec(r =>
    ensures
        r == match operator {
            Compare::Eq => order != Ordering::Equal,
            Compare::Lt => order != Ordering::Less,
            Compare::Le => order == Ordering::Greater,
            Compare::Gt => order != Ordering::Greater,
            Compare::Ge => order == Ordering::Less,
            Compare::Ne => false,
        },
)]
fn fails(operator: Compare, order: Ordering) -> bool {
    match operator {
        Compare::Eq => !matches!(order, Ordering::Equal),
        Compare::Lt => !matches!(order, Ordering::Less),
        Compare::Le => matches!(order, Ordering::Greater),
        Compare::Gt => !matches!(order, Ordering::Greater),
        Compare::Ge => matches!(order, Ordering::Less),
        Compare::Ne => false,
    }
}

/// Whether some part rules out the value that one asks its operand for.
#[verus_spec(r =>
    ensures
        r == seen_ruled_out(text@, (*asked_for.0, asked_for.1, literal_of(asked_for.2)), asked_parts(all@)),
)]
fn ruled_out(
    text: &str,
    asked_for: &(&Expr, Compare, Written),
    all: &[(&Expr, Compare, Written)],
) -> bool {
    proof_decl! {
        let ghost given = (*asked_for.0, asked_for.1, literal_of(asked_for.2));
        let ghost asked = asked_parts(all@);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            asked == asked_parts(all@),
            given == (*asked_for.0, asked_for.1, literal_of(asked_for.2)),
            forall|j: int| 0 <= j < i ==> !(seen_same(text@, given.0, (#[trigger] asked[j]).0)
                && seen_cannot_stand(given.2, asked[j].1, asked[j].2)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! { lemma_asked_at(all@, i as int); }
        if one_part(text, asked_for.0, all[i].0) && cannot_stand(&asked_for.2, all[i].1, &all[i].2)
        {
            proof! { assert(seen_same(text@, given.0, asked[i as int].0)); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether two parts of the query are the same but for where they are written.
// unproved(library): `same` reads the text of the query with `str::get`.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == seen_same(text@, *a, *b),
)]
fn one_part(text: &str, a: &Expr, b: &Expr) -> bool {
    same(text, a, b)
}

/// The predicate a term is, where it is one.
#[verus_spec(r =>
    ensures
        r is None <==> get(term.formal(), "bool"@) is None,
        r matches Some(p) ==> get(term.formal(), "bool"@) == Some(p.formal()),
)]
fn unwrapped(term: &Term) -> Option<Predicate> {
    let of = under(term.draft(), "bool")?;
    Some(Predicate::from_json(copy(of)))
}

/// The predicate of a constant, where a term is one: `true` and `false`, and
/// unknown for any other.
#[verus_spec(r =>
    ensures
        r matches Some(p) ==> forall|w: World, at: Scope, v: Value|
            #![trigger stays_truth(w, p, at, meaning::as_truth(v))]
            const_agrees(term.formal(), v) ==> stays_truth(w, p, at, meaning::as_truth(v)),
)]
fn constant_condition(term: &Term) -> Option<Predicate> {
    let (json, None) = term.as_constant()? else {
        return None;
    };
    let truth = match json.kind {
        Is::Bool(true) => Truth::True,
        Is::Bool(false) => Truth::False,
        _ => Truth::Unknown,
    };
    let r = Predicate::literal(truth);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger stays_truth(w, r, at, meaning::as_truth(v))]
            const_agrees(term.formal(), v) implies stays_truth(w, r, at, meaning::as_truth(v)) by {
            lemma_stays_literal(w, r, at, truth);
        }
    }
    Some(r)
}

/// A value as a condition: `true` and `false`, and unknown for any other, a
/// text such as `"yes"` and a list of several among them. A term that is a
/// predicate as a value is taken out of it.
#[verus_spec(r =>
    ensures
        get(of.term.formal(), "bool"@) is Some ==> get(of.term.formal(), "bool"@) == Some(
            r.formal(),
        ),
        get(of.term.formal(), "bool"@) is None ==> forall|w: World, at: Scope, v: Value|
            #![trigger stays_truth(w, r, at, meaning::as_truth(v))]
            const_agrees(of.term.formal(), v) && stays_worth(w, of.term, at, v) ==> stays_truth(
                w,
                r,
                at,
                meaning::as_truth(v),
            ),
)]
pub(super) fn as_condition(of: Val) -> Predicate {
    proof_decl! { let ghost given = of; }
    if let Some(of) = unwrapped(&of.term) {
        return of;
    }
    if let Some(of) = constant_condition(&of.term) {
        return of;
    }
    let r = Predicate::truth(of.term);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger stays_truth(w, r, at, meaning::as_truth(v))]
            const_agrees(given.term.formal(), v) && stays_worth(w, given.term, at, v) implies
            stays_truth(w, r, at, meaning::as_truth(v)) by {
            lemma_stays_truth_of(w, r, given.term, at, v);
        }
    }
    r
}
