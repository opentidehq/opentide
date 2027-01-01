//! Comparisons with `null`, of a condition, and of what reads no field.

#[cfg(verus_keep_ghost)]
use super::Bound;
#[cfg(verus_keep_ghost)]
use super::asked::{compares, followable, followed};
#[cfg(verus_keep_ghost)]
use super::chain;
#[cfg(verus_keep_ghost)]
use super::connected::{
    answers, every, lemma_every_of, lemma_is, lemma_negated, lemma_settled, lemma_three,
};
use super::known::is_unknown_side;
#[cfg(verus_keep_ghost)]
use super::renamed;
#[cfg(verus_keep_ghost)]
use super::script::{
    all_optional, columns_of, comes_to, grew, runs_of, some_sure, views, went_on, with_field,
};
#[cfg(verus_keep_ghost)]
use super::shape::{any_mapped, lemma_sure_mapped, lemma_unmapped};
#[cfg(verus_keep_ghost)]
use super::shape::{is_sure, lemma_names, listed as listed_field, named, null_before};
#[cfg(verus_keep_ghost)]
use super::truth_of;
use super::{Cond, Lower, fields_in, literal_of, reads_a_field, reads_a_sure_field};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::Asked;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    Nulled, absent, anywhere, bare, boxed_run, computed_beside, constant, double_typed,
    has_null as nulls_within, has_run, is_condition as is_truth, is_order,
    is_remainder as remainder, is_run, is_zero_written, mapped_in, minus_zero_unknown,
    moves_dividend, moves_factor, named_beside_null, names_on_the_way, nulled, nulled_run,
    of_condition, of_values, only_places, plain_numbers, planned, planned_null, scaled_beside,
    settled, sure_field, text_of_sign, twice_box, unknown_side, unknown_under_string, unordered,
    unsure_order, unsure_sum, unsure_text_order, whole,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    all_reads, are_picks, args_needed, calc_of, computed, is_value, is_whole, literal_in, minus,
    named_after, names_a_field, needed, numeric, picked, places_from, reads, run_made, run_names,
    run_needed, run_reads, run_type, run_types, some_argument_stops, some_names,
    some_operand_stops, stops, too_long, type_in, with_zero, worked, worked_each,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{self, asked, kind, read_as};
use crate::eql::value::Literal;
use crate::esql::value::Ty;
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
use crate::index::{any_of, negated};
#[cfg(verus_keep_ghost)]
use crate::indexed::{Written, some_value};
#[cfg(verus_keep_ghost)]
use crate::made::{each_says, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_not_present_tells, lemma_one_of_tells, lemma_present_tells, one_of, tells, there,
    true_when, worth,
};
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::Calc;
use opentide_eql::reading::{Expr, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;

impl Lower<'_> {
    /// The same condition where what it asks reads no field: it has no answer
    /// where one of these is null, nor where it does not hold and is asked of a
    /// list with `null` in it.
    #[verus_spec(r =>
        ensures
            followed(*old(self), *final(self)),
            one_names(of@) ==> r == cond,
            !one_names(of@) ==> forall|q: Asked, w: World, at: Scope, hold: bool|
                #![trigger old(self).fits(q, w, at), true_when(w, cond.holds, at, hold)]
                old(self).fits(q, w, at) && true_when(w, cond.holds, at, hold)
                    ==> answers(w, r, at, constant_answer(q, of@, null, hold)),
    )]
    pub(super) fn of_constants(&mut self, cond: Cond, of: &[&Expr], null: bool) -> Cond {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= of@.len(),
                *self == *old(self),
                forall|i: int| 0 <= i < n ==> !names_a_field(*#[trigger] of@[i]),
            decreases of@.len() - n,
        ))]
        while n < of.len() {
            if reads_a_field(of[n]) {
                proof! { assert(names_a_field(*of@[n as int])); }
                return cond;
            }
            n += 1;
        }
        // None of them reads one, so none is asked of an event.
        self.start(false);
        let mut has = Vec::new();
        // The one that each of `has` is of.
        proof_decl! {
            let ghost mut has_of = Seq::<int>::empty();
            let ghost start = *self;
        }
        proof! { lemma_none_gathered(*old(self), of@); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= of@.len(),
                !one_names(of@),
                followed(*old(self), start),
                followed(start, *self),
                self.reads.script is None,
                gathered(*old(self), has@, of@, has_of, n as int),
            decreases of@.len() - n,
        ))]
        while n < of.len() {
            let node = of[n];
            proof_decl! { let ghost (had, had_of, mid) = (has@, has_of, *self); }
            match literal_of(node) {
                Some(Literal::Null) => {
                    let r = Cond::none();
                    proof! { lemma_null_among(*old(self), r, cond, of@, n as int, null); }
                    return r;
                }
                Some(_) => {
                    proof! { lemma_gathered_literal(*old(self), has@, of@, has_of, n as int); }
                }
                None => {
                    proof! { assert(!names_a_field(*of@[n as int])); }
                    let value = self.value(node).term;
                    proof_decl! { let ghost term = value; }
                    let there_is = Predicate::present(value);
                    proof_decl! { let ghost present = there_is; }
                    let settled = Predicate::settle(there_is);
                    proof! {
                        assert forall|q: Asked, w: World, at: Scope|
                            #[trigger] old(self).fits(q, w, at)
                                implies true_when(w, settled, at, there(constant(q, *node))) by {
                            assert(mid.fits(q, w, at));
                            lemma_folded(q, *node);
                            let v = worked(q, *node, Seq::empty());
                            assert(worth(w, term, at, v));
                            lemma_present_there(w, present, term, at, v);
                            lemma_settled(w, settled, present, at, there(v));
                        }
                    }
                    has.push(settled);
                    proof! {
                        has_of = has_of.push(n as int);
                        lemma_gathered_computed(*old(self), had, settled, of@, had_of, n as int);
                    }
                }
            }
            n += 1;
        }
        // A box may hold of what has no value.
        let safe = has.is_empty();
        proof_decl! { let ghost (values, was) = (has@, cond.holds); }
        let holds = Predicate::settle(cond.holds);
        proof_decl! { let ghost settled = holds; }
        if null {
            has.push(holds.again());
        }
        proof_decl! { let ghost all = has@; }
        proof! { assert(null ==> all.drop_last() =~= values); }
        let r = Cond {
            holds,
            has: if has.is_empty() {
                None
            } else {
                Some(Predicate::all(has))
            },
            safe,
        };
        proof! {
            lemma_constants_answer(*old(self), r, was, settled, values, all, of@, has_of, null);
        }
        r
    }

    /// `x == null` asks whether `x` has no value and `x != null` whether it has one.
    #[verus_spec(r =>
        requires
            null_before(*null),
            !names_a_field(*null),
            !is_truth(*of),
            followable(*old(self), *of, sign, *null),
            !unordered(*of, sign),
        ensures
            followed(*old(self), *final(self)),
            compares(*old(self), r, *of, sign, *null),
    )]
    pub(super) fn with_null(&mut self, of: &Expr, sign: Sign, null: &Expr) -> Cond {
        if !matches!(sign, Sign::Eq | Sign::Ne) {
            return self.before_null(of, sign, null);
        }
        // A script stops where a long run comes to null on the way. And a constant that is
        // not known here may be a value for Elasticsearch.
        if has_named_run(of) || is_unknown_side(of) {
            let r = self.not_followed(of, null, sign);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                    #![trigger answers(w, r, at, of_values(q, whole, old(self).asking, *of, sign, *null))]
                    old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                        implies answers(w, r, at, of_values(q, whole, old(self).asking, *of, sign, *null)) by {
                    lemma_named_beside(q, *of, sign, *null);
                }
            }
            return r;
        }
        let r = self.lacks(of, matches!(sign, Sign::Ne));
        proof! {
            assert(sign is Eq || sign is Ne);
            lemma_null_answers(*old(self), r, *of, sign, *null);
        }
        r
    }

    /// Whether it has no value, or with `negate` whether it has one.
    #[verus_spec(r =>
        requires
            !names_on_the_way(*of),
        ensures
            followed(*old(self), *final(self)),
            r.has is None,
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at)
                    ==> true_when(w, r.holds, at, absent(q, *of) == !negate),
    )]
    pub(super) fn lacks(&mut self, of: &Expr, negate: bool) -> Cond {
        let field = match self.asked_field(of, Ty::Text) {
            Some(field) if matches!(field.says, Says::Field { .. }) => Some(field),
            _ => None,
        };
        if let Some(field) = field {
            let is = self.there_is(field, negate);
            proof! {
                assert forall|q: Asked, w: World, at: Scope|
                    #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies true_when(w, is, at, absent(q, *of) == !negate) by {
                    let v = meaning::value_of(q, field_name(*field));
                    assert(true_when(w, is, at, there(v) == negate));
                    lemma_absent_field(q, *of, *field);
                    assert(true_when(w, is, at, absent(q, *of) == !negate));
                }
            }
            return Cond::sure(is);
        }
        let either = self.computed_null(of);
        proof_decl! { let ghost none = either; }
        let is = if negate { negated(either) } else { either };
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies true_when(w, is, at, absent(q, *of) == !negate) by {
                assert(true_when(w, none, at, gives_none(q, *of)));
                lemma_absent_scripted(q, *of);
                if negate {
                    lemma_negated(w, is, none, at, gives_none(q, *of));
                }
                assert(true_when(w, is, at, absent(q, *of) == !negate));
            }
        }
        Cond::sure(is)
    }

    /// Whether a field has a value, asked of the index, or has none.
    #[verus_spec(r =>
        requires
            field.says is Field,
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> true_when(
                    w,
                    r,
                    at,
                    there(meaning::value_of(q, field_name(*field))) == has,
                ),
    )]
    fn there_is(&mut self, field: &Expr, has: bool) -> Predicate {
        self.start(false);
        proof_decl! { let ghost start = *self; }
        let value = self.value(field).term;
        proof_decl! { let ghost term = value; }
        let there_is = Predicate::present(value);
        proof_decl! { let ghost present = there_is; }
        let r = if has {
            there_is
        } else {
            Predicate::not(there_is)
        };
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies true_when(
                    w,
                    r,
                    at,
                    there(meaning::value_of(q, field_name(*field))) == has,
                ) by {
                assert(start.fits(q, w, at));
                let v = meaning::value_of(q, field_name(*field));
                assert(worth(w, term, at, v));
                if has {
                    lemma_present_there(w, r, term, at, v);
                } else {
                    lemma_not_there(w, r, present, term, at, v);
                }
            }
        }
        r
    }

    /// Whether what a script computes of it has no value: a script gives none
    /// for a missing field that is no place, and where it computes none.
    #[verus_spec(r =>
        requires
            !names_on_the_way(*of),
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> true_when(w, r, at, gives_none(q, *of)),
    )]
    fn computed_null(&mut self, of: &Expr) -> Predicate {
        let mut none = self.lacking(of);
        proof_decl! { let ghost lacks = none@; }
        self.start(true);
        proof_decl! { let ghost start = *self; }
        let value = self.value(of).term;
        proof_decl! {
            let ghost read = *self;
            let ghost term = value;
        }
        let there_is = Predicate::present(value);
        proof_decl! { let ghost present = there_is; }
        let computed = Predicate::not(there_is);
        proof_decl! { let ghost last = computed; }
        let script = self.answered(computed, false).holds;
        proof_decl! { let ghost ran = script; }
        none.push(script);
        let r = any_of(none);
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies true_when(w, r, at, gives_none(q, *of)) by {
                assert(start.fits(q, w, at));
                lemma_script_null(start, read, *of, term, present, last, ran, q, w, at);
                lemma_absent_computed(q, *of);
                let lacked = lacks_one(q, needed(*of));
                let hold = choose|hold: Seq<bool>| #[trigger] each_holds(w, lacks, at, hold, lacked);
                lemma_each_holds(w, lacks, at, lacked);
                lemma_one_more(w, r, lacks, ran, at, hold, lacked, null_computed(q, *of));
            }
        }
        r
    }

    /// Whether each field it reads as no place has no value.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> exists|hold: Seq<bool>| #[trigger]
                    each_holds(w, r@, at, hold, lacks_one(q, needed(*of))),
    )]
    fn lacking(&self, of: &Expr) -> Vec<Predicate> {
        let fields = fields_in(of);
        let mut none: Vec<Predicate> = Vec::new();
        // The field that each of `none` is of.
        proof_decl! { let ghost mut from = Seq::<int>::empty(); }
        proof! { lemma_none_lacked(*self, *of, fields@); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= fields@.len(),
                lacked(*self, *of, fields@, none@, from, n as int),
            decreases fields@.len() - n,
        ))]
        while n < fields.len() {
            let name = fields[n].0.as_str();
            let as_value = read_as_value(of, name);
            proof! {
                if !as_value {
                    lemma_place_lacked(*self, *of, fields@, none@, from, n as int);
                }
            }
            if as_value {
                proof_decl! { let ghost had = none@; }
                let column = self.column(name);
                proof_decl! { let ghost term = column; }
                let has = Predicate::present(column);
                proof_decl! { let ghost present = has; }
                let lacks = Predicate::not(has);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope|
                        #[trigger] self.fits(q, w, at) implies true_when(w, lacks, at, !there(meaning::value_of(q, name@))) by {
                        let v = meaning::value_of(q, name@);
                        assert(worth(w, term, at, v));
                        lemma_not_there(w, lacks, present, term, at, v);
                    }
                }
                none.push(lacks);
                proof! {
                    lemma_one_lacked(*self, *of, fields@, had, lacks, from, n as int);
                    from = from.push(n as int);
                }
            }
            n += 1;
        }
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies exists|hold: Seq<bool>| #[trigger]
                each_holds(w, none@, at, hold, lacks_one(q, needed(*of))) by {
                lemma_all_lacked(*self, *of, fields@, none@, from, q, w, at);
            }
        }
        none
    }

    /// The field that the index is asked about, where an expression is one: also
    /// `+f`, and `string(f)` of a field of one type.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> match r {
                    Some(field) => sought(q, *node, texts) == Some(*field),
                    None => sought(q, *node, texts) is None,
                },
        decreases node,
    )]
    pub(super) fn asked_field<'e>(&self, node: &'e Expr, texts: Ty) -> Option<&'e Expr> {
        match &node.says {
            Says::Field { .. } | Says::Unnamed(_) => Some(node),
            Says::Signed { minus: false, of } => self.asked_field(of, texts),
            Says::Call { name, args, .. } if name.as_str() == "string" && args.len() == 1 => {
                let field = self.asked_field(&args[0], texts)?;
                let Says::Field { name, .. } = &field.says else {
                    return None;
                };
                let ty = self.ty(self.stands_for(name));
                match (ty, texts) {
                    (Ty::Text, Ty::Text) | (Ty::Unknown, Ty::Unknown) => Some(field),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

/// Whether it has a run of arithmetic that a script names on its way.
#[verus_spec(r =>
    ensures
        r == names_on_the_way(*node),
    decreases node,
)]
pub(super) fn has_named_run(node: &Expr) -> bool {
    if matches!(&node.says, Says::Math(_, ops) if ops.len() > 8 && ops.len() < 32) {
        return true;
    }
    let parts = node.parts();
    proof! { lemma_parts_smaller(*node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            !(node.says matches Says::Math(_, ops) && 8 < ops@.len() < 32),
            parts@.len() == parts_of(*node).len(),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
            forall|i: int| 0 <= i < n ==> !names_on_the_way(#[trigger] parts_of(*node)[i]),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
        if has_named_run(parts[n]) {
            proof! { assert(names_on_the_way(parts_of(*node)[n as int])); }
            return true;
        }
        n += 1;
    }
    false
}

/// Whether it is a field, also under a sign or `string()`.
#[verus_spec(r =>
    ensures
        r == meaning::conditions::copies_a_field(*node),
    decreases node,
)]
pub(super) fn is_copied(node: &Expr) -> bool {
    match &node.says {
        Says::Field { .. } => true,
        Says::Signed { of, .. } => is_copied(of),
        Says::Call { name, args, .. } if name.as_str() == "string" && args.len() == 1 => {
            is_copied(&args[0])
        }
        _ => false,
    }
}

/// Whether every field it reads is an optional place: a script computes it of an event
/// that has none of them too.
#[verus_spec(r => ensures r == only_places(*node))]
pub(super) fn reads_places_only(node: &Expr) -> bool {
    proof! { assert(is_sure() =~= sure_field()); }
    if !reads_a_field(node) || reads_a_sure_field(node) {
        return false;
    }
    let fields = fields_in(node);
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= fields@.len(),
            forall|i: int| 0 <= i < n ==> !needed(*node).contains((#[trigger] fields@[i]).0@),
        decreases fields@.len() - n,
    ))]
    while n < fields.len() {
        if read_as_value(node, fields[n].0.as_str()) {
            return false;
        }
        n += 1;
    }
    proof! {
        assert forall|name: Text| !#[trigger] needed(*node).contains(name) by {
            if needed(*node).contains(name) {
                lemma_needed_named(*node, name);
                assert(listed_field(fields@, name));
            }
        }
    }
    true
}

/// Whether a script reads a field of this name as more than a place: as one, it
/// runs also without a value.
#[verus_spec(r =>
    ensures
        r == needed(*node).contains(name@),
    decreases node,
)]
fn read_as_value(node: &Expr, name: &str) -> bool {
    proof! { lemma_parts_smaller(*node); }
    match &node.says {
        Says::Field { name: field, .. } => {
            let r = field.as_str() == name;
            proof! { lemma_single(field@, name@); }
            r
        }
        Says::Signed { of, .. } => {
            proof! { assert(parts_of(*node)[0] == **of); }
            read_as_value(of, name)
        }
        Says::Math(first, rest) if rest.len() < 32 => {
            proof! { assert(parts_of(*node)[0] == **first); }
            let mut found = read_as_value(first, name);
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= rest@.len(),
                    node.says == Says::Math(*first, *rest),
                    found == (needed(**first).contains(name@) || run_needed(rest@.take(n as int)).contains(name@)),
                decreases rest@.len() - n,
            ))]
            while n < rest.len() {
                proof! {
                    lemma_parts_smaller(*node);
                    assert(parts_of(*node)[n + 1] == rest@[n as int].1);
                    lemma_run_needed_step(rest@, n as int, name@);
                }
                let next = read_as_value(&rest[n].1, name);
                found = found || next;
                n += 1;
            }
            proof! {
                assert(rest@.take(rest@.len() as int) =~= rest@);
                lemma_concat(needed(**first), run_needed(rest@), name@);
            }
            found
        }
        Says::Call {
            name: call, args, ..
        } => {
            // Past these come the places.
            let from = if call.as_str() == "substring" {
                1
            } else if call.as_str() == "indexOf" {
                2
            } else {
                args.len()
            };
            let mut found = false;
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= args@.len(),
                    node.says matches Says::Call { name: c, args: a, .. } && c == *call && a == *args,
                    from as nat == places_from(call@, args@.len()),
                    found == args_needed(args@.take(n as int), from as nat).contains(name@),
                decreases args@.len() - n,
            ))]
            while n < args.len() {
                proof! {
                    lemma_parts_smaller(*node);
                    assert(parts_of(*node)[n as int] == args@[n as int]);
                    lemma_args_needed_step(args@, n as int, from as nat, name@);
                }
                if n < from {
                    let next = read_as_value(&args[n], name);
                    found = found || next;
                }
                n += 1;
            }
            proof! { assert(args@.take(args@.len() as int) =~= args@); }
            found
        }
        _ => false,
    }
}

verus! {

/// `!=` or `==`.
pub(super) open spec fn sign_of(negate: bool) -> Sign {
    if negate {
        Sign::Ne
    } else {
        Sign::Eq
    }
}

/// The name of a field.
pub(super) open spec fn field_name(of: Expr) -> Text {
    match of.says {
        Says::Field { name, .. } => name@,
        _ => Seq::empty(),
    }
}

/// Whether one of some expressions names a field.
pub(super) open spec fn one_names(of: Seq<&Expr>) -> bool {
    exists|i: int| 0 <= i < of.len() && names_a_field(*#[trigger] of[i])
}

/// Whether the constant at a place of these has no value.
pub(super) open spec fn lacking(q: Asked, of: Seq<&Expr>, i: int) -> bool {
    !there(constant(q, *of[i]))
}

/// Whether one of some constants has none.
pub(super) open spec fn some_lack(q: Asked, of: Seq<&Expr>) -> bool {
    exists|i: int| 0 <= i < of.len() && #[trigger] lacking(q, of, i)
}

/// What a condition of constants answers that holds `hold`: nothing where one of
/// them has no value, and, asked of a list with `null` in it, where it does not
/// hold.
pub(super) open spec fn constant_answer(q: Asked, of: Seq<&Expr>, null: bool, hold: bool) -> Option<
    bool,
> {
    if some_lack(q, of) || null && !hold {
        None
    } else {
        Some(hold)
    }
}

/// What `of_constants` has gathered of the first `n`: for each that is no
/// literal, whether it has a value.
#[verifier::opaque]
pub(super) open(super) spec fn gathered(
    old: Lower,
    has: Seq<Predicate>,
    of: Seq<&Expr>,
    has_of: Seq<int>,
    n: int,
) -> bool {
    &&& has_of.len() == has.len()
    &&& forall|j: int| 0 <= j < has.len() ==> 0 <= #[trigger] has_of[j] < n
    &&& forall|j: int, q: Asked, w: World, at: Scope|
        #![trigger old.fits(q, w, at), has[j]]
        0 <= j < has.len() && old.fits(q, w, at) ==> true_when(
            w,
            has[j],
            at,
            there(constant(q, *of[has_of[j]])),
        )
    &&& forall|i: int| 0 <= i < n ==> literal_stands(*#[trigger] of[i]) || has_of.contains(i)
}

proof fn lemma_none_gathered(old: Lower, of: Seq<&Expr>)
    ensures
        gathered(old, Seq::empty(), of, Seq::empty(), 0),
{
    reveal(gathered);
}

proof fn lemma_gathered_literal(
    old: Lower,
    has: Seq<Predicate>,
    of: Seq<&Expr>,
    has_of: Seq<int>,
    n: int,
)
    requires
        gathered(old, has, of, has_of, n),
        literal_stands(*of[n]),
    ensures
        gathered(old, has, of, has_of, n + 1),
{
    reveal(gathered);
}

proof fn lemma_gathered_computed(
    old: Lower,
    had: Seq<Predicate>,
    one: Predicate,
    of: Seq<&Expr>,
    had_of: Seq<int>,
    n: int,
)
    requires
        gathered(old, had, of, had_of, n),
        0 <= n,
        forall|q: Asked, w: World, at: Scope| #[trigger]
            old.fits(q, w, at) ==> true_when(w, one, at, there(constant(q, *of[n]))),
    ensures
        gathered(old, had.push(one), of, had_of.push(n), n + 1),
{
    reveal(gathered);
    let has = had.push(one);
    let has_of = had_of.push(n);
    assert forall|j: int, q: Asked, w: World, at: Scope|
        #![trigger old.fits(q, w, at), has[j]]
        0 <= j < has.len() && old.fits(q, w, at) implies true_when(
        w,
        has[j],
        at,
        there(constant(q, *of[has_of[j]])),
    ) by {
        if j < had.len() {
            assert(has[j] == had[j]);
            assert(has_of[j] == had_of[j]);
        }
    }
    assert forall|i: int| 0 <= i < n + 1 implies literal_stands(*#[trigger] of[i])
        || has_of.contains(i) by {
        if i < n {
            if had_of.contains(i) {
                let j = had_of.index_of(i);
                assert(has_of[j] == i);
            }
        } else {
            assert(has_of[had_of.len() as int] == i);
        }
    }
}

/// `null` among the constants leaves no answer.
proof fn lemma_null_among(old: Lower, r: Cond, cond: Cond, of: Seq<&Expr>, n: int, null: bool)
    requires
        0 <= n < of.len(),
        literal_in(*of[n]) == Some(Written::Null),
        forall|w: World, at: Scope| #[trigger] answers(w, r, at, None),
    ensures
        forall|q: Asked, w: World, at: Scope, hold: bool|
            #![trigger old.fits(q, w, at), true_when(w, cond.holds, at, hold)]
            old.fits(q, w, at) && true_when(w, cond.holds, at, hold) ==> answers(
                w,
                r,
                at,
                constant_answer(q, of, null, hold),
            ),
{
    assert forall|q: Asked, w: World, at: Scope, hold: bool|
        #![trigger old.fits(q, w, at), true_when(w, cond.holds, at, hold)]
        old.fits(q, w, at) && true_when(w, cond.holds, at, hold) implies answers(
        w,
        r,
        at,
        constant_answer(q, of, null, hold),
    ) by {
        assert(constant(q, *of[n]) == Value::Missing);
        assert(lacking(q, of, n));
    }
}

/// Every one gathered has a value where no constant lacks one.
proof fn lemma_every_gathered(
    q: Asked,
    old: Lower,
    has: Seq<Predicate>,
    of: Seq<&Expr>,
    has_of: Seq<int>,
    each: Seq<bool>,
)
    requires
        gathered(old, has, of, has_of, of.len() as int),
        each.len() == has.len(),
        forall|j: int|
            0 <= j < each.len() ==> #[trigger] each[j] == there(constant(q, *of[has_of[j]])),
    ensures
        every(each) == !some_lack(q, of),
{
    reveal(gathered);
    lemma_literals(q, of);
    if every(each) {
        assert forall|i: int| 0 <= i < of.len() implies !#[trigger] lacking(q, of, i) by {
            if !literal_stands(*of[i]) {
                let j = has_of.index_of(i);
                assert(each[j]);
            }
        }
    }
    if !some_lack(q, of) {
        assert forall|j: int| 0 <= j < each.len() implies #[trigger] each[j] by {
            assert(!lacking(q, of, has_of[j]));
        }
    }
}

proof fn lemma_constants_answer(
    old: Lower,
    r: Cond,
    was: Predicate,
    settled: Predicate,
    values: Seq<Predicate>,
    all: Seq<Predicate>,
    of: Seq<&Expr>,
    has_of: Seq<int>,
    null: bool,
)
    requires
        gathered(old, values, of, has_of, of.len() as int),
        forall|p: means::Predicate| #[trigger]
            says(settled.formal(), p) ==> (p matches means::Predicate::Settle(x) && says(
                was.formal(),
                *x,
            )),
        r.holds == settled,
        r.safe == (values.len() == 0),
        null ==> all.len() == values.len() + 1 && all.drop_last() == values && all.last().formal()
            == settled.formal(),
        !null ==> all == values,
        r.has is Some <==> all.len() > 0,
        r.has matches Some(has) ==> forall|p: means::Predicate| #[trigger]
            says(has.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(all, ps)),
    ensures
        forall|q: Asked, w: World, at: Scope, hold: bool|
            #![trigger old.fits(q, w, at), true_when(w, was, at, hold)]
            old.fits(q, w, at) && true_when(w, was, at, hold) ==> answers(
                w,
                r,
                at,
                constant_answer(q, of, null, hold),
            ),
{
    assert forall|q: Asked, w: World, at: Scope, hold: bool|
        #![trigger old.fits(q, w, at), true_when(w, was, at, hold)]
        old.fits(q, w, at) && true_when(w, was, at, hold) implies answers(
        w,
        r,
        at,
        constant_answer(q, of, null, hold),
    ) by {
        lemma_settled(w, settled, was, at, hold);
        lemma_constants_have(q, w, at, old, r, settled, values, all, of, has_of, null, hold);
    }
}

/// The same for one event: where each of them has a value, and what is beside `null` holds.
proof fn lemma_constants_have(
    q: Asked,
    w: World,
    at: Scope,
    old: Lower,
    r: Cond,
    settled: Predicate,
    values: Seq<Predicate>,
    all: Seq<Predicate>,
    of: Seq<&Expr>,
    has_of: Seq<int>,
    null: bool,
    hold: bool,
)
    requires
        old.fits(q, w, at),
        gathered(old, values, of, has_of, of.len() as int),
        true_when(w, settled, at, hold),
        r.holds == settled,
        r.safe == (values.len() == 0),
        null ==> all.len() == values.len() + 1 && all.drop_last() == values && all.last().formal()
            == settled.formal(),
        !null ==> all == values,
        r.has is Some <==> all.len() > 0,
        r.has matches Some(has) ==> forall|p: means::Predicate| #[trigger]
            says(has.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(all, ps)),
    ensures
        answers(w, r, at, constant_answer(q, of, null, hold)),
{
    // What a constant comes to says nothing here.
    hide(constant);
    let each = Seq::new(values.len(), |j: int| there(constant(q, *of[has_of[j]])));
    lemma_every_gathered(q, old, values, of, has_of, each);
    lemma_each_gathered(q, w, at, old, values, of, has_of, each);
    let hold_of = if null {
        each.push(hold)
    } else {
        each
    };
    lemma_every_last(each, hold);
    lemma_all_hold(w, at, settled, values, all, each, null, hold);
    if let Some(has) = r.has {
        lemma_every_of(w, has, all, at, hold_of);
    }
    lemma_has_answer(w, r, at, every(hold_of), hold);
}

/// Each of them has a value just where the module asks it, and so holds what is beside `null`.
proof fn lemma_all_hold(
    w: World,
    at: Scope,
    settled: Predicate,
    values: Seq<Predicate>,
    all: Seq<Predicate>,
    each: Seq<bool>,
    null: bool,
    hold: bool,
)
    requires
        true_when(w, settled, at, hold),
        each.len() == values.len(),
        forall|j: int| 0 <= j < values.len() ==> true_when(w, #[trigger] values[j], at, each[j]),
        null ==> all.len() == values.len() + 1 && all.drop_last() == values && all.last().formal()
            == settled.formal(),
        !null ==> all == values,
    ensures
        forall|j: int|
            0 <= j < all.len() ==> true_when(
                w,
                #[trigger] all[j],
                at,
                if null {
                    each.push(hold)
                } else {
                    each
                }[j],
            ),
{
    let hold_of = if null {
        each.push(hold)
    } else {
        each
    };
    assert forall|j: int| 0 <= j < all.len() implies true_when(
        w,
        #[trigger] all[j],
        at,
        hold_of[j],
    ) by {
        if j < values.len() {
            assert(null ==> all[j] == all.drop_last()[j]);
            assert(all[j] == values[j]);
        } else {
            assert(all[j] == all.last());
        }
    }
}

/// A condition that says when it has an answer has that answer.
proof fn lemma_has_answer(w: World, r: Cond, at: Scope, given: bool, hold: bool)
    requires
        true_when(w, r.holds, at, hold),
        r.has is None ==> given,
        r.has matches Some(p) ==> true_when(w, p, at, given),
        r.safe && !given ==> !hold,
    ensures
        answers(
            w,
            r,
            at,
            if given {
                Some(hold)
            } else {
                None
            },
        ),
{
}

/// Each of the values gathered is there just where the module asks it.
proof fn lemma_each_gathered(
    q: Asked,
    w: World,
    at: Scope,
    old: Lower,
    values: Seq<Predicate>,
    of: Seq<&Expr>,
    has_of: Seq<int>,
    each: Seq<bool>,
)
    requires
        old.fits(q, w, at),
        gathered(old, values, of, has_of, of.len() as int),
        each == Seq::new(values.len(), |j: int| there(constant(q, *of[has_of[j]]))),
    ensures
        forall|j: int| 0 <= j < values.len() ==> true_when(w, #[trigger] values[j], at, each[j]),
{
    reveal(gathered);
}

/// One more of them.
proof fn lemma_every_last(each: Seq<bool>, hold: bool)
    ensures
        every(each.push(hold)) == (every(each) && hold),
{
    lemma_three(each, Seq::empty(), hold);
    assert(each.push(hold) =~= each + Seq::empty() + seq![hold]);
}

/// Whether one of some fields has no value.
#[verifier::opaque]
pub(super) open(super) spec fn lacks_one(q: Asked, names: Seq<Text>) -> bool {
    exists|n: Text| #[trigger] names.contains(n) && !there(meaning::value_of(q, n))
}

proof fn lemma_single(one: Text, name: Text)
    ensures
        seq![one].contains(name) == (one == name),
{
    assert(seq![one][0] == one);
}

proof fn lemma_concat(a: Seq<Text>, b: Seq<Text>, n: Text)
    ensures
        (a + b).contains(n) == (a.contains(n) || b.contains(n)),
{
    if a.contains(n) {
        let i = a.index_of(n);
        assert((a + b)[i] == n);
    }
    if b.contains(n) {
        let i = b.index_of(n);
        assert((a + b)[a.len() + i] == n);
    }
    if (a + b).contains(n) {
        let i = (a + b).index_of(n);
        if i < a.len() {
            assert(a[i] == n);
        } else {
            assert(b[i - a.len()] == n);
        }
    }
}

proof fn lemma_lacks_none(q: Asked)
    ensures
        !lacks_one(q, Seq::empty()),
{
    reveal(lacks_one);
}

proof fn lemma_lacks_single(q: Asked, name: Text)
    ensures
        lacks_one(q, seq![name]) == !there(meaning::value_of(q, name)),
{
    reveal(lacks_one);
    lemma_single(name, name);
    if lacks_one(q, seq![name]) {
        let n = choose|n: Text| #[trigger]
            seq![name].contains(n) && !there(meaning::value_of(q, n));
        lemma_single(name, n);
    }
}

proof fn lemma_lacks_concat(q: Asked, a: Seq<Text>, b: Seq<Text>)
    ensures
        lacks_one(q, a + b) == (lacks_one(q, a) || lacks_one(q, b)),
{
    reveal(lacks_one);
    if lacks_one(q, a) {
        let n = choose|n: Text| #[trigger] a.contains(n) && !there(meaning::value_of(q, n));
        lemma_concat(a, b, n);
        assert((a + b).contains(n));
    }
    if lacks_one(q, b) {
        let n = choose|n: Text| #[trigger] b.contains(n) && !there(meaning::value_of(q, n));
        lemma_concat(a, b, n);
        assert((a + b).contains(n));
    }
    if lacks_one(q, a + b) {
        let n = choose|n: Text| #[trigger] (a + b).contains(n) && !there(meaning::value_of(q, n));
        lemma_concat(a, b, n);
        assert(a.contains(n) || b.contains(n));
    }
}

/// What a side needs, one of its parts does.
pub(super) proof fn lemma_needed_part(of: Expr, name: Text)
    requires
        needed(of).contains(name),
        !(of.says is Field),
    ensures
        exists|j: int|
            0 <= j < parts_of(of).len() && #[trigger] needed(parts_of(of)[j]).contains(name),
{
    match of.says {
        Says::Signed { of: x, .. } => {
            assert(parts_of(of)[0] == *x);
            assert(needed(parts_of(of)[0]).contains(name));
        },
        Says::Math(first, rest) => {
            lemma_concat(needed(*first), crate::eql::meaning::values::run_needed(rest@), name);
            if needed(*first).contains(name) {
                assert(parts_of(of)[0] == *first);
                assert(needed(parts_of(of)[0]).contains(name));
            } else {
                let i = lemma_run_needed_at(rest@, name);
                assert(parts_of(of)[i + 1] == rest@[i].1);
                assert(needed(parts_of(of)[i + 1]).contains(name));
            }
        },
        Says::Call { name: called, args, .. } => {
            let i = lemma_args_needed_at(
                args@,
                crate::eql::meaning::values::places_from(called@, args@.len()),
                name,
            );
            assert(parts_of(of)[i] == args@[i]);
            assert(needed(parts_of(of)[i]).contains(name));
        },
        _ => {},
    }
}

proof fn lemma_run_needed_at(of: Seq<(Calc, Expr)>, name: Text) -> (i: int)
    requires
        crate::eql::meaning::values::run_needed(of).contains(name),
    ensures
        0 <= i < of.len(),
        needed(of[i].1).contains(name),
    decreases of.len(),
{
    if needed(of.last().1).contains(name) {
        of.len() - 1
    } else {
        lemma_run_needed_at(of.drop_last(), name)
    }
}

proof fn lemma_args_needed_at(of: Seq<Expr>, from: nat, name: Text) -> (i: int)
    requires
        crate::eql::meaning::values::args_needed(of, from).contains(name),
    ensures
        0 <= i < of.len(),
        needed(of[i]).contains(name),
    decreases of.len(),
{
    if of.len() - 1 < from && needed(of.last()).contains(name) {
        of.len() - 1
    } else {
        lemma_args_needed_at(of.drop_last(), from, name)
    }
}

proof fn lemma_run_needed_step(of: Seq<(Calc, Expr)>, n: int, name: Text)
    requires
        0 <= n < of.len(),
    ensures
        run_needed(of.take(n + 1)).contains(name) == (run_needed(of.take(n)).contains(name)
            || needed(of[n].1).contains(name)),
{
    assert(of.take(n + 1).drop_last() =~= of.take(n));
    lemma_concat(run_needed(of.take(n)), needed(of[n].1), name);
}

proof fn lemma_args_needed_step(of: Seq<Expr>, n: int, from: nat, name: Text)
    requires
        0 <= n < of.len(),
    ensures
        args_needed(of.take(n + 1), from).contains(name) == (args_needed(of.take(n), from).contains(
            name,
        ) || n < from && needed(of[n]).contains(name)),
{
    assert(of.take(n + 1).drop_last() =~= of.take(n));
    let last = if n >= from {
        Seq::<Text>::empty()
    } else {
        needed(of[n])
    };
    lemma_concat(args_needed(of.take(n), from), last, name);
}

/// What it needs is a field of it.
pub(super) proof fn lemma_needed_named(of: Expr, name: Text)
    requires
        needed(of).contains(name),
    ensures
        anywhere(of, named(name)),
    decreases of, 1nat,
{
    lemma_parts_smaller(of);
    match of.says {
        Says::Field { name: field, .. } => {
            lemma_single(field@, name);
        },
        Says::Signed { of: x, .. } => {
            assert(parts_of(of)[0] == *x);
            lemma_needed_named(*x, name);
        },
        Says::Math(first, rest) => {
            lemma_concat(needed(*first), run_needed(rest@), name);
            if needed(*first).contains(name) {
                assert(parts_of(of)[0] == *first);
                lemma_needed_named(*first, name);
            } else {
                let i = lemma_run_has(rest@, name);
                assert(parts_of(of)[i + 1] == rest@[i].1);
                assert(is_smaller_than(parts_of(of)[i + 1], of));
                lemma_needed_named(rest@[i].1, name);
            }
        },
        Says::Call { name: call, args, .. } => {
            let i = lemma_args_has(args@, places_from(call@, args@.len()), name);
            assert(parts_of(of)[i] == args@[i]);
            assert(is_smaller_than(parts_of(of)[i], of));
            lemma_needed_named(args@[i], name);
        },
        _ => {},
    }
}

proof fn lemma_run_has(of: Seq<(Calc, Expr)>, name: Text) -> (i: int)
    requires
        run_needed(of).contains(name),
    ensures
        0 <= i < of.len(),
        needed(of[i].1).contains(name),
    decreases of.len(),
{
    lemma_concat(run_needed(of.drop_last()), needed(of.last().1), name);
    if needed(of.last().1).contains(name) {
        of.len() - 1
    } else {
        lemma_run_has(of.drop_last(), name)
    }
}

proof fn lemma_args_has(of: Seq<Expr>, from: nat, name: Text) -> (i: int)
    requires
        args_needed(of, from).contains(name),
    ensures
        0 <= i < of.len(),
        needed(of[i]).contains(name),
    decreases of.len(),
{
    let last = if of.len() - 1 >= from {
        Seq::<Text>::empty()
    } else {
        needed(of.last())
    };
    lemma_concat(args_needed(of.drop_last(), from), last, name);
    if last.contains(name) {
        of.len() - 1
    } else {
        lemma_args_has(of.drop_last(), from, name)
    }
}

// What a script computes of nothing --------------------------------------------
/// Without a long run on the way, a script stops exactly where a field it needs
/// has no value.
proof fn lemma_stops(q: Asked, of: Expr, picks: Seq<Value>, place: bool)
    requires
        !names_on_the_way(of),
    ensures
        stops(q, of, picks, place) == (!place && literal_in(of) is None && lacks_one(
            q,
            needed(of),
        )),
    decreases of, 1nat, 0nat,
{
    hide(worked);
    lemma_parts_smaller(of);
    lemma_literal_needs(q, of);
    if literal_in(of) is Some {
        return;
    }
    match of.says {
        Says::Field { name, .. } => {
            assert(needed(of)[0] == name@);
            assert(needed(of) =~= seq![name@]);
            lemma_lacks_single(q, name@);
        },
        Says::Signed { of: x, .. } => {
            assert(parts_of(of)[0] == *x);
            lemma_stops(q, *x, picks, place);
            lemma_literal_needs(q, *x);
            assert(needed(of) == needed(*x));
        },
        Says::Math(first, rest) => {
            lemma_math_stops(q, of, picks, place);
        },
        Says::Call { name, args, .. } => {
            assert forall|i: int| 0 <= i < args@.len() implies !names_on_the_way(
                #[trigger] args@[i],
            ) by {
                assert(parts_of(of)[i] == args@[i]);
            }
            lemma_args_stop(q, of, args@, picks, place, places_from(name@, args@.len()));
            assert(needed(of) == args_needed(args@, places_from(name@, args@.len())));
        },
        _ => {
            assert(needed(of) =~= Seq::<Text>::empty());
            lemma_lacks_none(q);
        },
    }
}

proof fn lemma_math_stops(q: Asked, of: Expr, picks: Seq<Value>, place: bool)
    requires
        !names_on_the_way(of),
        of.says is Math,
        literal_in(of) is None,
    ensures
        stops(q, of, picks, place) == (!place && lacks_one(q, needed(of))),
    decreases of, 0nat, 32nat,
{
    lemma_parts_smaller(of);
    if let Says::Math(first, rest) = of.says {
        assert(parts_of(of)[0] == *first);
        lemma_math_unfolds(q, of, picks, place);
        if !too_long(rest@) {
            let k = reads(*first).len() as int;
            assert forall|i: int| 0 <= i < rest@.len() implies is_smaller_than(
                #[trigger] rest@[i].1,
                of,
            ) && !names_on_the_way(rest@[i].1) by {
                assert(parts_of(of)[i + 1] == rest@[i].1);
            }
            lemma_stops(q, *first, picks.take(k), place);
            lemma_literal_needs(q, *first);
            lemma_run_stops(q, of, rest@, picks.skip(k), place);
            lemma_lacks_concat(q, needed(*first), run_needed(rest@));
            assert(needed(of) == needed(*first) + run_needed(rest@));
        } else {
            assert(needed(of) =~= Seq::<Text>::empty());
            lemma_lacks_none(q);
        }
    }
}

/// A run that no script names on the way stops only where an operand does.
#[verifier::spinoff_prover]
proof fn lemma_math_unfolds(q: Asked, of: Expr, picks: Seq<Value>, place: bool)
    requires
        !names_on_the_way(of),
        of.says is Math,
        literal_in(of) is None,
    ensures
        of.says matches Says::Math(first, rest) && stops(q, of, picks, place) == (!too_long(rest@)
            && (stops(q, *first, picks.take(reads(*first).len() as int), place)
            || some_operand_stops(q, rest@, picks.skip(reads(*first).len() as int), place))),
{
    hide(worked);
    hide(type_in);
    hide(run_made);
    hide(worked_each);
    if let Says::Math(first, rest) = of.says {
        if !too_long(rest@) {
            assert(!(8 < rest@.len()));
        }
    }
}

/// A literal needs no field.
proof fn lemma_literal_needs(q: Asked, of: Expr)
    ensures
        literal_in(of) is Some ==> !lacks_one(q, needed(of)),
    decreases of,
{
    reveal(lacks_one);
    match of.says {
        Says::Signed { of: x, .. } => {
            lemma_literal_needs(q, *x);
        },
        _ => {
            if literal_in(of) is Some {
                assert(needed(of) =~= Seq::<Text>::empty());
            }
        },
    }
}

proof fn lemma_run_stops(
    q: Asked,
    of: Expr,
    rest: Seq<(Calc, Expr)>,
    picks: Seq<Value>,
    place: bool,
)
    requires
        forall|i: int| 0 <= i < rest.len() ==> is_smaller_than(#[trigger] rest[i].1, of),
        forall|i: int| 0 <= i < rest.len() ==> !names_on_the_way(#[trigger] rest[i].1),
    ensures
        some_operand_stops(q, rest, picks, place) == (!place && lacks_one(q, run_needed(rest))),
    decreases of, 0nat, rest.len(),
{
    if rest.len() > 0 {
        let less = rest.drop_last();
        let n = run_reads(less).len() as int;
        assert forall|i: int| 0 <= i < less.len() implies is_smaller_than(#[trigger] less[i].1, of)
            && !names_on_the_way(less[i].1) by {
            assert(less[i] == rest[i]);
        }
        assert(rest.last() == rest[rest.len() - 1]);
        lemma_run_stops(q, of, less, picks.take(n), place);
        lemma_stops(q, rest.last().1, picks.skip(n), place);
        lemma_literal_needs(q, rest.last().1);
        lemma_lacks_concat(q, run_needed(less), needed(rest.last().1));
    } else {
        assert(run_needed(rest) =~= Seq::<Text>::empty());
        lemma_lacks_none(q);
    }
}

proof fn lemma_args_stop(
    q: Asked,
    of: Expr,
    args: Seq<Expr>,
    picks: Seq<Value>,
    place: bool,
    from: nat,
)
    requires
        forall|i: int| 0 <= i < args.len() ==> is_smaller_than(#[trigger] args[i], of),
        forall|i: int| 0 <= i < args.len() ==> !names_on_the_way(#[trigger] args[i]),
    ensures
        some_argument_stops(q, args, picks, place, from) == (!place && lacks_one(
            q,
            args_needed(args, from),
        )),
    decreases of, 0nat, args.len(),
{
    if args.len() > 0 {
        let less = args.drop_last();
        let n = all_reads(less).len() as int;
        assert forall|i: int| 0 <= i < less.len() implies is_smaller_than(#[trigger] less[i], of)
            && !names_on_the_way(less[i]) by {
            assert(less[i] == args[i]);
        }
        assert(args.last() == args[args.len() - 1]);
        lemma_args_stop(q, of, less, picks.take(n), place, from);
        let placed = args.len() - 1 >= from;
        lemma_stops(q, args.last(), picks.skip(n), place || placed);
        lemma_literal_needs(q, args.last());
        let last = if placed {
            Seq::<Text>::empty()
        } else {
            needed(args.last())
        };
        lemma_lacks_none(q);
        lemma_lacks_concat(q, args_needed(less, from), last);
    } else {
        assert(args_needed(args, from) =~= Seq::<Text>::empty());
        lemma_lacks_none(q);
    }
}

/// A script stops wherever a field it needs has no value.
proof fn lemma_lack_stops(q: Asked, of: Expr, picks: Seq<Value>)
    requires
        lacks_one(q, needed(of)),
    ensures
        stops(q, of, picks, false),
    decreases of, 1nat, 0nat,
{
    hide(worked);
    hide(run_made);
    hide(type_in);
    lemma_parts_smaller(of);
    lemma_literal_needs(q, of);
    match of.says {
        Says::Field { name, .. } => {
            assert(needed(of) =~= seq![name@]);
            lemma_lacks_single(q, name@);
        },
        Says::Signed { of: x, .. } => {
            assert(parts_of(of)[0] == *x);
            lemma_lack_stops(q, *x, picks);
        },
        Says::Math(first, rest) => {
            lemma_lacks_none(q);
            assert(parts_of(of)[0] == *first);
            let k = reads(*first).len() as int;
            lemma_lacks_concat(q, needed(*first), run_needed(rest@));
            assert forall|i: int| 0 <= i < rest@.len() implies is_smaller_than(
                #[trigger] rest@[i].1,
                of,
            ) by {
                assert(parts_of(of)[i + 1] == rest@[i].1);
            }
            if lacks_one(q, needed(*first)) {
                lemma_lack_stops(q, *first, picks.take(k));
            } else {
                lemma_lack_run(q, of, rest@, picks.skip(k));
            }
        },
        Says::Call { name, args, .. } => {
            assert forall|i: int| 0 <= i < args@.len() implies is_smaller_than(
                #[trigger] args@[i],
                of,
            ) by {
                assert(parts_of(of)[i] == args@[i]);
            }
            lemma_lack_args(q, of, args@, picks, places_from(name@, args@.len()));
        },
        _ => {
            lemma_lacks_none(q);
        },
    }
}

proof fn lemma_lack_run(q: Asked, of: Expr, rest: Seq<(Calc, Expr)>, picks: Seq<Value>)
    requires
        forall|i: int| 0 <= i < rest.len() ==> is_smaller_than(#[trigger] rest[i].1, of),
        lacks_one(q, run_needed(rest)),
    ensures
        some_operand_stops(q, rest, picks, false),
    decreases of, 0nat, rest.len(),
{
    lemma_lacks_none(q);
    if rest.len() > 0 {
        let less = rest.drop_last();
        let n = run_reads(less).len() as int;
        assert forall|i: int| 0 <= i < less.len() implies is_smaller_than(
            #[trigger] less[i].1,
            of,
        ) by {
            assert(less[i] == rest[i]);
        }
        assert(rest.last() == rest[rest.len() - 1]);
        lemma_lacks_concat(q, run_needed(less), needed(rest.last().1));
        if lacks_one(q, run_needed(less)) {
            lemma_lack_run(q, of, less, picks.take(n));
        } else {
            lemma_lack_stops(q, rest.last().1, picks.skip(n));
        }
    }
}

proof fn lemma_lack_args(q: Asked, of: Expr, args: Seq<Expr>, picks: Seq<Value>, from: nat)
    requires
        forall|i: int| 0 <= i < args.len() ==> is_smaller_than(#[trigger] args[i], of),
        lacks_one(q, args_needed(args, from)),
    ensures
        some_argument_stops(q, args, picks, false, from),
    decreases of, 0nat, args.len(),
{
    lemma_lacks_none(q);
    if args.len() > 0 {
        let less = args.drop_last();
        let n = all_reads(less).len() as int;
        assert forall|i: int| 0 <= i < less.len() implies is_smaller_than(
            #[trigger] less[i],
            of,
        ) by {
            assert(less[i] == args[i]);
        }
        assert(args.last() == args[args.len() - 1]);
        let last = if args.len() - 1 >= from {
            Seq::<Text>::empty()
        } else {
            needed(args.last())
        };
        lemma_lacks_concat(q, args_needed(less, from), last);
        if lacks_one(q, args_needed(less, from)) {
            lemma_lack_args(q, of, less, picks.take(n), from);
        } else {
            lemma_lack_stops(q, args.last(), picks.skip(n));
        }
    }
}

/// Where no index has a field of it and one is more than a place, a script stops.
pub(super) proof fn lemma_gone_stops(q: Asked, of: Expr, picks: Seq<Value>)
    requires
        names_a_field(of),
        !mapped_in(q, of),
        !only_places(of),
    ensures
        stops(q, of, picks, false),
{
    if anywhere(of, sure_field()) {
        assert(is_sure() =~= sure_field());
        lemma_sure_mapped(q, of);
    }
    let name = choose|name: Text| #[trigger] needed(of).contains(name);
    lemma_needed_named(of, name);
    lemma_unmapped_gone(q, of, name);
    assert(lacks_one(q, needed(of))) by {
        reveal(lacks_one);
    }
    lemma_lack_stops(q, of, picks);
}

/// No script stops at a constant without a long run in it.
pub(super) proof fn lemma_constant_runs(q: Asked, of: Expr, picks: Seq<Value>)
    requires
        !names_a_field(of),
        !names_on_the_way(of),
    ensures
        !stops(q, of, picks, false),
{
    assert(!lacks_one(q, needed(of))) by {
        reveal(lacks_one);
        assert forall|n: Text| !#[trigger] needed(of).contains(n) by {
            if needed(of).contains(n) {
                lemma_needed_named(of, n);
                lemma_named_names(of, n);
            }
        }
    }
    lemma_stops(q, of, picks, false);
}

/// Whether some picks leave what a script computes without a value.
pub(super) open spec fn gives_none(q: Asked, of: Expr) -> bool {
    exists|picks: Seq<Value>| #[trigger]
        are_picks(q, reads(of), picks) && !there(computed(q, of, picks))
}

/// Whether some picks a script runs for compute no value.
pub(super) open spec fn null_computed(q: Asked, of: Expr) -> bool {
    exists|picks: Seq<Value>| #[trigger] are_picks(q, reads(of), picks) && runs_null(q, of, picks)
}

pub(super) open spec fn runs_null(q: Asked, of: Expr, picks: Seq<Value>) -> bool {
    !stops(q, of, picks, false) && !there(worked(q, of, picks))
}

/// Every field has a pick.
pub(super) proof fn lemma_some_picks(q: Asked, fields: Seq<(Text, bool)>)
    ensures
        exists|picks: Seq<Value>| #[trigger] are_picks(q, fields, picks),
    decreases fields.len(),
{
    if fields.len() == 0 {
        assert(are_picks(q, fields, Seq::empty()));
    } else {
        let less = fields.drop_last();
        lemma_some_picks(q, less);
        let had = choose|picks: Seq<Value>| #[trigger] are_picks(q, less, picks);
        let v = meaning::value_of(q, fields.last().0);
        let one = if there(v) {
            listed(v)[0]
        } else {
            Value::Missing
        };
        if there(v) {
            assert(listed(v).len() > 0) by {
                if let Value::List(all) = v {
                    if all.len() == 0 {
                        assert(all =~= Seq::<Value>::empty());
                    }
                }
            }
            assert(some_value(v, is_value(one)));
        }
        assert(picked(v, one));
        let picks = had.push(one);
        assert forall|i: int| 0 <= i < fields.len() implies picked(
            meaning::value_of(q, fields[i].0),
            #[trigger] picks[i],
        ) by {
            if i < less.len() {
                assert(picks[i] == had[i]);
                assert(fields[i] == less[i]);
            }
        }
        assert(are_picks(q, fields, picks));
    }
}

/// What a script computes has no value where a field it needs has none, and
/// else where the module finds none.
proof fn lemma_absent_computed(q: Asked, of: Expr)
    requires
        !names_on_the_way(of),
    ensures
        gives_none(q, of) == (lacks_one(q, needed(of)) || null_computed(q, of)),
{
    reveal(lacks_one);
    lemma_some_picks(q, reads(of));
    lemma_literal_needs(q, of);
    assert forall|picks: Seq<Value>| #[trigger] are_picks(q, reads(of), picks) implies !there(
        computed(q, of, picks),
    ) == (lacks_one(q, needed(of)) || runs_null(q, of, picks)) by {
        lemma_stops(q, of, picks, false);
        if !stops(q, of, picks, false) {
            lemma_computed_there(q, of, picks);
        }
    }
    if lacks_one(q, needed(of)) {
        let picks = choose|picks: Seq<Value>| #[trigger] are_picks(q, reads(of), picks);
        assert(!there(computed(q, of, picks)));
    }
}

/// The field of a `bare` side is the one the index is asked about.
pub(super) open spec fn sought(q: Asked, of: Expr, texts: Ty) -> Option<Expr>
    decreases of,
{
    match of.says {
        Says::Field { .. } | Says::Unnamed(_) => Some(of),
        Says::Signed { minus, of: x } => if minus {
            None
        } else {
            sought(q, *x, texts)
        },
        Says::Call { name, args, .. } => if name@ == "string"@ && args@.len() == 1 {
            match sought(q, args@[0], texts) {
                Some(field) => match field.says {
                    Says::Field { name, .. } => if (texts is Text && kind(
                        read_as(q.renamed, name@),
                        q.ecs,
                    ) is Text) || (texts is Unknown && kind(
                        read_as(q.renamed, name@),
                        q.ecs,
                    ) is Unknown) {
                        Some(field)
                    } else {
                        None
                    },
                    _ => None,
                },
                None => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// Beside texts it is `bare` where that is a field.
pub(super) proof fn lemma_sought_bare(q: Asked, of: Expr)
    ensures
        bare(q, of).says is Field ==> sought(q, of, Ty::Text) == Some(bare(q, of)),
        sought(q, of, Ty::Text) matches Some(f) ==> (f.says is Field ==> bare(q, of) == f),
        bare(q, of).says is Field && type_in(q, of) is Text ==> type_in(q, bare(q, of)) is Text,
        sought(q, of, Ty::Text) matches Some(f) ==> type_in(q, of) == type_in(q, f),
    decreases of,
{
    match of.says {
        Says::Signed { minus, of: x } => {
            lemma_sought_bare(q, *x);
        },
        Says::Call { name, args, .. } => {
            if args@.len() == 1 {
                lemma_sought_bare(q, args@[0]);
            }
            reveal_strlit("string");
            reveal_strlit("length");
            reveal_strlit("indexOf");
            reveal_strlit("concat");
            assert("string"@ != "length"@) by {
                assert("string"@[1] != "length"@[1]);
            }
            assert("string"@ != "indexOf"@) by {
                assert("string"@.len() != "indexOf"@.len());
            }
        },
        _ => {},
    }
}

proof fn lemma_absent_field(q: Asked, of: Expr, field: Expr)
    requires
        sought(q, of, Ty::Text) == Some(field),
        field.says is Field,
    ensures
        absent(q, of) == !there(meaning::value_of(q, field_name(field))),
{
    lemma_sought_bare(q, of);
}

/// Where no field is asked of the index, absent is what a script finds.
proof fn lemma_absent_scripted(q: Asked, of: Expr)
    requires
        sought(q, of, Ty::Text) matches Some(f) ==> !(f.says is Field),
    ensures
        absent(q, of) == gives_none(q, of),
{
    lemma_sought_bare(q, of);
}

/// A long run beside `null` is a box.
proof fn lemma_named_beside(q: Asked, of: Expr, sign: Sign, null: Expr)
    requires
        !is_order(sign),
        null_before(null),
        !names_a_field(null),
        names_on_the_way(of) || unknown_side(q, of),
    ensures
        named_beside_null(q, of, sign, null),
{
    lemma_planned_as_null(null);
}

/// What says whether a side is absent answers `== null`, or `!= null`.
proof fn lemma_null_answers(old: Lower, r: Cond, of: Expr, sign: Sign, null: Expr)
    requires
        null_before(null),
        !names_a_field(null),
        !is_truth(of),
        !is_order(sign),
        !names_on_the_way(of),
        forall|q: Asked| !#[trigger] unknown_side(q, of),
        followable(old, of, sign, null),
        r.has is None,
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> true_when(w, r.holds, at, absent(q, of) == (sign is Eq)),
    ensures
        compares(old, r, of, sign, null),
{
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger answers(w, r, at, of_values(q, whole, old.asking, of, sign, null))]
        old.fits(q, w, at) && old.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        of_values(q, whole, old.asking, of, sign, null),
    ) by {
        assert(!boxed_run(q, of, sign, null) && !twice_box(q, whole, of, sign, null));
        lemma_beside_null(q, whole, old.asking, of, sign, null);
        assert(true_when(w, r.holds, at, absent(q, of) == (sign is Eq)));
    }
}

/// `== null` and `!= null` of a side that is no condition, where nothing makes a
/// box of it: whether it is absent.
#[verifier::spinoff_prover]
proof fn lemma_beside_null(q: Asked, whole: Expr, at: ByteSpan, of: Expr, sign: Sign, null: Expr)
    requires
        null_before(null),
        !names_a_field(null),
        !is_order(sign),
        !names_on_the_way(of),
        !unknown_side(q, of),
        !boxed_run(q, of, sign, null),
        !twice_box(q, whole, of, sign, null),
    ensures
        of_values(q, whole, at, of, sign, null) == Some(absent(q, of) == (sign is Eq)),
{
    hide(only_places);
    hide(meaning::conditions::unsaid_beside);
    hide(meaning::conditions::computed_constant);
    hide(boxed_run);
    hide(twice_box);
    hide(meaning::conditions::computed_beside);
    hide(names_on_the_way);
    hide(meaning::conditions::moved);
    hide(meaning::conditions::plain);
    hide(absent);
    hide(nulled);
    hide(meaning::conditions::constant);
    hide(mapped_in);
    lemma_planned_as_null(null);
    lemma_planned_literal(null);
    lemma_null_unboxed(q, whole, of, sign, null);
    assert(planned(q, null) == Value::Missing) by {
        lemma_planned_as_null(null);
    }
    assert(!mapped_in(q, null)) by {
        lemma_nameless_unmapped(q, null);
    }
    if !mapped_in(q, of) {
        lemma_unmapped_absent(q, of);
    }
}

/// Nothing beside such a `null` makes a box of `== null` or `!= null`.
proof fn lemma_null_unboxed(q: Asked, whole: Expr, of: Expr, sign: Sign, null: Expr)
    requires
        null_before(null),
        !names_a_field(null),
        !names_on_the_way(of),
        !unknown_side(q, of),
    ensures
        !named_beside_null(q, of, sign, null),
        !computed_beside(q, of, null),
        !minus_zero_unknown(q, of, null),
        !twice_box(q, whole, null, sign, of),
        !unsure_text_order(q, of, sign, null),
        !scaled_beside(q, of, null),
{
    lemma_planned_as_null(null);
    lemma_planned_literal(null);
    reveal(unsure_text_order);
    reveal(scaled_beside);
}

/// What is planned as `null` is written as no other literal.
pub(super) proof fn lemma_planned_literal(of: Expr)
    requires
        planned_null(of),
    ensures
        literal_in(of) matches Some(w) ==> w is Null,
    decreases of,
{
    if let Says::Signed { of: x, .. } = of.says {
        lemma_parts_smaller(of);
        assert(parts_of(of) =~= seq![*x]);
        let i = choose|i: int|
            0 <= i < parts_of(of).len() && planned_null(#[trigger] parts_of(of)[i]);
        lemma_planned_literal(*x);
    }
}

/// What names no field reads no mapped one.
pub(super) proof fn lemma_nameless_unmapped(q: Asked, of: Expr)
    requires
        !names_a_field(of),
    ensures
        !mapped_in(q, of),
    decreases of,
{
    lemma_names(of);
    lemma_parts_smaller(of);
    assert forall|i: int| 0 <= i < parts_of(of).len() implies !mapped_in(
        q,
        #[trigger] parts_of(of)[i],
    ) by {
        lemma_nameless_unmapped(q, parts_of(of)[i]);
    }
}

/// The code and the meaning say alike what is `null` before any event is read.
pub(super) proof fn lemma_planned_as_null(of: Expr)
    ensures
        null_before(of) == planned_null(of),
    decreases of,
{
    lemma_parts_smaller(of);
    assert forall|i: int| 0 <= i < parts_of(of).len() implies null_before(
        #[trigger] parts_of(of)[i],
    ) == planned_null(parts_of(of)[i]) by {
        lemma_planned_as_null(parts_of(of)[i]);
    }
}

/// A side that reads no mapped field is absent where its constant has no value.
proof fn lemma_unmapped_absent(q: Asked, of: Expr)
    requires
        !mapped_in(q, of),
        !names_on_the_way(of),
    ensures
        (constant(q, of) is Missing) == absent(q, of),
{
    let none = Seq::new(reads(of).len(), |i: int| Value::Missing);
    let side = bare(q, of);
    lemma_reads_unmapped(q, of);
    // Each pick of a field without a value is none.
    assert(are_picks(q, reads(of), none)) by {
        assert forall|i: int| 0 <= i < reads(of).len() implies picked(
            meaning::value_of(q, reads(of)[i].0),
            #[trigger] none[i],
        ) by {
            assert(gone_at(q, reads(of), i));
        }
    }
    assert forall|picks: Seq<Value>| #[trigger] are_picks(q, reads(of), picks) implies picks
        == none by {
        assert forall|i: int| 0 <= i < picks.len() implies #[trigger] picks[i] == none[i] by {
            assert(gone_at(q, reads(of), i));
            assert(picked(meaning::value_of(q, reads(of)[i].0), picks[i]));
        }
        assert(picks =~= none);
    }
    assert(gives_none(q, of) == !there(computed(q, of, none)));
    lemma_unmapped_constant(q, of, none);
}

/// The same, of the one pick there is.
proof fn lemma_unmapped_constant(q: Asked, of: Expr, none: Seq<Value>)
    requires
        !mapped_in(q, of),
        !names_on_the_way(of),
        none == Seq::new(reads(of).len(), |i: int| Value::Missing),
    ensures
        (constant(q, of) is Missing) == if bare(q, of).says is Field {
            !there(meaning::value_of(q, field_name(bare(q, of))))
        } else {
            !there(computed(q, of, none))
        },
{
    reveal(lacks_one);
    let side = bare(q, of);
    lemma_literal_needs(q, of);
    if of.says is Null {
        assert(literal_in(of) == Some(Written::Null));
        assert(side == of);
    } else if literal_in(of) is Some {
        lemma_literal_bare(q, of);
    } else {
        lemma_stops(q, of, none, false);
        if side.says is Field {
            let name = field_name(side);
            lemma_bare_needs(q, of);
            lemma_needed_named(of, name);
            lemma_unmapped_gone(q, of, name);
            lemma_named_names(of, name);
            assert(lacks_one(q, needed(of)));
        } else if !names_a_field(of) {
            assert(!lacks_one(q, needed(of))) by {
                assert forall|n: Text| !#[trigger] needed(of).contains(n) by {
                    if needed(of).contains(n) {
                        lemma_needed_named(of, n);
                        lemma_named_names(of, n);
                    }
                }
            }
        }
    }
}

pub(super) open spec fn gone_at(q: Asked, fields: Seq<(Text, bool)>, i: int) -> bool {
    !there(meaning::value_of(q, fields[i].0))
}

proof fn lemma_gone_concat(q: Asked, a: Seq<(Text, bool)>, b: Seq<(Text, bool)>)
    requires
        forall|i: int| 0 <= i < a.len() ==> #[trigger] gone_at(q, a, i),
        forall|i: int| 0 <= i < b.len() ==> #[trigger] gone_at(q, b, i),
    ensures
        forall|i: int| 0 <= i < (a + b).len() ==> #[trigger] gone_at(q, a + b, i),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies #[trigger] gone_at(q, a + b, i) by {
        if i < a.len() {
            assert(gone_at(q, a, i));
        } else {
            assert(gone_at(q, b, i - a.len()));
        }
    }
}

proof fn lemma_part_unmapped(q: Asked, of: Expr, i: int)
    requires
        !mapped_in(q, of),
        0 <= i < parts_of(of).len(),
    ensures
        !mapped_in(q, parts_of(of)[i]),
{
}

/// What reads no mapped field reads no field that has a value.
pub(super) proof fn lemma_reads_unmapped(q: Asked, of: Expr)
    requires
        !mapped_in(q, of),
    ensures
        forall|i: int| 0 <= i < reads(of).len() ==> #[trigger] gone_at(q, reads(of), i),
    decreases of, 1nat, 0nat,
{
    lemma_parts_smaller(of);
    match of.says {
        Says::Field { name, optional } => {
            assert(optional && !there(meaning::value_of(q, name@)));
            assert(reads(of) =~= seq![(name@, optional)]);
            assert(gone_at(q, reads(of), 0));
        },
        Says::Signed { of: x, .. } => {
            assert(parts_of(of)[0] == *x);
            lemma_part_unmapped(q, of, 0);
            lemma_reads_unmapped(q, *x);
            assert(reads(of) == reads(*x));
        },
        Says::Math(first, rest) => {
            if !too_long(rest@) {
                assert(parts_of(of)[0] == *first);
                lemma_part_unmapped(q, of, 0);
                lemma_reads_unmapped(q, *first);
                assert forall|i: int| 0 <= i < rest@.len() implies is_smaller_than(
                    #[trigger] rest@[i].1,
                    of,
                ) && !mapped_in(q, rest@[i].1) by {
                    assert(parts_of(of)[i + 1] == rest@[i].1);
                    lemma_part_unmapped(q, of, i + 1);
                }
                lemma_run_unmapped(q, of, rest@);
                lemma_gone_concat(q, reads(*first), run_reads(rest@));
                assert(reads(of) == reads(*first) + run_reads(rest@));
            } else {
                assert(reads(of) =~= Seq::<(Text, bool)>::empty());
            }
        },
        Says::Call { args, .. } => {
            assert forall|i: int| 0 <= i < args@.len() implies is_smaller_than(
                #[trigger] args@[i],
                of,
            ) && !mapped_in(q, args@[i]) by {
                assert(parts_of(of)[i] == args@[i]);
                lemma_part_unmapped(q, of, i);
            }
            lemma_args_unmapped(q, of, args@);
            assert(reads(of) == all_reads(args@));
        },
        _ => {},
    }
}

proof fn lemma_run_unmapped(q: Asked, of: Expr, rest: Seq<(Calc, Expr)>)
    requires
        forall|i: int| 0 <= i < rest.len() ==> is_smaller_than(#[trigger] rest[i].1, of),
        forall|i: int| 0 <= i < rest.len() ==> !mapped_in(q, #[trigger] rest[i].1),
    ensures
        forall|i: int| 0 <= i < run_reads(rest).len() ==> #[trigger] gone_at(q, run_reads(rest), i),
    decreases of, 0nat, rest.len(),
{
    if rest.len() > 0 {
        let less = rest.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies is_smaller_than(#[trigger] less[i].1, of)
            && !mapped_in(q, less[i].1) by {
            assert(less[i] == rest[i]);
        }
        assert(rest.last() == rest[rest.len() - 1]);
        lemma_run_unmapped(q, of, less);
        lemma_reads_unmapped(q, rest.last().1);
        lemma_gone_concat(q, run_reads(less), reads(rest.last().1));
    }
}

proof fn lemma_args_unmapped(q: Asked, of: Expr, args: Seq<Expr>)
    requires
        forall|i: int| 0 <= i < args.len() ==> is_smaller_than(#[trigger] args[i], of),
        forall|i: int| 0 <= i < args.len() ==> !mapped_in(q, #[trigger] args[i]),
    ensures
        forall|i: int| 0 <= i < all_reads(args).len() ==> #[trigger] gone_at(q, all_reads(args), i),
    decreases of, 0nat, args.len(),
{
    if args.len() > 0 {
        let less = args.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies is_smaller_than(#[trigger] less[i], of)
            && !mapped_in(q, less[i]) by {
            assert(less[i] == args[i]);
        }
        assert(args.last() == args[args.len() - 1]);
        lemma_args_unmapped(q, of, less);
        lemma_reads_unmapped(q, args.last());
        lemma_gone_concat(q, all_reads(less), reads(args.last()));
    }
}

/// A field of what reads no mapped one has no value.
proof fn lemma_unmapped_gone(q: Asked, of: Expr, name: Text)
    requires
        !mapped_in(q, of),
        anywhere(of, named(name)),
    ensures
        !there(meaning::value_of(q, name)),
    decreases of,
{
    lemma_parts_smaller(of);
    if !named(name)(of) {
        let i = choose|i: int|
            0 <= i < parts_of(of).len() && anywhere(#[trigger] parts_of(of)[i], named(name));
        lemma_part_unmapped(q, of, i);
        lemma_unmapped_gone(q, parts_of(of)[i], name);
    }
}

/// What has a field names one.
pub(super) proof fn lemma_named_names(of: Expr, name: Text)
    requires
        anywhere(of, named(name)),
    ensures
        names_a_field(of),
    decreases of,
{
    lemma_parts_smaller(of);
    if !named(name)(of) {
        let i = choose|i: int|
            0 <= i < parts_of(of).len() && anywhere(#[trigger] parts_of(of)[i], named(name));
        lemma_named_names(parts_of(of)[i], name);
        lemma_names(of);
    }
}

/// A literal is asked as no field.
proof fn lemma_literal_bare(q: Asked, of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        !(bare(q, of).says is Field),
    decreases of,
{
    if let Says::Signed { minus, of: x } = of.says {
        lemma_literal_bare(q, *x);
    }
}

/// What is asked of a `bare` field needs it.
proof fn lemma_bare_needs(q: Asked, of: Expr)
    requires
        bare(q, of).says is Field,
    ensures
        needed(of).contains(field_name(bare(q, of))),
    decreases of,
{
    let name = field_name(bare(q, of));
    match of.says {
        Says::Field { .. } => {
            lemma_single(name, name);
        },
        Says::Signed { of: x, .. } => {
            lemma_bare_needs(q, *x);
        },
        Says::Call { name: call, args, .. } => {
            lemma_bare_needs(q, args@[0]);
            reveal_strlit("string");
            reveal_strlit("substring");
            reveal_strlit("indexOf");
            assert(call@ != "substring"@) by {
                assert("string"@.len() != "substring"@.len());
            }
            assert(call@ != "indexOf"@) by {
                assert("string"@.len() != "indexOf"@.len());
            }
            assert(places_from(call@, 1) == 1);
            assert(args@.take(1) =~= args@);
            assert(args@.take(0) =~= Seq::<Expr>::empty());
            lemma_args_needed_step(args@, 0, 1, name);
        },
        _ => {},
    }
}

/// The names of a script's fields, where `holds` says of a script that runs that
/// it computes no value.
proof fn lemma_script_null(
    start: Lower,
    read: Lower,
    of: Expr,
    term: Term,
    present: Predicate,
    computed: Predicate,
    ran: Predicate,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        start.fits(q, w, at),
        start.reads.script matches Some(before) && before@.len() == 0,
        !start.reads.places,
        grew(start, read, reads(of), runs_of(of, false), comes_to(of, term, None, false)) || exists|
            sign: Option<Term>,
        |
            grew(
                start,
                read,
                reads(of),
                runs_of(of, false),
                #[trigger] comes_to(of, term, sign, false),
            ),
        forall|p: means::Predicate| #[trigger]
            says(present.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(term.formal(), x) && empty == means::Choice::Set(false)),
        forall|p: means::Predicate| #[trigger]
            says(computed.formal(), p) ==> (p matches means::Predicate::Not(s) && says(
                present.formal(),
                *s,
            )),
        read.reads.script matches Some(after) && chain::ended(after@, ran, computed),
    ensures
        true_when(w, ran, at, null_computed(q, of)),
{
    let after = read.reads.script->0@;
    let fields = reads(of);
    let hold = |p: Seq<Value>| runs_null(q, of, p);
    assert(start.reads.script->0@ =~= Seq::<Bound>::empty());
    let empty = Seq::<Bound>::empty();
    assert(after.take(0) =~= empty);
    assert(chain::columns(empty) =~= Seq::<Text>::empty());
    assert(chain::columns(after) =~= columns_of(renamed(start.renamed), fields));
    assert(chain::of_fields(q, at, after, fields));
    assert(chain::readable(after) ==> forall|picks: Seq<Value>, here: Scope| #[trigger]
        chain::named(w, at, after, picks, here) ==> true_when(w, computed, here, hold(picks))) by {
        if chain::readable(after) {
            assert forall|picks: Seq<Value>, here: Scope| #[trigger]
                chain::named(w, at, after, picks, here) implies true_when(
                w,
                computed,
                here,
                hold(picks),
            ) by {
                chain::lemma_named(w, at, after, picks, here);
                assert(picks.len() == fields.len());
                assert(after.take(after.len() as int) =~= after);
                assert(picks.subrange(0, fields.len() as int) =~= picks);
                assert(worth(w, term, here, worked(q, of, picks)) && !stops(q, of, picks, false));
                assert forall|p: means::Predicate| #[trigger]
                    says(computed.formal(), p) implies tells(w, p, here, hold(picks)) by {
                    let inner = *p->Not_0;
                    assert(says(present.formal(), inner));
                    lemma_not_present_tells(w, inner->Present_0, here, worked(q, of, picks));
                }
            }
        }
    }
    assert(chain::readable(after) ==> forall|picks: Seq<Value>| #[trigger]
        are_picks(q, fields, picks) && hold(picks) ==> exists|here: Scope| #[trigger]
            chain::named(w, at, after, picks, here)) by {
        if chain::readable(after) {
            assert forall|picks: Seq<Value>| #[trigger]
                are_picks(q, fields, picks) && hold(picks) implies exists|here: Scope| #[trigger]
                chain::named(w, at, after, picks, here) by {
                assert(chain::named(w, at, empty, Seq::empty(), at));
                assert(runs_of(of, false)(q, picks));
                assert(Seq::<Value>::empty() + picks =~= picks);
            }
        }
    }
    assert(chain::sound(w, at, empty));
    assert(chain::answers(q, w, at, after, fields, computed, hold));
    assert((exists|picks: Seq<Value>| #[trigger] are_picks(q, fields, picks) && hold(picks))
        == null_computed(q, of)) by {
        if null_computed(q, of) {
            let picks = choose|picks: Seq<Value>| #[trigger]
                are_picks(q, reads(of), picks) && runs_null(q, of, picks);
            assert(hold(picks));
        }
    }
}

/// What holds of each of some predicates, and whether one of them does.
pub(super) open spec fn each_holds(
    w: World,
    of: Seq<Predicate>,
    at: Scope,
    hold: Seq<bool>,
    one: bool,
) -> bool {
    &&& of.len() == hold.len()
    &&& forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], at, hold[i])
    &&& one == exists|i: int| 0 <= i < hold.len() && #[trigger] hold[i]
}

proof fn lemma_each_holds(w: World, of: Seq<Predicate>, at: Scope, one: bool)
    requires
        exists|hold: Seq<bool>| #[trigger] each_holds(w, of, at, hold, one),
    ensures
        each_holds(
            w,
            of,
            at,
            choose|hold: Seq<bool>| #[trigger] each_holds(w, of, at, hold, one),
            one,
        ),
{
}

/// `any_of` them and one more.
proof fn lemma_one_more(
    w: World,
    r: Predicate,
    of: Seq<Predicate>,
    one: Predicate,
    at: Scope,
    hold: Seq<bool>,
    some: bool,
    more: bool,
)
    requires
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> one_of(p, of.push(one)),
        each_holds(w, of, at, hold, some),
        true_when(w, one, at, more),
    ensures
        true_when(w, r, at, some || more),
{
    let all = of.push(one);
    let holds = hold.push(more);
    assert forall|i: int| 0 <= i < all.len() implies true_when(
        w,
        #[trigger] all[i],
        at,
        holds[i],
    ) by {
        if i < of.len() {
            assert(all[i] == of[i]);
        }
    }
    assert((exists|i: int| 0 <= i < holds.len() && #[trigger] holds[i]) == (some || more)) by {
        if some {
            let i = choose|i: int| 0 <= i < hold.len() && #[trigger] hold[i];
            assert(holds[i]);
        }
        if more {
            assert(holds[hold.len() as int]);
        }
        if exists|i: int| 0 <= i < holds.len() && #[trigger] holds[i] {
            let i = choose|i: int| 0 <= i < holds.len() && #[trigger] holds[i];
            if i < hold.len() {
                assert(hold[i]);
            }
        }
    }
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        some || more,
    ) by {
        lemma_one_of_tells(w, p, all, at, holds);
    }
}

// What `lacking` has gathered ----------------------------------------------------
/// One predicate for each of the first `n` fields that it needs.
#[verifier::opaque]
pub(super) open(super) spec fn lacked(
    old: Lower,
    of: Expr,
    fields: Seq<(String, bool)>,
    none: Seq<Predicate>,
    from: Seq<int>,
    n: int,
) -> bool {
    &&& from.len() == none.len()
    &&& forall|j: int|
        0 <= j < none.len() ==> 0 <= #[trigger] from[j] < n && needed(of).contains(
            fields[from[j]].0@,
        )
    &&& forall|j: int, q: Asked, w: World, at: Scope|
        #![trigger old.fits(q, w, at), none[j]]
        0 <= j < none.len() && old.fits(q, w, at) ==> true_when(
            w,
            none[j],
            at,
            !there(meaning::value_of(q, fields[from[j]].0@)),
        )
    &&& forall|i: int|
        0 <= i < n && needed(of).contains(#[trigger] fields[i].0@) ==> from.contains(i)
}

proof fn lemma_none_lacked(old: Lower, of: Expr, fields: Seq<(String, bool)>)
    ensures
        lacked(old, of, fields, Seq::empty(), Seq::empty(), 0),
{
    reveal(lacked);
}

proof fn lemma_place_lacked(
    old: Lower,
    of: Expr,
    fields: Seq<(String, bool)>,
    none: Seq<Predicate>,
    from: Seq<int>,
    n: int,
)
    requires
        lacked(old, of, fields, none, from, n),
        !needed(of).contains(fields[n].0@),
    ensures
        lacked(old, of, fields, none, from, n + 1),
{
    reveal(lacked);
}

proof fn lemma_one_lacked(
    old: Lower,
    of: Expr,
    fields: Seq<(String, bool)>,
    had: Seq<Predicate>,
    one: Predicate,
    had_from: Seq<int>,
    n: int,
)
    requires
        lacked(old, of, fields, had, had_from, n),
        0 <= n,
        needed(of).contains(fields[n].0@),
        forall|q: Asked, w: World, at: Scope| #[trigger]
            old.fits(q, w, at) ==> true_when(
                w,
                one,
                at,
                !there(meaning::value_of(q, fields[n].0@)),
            ),
    ensures
        lacked(old, of, fields, had.push(one), had_from.push(n), n + 1),
{
    reveal(lacked);
    let none = had.push(one);
    let from = had_from.push(n);
    assert forall|j: int, q: Asked, w: World, at: Scope|
        #![trigger old.fits(q, w, at), none[j]]
        0 <= j < none.len() && old.fits(q, w, at) implies true_when(
        w,
        none[j],
        at,
        !there(meaning::value_of(q, fields[from[j]].0@)),
    ) by {
        if j < had.len() {
            assert(none[j] == had[j]);
            assert(from[j] == had_from[j]);
        }
    }
    assert forall|i: int|
        0 <= i < n + 1 && needed(of).contains(#[trigger] fields[i].0@) implies from.contains(i) by {
        if i < n {
            let j = had_from.index_of(i);
            assert(from[j] == i);
        } else {
            assert(from[had_from.len() as int] == i);
        }
    }
}

proof fn lemma_all_lacked(
    old: Lower,
    of: Expr,
    fields: Seq<(String, bool)>,
    none: Seq<Predicate>,
    from: Seq<int>,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        lacked(old, of, fields, none, from, fields.len() as int),
        forall|name: Text| #[trigger] anywhere(of, named(name)) ==> listed_field(fields, name),
        old.fits(q, w, at),
    ensures
        exists|hold: Seq<bool>| #[trigger] each_holds(w, none, at, hold, lacks_one(q, needed(of))),
{
    reveal(lacks_one);
    reveal(lacked);
    let hold = Seq::new(none.len(), |j: int| !there(meaning::value_of(q, fields[from[j]].0@)));
    assert forall|i: int| 0 <= i < none.len() implies true_when(
        w,
        #[trigger] none[i],
        at,
        hold[i],
    ) by {
        assert(old.fits(q, w, at));
    }
    assert(lacks_one(q, needed(of)) == exists|i: int| 0 <= i < hold.len() && #[trigger] hold[i])
        by {
        if lacks_one(q, needed(of)) {
            let name = choose|n: Text| #[trigger]
                needed(of).contains(n) && !there(meaning::value_of(q, n));
            lemma_needed_named(of, name);
            assert(listed_field(fields, name));
            let i = choose|i: int| 0 <= i < fields.len() && (#[trigger] fields[i]).0@ == name;
            assert(needed(of).contains(fields[i].0@));
            let j = from.index_of(i);
            assert(hold[j]);
        }
        if exists|i: int| 0 <= i < hold.len() && #[trigger] hold[i] {
            let j = choose|i: int| 0 <= i < hold.len() && #[trigger] hold[i];
            assert(needed(of).contains(fields[from[j]].0@));
        }
    }
    assert(each_holds(w, none, at, hold, lacks_one(q, needed(of))));
}

/// `not` of `present` of what a term gives tells whether that is no value.
proof fn lemma_not_there(w: World, r: Predicate, present: Predicate, of: Term, at: Scope, v: Value)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(s) && says(
                present.formal(),
                *s,
            )),
        forall|p: means::Predicate| #[trigger]
            says(present.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(of.formal(), x) && empty == means::Choice::Set(false)),
        worth(w, of, at, v),
    ensures
        true_when(w, r, at, !there(v)),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        !there(v),
    ) by {
        let inner = *p->Not_0;
        assert(says(present.formal(), inner));
        lemma_not_present_tells(w, inner->Present_0, at, v);
    }
}

/// Whether an expression is a literal that has a value.
pub(super) open spec fn literal_stands(of: Expr) -> bool {
    literal_in(of) matches Some(w) && !(w is Null)
}

/// Such a one is a constant that has a value.
proof fn lemma_literals(q: Asked, of: Seq<&Expr>)
    ensures
        forall|i: int|
            0 <= i < of.len() && literal_stands(*of[i]) ==> !#[trigger] lacking(q, of, i),
{
    assert forall|i: int| 0 <= i < of.len() && literal_stands(*of[i]) implies !#[trigger] lacking(
        q,
        of,
        i,
    ) by {
        let one = *of[i];
        assert(!(one.says is Null));
    }
}

/// What names no field reads none.
proof fn lemma_no_reads(of: Expr)
    requires
        !names_a_field(of),
    ensures
        reads(of).len() == 0,
    decreases of,
{
    lemma_parts_smaller(of);
    match of.says {
        Says::Signed { of: x, .. } => lemma_no_reads(*x),
        Says::Math(first, rest) => {
            lemma_no_reads(*first);
            lemma_no_run_reads(rest@);
        },
        Says::Call { args, .. } => lemma_no_all_reads(args@),
        _ => {},
    }
}

proof fn lemma_no_all_reads(of: Seq<Expr>)
    requires
        !some_names(of),
    ensures
        all_reads(of).len() == 0,
    decreases of,
{
    if of.len() > 0 {
        lemma_no_all_reads(of.drop_last());
        lemma_no_reads(of.last());
    }
}

proof fn lemma_no_run_reads(of: Seq<(Calc, Expr)>)
    requires
        !run_names(of),
    ensures
        run_reads(of).len() == 0,
    decreases of,
{
    if of.len() > 0 {
        lemma_no_run_reads(of.drop_last());
        lemma_no_reads(of.last().1);
    }
}

/// A constant that reads no field has a value where the module computes one.
proof fn lemma_folded(q: Asked, of: Expr)
    requires
        !names_a_field(of),
        !(of.says is Null),
    ensures
        there(constant(q, of)) == there(worked(q, of, Seq::empty())),
{
    let none = Seq::new(reads(of).len(), |i: int| Value::Missing);
    lemma_no_reads(of);
    assert(none =~= Seq::<Value>::empty());
    if literal_in(of) is None && !stops(q, of, none, false) {
        lemma_computed_there(q, of, Seq::empty());
    }
}

/// The sign of a zero takes no value away.
proof fn lemma_zero_there(of: Value, minus: bool)
    ensures
        there(with_zero(of, minus)) == there(of),
    decreases of,
{
    let made = with_zero(of, minus);
    if let Value::List(items) = of {
        if items.len() == 0 {
            assert(items =~= Seq::empty());
            assert(one(of) == of);
        } else {
            assert(of != Value::List(Seq::empty())) by {
                assert(Seq::<Value>::empty().len() == 0);
            }
            if let Value::List(all) = one(of) {
                if all.len() > 0 {
                    assert(made matches Value::List(new) && new.len() == all.len());
                    assert(made != Value::List(Seq::empty())) by {
                        assert(Seq::<Value>::empty().len() == 0);
                    }
                }
            }
        }
    }
}

proof fn lemma_computed_there(q: Asked, of: Expr, picks: Seq<Value>)
    requires
        !stops(q, of, picks, false),
    ensures
        there(computed(q, of, picks)) == there(worked(q, of, picks)),
    decreases of,
{
    hide(with_zero);
    lemma_zero_there(worked(q, of, picks), false);
    lemma_zero_there(worked(q, of, picks), minus(q, of, picks));
    if literal_in(of) is None {
        if let Says::Signed { minus, of: x } = of.says {
            if !minus {
                lemma_computed_there(q, *x, picks);
            }
        }
    }
}

/// `present` of what a term gives tells whether that is a value.
pub(super) proof fn lemma_present_there(w: World, r: Predicate, of: Term, at: Scope, v: Value)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
                of.formal(),
                x,
            ) && empty == means::Choice::Set(false)),
        worth(w, of, at, v),
    ensures
        true_when(w, r, at, there(v)),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        there(v),
    ) by {
        lemma_present_tells(w, p->Present_0, at, v);
    }
}

} // verus!
