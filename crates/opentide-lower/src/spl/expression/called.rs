//! The calls of functions that are proved: `isnull`, `isnotnull`, `isnum`, `isstr`, `like`
//! with a pattern that is written, and `nullif`.
use super::addresses::{has_sign, within};
#[cfg(verus_keep_ghost)]
use super::addresses::{is_cidr, lemma_cidr_said, lemma_no_network_said};
#[cfg(verus_keep_ghost)]
use super::among::{is_among, told_among};
use super::bits::bits_of;
use super::boxed_calls::is_boxed;
#[cfg(verus_keep_ghost)]
use super::boxed_calls::lemma_boxed_only;
#[cfg(verus_keep_ghost)]
use super::called_said::{
    asks_one, calls_it, condition_of, is_question, lemma_argument_smaller,
    lemma_comparison_decided, lemma_condition_reached, lemma_condition_said,
    lemma_connective_decided, lemma_nullif_said, lemma_question_decided, lemma_sides_taken,
    opposite,
};
use super::choose::{choice_of, literal, null_value};
use super::extreme_calls::extreme_of;
#[cfg(verus_keep_ghost)]
use super::extremes_said::is_extreme;
use super::finds::matches;
#[cfg(verus_keep_ghost)]
use super::finds::{is_match, lemma_match_said};
use super::listed_calls::listed_of;
#[cfg(verus_keep_ghost)]
use super::listed_said::{is_appended, is_joined_by, is_list_call};
use super::looked_calls::looked_of;
#[cfg(verus_keep_ghost)]
use super::looked_said::is_looked;
use super::moved_calls::{moved_by, parsed_by};
#[cfg(verus_keep_ghost)]
use super::moved_said::{is_moved, is_parsed};
use super::number_calls::{how_of as number_of, pi_value};
#[cfg(verus_keep_ghost)]
use super::numbers_said::{found_apart, is_number_call};
#[cfg(verus_keep_ghost)]
use super::reach::{in_64, lemma_reach_parts, told_reach};
#[cfg(verus_keep_ghost)]
use super::said::{lemma_value_at, lemma_value_said_stays};
#[cfg(verus_keep_ghost)]
use super::sides::{
    lemma_no_list, lemma_side, lemma_types, may_be_number, may_be_text, side, told_both,
};
use super::text_calls::how_of;
#[cfg(verus_keep_ghost)]
use super::texts_said::is_text_call;
use super::timed_calls::dated_of;
#[cfg(verus_keep_ghost)]
use super::timed_said::is_dated;
use super::zipped_calls::zipped_by;
#[cfg(verus_keep_ghost)]
use super::zipped_said::is_zipped;
use super::{Made, Val, told_text};
#[cfg(verus_keep_ghost)]
use super::{
    Meant, as_tested, asked, compare_holds, cut_free, lemma_cut_free_chain, lemma_uncovered,
    made_said, told_covered, told_made, told_val,
};
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
use crate::cast::{as_a, number as to_number};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Constant, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::spl::compared::lemma_has_double;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::On;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::conditions::{is_number, is_string};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::{holds, some};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, as_number, as_text_of, unless_equal};
use crate::spl::plain::{Expr, Says, Sign};
use crate::spl::table::{Kind, Table};
use crate::spl::{Lowering, settled};
#[cfg(verus_keep_ghost)]
use crate::told::algebra::lemma_choose_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_all_tells, lemma_any_tells, lemma_constant_worth, lemma_literal_tells,
    lemma_not_present_tells, lemma_not_tells, lemma_present_tells, tells, there, true_when, worth,
};
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use crate::worked::one_case;
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::records::lemma_texts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed, one};
use vstd::prelude::*;

verus! {

/// Whether two conditions hold.
pub(super) open spec fn two_hold(
    w: World,
    a: Predicate,
    b: Predicate,
    at: Scope,
    first: bool,
    second: bool,
) -> bool {
    true_when(w, a, at, first) && true_when(w, b, at, second)
}

/// Whether there is one value: something, and no list.
pub(super) open spec fn is_one(a: Meant) -> bool {
    some(a.v) && !(a.v is List)
}

} // verus!
/// Whether one of two conditions holds.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, first: bool, second: bool| #[trigger]
            two_hold(w, a, b, at, first, second) ==> true_when(w, r, at, first || second),
)]
pub(super) fn either(a: Predicate, b: Predicate) -> Predicate {
    let parts = vec![a, b];
    proof_decl! { let ghost given = parts@; }
    let r = Predicate::some_of(parts);
    proof! {
        assert forall|w: World, at: Scope, first: bool, second: bool| #[trigger]
            two_hold(w, a, b, at, first, second) implies true_when(w, r, at, first || second) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, first || second) by {
                let ps = p->Any_0;
                let hold = seq![first, second];
                assert(given[0] == a && given[1] == b);
                assert(says(given[0].formal(), ps[0]) && says(given[1].formal(), ps[1]));
                lemma_any_tells(w, ps, at, hold);
                assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (first || second)) by {
                    assert(hold[0] == first && hold[1] == second);
                }
            }
        }
    }
    r
}

/// Whether both of two conditions hold.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, first: bool, second: bool| #[trigger]
            two_hold(w, a, b, at, first, second) ==> true_when(w, r, at, first && second),
)]
pub(super) fn both(a: Predicate, b: Predicate) -> Predicate {
    let parts = vec![a, b];
    proof_decl! { let ghost given = parts@; }
    let r = Predicate::all(parts);
    proof! {
        assert forall|w: World, at: Scope, first: bool, second: bool| #[trigger]
            two_hold(w, a, b, at, first, second) implies true_when(w, r, at, first && second) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, first && second) by {
                let ps = p->All_0;
                let hold = seq![first, second];
                assert(given[0] == a && given[1] == b);
                assert(says(given[0].formal(), ps[0]) && says(given[1].formal(), ps[1]));
                lemma_all_tells(w, ps, at, hold);
                assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (first && second)) by {
                    assert(hold[0] == first && hold[1] == second);
                }
            }
        }
    }
    r
}

/// Whether a term has a value, or none.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> true_when(w, r, at, there(v) == wanted),
)]
pub(super) fn is_there(of: Term, wanted: bool) -> Predicate {
    let bare = Predicate::present(of);
    proof_decl! { let ghost inner = bare; }
    let r = if wanted { bare } else { Predicate::not(bare) };
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies true_when(w, r, at, there(v) == wanted) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, there(v) == wanted) by {
                if wanted {
                    lemma_present_tells(w, p->Present_0, at, v);
                } else {
                    let q = *p->Not_0;
                    assert(says(inner.formal(), q));
                    lemma_not_present_tells(w, q->Present_0, at, v);
                }
            }
        }
    }
    r
}

/// A condition that always or never holds.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope| #[trigger] true_when(w, r, at, holds),
)]
pub(super) fn always(holds: bool) -> Predicate {
    let of = if holds { Truth::True } else { Truth::False };
    let r = Predicate::literal(of);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] true_when(w, r, at, holds) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, holds) by {
                lemma_literal_tells(w, of, at);
            }
        }
    }
    r
}

/// Nothing where a condition holds, and a value elsewhere.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, holds: bool, v: Value| #[trigger] one_case(w, when, then, at, holds, v)
            ==> worth(w, r, at, if holds { Value::Missing } else { v }),
)]
pub(super) fn unless(when: Predicate, then: Term) -> Term {
    let nothing = Constant::Missing;
    let none = Term::constant(nothing);
    proof_decl! { let ghost empty = none; }
    let cases = vec![(when, none)];
    proof_decl! { let ghost given = cases@; }
    let r = Term::choose(cases, Some(then));
    proof! {
        assert forall|w: World, at: Scope, holds: bool, v: Value| #[trigger] one_case(w, when, then, at, holds, v)
            implies worth(w, r, at, if holds { Value::Missing } else { v }) by {
            let u = if holds { Value::Missing } else { v };
            lemma_constant_worth(w, nothing, empty, at);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, u) by {
                let ps = x->Choose_0;
                let other = x->Choose_1;
                assert(given[0] == (when, empty));
                assert(says(when.formal(), ps[0].0) && says_term(empty.formal(), ps[0].1));
                assert(tells(w, ps[0].0, at, holds));
                assert(gives(w, ps[0].1, at, Value::Missing));
                assert(gives(w, *other->Some_0, at, v));
                lemma_choose_gives(w, ps, other, at, if holds { 0 } else { 1 }, seq![holds], u);
            }
        }
    }
    r
}

verus! {

/// A value has a text where it is one.
#[verifier::spinoff_prover]
proof fn lemma_text_there(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
    ensures
        there(as_kind(side(a), crate::words::Kind::Str, None)) == is_one(a),
{
    lemma_side(of, w, at, a);
    lemma_no_list(of, w, at, a);
}

/// A value is a number where it reads as one.
#[verifier::spinoff_prover]
proof fn lemma_number_there(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
        in_64(a),
    ensures
        there(as_kind(side(a), crate::words::Kind::Real, None)) == (is_one(a) && number(
            side(a),
        ) is Some),
{
    lemma_side(of, w, at, a);
    lemma_no_list(of, w, at, a);
    if let Some(Value::Int(n)) = number(side(a)) {
        lemma_has_double(n, 1);
    }
}

} // verus!
#[verus_verify]
impl Val {
    /// Whether it is one value.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*self, w, at, a) ==> true_when(w, r, at, is_one(a) == wanted),
    )]
    pub(super) fn is_single(&self, wanted: bool) -> Predicate {
        let of = self.plain();
        proof_decl! { let ghost own = of; }
        let text = as_a(of, crate::words::Kind::Str, None);
        proof_decl! { let ghost read = text; }
        let r = is_there(text, wanted);
        proof! {
            assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*self, w, at, a) implies true_when(w, r, at, is_one(a) == wanted) by {
                lemma_side(*self, w, at, a);
                assert(worth(w, own, at, as_tested(self.kind, a.v)));
                assert(worth(w, read, at, as_kind(side(a), crate::words::Kind::Str, None)));
                lemma_text_there(*self, w, at, a);
            }
        }
        r
    }

    /// Whether it is one value that reads as a number.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*self, w, at, a) && in_64(a) ==> true_when(w, r, at, is_one(a) && number(side(a)) is Some),
    )]
    fn reads_as_one(&self) -> Predicate {
        let of = self.plain();
        proof_decl! { let ghost own = of; }
        let read = to_number(of);
        proof_decl! { let ghost seen = read; }
        let r = is_there(read, true);
        proof! {
            assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*self, w, at, a) && in_64(a) implies true_when(w, r, at, is_one(a) && number(side(a)) is Some) by {
                lemma_side(*self, w, at, a);
                assert(worth(w, own, at, as_tested(self.kind, a.v)));
                assert(worth(w, seen, at, as_kind(side(a), crate::words::Kind::Real, None)));
                lemma_number_there(*self, w, at, a);
            }
        }
        r
    }
}

verus! {

// ---- `isnum` and `isstr`
/// The texts that are numbers to `isnum`, of a field.
spec fn unbounded(a: Meant) -> bool {
    let s = as_text_of(a);
    s == Some("Infinity"@) || s == Some("-Infinity"@) || s == Some("NaN"@)
}

/// What the values of [`Lowering::names_no_number`] are to the meaning.
spec fn three() -> Seq<Meant> {
    seq![
        Meant { v: Value::Str("Infinity"@), ty: Ty::Str },
        Meant { v: Value::Str("-Infinity"@), ty: Ty::Str },
        Meant { v: Value::Str("NaN"@), ty: Ty::Str },
    ]
}

/// A field that is one value is equal to a text where its text is that, for none of these
/// reads as a number.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_same_text(of: Val, w: World, at: Scope, a: Meant, s: Seq<char>)
    requires
        told_val(of, w, at, a),
        is_one(a),
        a.ty is Field,
    ensures
        compare_holds(Sign::Eq, a, Meant { v: Value::Str(s), ty: Ty::Str }) == (as_text_of(a)
            == Some(s)),
{
    lemma_no_list(of, w, at, a);
    assert(one(Value::Str(s)) == Value::Str(s));
    if let Some(t) = as_text_of(a) {
        lemma_texts(t, s);
    }
}

/// One value is among the three where its text is one of them.
#[verifier::spinoff_prover]
proof fn lemma_three(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
        is_one(a),
        a.ty is Field,
    ensures
        is_among(a, three()) == unbounded(a),
{
    hide(told_val);
    hide(is_one);
    hide(compare_holds);
    hide(as_text_of);
    let all = three();
    lemma_same_text(of, w, at, a, "Infinity"@);
    lemma_same_text(of, w, at, a, "-Infinity"@);
    lemma_same_text(of, w, at, a, "NaN"@);
    assert(compare_holds(Sign::Eq, a, all[0]) == (as_text_of(a) == Some("Infinity"@)));
    assert(compare_holds(Sign::Eq, a, all[1]) == (as_text_of(a) == Some("-Infinity"@)));
    assert(compare_holds(Sign::Eq, a, all[2]) == (as_text_of(a) == Some("NaN"@)));
}

/// Whether a value is a number to `isnum`.
#[verifier::spinoff_prover]
proof fn lemma_is_number(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
        !may_be_text(of),
    ensures
        !of.types.field ==> holds(is_number(a)) == is_one(a),
        a.ty is Field ==> holds(is_number(a)) == (is_one(a) && (number(side(a)) is Some
            || unbounded(a))),
{
    lemma_side(of, w, at, a);
    lemma_no_list(of, w, at, a);
    if is_one(a) {
        lemma_types(of, w, at, a);
    }
}

/// The same of a field, by the test of the three texts.
#[verifier::spinoff_prover]
proof fn lemma_field_number(of: Val, names: Seq<Val>, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
        of.types.field && !may_be_text(of) && !may_be_number(of),
        names.len() == 3,
        told_val(names[0], w, at, three()[0]),
        told_val(names[1], w, at, three()[1]),
        told_val(names[2], w, at, three()[2]),
    ensures
        told_among(of, names, w, at, a, three()),
        holds(is_number(a)) == ((is_one(a) && number(side(a)) is Some) || (is_one(a) && is_among(
            a,
            three(),
        ))),
        !of.list && is_among(a, three()) ==> is_one(a),
{
    hide(is_number);
    hide(as_text_of);
    let bs = three();
    assert forall|j: int| 0 <= j < bs.len() implies told_val(#[trigger] names[j], w, at, bs[j]) by {
        assert(j == 0 || j == 1 || j == 2);
    }
    lemma_no_list(of, w, at, a);
    lemma_is_number(of, w, at, a);
    if is_one(a) {
        lemma_types(of, w, at, a);
        lemma_three(of, w, at, a);
    } else {
        lemma_no_is_number(a);
    }
}

/// Nothing and a list are no number.
proof fn lemma_no_is_number(a: Meant)
    requires
        !is_one(a),
        one(a.v) == a.v,
    ensures
        !holds(is_number(a)),
{
}

/// No text that is written or made is one.
#[verifier::spinoff_prover]
proof fn lemma_no_number(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
        may_be_text(of) && !of.types.field && !may_be_number(of),
    ensures
        !holds(is_number(a)),
{
    lemma_no_list(of, w, at, a);
    if is_one(a) {
        lemma_types(of, w, at, a);
    }
}

/// Whether a value is a text to `isstr`.
#[verifier::spinoff_prover]
proof fn lemma_is_string(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
    ensures
        !may_be_number(of) ==> holds(is_string(a)) == is_one(a),
        may_be_number(of) && !of.types.field && !may_be_text(of) ==> !holds(is_string(a)),
{
    lemma_no_list(of, w, at, a);
    if is_one(a) {
        lemma_types(of, w, at, a);
    }
}

} // verus!
/// A text that the search writes, as a value.
#[verus_spec(r =>
    ensures
        r.kind is Str && !r.list && r.types == super::types_of(Kind::Str),
        forall|w: World, at: Scope| #[trigger] told_val(r, w, at, Meant { v: Value::Str(of@), ty: Ty::Str }),
)]
pub(super) fn a_text(of: &str) -> Val {
    let term = told_text(of);
    let r = Val::made(term, Kind::Str);
    proof! {
        let v = Value::Str(of@);
        assert(listed(v) == seq![v]);
        assert forall|w: World, at: Scope| #[trigger] told_val(r, w, at, Meant { v, ty: Ty::Str }) by {
            assert(worth(w, term, at, v));
        }
    }
    r
}

/// Whether a field is one value that reads as a number, or one of the three texts, by the test
/// of these.
#[verus_spec(r =>
    requires
        of.types.field && !may_be_text(*of) && !may_be_number(*of),
        three_texts@.len() == 3,
        forall|w: World, at: Scope| #[trigger] told_val(three_texts@[0], w, at, three()[0]),
        forall|w: World, at: Scope| #[trigger] told_val(three_texts@[1], w, at, three()[1]),
        forall|w: World, at: Scope| #[trigger] told_val(three_texts@[2], w, at, three()[2]),
    ensures
        (forall|w: World, at: Scope, a: Meant, bs: Seq<Meant>| #[trigger] told_among(*of, three_texts@, w, at, a, bs)
            ==> true_when(w, listed_in, at, is_among(a, bs))) ==> forall|w: World, at: Scope, a: Meant|
            #[trigger] told_val(*of, w, at, a) && in_64(a) ==> true_when(w, r, at, holds(is_number(a))),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract names the three texts")
)]
fn reads_or_named(of: &Val, three_texts: &[Val], listed_in: Predicate) -> Predicate {
    proof_decl! { let ghost among = listed_in; }
    let single = of.is_single(true);
    proof_decl! { let ghost one = single; }
    let named = if of.list {
        both(single, listed_in)
    } else {
        listed_in
    };
    let read = of.reads_as_one();
    let r = either(read, named);
    proof! {
        if forall|w: World, at: Scope, a: Meant, bs: Seq<Meant>| #[trigger] told_among(*of, three_texts@, w, at, a, bs)
            ==> true_when(w, among, at, is_among(a, bs)) {
            assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*of, w, at, a) && in_64(a)
                implies true_when(w, r, at, holds(is_number(a))) by {
                assert(told_val(three_texts@[0], w, at, three()[0]));
                assert(told_val(three_texts@[1], w, at, three()[1]));
                assert(told_val(three_texts@[2], w, at, three()[2]));
                lemma_field_number(*of, three_texts@, w, at, a);
                let (reads, one_of) = (is_one(a) && number(side(a)) is Some, is_among(a, three()));
                assert(true_when(w, among, at, one_of));
                if of.list {
                    assert(two_hold(w, one, among, at, is_one(a), one_of));
                }
                assert(two_hold(w, read, named, at, reads, is_one(a) && one_of));
            }
        }
    }
    r
}

#[verus_verify]
impl Lowering<'_> {
    /// `isnum(x)`: a field's text is a number where it reads as one, no text that a function
    /// made is one, and a number that is computed always is.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> forall|w: World, at: Scope, a: Meant|
                #[trigger] told_val(*of, w, at, a) && in_64(a) ==> true_when(w, r, at, holds(is_number(a))),
    )]
    fn is_number(&mut self, place: ByteSpan, of: &Val) -> Predicate {
        proof! { old(self).lemma_aside_self(); }
        if of.only_text() {
            let r = always(false);
            proof! {
                assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*of, w, at, a)
                    implies true_when(w, r, at, holds(is_number(a))) by {
                    lemma_no_number(*of, w, at, a);
                }
            }
            return r;
        }
        if of.textual() || of.numeric() && of.types.field {
            // Splunk goes by the type that the row's value has: a text of digits that a
            // function made is no number, and a field's is.
            self.guess(place);
            return of.reads_as_one();
        }
        if !of.types.field {
            let r = of.is_single(true);
            proof! {
                assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*of, w, at, a)
                    implies true_when(w, r, at, holds(is_number(a))) by {
                    lemma_is_number(*of, w, at, a);
                }
            }
            return r;
        }
        let names = vec![a_text("Infinity"), a_text("-Infinity"), a_text("NaN")];
        let among = self.one_of(place, of, &names);
        reads_or_named(of, &names, among)
    }

    /// `isstr(x)`: a field is a text too where it reads as a number, and no number that is
    /// computed is one.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> forall|w: World, at: Scope, a: Meant|
                #[trigger] told_val(*of, w, at, a) ==> true_when(w, r, at, holds(is_string(a))),
    )]
    fn is_text(&mut self, place: ByteSpan, of: &Val) -> Predicate {
        proof! { old(self).lemma_aside_self(); }
        let r = if of.only_number() {
            always(false)
        } else {
            if of.numeric() {
                self.guess(place);
            }
            of.is_single(true)
        };
        proof! {
            if cut_free(*self, *old(self)) {
                assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*of, w, at, a)
                    implies true_when(w, r, at, holds(is_string(a))) by {
                    lemma_is_string(*of, w, at, a);
                }
            }
        }
        r
    }
}

verus! {

// ---- `nullif`
/// Whether two values, each of which there is, are both lists or both none.
spec fn shape_is(x: Val, y: Val, a: Meant, b: Meant) -> bool {
    if !y.list {
        is_one(a)
    } else if !x.list {
        is_one(b)
    } else {
        is_one(a) == is_one(b)
    }
}

/// Two values are equal to `nullif` where `=` says so and both are lists or none is.
proof fn lemma_unless_equal(x: Val, y: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        told_both(x, y, w, at, a, b),
    ensures
        unless_equal(a, b).v == if same_to_nullif(x, y, a, b) {
            Value::Missing
        } else {
            a.v
        },
{
    reveal(same_to_nullif);
    lemma_no_list(x, w, at, a);
    lemma_no_list(y, w, at, b);
}

} // verus!
/// The test of [`shape_is`].
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*x, *y, w, at, a, b)
            ==> true_when(w, r, at, shape_is(*x, *y, a, b)),
)]
fn shape(x: &Val, y: &Val) -> Predicate {
    if !y.list {
        x.is_single(true)
    } else if !x.list {
        y.is_single(true)
    } else {
        alike(x, y)
    }
}

/// Whether two values are both one or both none.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*x, *y, w, at, a, b)
            ==> true_when(w, r, at, is_one(a) == is_one(b)),
)]
fn alike(x: &Val, y: &Val) -> Predicate {
    let (one, other) = (x.is_single(true), y.is_single(true));
    let (several, others) = (x.is_single(false), y.is_single(false));
    let single = both(one, other);
    let lists = both(several, others);
    let r = either(single, lists);
    proof! {
        assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*x, *y, w, at, a, b)
            implies true_when(w, r, at, is_one(a) == is_one(b)) by {
            assert(two_hold(w, one, other, at, is_one(a), is_one(b)));
            assert(two_hold(w, several, others, at, !is_one(a), !is_one(b)));
            assert(two_hold(w, single, lists, at, is_one(a) && is_one(b), !is_one(a) && !is_one(b)));
        }
    }
    r
}

verus! {

/// Whether two values are equal to `nullif`.
#[verifier::opaque]
spec fn same_to_nullif(x: Val, y: Val, a: Meant, b: Meant) -> bool {
    compare_holds(Sign::Eq, a, b) && ((x.list || y.list) ==> shape_is(x, y, a, b))
}

} // verus!
/// The test of [`same_to_nullif`], by the test of `=`.
#[verus_spec(r =>
    ensures
        (forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*x, *y, w, at, a, b)
            ==> true_when(w, equal, at, compare_holds(Sign::Eq, a, b))) ==> forall|w: World, at: Scope, a: Meant, b: Meant|
            #[trigger] told_both(*x, *y, w, at, a, b) ==> true_when(w, r, at, same_to_nullif(*x, *y, a, b)),
)]
fn same_shaped(x: &Val, y: &Val, equal: Predicate) -> Predicate {
    if !x.list && !y.list {
        proof! { reveal(same_to_nullif); }
        return equal;
    }
    let shaped = shape(x, y);
    let r = both(equal, shaped);
    proof! {
        if forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*x, *y, w, at, a, b)
            ==> true_when(w, equal, at, compare_holds(Sign::Eq, a, b)) {
            assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*x, *y, w, at, a, b)
                implies true_when(w, r, at, same_to_nullif(*x, *y, a, b)) by {
                reveal(same_to_nullif);
                assert(two_hold(w, equal, shaped, at, compare_holds(Sign::Eq, a, b), shape_is(*x, *y, a, b)));
            }
        }
    }
    r
}

/// The first of two values where they are not equal to `nullif`, by the test of `=`.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        (forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*x, *y, w, at, a, b)
            ==> true_when(w, equal, at, compare_holds(Sign::Eq, a, b))) ==> forall|w: World, at: Scope, a: Meant, b: Meant|
            #[trigger] told_both(*x, *y, w, at, a, b) ==> worth(w, r, at, unless_equal(a, b).v),
)]
fn first_unless(x: &Val, y: &Val, equal: Predicate) -> Term {
    proof_decl! { let ghost said = equal; }
    let same = same_shaped(x, y, equal);
    let first = x.term.again();
    proof_decl! { let ghost given = first; }
    let term = unless(same, first);
    proof! {
        if forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*x, *y, w, at, a, b)
            ==> true_when(w, said, at, compare_holds(Sign::Eq, a, b)) {
            assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*x, *y, w, at, a, b)
                implies worth(w, term, at, unless_equal(a, b).v) by {
                lemma_unless_equal(*x, *y, w, at, a, b);
                let holds = same_to_nullif(*x, *y, a, b);
                assert(worth(w, given, at, a.v));
                assert(one_case(w, same, given, at, holds, a.v));
            }
        }
    }
    term
}

#[verus_verify]
impl Lowering<'_> {
    /// `nullif(a, b)`: nothing where the two are equal, else the first. A list is never equal
    /// to one value here.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            r.kind == x.kind && r.list == x.list && r.types == x.types && r.check == x.check && r.whole_of is None,
            plainly(r.term.formal()),
            cut_free(*final(self), *old(self)) ==> forall|w: World, at: Scope, a: Meant, b: Meant|
                #[trigger] told_both(*x, *y, w, at, a, b) ==> worth(w, r.term, at, unless_equal(a, b).v),
    )]
    fn unless_same(&mut self, place: ByteSpan, x: &Val, y: &Val) -> Val {
        let same = self.compare(place, Sign::Eq, x, y);
        let term = first_unless(x, y, same);
        Val {
            term,
            kind: x.kind,
            list: x.list,
            types: x.types,
            check: x.check,
            whole: x.whole,
            whole_of: None,
        }
    }
}

/// The conditions of one argument that are proved.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Asks {
    Null,
    NotNull,
    Number,
    Text,
}

verus! {

impl Asks {
    /// The function's name.
    spec fn name(self) -> Seq<char> {
        match self {
            Asks::Null => "isnull"@,
            Asks::NotNull => "isnotnull"@,
            Asks::Number => "isnum"@,
            Asks::Text => "isstr"@,
        }
    }
}

} // verus!
/// The condition that a function of this name is.
#[verus_spec(r =>
    ensures
        r matches Some(it) ==> name@ == it.name(),
        r is None ==> !asks_one(name@),
)]
fn asked_of_one(name: &str) -> Option<Asks> {
    if name == "isnull" {
        Some(Asks::Null)
    } else if name == "isnotnull" {
        Some(Asks::NotNull)
    } else if name == "isnum" {
        Some(Asks::Number)
    } else if name == "isstr" {
        Some(Asks::Text)
    } else {
        None
    }
}

/// Whether an expression is a call that is always true or false, whatever it is asked of.
#[verus_spec(r =>
    ensures
        r ==> is_question(*of),
)]
fn is_decided(of: &Expr) -> bool {
    let Says::Call(name, args) = &of.says else {
        return false;
    };
    if args.is_empty() {
        proof! { assert(args@ =~= Seq::empty()); }
        return name.as_str() == "true" || name.as_str() == "false";
    }
    if args.len() == 1 {
        proof! { assert(args@ =~= seq![args@[0]]); }
        return asked_of_one(name.as_str()).is_some();
    }
    false
}

/// Whether an expression is a text that is written and not empty.
#[verus_spec(r =>
    ensures
        r == (of.says matches Says::Text(text) && text@.len() > 0),
)]
fn writes_some(of: &Expr) -> bool {
    match &of.says {
        Says::Text(text) => !text.is_empty(),
        _ => false,
    }
}

/// The name of `isnotnull` or `isnull`.
#[verus_spec(r => ensures r@ == if wanted { "isnotnull"@ } else { "isnull"@ })]
fn null_name(wanted: bool) -> &'static str {
    if wanted { "isnotnull" } else { "isnull" }
}

/// The sign that says the opposite.
#[verus_spec(r => ensures r == opposite(sign))]
fn turned(sign: Sign) -> Sign {
    match sign {
        Sign::Eq => Sign::Ne,
        Sign::Ne => Sign::Eq,
        Sign::Lt => Sign::Ge,
        Sign::Ge => Sign::Lt,
        Sign::Gt => Sign::Le,
        Sign::Le => Sign::Gt,
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// A call of a function: those that are proved here, and the others ([`Lowering::call`]).
    #[verus_spec(r =>
        requires
            of.says matches Says::Call(..),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
        decreases *of, 3int,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::too_many_lines,
            reason = "one list of the calls that are proved"
        )
    )]
    pub(super) fn call_arm(&mut self, of: &Expr, table: &Table) -> Made {
        let Says::Call(name, args) = &of.says else {
            proof! {
                assert(false);
                old(self).lemma_aside_self();
            }
            return Made::Value(Val::whole(0));
        };
        if let Some(how) = choice_of(name.as_str(), args.len()) {
            return Made::Value(self.choose_call(of, how, args.as_slice(), table));
        }
        if args.is_empty() {
            proof! { assert(args@ =~= Seq::empty()); }
            if name.as_str() == "null" {
                return Made::Value(null_value(of));
            }
            if name.as_str() == "true" {
                return Made::Test(literal(of, true));
            }
            if name.as_str() == "false" {
                return Made::Test(literal(of, false));
            }
            if name.as_str() == "pi" {
                return Made::Value(pi_value(of));
            }
        }
        if args.len() == 1 {
            proof! { assert(args@ =~= seq![args@[0]]); }
            if let Some(asks) = asked_of_one(name.as_str()) {
                return Made::Test(self.asks_call(of, asks, &args[0], table));
            }
            if name.as_str() == "isint" {
                return Made::Test(self.whole_call(of, &args[0], table));
            }
        }
        if args.len() == 2 {
            proof! { assert(args@ =~= seq![args@[0], args@[1]]); }
            if name.as_str() == "nullif" {
                return Made::Value(self.nullif_call(of, &args[0], &args[1], table));
            }
            if let Some(how) = bits_of(name.as_str()) {
                return Made::Value(self.bits_call(of, how, args.as_slice(), table));
            }
            if name.as_str() == "atan2" {
                return Made::Value(self.angle_call(of, &args[0], &args[1], table));
            }
            if name.as_str() == "like" && matches!(args[1].says, Says::Text(_)) {
                return Made::Test(self.like_call(of, &args[0], &args[1], table));
            }
            if name.as_str() == "match" && matches!(args[1].says, Says::Text(_)) {
                return Made::Test(self.match_call(of, &args[0], &args[1], table));
            }
            if name.as_str() == "cidrmatch" && matches!(args[0].says, Says::Text(_)) {
                return Made::Test(self.cidr_call(of, &args[0], &args[1], table));
            }
            if name.as_str() == "split" && writes_some(&args[1]) {
                return Made::Value(self.split_call(of, args.as_slice(), table));
            }
        }
        if args.len() >= 2 && name.as_str() == "in" {
            return Made::Test(self.in_call(of, args.as_slice(), table));
        }
        if let Some(r) = self.value_call(of, table) {
            return Made::Value(r);
        }
        if is_boxed(name.as_str()) {
            proof! { lemma_boxed_only(name@, args@); }
            return self.boxed_call(of, name.as_str(), args.as_slice(), table);
        }
        proof_decl! { let ghost start = *self; }
        proof! { old(self).lemma_aside_self(); }
        let replaced = if name.as_str() == "replace" {
            self.replace_call(of, table)
        } else {
            None
        };
        if let Some(r) = replaced {
            return Made::Value(r);
        }
        if name.as_str() == "now" && args.is_empty() {
            return Made::Value(self.now_call(of, args.as_slice(), table));
        }
        if args.len() == 1 && name.as_str() == "tostring" {
            proof! { assert(args@ =~= seq![args@[0]]); }
            if let Some(r) = self.shown_call(of, &args[0], table) {
                return Made::Value(r);
            }
        }
        proof! {
            letters!["isnull" "isnotnull" "isnum" "isstr" "like" "nullif" "null" "true" "false" "tostring" "match" "cidrmatch" "replace" "split" "in" "mvappend" "now" "mvfilter" "mvmap" "mvzip"];
            if !(name@ == "tostring"@ && args@.len() == 1) && name@ != "replace"@ {
                lemma_uncovered(start, *table, *of);
            }
        }
        proof_decl! { let ghost before = *self; }
        let r = self.call(name, args, of, table);
        proof! {
            self.lemma_aside_trans(before, start);
            if cut_free(*self, start) {
                lemma_cut_free_chain(start, before, *self);
            }
        }
        r
    }

    /// A call of a function that gives a value and is found by its name and by what is
    /// written: those of texts, of one number and of lists, `min`, `max` and
    /// those of times.
    #[verus_spec(r =>
        requires
            of.says matches Says::Call(..),
        ensures
            final(self).stays_but_aside(*old(self)),
            r matches Some(v) ==> cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(v)),
            r is None ==> *final(self) == *old(self) && (of.says matches Says::Call(name, args)
                ==> !is_text_call(name@, args@) && !is_extreme(name@, args@) && (is_number_call(name@, args@)
                ==> found_apart(name@, args@)) && !is_list_call(name@, args@) && !is_joined_by(name@, args@) && !is_appended(name@, args@) && !is_dated(name@, args@) && !is_moved(name@, args@) && !is_parsed(name@, args@) && !is_looked(name@, args@) && !is_zipped(name@, args@)),
        decreases *of, 2int,
    )]
    fn value_call(&mut self, of: &Expr, table: &Table) -> Option<Val> {
        let Says::Call(name, args) = &of.says else {
            proof! { old(self).lemma_aside_self(); }
            return None;
        };
        if let Some(how) = how_of(name.as_str(), args.as_slice()) {
            return Some(self.text_call(of, how, &args[0], table));
        }
        if let Some(greatest) = extreme_of(name.as_str(), args.len()) {
            return Some(self.extreme_call(of, greatest, args.as_slice(), table));
        }
        if let Some(how) = number_of(name.as_str(), args.as_slice()) {
            return Some(self.number_call(of, how, &args[0], table));
        }
        if let Some(how) = listed_of(name.as_str(), args.as_slice()) {
            return Some(self.list_call(of, how, &args[0], table));
        }
        if name.as_str() == "mvjoin" && args.len() == 2 {
            return Some(self.join_call(of, &args[0], &args[1], table));
        }
        if name.as_str() == "mvappend" && args.len() >= 2 {
            return Some(self.append_call(of, args.as_slice(), table));
        }
        if let Some(by) = zipped_by(name.as_str(), args.as_slice()) {
            return Some(self.zip_call(of, args.as_slice(), by, table));
        }
        if let Some(format) = dated_of(name.as_str(), args.as_slice()) {
            return Some(self.date_call(of, args.as_slice(), &format, table));
        }
        if let Some(modifier) = moved_by(name.as_str(), args.as_slice()) {
            return Some(self.moved_call(of, args.as_slice(), modifier, table));
        }
        if let Some(format) = parsed_by(name.as_str(), args.as_slice()) {
            return Some(self.parsed_call(of, args.as_slice(), format, table));
        }
        if let Some(list) = looked_of(name.as_str(), args.as_slice()) {
            return Some(self.looked_call(of, args.as_slice(), list, table));
        }
        proof! { old(self).lemma_aside_self(); }
        None
    }

    /// `isnull(x)` and the others that ask one thing of a value.
    #[verus_spec(r =>
        requires
            calls_it(*of, asks.name(), seq![*x]),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Test(r)),
        decreases *of, 1int,
    )]
    fn asks_call(&mut self, of: &Expr, asks: Asks, x: &Expr, table: &Table) -> Predicate {
        proof! {
            letters!["isnull" "isnotnull" "isnum" "isstr" "like" "nullif"];
            lemma_argument_smaller(*of, 0);
        }
        if matches!(asks, Asks::Null | Asks::NotNull) {
            return self.null_call(of, matches!(asks, Asks::NotNull), x, table);
        }
        let value = self.value(x, table);
        proof_decl! { let ghost before = *self; }
        let number = matches!(asks, Asks::Number);
        if number && value.only_text() || !number && value.only_number() {
            self.needless(x, "what is no field has one type, whatever it says");
        }
        proof_decl! { let ghost noted = *self; }
        let r = if number {
            self.is_number(of.at.span, &value)
        } else {
            self.is_text(of.at.span, &value)
        };
        proof! {
            before.lemma_aside_self();
            noted.lemma_aside_trans(before, *old(self));
            self.lemma_aside_trans(noted, *old(self));
            if cut_free(*self, *old(self)) {
                lemma_cut_free_chain(*old(self), noted, *self);
                lemma_cut_free_chain(*old(self), before, noted);
                lemma_condition_said(*old(self), *table, *of, asks.name(), seq![*x], value, r);
            }
        }
        r
    }

    /// `isnull(x)` and `isnotnull(x)`. A condition that is undecided is nothing, as
    /// `isnull(n=5)` where `n` reads as no number.
    #[verus_spec(r =>
        requires
            calls_it(*of, if wanted { "isnotnull"@ } else { "isnull"@ }, seq![*x]),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Test(r)),
        decreases *of, 0int,
    )]
    fn null_call(&mut self, of: &Expr, wanted: bool, x: &Expr, table: &Table) -> Predicate {
        proof_decl! { let ghost name = if wanted { "isnotnull"@ } else { "isnull"@ }; }
        proof_decl! { let ghost start = *self; }
        proof! {
            letters!["isnull" "isnotnull" "nullif"];
            lemma_argument_smaller(*of, 0);
            old(self).lemma_aside_self();
        }
        match &x.says {
            Says::All(_) | Says::Any(_) | Says::Xor(..) | Says::Not(_) => {
                self.needless(x, "`AND`, `OR`, `XOR` and `NOT` are always true or false");
                let r = always(wanted);
                proof! {
                    assert forall|on: On, w: World, at: Scope| #[trigger] asked(start, *table, on, w, at) && told_reach(on, *x)
                        implies true_when(w, r, at, holds(condition_of(name, told_made(on, *x), seq![*x]))) by {
                        lemma_connective_decided(on, *x);
                    }
                    lemma_condition_reached(start, *table, *of, name, seq![*x], r);
                }
                r
            }
            Says::Compare(..) => self.null_comparison(of, wanted, x, table),
            _ if is_decided(x) => {
                let r = always(wanted);
                proof! {
                    assert forall|on: On, w: World, at: Scope| #[trigger] asked(start, *table, on, w, at) && told_reach(on, *x)
                        implies true_when(w, r, at, holds(condition_of(name, told_made(on, *x), seq![*x]))) by {
                        lemma_question_decided(on, *x);
                    }
                    lemma_condition_reached(start, *table, *of, name, seq![*x], r);
                }
                r
            }
            _ => match self.made(x, table) {
                Made::Value(made) => {
                    proof_decl! { let ghost bare = made; }
                    let value = Val {
                        term: made.term.at(x.outer.span, &x.outer.via),
                        kind: made.kind,
                        list: made.list,
                        types: made.types,
                        check: made.check,
                        whole: made.whole,
                        whole_of: made.whole_of,
                    };
                    let given = value.plain();
                    proof_decl! { let ghost own = given; }
                    let r = is_there(given, wanted);
                    proof! {
                        if cut_free(*self, start) {
                            lemma_value_at(start, *table, *x, bare, value);
                            assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(value, w, at, a)
                                implies true_when(w, r, at, holds(condition_of(name, a, seq![*x]))) by {
                                lemma_side(value, w, at, a);
                                assert(worth(w, own, at, as_tested(value.kind, a.v)));
                            }
                            lemma_condition_said(start, *table, *of, name, seq![*x], value, r);
                        }
                    }
                    r
                }
                Made::Test(test) => {
                    // Only Splunk says where another condition is undecided.
                    proof_decl! { let ghost before = *self; }
                    self.guess(of.at.span);
                    proof! {
                        self.lemma_aside_trans(before, start);
                        before.lemma_aside_cuts(start);
                    }
                    let args = vec![Argument::Of(Term::bool(test))];
                    self.unsure(settled(Boxed::new(
                        null_name(wanted),
                        Why::Unsupported,
                        args,
                    )))
                }
            },
        }
    }

    /// `isnull(a=b)` and `isnotnull(a=b)`: a comparison is there where it or its opposite holds.
    #[verus_spec(r =>
        requires
            calls_it(*of, if wanted { "isnotnull"@ } else { "isnull"@ }, seq![*x]),
            x.says is Compare,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Test(r)),
        decreases *x, 4int,
    )]
    fn null_comparison(&mut self, of: &Expr, wanted: bool, x: &Expr, table: &Table) -> Predicate {
        proof_decl! { let ghost name = if wanted { "isnotnull"@ } else { "isnull"@ }; }
        proof_decl! { let ghost start = *self; }
        proof! { old(self).lemma_aside_self(); }
        let Says::Compare(sign, _, left, right) = &x.says else {
            proof! { assert(false); }
            return always(false);
        };
        let tested = self.value(left, table);
        proof_decl! { let ghost first = *self; }
        let value = self.value(right, table);
        proof_decl! { let ghost second = *self; }
        if super::is_too_large_twice(tested.term.draft(), value.term.draft()) {
            // Both sides are written twice below, which doubles with each call within one.
            self.session.too_large(of.at.span);
            proof! {
                self.lemma_aside_large(second);
                second.lemma_aside_trans(first, start);
                self.lemma_aside_trans(second, start);
            }
            let args = vec![Argument::Row];
            return self.unsure(Boxed::new(null_name(wanted), Why::Unsupported, args));
        }
        let one = self.compare(x.at.span, *sign, &tested, &value);
        proof_decl! { let ghost third = *self; }
        let other = self.compare(x.at.span, turned(*sign), &tested, &value);
        let decided = either(one, other);
        proof_decl! { let ghost bare = decided; }
        let r = if wanted { decided } else { not_so(decided) };
        proof! {
            second.lemma_aside_trans(first, start);
            third.lemma_aside_trans(second, start);
            self.lemma_aside_trans(third, start);
            if cut_free(*self, start) {
                lemma_cut_free_chain(start, third, *self);
                lemma_cut_free_chain(start, second, third);
                lemma_cut_free_chain(start, first, second);
                lemma_value_said_stays(first, start, *table, **right, value);
                let cols = table.layout(start.elements());
                if told_covered(cols, *x) {
                    lemma_sides_taken(cols, *x, **left, **right);
                }
                assert forall|on: On, w: World, at: Scope| told_covered(cols, *x) && #[trigger] asked(start, *table, on, w, at)
                    && told_reach(on, *x) implies true_when(w, r, at, holds(condition_of(name, told_made(on, *x), seq![*x]))) by {
                    let (a, b) = (told_made(on, **left), told_made(on, **right));
                    lemma_reach_parts(on, *x);
                    assert(told_both(tested, value, w, at, a, b));
                    assert(two_hold(w, one, other, at, compare_holds(*sign, a, b), compare_holds(opposite(*sign), a, b)));
                    lemma_comparison_decided(on, *x, *sign, **left, **right);
                    assert(true_when(w, bare, at, some(told_made(on, *x).v)));
                }
                lemma_condition_reached(start, *table, *of, name, seq![*x], r);
            }
        }
        r
    }

    /// `like(x, "a%")`, which is `x LIKE "a%"`.
    #[verus_spec(r =>
        requires
            calls_it(*of, "like"@, seq![*x, *y]),
            y.says is Text,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Test(r)),
        decreases *of, 1int,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the expression")
    )]
    fn like_call(&mut self, of: &Expr, x: &Expr, y: &Expr, table: &Table) -> Predicate {
        proof! {
            letters!["isnull" "isnotnull" "isnum" "isstr" "like" "nullif"];
            lemma_argument_smaller(*of, 0);
        }
        let tested = self.value(x, table);
        let Says::Text(pattern) = &y.says else {
            proof! { assert(false); }
            return always(false);
        };
        let r = tested.like(pattern);
        proof! {
            if cut_free(*self, *old(self)) {
                lemma_condition_said(*old(self), *table, *of, "like"@, seq![*x, *y], tested, r);
            }
        }
        r
    }

    /// `match(x, "a+")`.
    #[verus_spec(r =>
        requires
            calls_it(*of, "match"@, seq![*x, *y]),
            y.says is Text,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Test(r)),
        decreases *of, 1int,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the expression")
    )]
    fn match_call(&mut self, of: &Expr, x: &Expr, y: &Expr, table: &Table) -> Predicate {
        proof! { lemma_argument_smaller(*of, 0); }
        let tested = self.value(x, table);
        let Says::Text(pattern) = &y.says else {
            proof! { assert(false); }
            return always(false);
        };
        let own = tested.plain();
        proof_decl! { let ghost term = own; }
        let r = matches(own, pattern);
        proof! {
            if cut_free(*self, *old(self)) {
                if is_match("match"@, seq![*x, *y]) {
                    lemma_match_said(*old(self), *table, *of, *x, *y, pattern@, tested, term, r);
                } else {
                    letters!["isnull" "isnotnull" "isnum" "isstr" "like" "nullif" "null" "true" "false" "tostring" "match" "cidrmatch" "mvcount" "mvindex" "mvjoin" "mvsort" "mvdedup" "mvfind" "mvappend" "strftime" "relative_time" "now" "strptime" "mvfilter" "mvmap" "mvzip"];
                    lemma_uncovered(*old(self), *table, *of);
                }
            }
        }
        r
    }

    /// `cidrmatch("10.0.0.0/8", y)`.
    #[verus_spec(r =>
        requires
            calls_it(*of, "cidrmatch"@, seq![*x, *y]),
            x.says is Text,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Test(r)),
        decreases *of, 1int,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the expression")
    )]
    fn cidr_call(&mut self, of: &Expr, x: &Expr, y: &Expr, table: &Table) -> Predicate {
        proof! { lemma_argument_smaller(*of, 1); }
        let Says::Text(network) = &x.says else {
            proof! {
                assert(false);
                old(self).lemma_aside_self();
            }
            return always(false);
        };
        if !has_sign(network, '/') {
            self.needless(y, "no address is in what is no network");
            let r = always(false);
            proof! { lemma_no_network_said(*old(self), *table, *of, *x, *y, network@, r); }
            return r;
        }
        let tested = self.value(y, table);
        let own = tested.plain();
        proof_decl! { let ghost term = own; }
        let r = within(own, network);
        proof! {
            if cut_free(*self, *old(self)) {
                if is_cidr("cidrmatch"@, seq![*x, *y]) {
                    lemma_cidr_said(*old(self), *table, *of, *x, *y, network@, tested, term, r);
                } else {
                    letters!["isnull" "isnotnull" "isnum" "isstr" "like" "nullif" "null" "true" "false" "tostring" "match" "cidrmatch" "mvcount" "mvindex" "mvjoin" "mvsort" "mvdedup" "mvfind" "mvappend" "strftime" "relative_time" "now" "strptime" "mvfilter" "mvmap" "mvzip"];
                    lemma_uncovered(*old(self), *table, *of);
                }
            }
        }
        r
    }

    /// `nullif(x, y)`.
    #[verus_spec(r =>
        requires
            calls_it(*of, "nullif"@, seq![*x, *y]),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    fn nullif_call(&mut self, of: &Expr, x: &Expr, y: &Expr, table: &Table) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! {
            lemma_argument_smaller(*of, 0);
            lemma_argument_smaller(*of, 1);
        }
        let one = self.value(x, table);
        proof_decl! { let ghost first = *self; }
        let other = self.value(y, table);
        proof_decl! { let ghost second = *self; }
        let r = self.unless_same(of.at.span, &one, &other);
        proof_decl! { let ghost third = *self; }
        proof! {
            second.lemma_aside_trans(first, start);
            third.lemma_aside_trans(second, start);
            if cut_free(third, start) {
                lemma_cut_free_chain(start, second, third);
                lemma_cut_free_chain(start, first, second);
                lemma_value_said_stays(first, start, *table, *y, other);
                lemma_nullif_said(start, *table, *of, seq![*x, *y], one, other, r);
            }
        }
        self.if_not_too_large(of, r, table)
    }
}

/// Not what a condition says, which is settled first.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, holds: bool| #[trigger] true_when(w, of, at, holds) ==> true_when(w, r, at, !holds),
)]
pub(super) fn not_so(of: Predicate) -> Predicate {
    let inner = Predicate::settle(of);
    proof_decl! { let ghost settled = inner; }
    let r = Predicate::not(inner);
    proof! {
        assert forall|w: World, at: Scope, holds: bool| #[trigger] true_when(w, of, at, holds) implies true_when(w, r, at, !holds) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, !holds) by {
                let q = *p->Not_0;
                assert(says(settled.formal(), q));
                let s = *q->Settle_0;
                assert(says(of.formal(), s));
                lemma_not_tells(w, s, at, holds);
            }
        }
    }
    r
}
