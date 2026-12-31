//! What a join gives, by what is known of its two sides: a number that is computed, two texts
//! put together, or for two fields one of the two.
use super::Val;
#[cfg(verus_keep_ghost)]
use super::reach::{number_in, sum_in};
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_side, lemma_types, may_be_text, side, told_both};
#[cfg(verus_keep_ghost)]
use super::{Meant, as_tested, told_val};
use crate::called::concat;
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, together};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says};
#[cfg(verus_keep_ghost)]
use crate::spl::compared::lemma_has_double;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::is_of;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::Ty;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::as_text_of;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::{concatenated, is_single, some, span, summed};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::Checked;
use crate::spl::table::Kind;
use crate::spl::time::{lasting, length};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_present_tells, tells, there, true_when, worth};
use crate::worked::{Work, only_where, work};
#[cfg(verus_keep_ghost)]
use crate::worked::{one_case, two_worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::all_texts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    Operation, arithmetic, divide, fraction, modulo, number, operand, ratio,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::joined;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Quotient, Whole};
use vstd::prelude::*;

/// The type that Splunk's check gives a value before there is a row, apart from the types it
/// may have when it runs ([`super::Types`]).
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::spl) enum Check {
    /// A name: a field, of any type.
    Field,
    /// Not sure.
    Any,
    /// A text.
    Str,
    /// A number.
    Num,
    /// `null()`.
    #[expect(
        dead_code,
        reason = "the functions that give it are not proved yet (#5244)"
    )]
    Null,
    /// The several texts of `split` and `mvzip`.
    #[expect(
        dead_code,
        reason = "the functions that give it are not proved yet (#5244)"
    )]
    Several,
}

verus! {

impl Check {
    /// The type it stands for.
    pub(in crate::spl) open spec fn says(self) -> Checked {
        match self {
            Check::Field => Checked::Field,
            Check::Any => Checked::Any,
            Check::Str => Checked::Str,
            Check::Num => Checked::Num,
            Check::Null => Checked::Null,
            Check::Several => Checked::Several,
        }
    }
}

} // verus!

verus! {

// ---- What the module's arithmetic gives of two sides
/// The operation of a sum or a difference.
pub(super) open spec fn operation(minus: bool) -> Operation {
    if minus {
        Operation::Subtract
    } else {
        Operation::Add
    }
}

/// Whether a value is no text that is written or made, so that it is a number where it
/// reads as one.
pub(super) open spec fn reads_as_number(of: Val) -> bool {
    !may_be_text(of)
}

/// A side as the module's arithmetic has it: the number the meaning finds, or none.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_number_side(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
        reads_as_number(of),
    ensures
        number(side(a)) == number_in(a),
        operand(side(a)) == number_in(a),
        number_in(a) matches Some(x) ==> (x is Int || x is Real) && number(x) == Some(x) && operand(
            x,
        ) == Some(x),
{
    lemma_side(of, w, at, a);
    if some(a.v) && !(a.v is List) {
        lemma_types(of, w, at, a);
        assert(listed(a.v)[0] == a.v);
    }
}

/// Two sides multiplied, or added as the numbers they are.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_plain_work(
    op: Operation,
    left: Val,
    right: Val,
    w: World,
    at: Scope,
    a: Meant,
    b: Meant,
)
    requires
        told_both(left, right, w, at, a, b),
        reads_as_number(left),
        reads_as_number(right),
    ensures
        arithmetic(op, side(a), side(b)) == match (number_in(a), number_in(b)) {
            (Some(x), Some(y)) => arithmetic(op, x, y),
            _ => Value::Missing,
        },
        divide(side(a), side(b), Quotient::Real) == match (number_in(a), number_in(b)) {
            (Some(x), Some(y)) => divide(x, y, Quotient::Real),
            _ => Value::Missing,
        },
        modulo(side(a), side(b), Whole::Floor) == match (number_in(a), number_in(b)) {
            (Some(x), Some(y)) => modulo(x, y, Whole::Floor),
            _ => Value::Missing,
        },
{
    hide(fraction);
    hide(ratio);
    lemma_number_side(left, w, at, a);
    lemma_number_side(right, w, at, b);
}

/// A time and a number of seconds: the time moved by them.
#[verifier::spinoff_prover]
proof fn lemma_moved(
    op: Operation,
    left: Val,
    right: Val,
    w: World,
    at: Scope,
    a: Meant,
    b: Meant,
    by: Value,
)
    requires
        told_both(left, right, w, at, a, b),
        left.kind is Time,
        !(right.kind is Time),
        reads_as_number(left),
        reads_as_number(right),
        by == (match number_in(b) {
            Some(y) => span(y),
            None => Value::Missing,
        }),
        !(op is Multiply),
    ensures
        arithmetic(op, a.v, by) == sum_in(op, a, b),
        op is Add ==> sum_in(op, b, a) == sum_in(op, a, b),
{
    lemma_number_side(left, w, at, a);
    lemma_number_side(right, w, at, b);
    if !(a.v is Missing) {
        assert(!(a.v is List));
        assert(listed(a.v)[0] == a.v);
        assert(is_of(left.kind, listed(a.v)[0]));
        lemma_types(left, w, at, a);
        lemma_side(left, w, at, a);
    }
    if !(b.v is Missing) && !(b.v is List) {
        assert(is_of(right.kind, listed(b.v)[0]));
    }
    assert(by is Duration || by is Missing);
}

/// What the meaning adds or takes away, where the module's numbers hold it.
#[verifier::spinoff_prover]
proof fn lemma_summed(op: Operation, a: Meant, b: Meant, x: Value, y: Value)
    requires
        number_in(a) == Some(x),
        number_in(b) == Some(y),
        !(sum_in(op, a, b) is Missing),
        op is Add || op is Subtract,
    ensures
        summed(op, a, b, x, y) == (Meant { v: sum_in(op, a, b), ty: Ty::Num }),
{
    hide(arithmetic);
}

} // verus!

/// A number of seconds as a length of time: nothing where a field is no number, for a module
/// reads `5m` as one.
#[expect(clippy::collapsible_if, reason = "Verus reads no `let` chain")]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        reads_as_number(*by) && !(by.kind is Time) ==> forall|w: World, at: Scope, b: Meant| #[trigger]
            told_val(*by, w, at, b) ==> worth(w, r, at, lasted(b)),
)]
pub(super) fn lasts(by: &Val) -> Term {
    if let Some(n) = by.whole_of {
        if (-9_000_000_000..=9_000_000_000).contains(&n) {
            let r = length(n);
            proof! {
                assert forall|w: World, at: Scope, b: Meant| #[trigger] told_val(*by, w, at, b) && reads_as_number(*by) implies worth(w, r, at, lasted(b)) by {
                    lemma_number_side(*by, w, at, b);
                    assert(worth(w, r, at, Value::Duration(n * 1_000_000_000)));
                }
            }
            return r;
        }
    }
    let of = by.plain();
    proof_decl! { let ghost given = of; }
    if matches!(by.kind, Kind::Num) {
        let r = lasting(of);
        proof! {
            assert forall|w: World, at: Scope, b: Meant| #[trigger] told_val(*by, w, at, b) && reads_as_number(*by) implies worth(w, r, at, lasted(b)) by {
                lemma_lasted(*by, w, at, b);
                assert(worth(w, given, at, side(b)));
            }
        }
        return r;
    }
    let r = lasting_where_number(of);
    proof! {
        assert forall|w: World, at: Scope, b: Meant| #[trigger] told_val(*by, w, at, b) && reads_as_number(*by) && !(by.kind is Time) implies worth(w, r, at, lasted(b)) by {
            lemma_lasted(*by, w, at, b);
            assert(worth(w, given, at, side(b)));
        }
    }
    r
}

verus! {

/// A number of seconds as a length of time, and nothing for what reads as no number.
spec fn seconds_long(v: Value) -> Value {
    if as_kind(v, crate::words::Kind::Real, None) is Missing {
        Value::Missing
    } else {
        as_kind(v, crate::words::Kind::Duration, Some(1_000_000_000int))
    }
}

/// A double is there, or it is nothing.
proof fn lemma_double_there(v: Value)
    ensures
        there(as_kind(v, crate::words::Kind::Real, None)) == !(as_kind(
            v,
            crate::words::Kind::Real,
            None,
        ) is Missing),
{
}

} // verus!

/// A number of seconds as a length of time, and nothing for what reads as no number.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, seconds_long(v)),
)]
fn lasting_where_number(of: Term) -> Term {
    let copy = of.again();
    proof_decl! { let ghost same = copy; }
    let read = as_a(copy, crate::words::Kind::Real, None);
    let sure = Predicate::present(read);
    let long = lasting(of);
    let r = only_where(sure, long);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, seconds_long(v)) by {
            let double = as_kind(v, crate::words::Kind::Real, None);
            assert(worth(w, same, at, v));
            assert(worth(w, read, at, double));
            lemma_double_there(v);
            let is = !(double is Missing);
            assert(true_when(w, sure, at, is)) by {
                assert forall|p: means::Predicate| #[trigger] says(sure.formal(), p) implies tells(w, p, at, is) by {
                    lemma_present_tells(w, p->Present_0, at, double);
                }
            }
            assert(one_case(w, sure, long, at, is, as_kind(v, crate::words::Kind::Duration, Some(1_000_000_000int))));
        }
    }
    r
}

/// The sum or the difference of two sides that are numbers: a time where one of them is a
/// time that the other moves.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        reads_as_number(*left) && reads_as_number(*right) ==> forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
            told_both(*left, *right, w, at, a, b) ==> worth(w, r, at, sum_in(operation(minus), a, b)),
)]
pub(super) fn sum(minus: bool, left: &Val, right: &Val) -> Term {
    let what = if minus { Work::Subtract } else { Work::Add };
    let (first, second) = (
        matches!(left.kind, Kind::Time),
        matches!(right.kind, Kind::Time),
    );
    if first && !second {
        let (time, by) = (left.term.again(), lasts(right));
        proof_decl! { let ghost given = (time, by); }
        let r = work(what, time, by);
        proof! {
            assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b) && reads_as_number(*left) && reads_as_number(*right)
                implies worth(w, r, at, sum_in(operation(minus), a, b)) by {
                lemma_moved(operation(minus), *left, *right, w, at, a, b, lasted(b));
                assert(two_worth(w, given.0, given.1, at, a.v, lasted(b)));
            }
        }
        return r;
    }
    if second && !first && !minus {
        let (time, by) = (right.term.again(), lasts(left));
        proof_decl! { let ghost given = (time, by); }
        let r = work(what, time, by);
        proof! {
            assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b) && reads_as_number(*left) && reads_as_number(*right)
                implies worth(w, r, at, sum_in(operation(minus), a, b)) by {
                assert(told_both(*right, *left, w, at, b, a));
                lemma_moved(Operation::Add, *right, *left, w, at, b, a, lasted(a));
                assert(two_worth(w, given.0, given.1, at, b.v, lasted(a)));
            }
        }
        return r;
    }
    let (one, other) = (left.plain(), right.plain());
    proof_decl! { let ghost given = (one, other); }
    let r = work(what, one, other);
    proof! {
        assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b) && reads_as_number(*left) && reads_as_number(*right)
            implies worth(w, r, at, sum_in(operation(minus), a, b)) by {
            lemma_side(*left, w, at, a);
            lemma_side(*right, w, at, b);
            lemma_plain_work(operation(minus), *left, *right, w, at, a, b);
            lemma_not_moved(operation(minus), *left, *right, w, at, a, b);
            assert(two_worth(w, given.0, given.1, at, side(a), side(b)));
        }
    }
    r
}

verus! {

/// The length of time that a number of seconds is.
pub(super) open spec fn lasted(b: Meant) -> Value {
    match number_in(b) {
        Some(y) => span(y),
        None => Value::Missing,
    }
}

/// A cast gives it of what reads as a number.
#[verifier::spinoff_prover]
proof fn lemma_lasted(of: Val, w: World, at: Scope, b: Meant)
    requires
        told_val(of, w, at, b),
        reads_as_number(of),
        !(of.kind is Time),
    ensures
        as_tested(of.kind, b.v) == side(b),
        lasted(b) == seconds_long(side(b)),
        of.kind is Num ==> lasted(b) == as_kind(
            side(b),
            crate::words::Kind::Duration,
            Some(1_000_000_000int),
        ),
        one(side(b)) == side(b),
{
    lemma_side(of, w, at, b);
    lemma_number_side(of, w, at, b);
    if let Some(Value::Int(n)) = number_in(b) {
        if opentide_semantics::text::fits(n) {
            lemma_has_double(n, 1);
        } else {
            assert(!opentide_semantics::text::fits(n * 1_000_000_000));
        }
    }
    if !(b.v is Missing) && !(b.v is List) {
        assert(listed(b.v)[0] == b.v);
        assert(is_of(of.kind, listed(b.v)[0]));
    }
}

/// Two times, or two numbers, are added as they are.
#[verifier::spinoff_prover]
proof fn lemma_not_moved(
    op: Operation,
    left: Val,
    right: Val,
    w: World,
    at: Scope,
    a: Meant,
    b: Meant,
)
    requires
        told_both(left, right, w, at, a, b),
        left.kind is Time ==> right.kind is Time || a.v is Missing,
        right.kind is Time && op is Add ==> left.kind is Time || b.v is Missing,
    ensures
        sum_in(op, a, b) == match (number_in(a), number_in(b)) {
            (Some(x), Some(y)) => arithmetic(op, x, y),
            _ => Value::Missing,
        },
{
    if some(a.v) && !(a.v is List) {
        assert(listed(a.v)[0] == a.v);
        assert(is_of(left.kind, listed(a.v)[0]));
    }
    if some(b.v) && !(b.v is List) {
        assert(listed(b.v)[0] == b.v);
        assert(is_of(right.kind, listed(b.v)[0]));
    }
}

} // verus!

/// The texts of two sides put together.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
            told_both(*left, *right, w, at, a, b) ==> worth(w, r, at, concatenated(a, b).v),
)]
pub(super) fn put_together(left: &Val, right: &Val) -> Term {
    let (one, other) = (left.plain(), right.plain());
    proof_decl! { let ghost given = (one, other); }
    let r = concat_two(one, other);
    proof! {
        assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b)
            implies worth(w, r, at, concatenated(a, b).v) by {
            lemma_as_side(*left, w, at, a);
            lemma_as_side(*right, w, at, b);
            assert(two_worth(w, given.0, given.1, at, side(a), side(b)));
            lemma_together(*left, *right, w, at, a, b);
        }
    }
    r
}

/// Two texts put together.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Value, b: Value| #[trigger] two_worth(w, one, other, at, a, b) ==> worth(w, r, at, together(seq![a, b], Seq::empty())),
)]
fn concat_two(one: Term, other: Term) -> Term {
    let parts = vec![one, other];
    proof_decl! { let ghost given = parts@; }
    let r = concat(parts);
    proof! {
        assert forall|w: World, at: Scope, a: Value, b: Value| #[trigger] two_worth(w, one, other, at, a, b)
            implies worth(w, r, at, together(seq![a, b], Seq::empty())) by {
            let values = seq![a, b];
            assert(all_worth(w, given, at, values)) by {
                assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], at, values[i]) by {
                    assert(i == 0 || i == 1);
                }
            }
        }
    }
    r
}

verus! {

/// What a side is tested as is what Splunk has.
proof fn lemma_as_side(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
    ensures
        as_tested(of.kind, a.v) == side(a),
        worth(w, of.term, at, a.v),
{
    lemma_side(of, w, at, a);
}

} // verus!

verus! {

/// A side has a text exactly where it is one value.
#[verifier::spinoff_prover]
proof fn lemma_text_side(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
    ensures
        as_text(side(a)) == (if is_single(a) {
            as_text_of(a)
        } else {
            None
        }),
{
    lemma_side(of, w, at, a);
}

/// Two texts put together are what the meaning says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_together(left: Val, right: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        told_both(left, right, w, at, a, b),
    ensures
        together(seq![side(a), side(b)], Seq::empty()) == concatenated(a, b).v,
{
    lemma_text_side(left, w, at, a);
    lemma_text_side(right, w, at, b);
    let values = seq![side(a), side(b)];
    assert(values.drop_last() =~= seq![side(a)]);
    assert(values.drop_last().drop_last() =~= Seq::empty());
    reveal_with_fuel(all_texts, 3);
    if let (Some(x), Some(y)) = (as_text(side(a)), as_text(side(b))) {
        let parts = all_texts(values)->0;
        assert(parts =~= seq![x, y]);
        assert(parts.drop_last() =~= seq![x]);
        reveal_with_fuel(joined, 3);
        assert(joined(parts, Seq::empty()) =~= x + y);
    }
}

} // verus!
