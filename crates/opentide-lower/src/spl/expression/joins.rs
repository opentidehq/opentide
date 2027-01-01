//! Two values with a join between them, as the operands of a chain are joined one after the
//! other.
//!
//! `+` goes by the types its two sides have in a row: two numbers are added, and two fields
//! that are not both numbers are put together. What such a sum is, is kept in two parts (its
//! number and its text), so that the next join of the chain can go by them too.
use super::sums::{Check, put_together, sum};
use super::{Types, Val, is_too_large_twice};
use crate::cast::as_a;
use crate::form::{Argument, Boxed, Constant, Predicate, Term, Why};
use crate::spl::Lowering;
use crate::spl::plain::{Join, Sign};
use crate::spl::table::{Kind, seconds};
use crate::worked::{Work, first_there, only_where, work};
use opentide_core::ByteSpan;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::reach::{negates, number_in, reaches, sum_in};
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_side, lemma_types, may_be_number, may_be_text, side, told_both};
#[cfg(verus_keep_ghost)]
use super::sums::{lemma_number_side, lemma_plain_work, operation, reads_as_number};
#[cfg(verus_keep_ghost)]
use super::{Meant, compare_holds, cut_free, lemma_cut_free_chain, told_val};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::spl::compared::lemma_has_seconds;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::Ty;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::{
    added, binds, concatenated, is_single, joined_by, negated, nothing, some, worked,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{column, join_column, join_type};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{is_of, is_time, plain as as_splunk_has};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_not_present_tells, tells, there, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::worked::{one_case, two_worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    Operation, arithmetic, divide, fraction, int_value, modulo, real_value,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Quotient, Whole};

/// What some operands of a chain give when they are joined.
#[verus_verify]
pub(super) struct Sum {
    /// It as a value.
    pub val: Val,
    /// Its number and its text, where only a row says which of the two it is.
    pub parts: Option<(Val, Val)>,
    /// Whether it may be a time that `val` has as its seconds, for Splunk's check does not
    /// know it to be one: what is added to it would be rounded another way.
    pub timed: bool,
}

verus! {

/// What the meaning makes, as a column of a kind has it: a time as its seconds where the kind
/// is not one of times.
pub(super) open spec fn seen(kind: Kind, m: Meant) -> Meant {
    if kind is Time {
        m
    } else {
        Meant {
            v: match m.v {
                Value::List(items) => Value::List(items.map_values(|v: Value| as_splunk_has(v))),
                _ => as_splunk_has(m.v),
            },
            ty: m.ty,
        }
    }
}

/// It where it is a number.
pub(super) open spec fn number_of(m: Meant) -> Meant {
    if m.ty is Num {
        m
    } else {
        nothing()
    }
}

/// It where it is a text that is made.
pub(super) open spec fn text_of(m: Meant) -> Meant {
    if m.ty is Str {
        m
    } else {
        nothing()
    }
}

/// Whether a sum is what the meaning's `m` is at a row.
pub(super) open spec fn told_sum(of: Sum, w: World, at: Scope, m: Meant) -> bool {
    &&& told_val(of.val, w, at, seen(of.val.kind, m))
    &&& !of.timed ==> seen(of.val.kind, m) == m
    &&& of.parts matches Some((number, text)) ==> !of.timed && !(m.ty is Field) && told_val(
        number,
        w,
        at,
        number_of(m),
    ) && told_val(text, w, at, text_of(m)) && !(m.v is Ip)
}

/// What is known of the parts of a sum: a number and a text, and neither of times.
pub(super) open spec fn well_split(of: Sum) -> bool {
    of.parts matches Some((number, text)) ==> {
        &&& of.val.kind is Text
        &&& !number.list && !text.list
        &&& plainly(number.term.formal())
        &&& plainly(text.term.formal())
        &&& reads_as_number(number)
        &&& !(number.kind is Time)
        &&& !(text.kind is Time)
    }
}

/// Whether a sum and a side are what the meaning's `a` and `b` are.
pub(super) open spec fn told_sides(
    left: Sum,
    right: Val,
    w: World,
    at: Scope,
    a: Meant,
    b: Meant,
) -> bool {
    told_sum(left, w, at, a) && told_val(right, w, at, b)
}

/// Whether this is a number that is computed, or nothing.
pub(super) open spec fn is_number(v: Value, m: Meant) -> bool {
    m.v == v && (m.ty is Num || m == nothing())
}

// ---- What is known of a side
/// A number that is written or computed, and nothing else.
pub(super) open spec fn sure_number(of: Val) -> bool {
    may_be_number(of) && !of.types.field && !may_be_text(of)
}

/// A text that is written or made, and nothing else.
pub(super) open spec fn sure_text(of: Val) -> bool {
    may_be_text(of) && !of.types.field && !may_be_number(of)
}

/// A field, and nothing else.
pub(super) open spec fn sure_field(of: Val) -> bool {
    of.types.field && !of.types.num && !of.types.text
}

/// Whether a column of these holds numbers or times.
pub(super) open spec fn numeric(kind: Kind) -> bool {
    kind is Num || kind is Time
}

/// The type of a side that is a value, by what is known of it.
#[verifier::spinoff_prover]
proof fn lemma_sure(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
        is_single(a),
    ensures
        sure_number(of) ==> a.ty is Num,
        sure_text(of) ==> a.ty is Str,
        sure_field(of) ==> a.ty is Field,
        reads_as_number(of) ==> !(a.ty is Str),
        numeric(of.kind) && reads_as_number(of) ==> number_in(a) is Some,
{
    assert(!(a.v is List)) by {
        assert(opentide_semantics::value::one(a.v) == a.v);
    }
    lemma_types(of, w, at, a);
    assert(listed(a.v)[0] == a.v);
    assert(is_of(of.kind, listed(a.v)[0]));
    if of.kind is Time {
        lemma_has_seconds(a.v);
    }
}

// ---- What `+` says of them
/// Beside a number that is written or computed, and of two columns of numbers: the sum.
#[verifier::spinoff_prover]
proof fn lemma_added_numbers(left: Val, right: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        told_both(left, right, w, at, a, b),
        reads_as_number(left),
        reads_as_number(right),
        sure_number(left) || sure_number(right) || (numeric(left.kind) && numeric(right.kind)),
        reaches(Join::Plus, a, b),
    ensures
        is_number(sum_in(Operation::Add, a, b), added(a, b)),
{
    hide(arithmetic);
    if is_single(a) && is_single(b) {
        lemma_sure(left, w, at, a);
        lemma_sure(right, w, at, b);
    }
}

/// Two fields: the sum where both are numbers, else the two texts.
#[verifier::spinoff_prover]
proof fn lemma_added_fields(left: Val, right: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        told_both(left, right, w, at, a, b),
        sure_field(left),
        sure_field(right),
        reaches(Join::Plus, a, b),
    ensures
        is_number(sum_in(Operation::Add, a, b), number_of(added(a, b))),
        text_of(added(a, b)).v == (if sum_in(Operation::Add, a, b) is Missing {
            concatenated(a, b).v
        } else {
            Value::Missing
        }),
        !(added(a, b).ty is Field) && !(added(a, b).ty is Bool),
        concatenated(a, b).ty is Str,
{
    hide(arithmetic);
    if is_single(a) && is_single(b) {
        lemma_sure(left, w, at, a);
        lemma_sure(right, w, at, b);
    }
}

/// A text beside a text or a field: the two put together.
#[verifier::spinoff_prover]
proof fn lemma_added_texts(left: Val, right: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        told_both(left, right, w, at, a, b),
        sure_text(left) || sure_text(right),
        sure_text(left) || sure_field(left),
        sure_text(right) || sure_field(right),
    ensures
        added(a, b) == concatenated(a, b),
{
    hide(arithmetic);
    if is_single(a) && is_single(b) {
        lemma_sure(left, w, at, a);
        lemma_sure(right, w, at, b);
    }
}

/// A number that is written or computed beside a text that is: nothing.
#[verifier::spinoff_prover]
proof fn lemma_added_never(left: Val, right: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        told_both(left, right, w, at, a, b),
        (sure_number(left) && sure_text(right)) || (sure_text(left) && sure_number(right)),
    ensures
        added(a, b) == nothing(),
{
    hide(arithmetic);
    if is_single(a) && is_single(b) {
        lemma_sure(left, w, at, a);
        lemma_sure(right, w, at, b);
    }
}

/// A sum of which a row says whether it is a number or a text, beside one more.
#[verifier::spinoff_prover]
proof fn lemma_added_split(right: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        told_val(right, w, at, b),
        a.ty is Num || a.ty is Str,
        a.v is Missing || a.v is Int || a.v is Real || a.v is Str,
        reaches(Join::Plus, a, b),
    ensures
        reaches(Join::Plus, number_of(a), b),
        sure_field(right) ==> is_number(
            sum_in(Operation::Add, number_of(a), b),
            number_of(added(a, b)),
        ) && text_of(added(a, b)) == concatenated(text_of(a), b),
        sure_number(right) ==> is_number(sum_in(Operation::Add, number_of(a), b), added(a, b)),
        sure_text(right) ==> added(a, b) == concatenated(text_of(a), b),
        !(added(a, b).ty is Field) && !(added(a, b).ty is Bool),
{
    hide(arithmetic);
    if is_single(b) {
        lemma_sure(right, w, at, b);
    }
}

// ---- What the others say
/// `-`, of two sides that are no texts.
#[verifier::spinoff_prover]
proof fn lemma_less(left: Val, right: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        told_both(left, right, w, at, a, b),
        reads_as_number(left),
        reads_as_number(right),
        reaches(Join::Minus, a, b),
    ensures
        is_number(sum_in(Operation::Subtract, a, b), worked(Join::Minus, a, b)),
{
    hide(arithmetic);
}

/// A text that is made is no number to any of them.
#[verifier::spinoff_prover]
proof fn lemma_worked_never(
    join: Join,
    left: Val,
    right: Val,
    w: World,
    at: Scope,
    a: Meant,
    b: Meant,
)
    requires
        told_both(left, right, w, at, a, b),
        sure_text(left) || sure_text(right),
        !(join is Plus) && !(join is Point),
    ensures
        joined_by(join, a, b) == nothing(),
{
    if is_single(a) && is_single(b) {
        lemma_sure(left, w, at, a);
        lemma_sure(right, w, at, b);
    }
}

/// Only the number of a sum counts for them.
proof fn lemma_worked_split(join: Join, a: Meant, b: Meant)
    requires
        a.ty is Num || a.ty is Str,
        !(join is Plus) && !(join is Point),
    ensures
        joined_by(join, a, b) == joined_by(join, number_of(a), b),
        reaches(join, a, b) == reaches(join, number_of(a), b),
{
}

} // verus!

// ---- The terms
/// A number that is computed.
#[verus_spec(r =>
    ensures
        r == (Val {
            term,
            kind,
            list: false,
            types: Types { field: false, num: true, text: false },
            check,
            whole,
            whole_of: None,
        }),
)]
fn number(term: Term, kind: Kind, check: Check, whole: bool) -> Val {
    Val {
        term,
        kind,
        list: false,
        types: Types::number_only(),
        check,
        whole,
        whole_of: None,
    }
}

/// Two texts that are put together.
#[verus_spec(r =>
    ensures
        r == (Val {
            term,
            kind,
            list: false,
            types: Types { field: false, num: false, text: true },
            check,
            whole: false,
            whole_of: None,
        }),
)]
fn text(term: Term, kind: Kind, check: Check) -> Val {
    Val {
        term,
        kind,
        list: false,
        types: Types::of(Kind::Str),
        check,
        whole: false,
        whole_of: None,
    }
}

/// Nothing.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Missing),
)]
fn never() -> Term {
    let r = Term::constant(Constant::Missing);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Missing) by {
            lemma_constant_worth(w, Constant::Missing, r, at);
        }
    }
    r
}

/// The kind of two joined by one, by what is known of each.
#[verus_spec(r =>
    ensures
        r == join_column(join, column(left.kind, left.list), column(right.kind, right.list), left.check.says(), right.check.says()).kind,
        !join_column(join, column(left.kind, left.list), column(right.kind, right.list), left.check.says(), right.check.says()).list,
)]
fn kind_of(join: Join, left: &Val, right: &Val) -> Kind {
    let texts = matches!(left.check, Check::Str | Check::Several | Check::Any)
        || matches!(right.check, Check::Str | Check::Several | Check::Any);
    match join {
        Join::Point => Kind::Str,
        Join::Times | Join::Over | Join::Modulo => Kind::Num,
        Join::Minus => match (left.kind, right.kind) {
            (Kind::Time, Kind::Num | Kind::Text | Kind::Str) => Kind::Time,
            _ => Kind::Num,
        },
        Join::Plus => {
            if texts {
                return Kind::Text;
            }
            match (left.kind, right.kind) {
                (Kind::Time, Kind::Time) | (Kind::Num, Kind::Num) => Kind::Num,
                (Kind::Time, Kind::Num) | (Kind::Num, Kind::Time) => Kind::Time,
                _ => Kind::Text,
            }
        }
    }
}

/// The type of two joined by one, by the type of each.
#[verus_spec(r =>
    ensures
        r.says() == join_type(join, (left.says(), false), (right.says(), false)).0,
)]
fn check_of(join: Join, left: Check, right: Check) -> Check {
    match join {
        Join::Point => Check::Str,
        Join::Times | Join::Over | Join::Modulo | Join::Minus => Check::Num,
        Join::Plus => match (left, right) {
            (Check::Str, _) | (_, Check::Str) => Check::Str,
            (Check::Num, _) | (_, Check::Num) => Check::Num,
            _ => Check::Any,
        },
    }
}

verus! {

/// Whether a sum of two sides may be of this kind: one of times only where one of the two is
/// moved by the other, and one of numbers only where none is.
spec fn kind_fits(minus: bool, kind: Kind, left: Val, right: Val) -> bool {
    let moved = left.kind is Time && !(right.kind is Time) || right.kind is Time && !(
    left.kind is Time) && !minus;
    !(kind is Str) && (kind is Num ==> !moved) && (kind is Time ==> moved)
}

/// The kind that is known of a sum fits it.
proof fn lemma_kind_fits(join: Join, left: Val, right: Val, kind: Kind)
    requires
        kind == join_column(
            join,
            column(left.kind, left.list),
            column(right.kind, right.list),
            left.check.says(),
            right.check.says(),
        ).kind,
        join is Plus || join is Minus,
    ensures
        kind_fits(join is Minus, kind, left, right),
        kind is Time || kind is Num || kind is Text,
{
}

/// What two sides add up to, as a value.
#[verifier::spinoff_prover]
proof fn lemma_sum_is(minus: bool, left: Val, right: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        told_both(left, right, w, at, a, b),
        reads_as_number(left),
        reads_as_number(right),
    ensures
        ({
            let v = sum_in(operation(minus), a, b);
            let moved = left.kind is Time && !(right.kind is Time) || right.kind is Time && !(
            left.kind is Time) && !minus;
            v is Missing || (if moved {
                is_time(v)
            } else {
                v is Int || v is Real
            })
        }),
{
    lemma_number_side(left, w, at, a);
    lemma_number_side(right, w, at, b);
    if some(a.v) && !(a.v is List) {
        assert(listed(a.v)[0] == a.v);
        assert(is_of(left.kind, listed(a.v)[0]));
    }
    if some(b.v) && !(b.v is List) {
        assert(listed(b.v)[0] == b.v);
        assert(is_of(right.kind, listed(b.v)[0]));
    }
    if number_in(a) is Some && number_in(b) is Some {
        assert(opentide_semantics::value::one(a.v) == a.v);
        assert(opentide_semantics::value::one(b.v) == b.v);
        lemma_whole_or_not(operation(minus), number_in(a)->0, number_in(b)->0);
    }
}

/// Two numbers added are a number.
#[verifier::spinoff_prover]
proof fn lemma_whole_or_not(op: Operation, x: Value, y: Value)
    requires
        x is Int || x is Real,
        y is Int || y is Real,
    ensures
        arithmetic(op, x, y) is Int || arithmetic(op, x, y) is Real || arithmetic(
            op,
            x,
            y,
        ) is Missing,
{
}

/// A number that is computed, as a value of a kind.
#[verifier::spinoff_prover]
proof fn lemma_number_told(of: Val, w: World, at: Scope, v: Value, m: Meant)
    requires
        of.types == (Types { field: false, num: true, text: false }),
        of.whole_of is None,
        plainly(of.term.formal()),
        worth(w, of.term, at, seen(of.kind, m).v),
        is_number(v, m),
        v is Missing || v is Int || v is Real || is_time(v),
        !(of.kind is Str),
        of.kind is Num ==> !(v is Time),
        of.kind is Time ==> !(v is Int) && !(v is Real),
    ensures
        told_val(of, w, at, seen(of.kind, m)),
        !(v is Time) || of.kind is Time ==> seen(of.kind, m) == m,
{
    if v is Time {
        lemma_has_seconds(v);
    }
    let u = seen(of.kind, m).v;
    assert(listed(u) == seq![u]);
}

/// A text that is made, as a value of a kind.
#[verifier::spinoff_prover]
proof fn lemma_text_told(of: Val, w: World, at: Scope, m: Meant)
    requires
        of.types == (Types { field: false, num: false, text: true }),
        of.whole_of is None,
        plainly(of.term.formal()),
        worth(w, of.term, at, m.v),
        m.ty is Str,
        m.v is Str || m.v is Missing,
        of.kind is Str || of.kind is Text,
    ensures
        told_val(of, w, at, m),
        seen(of.kind, m) == m,
{
    assert(listed(m.v) == seq![m.v]);
}

} // verus!

#[verus_verify]
impl Lowering<'_> {
    /// The sum or the difference of two sides that are no texts, as a value of a kind.
    #[verus_spec(r =>
        requires
            kind_fits(minus, kind, *left, *right),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)),
            r.val.kind == kind && r.val.check == check && !r.val.list,
            plainly(r.val.term.formal()),
            r.parts is None,
            r.val.types == (Types { field: false, num: true, text: false }),
            r.timed ==> left.kind is Time || right.kind is Time,
            reads_as_number(*left) && reads_as_number(*right) ==> forall|w: World, at: Scope, a: Meant, b: Meant, m: Meant|
                #[trigger] told_both(*left, *right, w, at, a, b) && #[trigger] is_number(sum_in(operation(minus), a, b), m)
                    ==> told_sum(r, w, at, m),
    )]
    fn summed(&mut self, minus: bool, left: &Val, right: &Val, kind: Kind, check: Check) -> Sum {
        proof! { old(self).lemma_aside_self(); }
        // A time has whole seconds here, or as many digits as it needs.
        let exact = (left.whole || matches!(left.kind, Kind::Time))
            && (right.whole || matches!(right.kind, Kind::Time));
        if !exact {
            self.digits();
        }
        let (first, second) = (
            matches!(left.kind, Kind::Time),
            matches!(right.kind, Kind::Time),
        );
        let moved = first && !second || second && !first && !minus;
        let timed = moved && !matches!(kind, Kind::Time);
        let bare = sum(minus, left, right);
        proof_decl! { let ghost given = bare; }
        let term = if timed { seconds(bare) } else { bare };
        let r = Sum {
            val: number(term, kind, check, left.whole && right.whole),
            parts: None,
            timed,
        };
        proof! {
            assert forall|w: World, at: Scope, a: Meant, b: Meant, m: Meant|
                #[trigger] told_both(*left, *right, w, at, a, b) && #[trigger] is_number(sum_in(operation(minus), a, b), m)
                    && reads_as_number(*left) && reads_as_number(*right) implies told_sum(r, w, at, m) by {
                let v = sum_in(operation(minus), a, b);
                lemma_sum_is(minus, *left, *right, w, at, a, b);
                assert(worth(w, given, at, v));
                if v is Time {
                    lemma_has_seconds(v);
                }
                assert(worth(w, r.val.term, at, seen(kind, m).v));
                lemma_number_told(r.val, w, at, v, m);
            }
        }
        r
    }

    /// Two fields added: their sum where both are numbers, else the two put together.
    #[verus_spec(r =>
        requires
            kind is Text,
        ensures
            final(self).stays_but_aside(*old(self)),
            r.val.kind == kind && r.val.check == check && !r.val.list,
            plainly(r.val.term.formal()),
            well_split(r),
            cut_free(*final(self), *old(self)) && sure_field(*left) && sure_field(*right) ==> forall|w: World, at: Scope, a: Meant, b: Meant|
                #[trigger] told_both(*left, *right, w, at, a, b) && reaches(Join::Plus, a, b) ==> told_sum(r, w, at, added(a, b)),
    )]
    fn added_either(
        &mut self,
        place: ByteSpan,
        left: &Val,
        right: &Val,
        kind: Kind,
        check: Check,
    ) -> Sum {
        proof! { old(self).lemma_aside_self(); }
        if is_too_large_twice(left.term.draft(), right.term.draft()) {
            // Each side is written twice below, and that is too large for a module.
            self.session.too_large(place);
            proof! { self.lemma_aside_large(*old(self)); }
            let args = vec![Argument::Of(left.plain()), Argument::Of(right.plain())];
            return Sum {
                val: number(
                    Term::boxed(Boxed::new("+", Why::Unsupported, args)),
                    kind,
                    check,
                    false,
                ),
                parts: None,
                timed: false,
            };
        }
        let whole = self.summed(false, left, right, kind, check);
        let timed = whole.timed;
        proof_decl! { let ghost first = whole; }
        let sum = whole.val;
        let both = put_together(left, right);
        proof_decl! { let ghost texts = both; }
        let other = without(&sum.term, &both);
        let r = either(sum, both, other, kind, check, timed);
        proof! {
            lemma_either_added(r, first, *left, *right, texts, other);
        }
        r
    }
}

verus! {

/// What [`Lowering::added_either`] makes of two fields.
#[verifier::spinoff_prover]
proof fn lemma_either_added(r: Sum, whole: Sum, left: Val, right: Val, texts: Term, other: Term)
    requires
        whole.val.kind is Text,
        !whole.val.list,
        reads_as_number(left) && reads_as_number(right) ==> forall|
            w: World,
            at: Scope,
            a: Meant,
            b: Meant,
            m: Meant,
        | #[trigger]
            told_both(left, right, w, at, a, b) && #[trigger] is_number(
                sum_in(operation(false), a, b),
                m,
            ) ==> told_sum(whole, w, at, m),
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
            told_both(left, right, w, at, a, b) ==> worth(w, texts, at, concatenated(a, b).v),
        stands_without(other, whole.val.term, texts),
        forall|w: World, at: Scope, m: Meant| #[trigger]
            told_halves(whole.val, texts, other, whole.timed, w, at, Kind::Text, m) ==> told_sum(
                r,
                w,
                at,
                m,
            ),
    ensures
        sure_field(left) && sure_field(right) ==> forall|w: World, at: Scope, a: Meant, b: Meant|
         #[trigger]
            told_both(left, right, w, at, a, b) && reaches(Join::Plus, a, b) ==> told_sum(
                r,
                w,
                at,
                added(a, b),
            ),
{
    assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
        told_both(left, right, w, at, a, b) && reaches(Join::Plus, a, b) && sure_field(left)
            && sure_field(right) implies told_sum(r, w, at, added(a, b)) by {
        let m = added(a, b);
        let u = seen(Kind::Text, number_of(m)).v;
        lemma_added_fields(left, right, w, at, a, b);
        lemma_sum_is(false, left, right, w, at, a, b);
        lemma_added_kinds(a, b);
        assert(is_number(sum_in(operation(false), a, b), number_of(m)));
        assert(told_sum(whole, w, at, number_of(m)));
        assert(worth(w, texts, at, concatenated(a, b).v));
        lemma_seen_number(number_of(m));
        assert(u is Missing == sum_in(Operation::Add, a, b) is Missing);
        assert(two_worth(w, whole.val.term, texts, at, u, concatenated(a, b).v));
        assert(told_halves(whole.val, texts, other, whole.timed, w, at, Kind::Text, m));
    }
}

/// A sum is a number, a text or nothing.
#[verifier::spinoff_prover]
proof fn lemma_added_kinds(a: Meant, b: Meant)
    ensures
        added(a, b).ty is Num || added(a, b).ty is Str,
        added(a, b).ty is Str ==> added(a, b).v is Str || added(a, b).v is Missing,
        concatenated(a, b).v is Str || concatenated(a, b).v is Missing,
        concatenated(a, b).ty is Str,
{
    hide(arithmetic);
}

/// A number or a time as a column of texts has it is there, and is no list.
#[verifier::spinoff_prover]
proof fn lemma_seen_number(m: Meant)
    requires
        m.v is Missing || m.v is Int || m.v is Real || is_time(m.v),
    ensures
        seen(Kind::Text, m).v is Missing == m.v is Missing,
        !(seen(Kind::Text, m).v is List),
{
    if m.v is Time {
        lemma_has_seconds(m.v);
    }
}

} // verus!

verus! {

/// `not` of `present`, of a value that is no list.
proof fn lemma_none(w: World, p: Predicate, of: Term, at: Scope, v: Value)
    requires
        forall|q: means::Predicate| #[trigger]
            says(p.formal(), q) ==> (q matches means::Predicate::Not(r) && (
            *r matches means::Predicate::Present(x, empty) && says_term(of.formal(), x) && empty
                == means::Choice::Set(false))),
        worth(w, of, at, v),
        !(v is List),
    ensures
        true_when(w, p, at, v is Missing),
{
    assert forall|q: means::Predicate| #[trigger] says(p.formal(), q) implies tells(
        w,
        q,
        at,
        v is Missing,
    ) by {
        let r = *q->Not_0;
        lemma_not_present_tells(w, r->Present_0, at, v);
    }
}

/// Whether a term is a text where a number is not there, and nothing where it is.
spec fn stands_without(of: Term, sum: Term, texts: Term) -> bool {
    &&& plainly(of.formal())
    &&& forall|w: World, at: Scope, a: Value, b: Value| #[trigger]
        two_worth(w, sum, texts, at, a, b) && !(a is List) ==> worth(
            w,
            of,
            at,
            if a is Missing {
                b
            } else {
                Value::Missing
            },
        )
}

/// Whether a value and a text are the number and the text that the meaning's `m` is.
spec fn told_halves(
    sum: Val,
    shown: Term,
    other: Term,
    timed: bool,
    w: World,
    at: Scope,
    kind: Kind,
    m: Meant,
) -> bool {
    &&& m.ty is Num || m.ty is Str
    &&& told_val(sum, w, at, seen(kind, number_of(m)))
    &&& worth(w, other, at, text_of(m).v)
    &&& exists|t: Value| #[trigger]
        worth(w, shown, at, t) && (seen(kind, number_of(m)).v is Missing ==> t == text_of(m).v)
    &&& text_of(m).v is Str || text_of(m).v is Missing
    &&& !timed ==> seen(kind, m) == m
}

} // verus!

/// A text where a number is not there.
#[verus_spec(r =>
    ensures
        stands_without(r, *sum, *texts),
)]
fn without(sum: &Term, texts: &Term) -> Term {
    let copy = sum.again();
    let none = Predicate::not(Predicate::present(copy));
    let then = texts.again();
    proof_decl! { let ghost (tested, given) = (none, then); }
    let r = only_where(none, then);
    proof! {
        assert forall|w: World, at: Scope, a: Value, b: Value| #[trigger] two_worth(w, *sum, *texts, at, a, b) && !(a is List)
            implies worth(w, r, at, if a is Missing { b } else { Value::Missing }) by {
            lemma_none(w, tested, *sum, at, a);
            assert(one_case(w, tested, given, at, a is Missing, b));
        }
    }
    r
}

/// A sum of a number and a text, of which at most one is there. `shown` is a text that need
/// not know of the number: what is there where the number is not.
#[verus_spec(r =>
    requires
        plainly(sum.term.formal()),
        plainly(other.formal()),
        sum.kind is Text && !sum.list,
        kind is Text,
        sum.types == (Types { field: false, num: true, text: false }),
    ensures
        r.val.kind == kind && r.val.check == check && !r.val.list,
        plainly(r.val.term.formal()),
        well_split(r),
        r.timed == timed,
        forall|w: World, at: Scope, m: Meant| #[trigger] told_halves(sum, shown, other, timed, w, at, kind, m) ==> told_sum(r, w, at, m),
)]
fn either(sum: Val, shown: Term, other: Term, kind: Kind, check: Check, timed: bool) -> Sum {
    let one = sum.term.again();
    proof_decl! { let ghost (given, copy) = ((sum, shown, other), one); }
    let term = first_there(one, shown);
    proof! {
        assert forall|w: World, at: Scope, a: Value, b: Value| #[trigger] two_worth(w, given.0.term, given.1, at, a, b)
            implies worth(w, term, at, if a is Missing { b } else { a }) by {
            assert(two_worth(w, copy, given.1, at, a, b));
        }
    }
    let val = Val {
        term,
        kind,
        list: false,
        types: Types {
            field: false,
            num: true,
            text: true,
        },
        check,
        whole: false,
        whole_of: None,
    };
    let parts = if timed {
        None
    } else {
        Some((sum, text(other, Kind::Text, check)))
    };
    let r = Sum { val, parts, timed };
    proof! { lemma_either(r, given.0, given.1, given.2, timed, kind); }
    r
}

verus! {

/// What [`either`] makes of a number and a text.
spec fn made_either(r: Sum, sum: Val, shown: Term, other: Term, timed: bool, kind: Kind) -> bool {
    &&& kind is Text
    &&& sum.kind is Text && !sum.list
    &&& r.timed == timed
    &&& r.val.kind == kind && !r.val.list && r.val.whole_of is None
    &&& r.val.types == (Types { field: false, num: true, text: true })
    &&& plainly(r.val.term.formal())
    &&& plainly(other.formal())
    &&& r.parts matches Some((n, t)) ==> n == sum && t.term == other && t.kind is Text && !t.list
        && t.whole_of is None && t.types == (Types { field: false, num: false, text: true })
        && !timed
    &&& forall|w: World, at: Scope, a: Value, b: Value| #[trigger]
        two_worth(w, sum.term, shown, at, a, b) ==> worth(
            w,
            r.val.term,
            at,
            if a is Missing {
                b
            } else {
                a
            },
        )
}

/// It is what the two halves are.
#[verifier::spinoff_prover]
proof fn lemma_either(r: Sum, sum: Val, shown: Term, other: Term, timed: bool, kind: Kind)
    requires
        made_either(r, sum, shown, other, timed, kind),
    ensures
        forall|w: World, at: Scope, m: Meant| #[trigger]
            told_halves(sum, shown, other, timed, w, at, kind, m) ==> told_sum(r, w, at, m),
{
    assert forall|w: World, at: Scope, m: Meant| #[trigger]
        told_halves(sum, shown, other, timed, w, at, kind, m) implies told_sum(r, w, at, m) by {
        let n = seen(kind, number_of(m)).v;
        let t = choose|t: Value| #[trigger]
            worth(w, shown, at, t) && (n is Missing ==> t == text_of(m).v);
        assert(two_worth(w, sum.term, shown, at, n, t));
        lemma_halves(r, sum, shown, other, timed, w, at, kind, m);
    }
}

/// The two halves as one value.
#[verifier::spinoff_prover]
proof fn lemma_halves(
    r: Sum,
    sum: Val,
    shown: Term,
    other: Term,
    timed: bool,
    w: World,
    at: Scope,
    kind: Kind,
    m: Meant,
)
    requires
        told_halves(sum, shown, other, timed, w, at, kind, m),
        kind is Text,
        sum.kind is Text && !sum.list,
        r.timed == timed,
        r.val.kind == kind && !r.val.list && r.val.whole_of is None,
        r.val.types == (Types { field: false, num: true, text: true }),
        plainly(r.val.term.formal()),
        plainly(other.formal()),
        worth(
            w,
            r.val.term,
            at,
            if seen(kind, number_of(m)).v is Missing {
                text_of(m).v
            } else {
                seen(kind, number_of(m)).v
            },
        ),
        r.parts matches Some((n, t)) ==> n == sum && t.term == other && t.kind is Text && !t.list
            && t.whole_of is None && t.types == (Types { field: false, num: false, text: true })
            && !timed,
    ensures
        told_sum(r, w, at, m),
{
    let v = seen(kind, m).v;
    if m.ty is Str {
        assert(listed(m.v) == seq![m.v]);
    }
    if let Some((_, t)) = r.parts {
        lemma_text_told(t, w, at, text_of(m));
    }
}

} // verus!

#[verus_verify]
impl Lowering<'_> {
    /// A text and what is a number or a text by the row: the two put together, and nothing
    /// where it is a number, as `(n+z)+"a"` is.
    #[verus_spec(r =>
        requires
            kind is Text,
        ensures
            final(self).stays_but_aside(*old(self)),
            r.val.kind == kind && r.val.check == check && !r.val.list,
            plainly(r.val.term.formal()),
            well_split(r),
    )]
    fn beside_text(
        &mut self,
        place: ByteSpan,
        mixed: &Val,
        left: &Val,
        right: &Val,
        kind: Kind,
        check: Check,
    ) -> Sum {
        proof! { old(self).lemma_aside_self(); }
        if is_too_large_twice(left.term.draft(), right.term.draft()) {
            self.session.too_large(place);
            proof! { self.lemma_aside_large(*old(self)); }
            return joined_texts(left, right, kind, check);
        }
        let read = as_a(mixed.plain(), crate::words::Kind::Real, None);
        let both = put_together(left, right);
        whole_sum(text(without(&read, &both), kind, check))
    }

    /// `+` of two sides, neither of which is itself a number or a text by the row.
    #[verus_spec(r =>
        requires
            kind_fits(false, kind, *left, *right),
        ensures
            final(self).stays_but_aside(*old(self)),
            r.val.kind == kind && r.val.check == check && !r.val.list,
            plainly(r.val.term.formal()),
            well_split(r),
            cut_free(*final(self), *old(self)) ==> forall|w: World, at: Scope, a: Meant, b: Meant|
                #[trigger] told_both(*left, *right, w, at, a, b) && reaches(Join::Plus, a, b) ==> told_sum(r, w, at, added(a, b)),
    )]
    fn plus(&mut self, place: ByteSpan, left: &Val, right: &Val, kind: Kind, check: Check) -> Sum {
        let (one, other) = (what(left), what(right));
        let texts = matches!(kind, Kind::Text);
        let columns = matches!(
            (left.kind, right.kind),
            (Kind::Num | Kind::Time, Kind::Num | Kind::Time)
        );
        if numbers_added(one, other, columns && !texts) {
            let r = self.summed(false, left, right, kind, check);
            proof! {
                lemma_all_added(*left, *right);
                lemma_told_numbers(r, *left, *right, cut_free(*self, *old(self)));
            }
            return r;
        }
        if texts
            && matches!(
                (one, other),
                (What::Text, What::Text | What::Field) | (What::Field, What::Text)
            )
        {
            proof! { old(self).lemma_aside_self(); }
            return texts_added(left, right, kind, check);
        }
        if matches!(
            (one, other),
            (What::Number, What::Text) | (What::Text, What::Number)
        ) {
            proof! { old(self).lemma_aside_self(); }
            return never_added(left, right, kind, check);
        }
        if texts && matches!((one, other), (What::Field, What::Field)) {
            return self.added_either(place, left, right, kind, check);
        }
        self.guess(place);
        proof_decl! { let ghost guessed = *self; }
        let r = if texts && matches!((one, other), (What::Text, _)) {
            self.beside_text(place, right, left, right, kind, check)
        } else if texts && matches!((one, other), (_, What::Text)) {
            self.beside_text(place, left, left, right, kind, check)
        } else if texts && !matches!((one, other), (What::Number, _) | (_, What::Number)) {
            self.added_either(place, left, right, kind, check)
        } else {
            // So does a text beside a number: `(n+z)+1` is a number or nothing.
            self.summed(false, left, right, kind, check)
        };
        proof! {
            self.lemma_aside_trans(guessed, *old(self));
            if cut_free(*self, *old(self)) {
                lemma_cut_free_chain(*old(self), guessed, *self);
            }
        }
        r
    }

    /// `+` of a number or a text, by the row, and one more.
    #[verus_spec(r =>
        requires
            reads_as_number(*sum),
            !(sum.kind is Time) && !(texts.kind is Time),
            !sum.list && !texts.list,
            kind is Text,
        ensures
            final(self).stays_but_aside(*old(self)),
            r.val.kind == kind && r.val.check == check && !r.val.list,
            plainly(r.val.term.formal()),
            well_split(r),
            cut_free(*final(self), *old(self)) ==> forall|w: World, at: Scope, a: Meant, b: Meant|
                #[trigger] told_split(*sum, *texts, *right, w, at, a, b) && reaches(Join::Plus, a, b) ==> told_sum(r, w, at, added(a, b)),
    )]
    fn plus_split(
        &mut self,
        place: ByteSpan,
        sum: &Val,
        texts: &Val,
        right: &Val,
        kind: Kind,
        check: Check,
    ) -> Sum {
        proof! { old(self).lemma_aside_self(); }
        match what(right) {
            What::Number => {
                let r = self.summed(false, sum, right, kind, check);
                proof! {
                    assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_split(*sum, *texts, *right, w, at, a, b)
                        && reaches(Join::Plus, a, b) && cut_free(*self, *old(self)) implies told_sum(r, w, at, added(a, b)) by {
                        lemma_split_values(*sum, *texts, *right, w, at, a, b);
                        lemma_added_split(*right, w, at, a, b);
                        assert(told_both(*sum, *right, w, at, number_of(a), b));
                        assert(is_number(sum_in(operation(false), number_of(a), b), added(a, b)));
                    }
                }
                r
            }
            What::Text => {
                let r = joined_texts(texts, right, kind, check);
                proof! {
                    assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_split(*sum, *texts, *right, w, at, a, b)
                        && reaches(Join::Plus, a, b) implies told_sum(r, w, at, added(a, b)) by {
                        lemma_split_values(*sum, *texts, *right, w, at, a, b);
                        lemma_added_split(*right, w, at, a, b);
                        assert(told_both(*texts, *right, w, at, text_of(a), b));
                    }
                }
                r
            }
            What::Field => {
                let first = self.summed(false, sum, right, kind, check);
                proof_decl! { let ghost whole = first; }
                let both = put_together(texts, right);
                proof_decl! { let ghost second = both; }
                let timed = first.timed;
                let shown = both.again();
                proof_decl! { let ghost copy = shown; }
                let r = either(first.val, shown, both, kind, check, timed);
                proof! {
                    assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_split(*sum, *texts, *right, w, at, a, b)
                        && reaches(Join::Plus, a, b) && cut_free(*self, *old(self)) implies told_sum(r, w, at, added(a, b)) by {
                        lemma_split_values(*sum, *texts, *right, w, at, a, b);
                        lemma_added_split(*right, w, at, a, b);
                        assert(told_both(*sum, *right, w, at, number_of(a), b));
                        assert(told_both(*texts, *right, w, at, text_of(a), b));
                        lemma_added_kinds(a, b);
                        lemma_added_kinds(text_of(a), b);
                        assert(is_number(sum_in(operation(false), number_of(a), b), number_of(added(a, b))));
                        assert(told_sum(whole, w, at, number_of(added(a, b))));
                        assert(worth(w, copy, at, text_of(added(a, b)).v));
                        lemma_halved(whole, copy, second, w, at, kind, added(a, b));
                    }
                }
                r
            }
            What::Mixed => {
                self.guess(place);
                proof_decl! { let ghost guessed = *self; }
                let r = self.summed(false, sum, right, kind, check);
                proof! {
                    self.lemma_aside_trans(guessed, *old(self));
                    if cut_free(*self, *old(self)) {
                        lemma_cut_free_chain(*old(self), guessed, *self);
                    }
                }
                r
            }
        }
    }
}

/// Whether two sides are added as numbers, whatever a row has: beside a number that is
/// computed, and in two columns of numbers.
#[verus_spec(r =>
    ensures
        r == ((one is Number && (other is Number || other is Field)) || (one is Field && other is Number)
            || (one is Field && other is Field && columns)),
)]
fn numbers_added(one: What, other: What, columns: bool) -> bool {
    match (one, other) {
        (What::Number, What::Number | What::Field) => true,
        (What::Field, What::Number) => true,
        (What::Field, What::Field) => columns,
        _ => false,
    }
}

/// Two texts, or a text and a field, put together by `+`.
#[verus_spec(r =>
    requires
        kind is Text,
        sure_text(*left) || sure_text(*right),
        sure_text(*left) || sure_field(*left),
        sure_text(*right) || sure_field(*right),
    ensures
        r.val.kind == kind && r.val.check == check && !r.val.list,
        plainly(r.val.term.formal()),
        well_split(r),
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b) ==> told_sum(r, w, at, added(a, b)),
)]
fn texts_added(left: &Val, right: &Val, kind: Kind, check: Check) -> Sum {
    let r = joined_texts(left, right, kind, check);
    proof! {
        assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b)
            implies told_sum(r, w, at, added(a, b)) by {
            lemma_added_texts(*left, *right, w, at, a, b);
        }
    }
    r
}

/// Two sides put together as texts, as `.` does.
#[verus_spec(r =>
    requires
        kind is Text || kind is Str,
    ensures
        r.val.kind == kind && r.val.check == check && !r.val.list,
        plainly(r.val.term.formal()),
        well_split(r),
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b) ==> told_sum(r, w, at, concatenated(a, b)),
)]
fn joined_texts(left: &Val, right: &Val, kind: Kind, check: Check) -> Sum {
    let r = whole_sum(text(put_together(left, right), kind, check));
    proof! {
        assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b)
            implies told_sum(r, w, at, concatenated(a, b)) by {
            lemma_added_kinds(a, b);
            lemma_text_told(r.val, w, at, concatenated(a, b));
        }
    }
    r
}

/// Nothing, as what a join gives.
#[verus_spec(r =>
    ensures
        r.val.kind == kind && r.val.check == check && !r.val.list && !r.timed,
        plainly(r.val.term.formal()),
        well_split(r),
        forall|w: World, at: Scope| #[trigger] told_sum(r, w, at, nothing()),
)]
fn no_sum(kind: Kind, check: Check) -> Sum {
    let r = whole_sum(number(never(), kind, check, false));
    proof! {
        assert forall|w: World, at: Scope| #[trigger] told_sum(r, w, at, nothing()) by {
            assert(worth(w, r.val.term, at, Value::Missing));
        }
    }
    r
}

/// A number and a text with `+` between them, which give nothing.
#[verus_spec(r =>
    requires
        (sure_number(*left) && sure_text(*right)) || (sure_text(*left) && sure_number(*right)),
    ensures
        r.val.kind == kind && r.val.check == check && !r.val.list,
        plainly(r.val.term.formal()),
        well_split(r),
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b) ==> told_sum(r, w, at, added(a, b)),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract names the sides")
)]
fn never_added(left: &Val, right: &Val, kind: Kind, check: Check) -> Sum {
    let r = no_sum(kind, check);
    proof! {
        assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b)
            implies told_sum(r, w, at, added(a, b)) by {
            lemma_added_never(*left, *right, w, at, a, b);
            assert(told_sum(r, w, at, nothing()));
        }
    }
    r
}

verus! {

/// [`lemma_added_numbers`] of every row.
#[verifier::spinoff_prover]
proof fn lemma_all_added(left: Val, right: Val)
    requires
        reads_as_number(left),
        reads_as_number(right),
        sure_number(left) || sure_number(right) || (numeric(left.kind) && numeric(right.kind)),
    ensures
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
            told_both(left, right, w, at, a, b) && reaches(Join::Plus, a, b) ==> is_number(
                sum_in(Operation::Add, a, b),
                added(a, b),
            ),
{
    assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
        told_both(left, right, w, at, a, b) && reaches(Join::Plus, a, b) implies is_number(
        sum_in(Operation::Add, a, b),
        added(a, b),
    ) by {
        lemma_added_numbers(left, right, w, at, a, b);
    }
}

/// So a sum of numbers is what `+` gives.
#[verifier::spinoff_prover]
proof fn lemma_told_numbers(r: Sum, left: Val, right: Val, cut: bool)
    requires
        cut ==> forall|w: World, at: Scope, a: Meant, b: Meant, m: Meant| #[trigger]
            told_both(left, right, w, at, a, b) && #[trigger] is_number(
                sum_in(operation(false), a, b),
                m,
            ) ==> told_sum(r, w, at, m),
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
            told_both(left, right, w, at, a, b) && reaches(Join::Plus, a, b) ==> is_number(
                sum_in(Operation::Add, a, b),
                added(a, b),
            ),
    ensures
        cut ==> forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
            told_both(left, right, w, at, a, b) && reaches(Join::Plus, a, b) ==> told_sum(
                r,
                w,
                at,
                added(a, b),
            ),
{
    hide(told_sum);
    hide(told_both);
    hide(sum_in);
    hide(added);
    hide(reaches);
    assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
        told_both(left, right, w, at, a, b) && reaches(Join::Plus, a, b) && cut implies told_sum(
        r,
        w,
        at,
        added(a, b),
    ) by {
        assert(is_number(sum_in(operation(false), a, b), added(a, b)));
    }
}

} // verus!

/// A sum that is one value.
#[verus_spec(r => ensures r == (Sum { val, parts: None, timed: false }))]
pub(super) fn whole_sum(val: Val) -> Sum {
    Sum {
        val,
        parts: None,
        timed: false,
    }
}

/// What a side is before there is a row.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum What {
    /// A number that is written or computed.
    Number,
    /// A text that is written or made.
    Text,
    /// A field.
    Field,
    /// One of these by the row.
    Mixed,
}

/// What a side is, by what is known of it.
#[verus_spec(r =>
    ensures
        r is Number ==> sure_number(*of),
        r is Text ==> sure_text(*of),
        r is Field ==> sure_field(*of),
)]
fn what(of: &Val) -> What {
    let sum = of.types.num && !matches!(of.kind, Kind::Str);
    let text = of.types.text && matches!(of.kind, Kind::Str | Kind::Text);
    if of.types.only_field() {
        What::Field
    } else if sum && !text && !of.types.field {
        What::Number
    } else if text && !sum && !of.types.field {
        What::Text
    } else {
        What::Mixed
    }
}

verus! {

/// Whether a number, a text and a side are what the meaning's `a`, by its type, and `b` are.
spec fn told_split(
    sum: Val,
    texts: Val,
    right: Val,
    w: World,
    at: Scope,
    a: Meant,
    b: Meant,
) -> bool {
    &&& a.ty is Num || a.ty is Str
    &&& told_val(sum, w, at, number_of(a))
    &&& told_val(texts, w, at, text_of(a))
    &&& told_val(right, w, at, b)
    &&& !(a.v is Ip)
}

/// Such a value is a number, a text or nothing.
#[verifier::spinoff_prover]
proof fn lemma_split_values(
    sum: Val,
    texts: Val,
    right: Val,
    w: World,
    at: Scope,
    a: Meant,
    b: Meant,
)
    requires
        told_split(sum, texts, right, w, at, a, b),
        !sum.list && !texts.list,
        !(sum.kind is Time) && !(texts.kind is Time),
    ensures
        a.v is Missing || a.v is Int || a.v is Real || a.v is Str,
{
    if !(a.v is Missing) && !(a.v is List) {
        assert(listed(a.v)[0] == a.v);
    }
}

/// The two halves of a sum, from what is told of each.
#[verifier::spinoff_prover]
proof fn lemma_halved(
    whole: Sum,
    shown: Term,
    texts: Term,
    w: World,
    at: Scope,
    kind: Kind,
    m: Meant,
)
    requires
        kind is Text,
        whole.val.kind is Text,
        m.ty is Num || m.ty is Str,
        m.ty is Str ==> m.v is Str || m.v is Missing,
        told_sum(whole, w, at, number_of(m)),
        worth(w, shown, at, text_of(m).v),
        worth(w, texts, at, text_of(m).v),
    ensures
        told_halves(whole.val, shown, texts, whole.timed, w, at, kind, m),
{
}

} // verus!

#[verus_verify]
impl Lowering<'_> {
    /// `-`, `*`, `/` or `%` of two sides, the number of the first where a row says what it is.
    #[verus_spec(r =>
        requires
            !(join is Plus) && !(join is Point),
            if join is Minus { kind_fits(true, kind, *left, *right) } else { kind is Num },
        ensures
            final(self).stays_but_aside(*old(self)),
            r.val.kind == kind && r.val.check == check && !r.val.list,
            plainly(r.val.term.formal()),
            well_split(r),
            !(join is Minus) ==> !r.timed,
            cut_free(*final(self), *old(self)) ==> forall|w: World, at: Scope, a: Meant, b: Meant|
                #[trigger] told_both(*left, *right, w, at, a, b) && reaches(join, a, b) ==> told_sum(r, w, at, worked(join, a, b)),
    )]
    fn worked_out(
        &mut self,
        place: ByteSpan,
        join: Join,
        left: &Val,
        right: &Val,
        kind: Kind,
        check: Check,
    ) -> Sum {
        let (one, other) = (what(left), what(right));
        if matches!(one, What::Text) || matches!(other, What::Text) {
            let r = no_sum(kind, check);
            proof! {
                old(self).lemma_aside_self();
                assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b)
                    implies told_sum(r, w, at, worked(join, a, b)) by {
                    lemma_worked_never(join, *left, *right, w, at, a, b);
                    assert(told_sum(r, w, at, nothing()));
                }
            }
            return r;
        }
        if may_be_made(left) || may_be_made(right) {
            self.guess(place);
        }
        proof_decl! { let ghost guessed = *self; }
        proof! { old(self).lemma_aside_self(); }
        let r = match join {
            Join::Minus => {
                let r = self.summed(true, left, right, kind, check);
                proof! { lemma_told_less(r, *left, *right, cut_free(*self, guessed)); }
                r
            }
            Join::Modulo => self.left_over(place, left, right, check),
            _ => self.product(join, left, right, check),
        };
        proof! {
            self.lemma_aside_trans(guessed, *old(self));
            if cut_free(*self, *old(self)) {
                lemma_cut_free_chain(*old(self), guessed, *self);
            }
        }
        r
    }

    /// `*` or `/` of two numbers.
    #[verus_spec(r =>
        requires
            join is Times || join is Over,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)),
            r.val.kind is Num && r.val.check == check && !r.val.list && !r.timed,
            plainly(r.val.term.formal()),
            well_split(r),
            reads_as_number(*left) && reads_as_number(*right) ==> forall|w: World, at: Scope, a: Meant, b: Meant|
                #[trigger] told_both(*left, *right, w, at, a, b) && reaches(join, a, b) ==> told_sum(r, w, at, worked(join, a, b)),
    )]
    fn product(&mut self, join: Join, left: &Val, right: &Val, check: Check) -> Sum {
        proof! { old(self).lemma_aside_self(); }
        if !(is_exact(left) && is_exact(right)) {
            self.digits();
        }
        let times = matches!(join, Join::Times);
        let (one, other) = (left.plain(), right.plain());
        proof_decl! { let ghost given = (one, other); }
        let term = work(
            if times { Work::Multiply } else { Work::Divide },
            one,
            other,
        );
        let r = whole_sum(number(
            term,
            Kind::Num,
            check,
            times && left.whole && right.whole,
        ));
        proof! {
            assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b)
                && reaches(join, a, b) && reads_as_number(*left) && reads_as_number(*right)
                implies told_sum(r, w, at, worked(join, a, b)) by {
                lemma_side(*left, w, at, a);
                lemma_side(*right, w, at, b);
                assert(two_worth(w, given.0, given.1, at, side(a), side(b)));
                lemma_product(join, *left, *right, w, at, a, b);
                lemma_number_told(r.val, w, at, worked(join, a, b).v, worked(join, a, b));
            }
        }
        r
    }

    /// `%` of two numbers: nothing where the second is not above zero.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            r.val.kind is Num && r.val.check == check && !r.val.list && !r.timed,
            plainly(r.val.term.formal()),
            well_split(r),
            cut_free(*final(self), *old(self)) && reads_as_number(*left) && reads_as_number(*right) ==> told_over(r, *left, *right),
    )]
    fn left_over(&mut self, place: ByteSpan, left: &Val, right: &Val, check: Check) -> Sum {
        proof! { old(self).lemma_aside_self(); }
        if !(is_exact(left) && is_exact(right)) {
            self.digits();
        }
        proof_decl! { let ghost before = *self; }
        let whole = left.whole && right.whole;
        let term = floor_left(left, right);
        proof_decl! { let ghost bare = term; }
        if let Some(n) = right.whole_of {
            if n <= 0 {
                let r = no_sum(Kind::Num, check);
                proof! { lemma_over_none(r, *right, n); }
                return r;
            }
            let r = whole_sum(number(term, Kind::Num, check, whole));
            proof! { lemma_over_whole(r, *left, *right, n); }
            return r;
        }
        if is_too_large_twice(term.draft(), right.term.draft()) {
            // The second side is written twice below, and that is too large for a module.
            self.session.too_large(place);
            proof! {
                self.lemma_aside_large(before);
                self.lemma_aside_trans(before, *old(self));
            }
            return whole_sum(number(term, Kind::Num, check, whole));
        }
        let zero = Val::whole(0);
        let above = self.compare(place, Sign::Gt, right, &zero);
        proof_decl! { let ghost asks = above; }
        let r = whole_sum(number(only_where(above, term), Kind::Num, check, whole));
        proof! {
            self.lemma_aside_trans(before, *old(self));
            if cut_free(*self, *old(self)) {
                lemma_cut_free_chain(*old(self), before, *self);
                lemma_over_any(r, *left, *right, zero, asks, bare);
            }
        }
        r
    }

    /// What some operands give, joined with one more.
    #[verus_spec(r =>
        requires
            well_split(*left),
        ensures
            final(self).stays_but_aside(*old(self)),
            join_said(join, *left, *right, r),
            cut_free(*final(self), *old(self)) ==> join_told(join, *left, *right, r),
    )]
    pub(super) fn one_more(&mut self, place: ByteSpan, join: Join, left: &Sum, right: &Val) -> Sum {
        let kind = kind_of(join, &left.val, right);
        let check = check_of(join, left.val.check, right.check);
        proof! { old(self).lemma_aside_self(); }
        if left.timed {
            // It is a time that Splunk's check does not know to be one, so it stands here as
            // its seconds, and what is added to those would be rounded another way.
            self.guess(place);
        }
        proof_decl! { let ghost guessed = *self; }
        let r = match join {
            Join::Point => {
                proof! { guessed.lemma_aside_self(); }
                joined_texts(&left.val, right, kind, check)
            }
            Join::Plus => {
                proof! { lemma_kind_fits(join, left.val, *right, kind); }
                match (&left.parts, kind) {
                    (Some((sum, texts)), Kind::Text) => {
                        self.plus_split(place, sum, texts, right, kind, check)
                    }
                    _ => self.plus(place, &left.val, right, kind, check),
                }
            }
            _ => {
                proof! {
                    if join is Minus {
                        lemma_kind_fits(join, left.val, *right, kind);
                    }
                }
                match &left.parts {
                    Some((sum, _)) => self.worked_out(place, join, sum, right, kind, check),
                    None => self.worked_out(place, join, &left.val, right, kind, check),
                }
            }
        };
        proof! {
            self.lemma_aside_trans(guessed, *old(self));
            if cut_free(*self, *old(self)) {
                lemma_cut_free_chain(*old(self), guessed, *self);
                lemma_join_told(join, *left, *right, r);
            }
        }
        r
    }
}

/// What a division of two sides leaves that is rounded down.
#[verus_spec(r =>
    ensures
        floors(r, *left, *right),
)]
fn floor_left(left: &Val, right: &Val) -> Term {
    let (one, other) = (left.plain(), right.plain());
    proof_decl! { let ghost given = (one, other); }
    let r = work(Work::Modulo, one, other);
    proof! {
        assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b)
            implies worth(w, r, at, modulo(side(a), side(b), Whole::Floor)) by {
            lemma_side(*left, w, at, a);
            lemma_side(*right, w, at, b);
            assert(two_worth(w, given.0, given.1, at, side(a), side(b)));
        }
    }
    r
}

verus! {

/// Whether a term is that at every row.
spec fn floors(of: Term, left: Val, right: Val) -> bool {
    &&& plainly(of.formal())
    &&& forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
        told_both(left, right, w, at, a, b) ==> worth(
            w,
            of,
            at,
            modulo(side(a), side(b), Whole::Floor),
        )
}

/// Whether a sum is what `%` gives of two sides.
spec fn told_over(r: Sum, left: Val, right: Val) -> bool {
    forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
        told_both(left, right, w, at, a, b) ==> told_sum(r, w, at, worked(Join::Modulo, a, b))
}

/// `%` by a whole number that is not above zero.
#[verifier::spinoff_prover]
proof fn lemma_over_none(r: Sum, right: Val, n: i64)
    requires
        right.whole_of == Some(n),
        n <= 0,
        forall|w: World, at: Scope| #[trigger] told_sum(r, w, at, nothing()),
    ensures
        forall|left: Val| #[trigger] told_over(r, left, right),
{
    assert forall|left: Val| #[trigger] told_over(r, left, right) by {
        assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
            told_both(left, right, w, at, a, b) implies told_sum(
            r,
            w,
            at,
            worked(Join::Modulo, a, b),
        ) by {
            lemma_by_whole(right, w, at, a, b, n);
            assert(told_sum(r, w, at, nothing()));
        }
    }
}

/// `%` by one that is.
#[verifier::spinoff_prover]
proof fn lemma_over_whole(r: Sum, left: Val, right: Val, n: i64)
    requires
        right.whole_of == Some(n),
        n > 0,
        floors(r.val.term, left, right),
        r == plain_sum(r.val),
    ensures
        reads_as_number(left) && reads_as_number(right) ==> told_over(r, left, right),
{
    if reads_as_number(left) && reads_as_number(right) {
        assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
            told_both(left, right, w, at, a, b) implies told_sum(
            r,
            w,
            at,
            worked(Join::Modulo, a, b),
        ) by {
            let m = worked(Join::Modulo, a, b);
            lemma_by_whole(right, w, at, a, b, n);
            lemma_left_over(left, right, w, at, a, b);
            lemma_number_told(r.val, w, at, m.v, m);
        }
    }
}

/// `%` by a side of which a row says whether it is.
#[verifier::spinoff_prover]
proof fn lemma_over_any(r: Sum, left: Val, right: Val, zero: Val, asks: Predicate, bare: Term)
    requires
        floors(bare, left, right),
        r == plain_sum(r.val),
        plainly(r.val.term.formal()),
        zero.kind is Num,
        !zero.list,
        zero.whole_of == Some(0i64),
        zero.types == (Types { field: false, num: true, text: false }),
        plainly(zero.term.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, zero.term, at, Value::Int(0)),
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
            told_both(right, zero, w, at, a, b) ==> true_when(
                w,
                asks,
                at,
                compare_holds(Sign::Gt, a, b),
            ),
        forall|w: World, at: Scope, holds: bool, v: Value| #[trigger]
            one_case(w, asks, bare, at, holds, v) ==> worth(
                w,
                r.val.term,
                at,
                if holds {
                    v
                } else {
                    Value::Missing
                },
            ),
    ensures
        reads_as_number(left) && reads_as_number(right) ==> told_over(r, left, right),
{
    if reads_as_number(left) && reads_as_number(right) {
        assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
            told_both(left, right, w, at, a, b) implies told_sum(
            r,
            w,
            at,
            worked(Join::Modulo, a, b),
        ) by {
            let m = worked(Join::Modulo, a, b);
            let none = Meant { v: Value::Int(0), ty: Ty::Num };
            let v = modulo(side(a), side(b), Whole::Floor);
            let holds = compare_holds(Sign::Gt, b, none);
            assert(worth(w, zero.term, at, Value::Int(0)));
            lemma_zero(zero, w, at);
            assert(told_both(right, zero, w, at, b, none));
            assert(one_case(w, asks, bare, at, holds, v));
            lemma_above(right, w, at, b);
            lemma_left_over(left, right, w, at, a, b);
            lemma_number_told(r.val, w, at, m.v, m);
        }
    }
}

/// A sum that is a number that is computed.
spec fn plain_sum(of: Val) -> Sum {
    Sum {
        val: Val {
            kind: Kind::Num,
            list: false,
            types: Types { field: false, num: true, text: false },
            whole_of: None,
            ..of
        },
        parts: None,
        timed: false,
    }
}

} // verus!

/// Whether a side has no digits after its point: a time has whole seconds here, or as many
/// digits as it needs.
#[verus_spec(r => ensures r == (of.whole || of.kind is Time))]
fn is_exact(of: &Val) -> bool {
    of.whole || matches!(of.kind, Kind::Time)
}

/// Whether a side may be a text that is written or made.
#[verus_spec(r => ensures r == !reads_as_number(*of))]
fn may_be_made(of: &Val) -> bool {
    of.types.text && matches!(of.kind, Kind::Str | Kind::Text)
}

verus! {

/// What the search alone says of a join.
pub(super) open spec fn join_said(join: Join, left: Sum, right: Val, r: Sum) -> bool {
    &&& r.val.kind == join_column(
        join,
        column(left.val.kind, left.val.list),
        column(right.kind, right.list),
        left.val.check.says(),
        right.check.says(),
    ).kind
    &&& r.val.check.says() == join_type(
        join,
        (left.val.check.says(), false),
        (right.check.says(), false),
    ).0
    &&& !r.val.list
    &&& binds(join) ==> !r.timed
    &&& well_split(r)
}

/// A join is what the meaning makes of its two sides.
#[verifier::opaque]
pub(super) open spec fn join_told(join: Join, left: Sum, right: Val, r: Sum) -> bool {
    forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
        told_sides(left, right, w, at, a, b) && reaches(join, a, b) ==> told_sum(
            r,
            w,
            at,
            joined_by(join, a, b),
        )
}

/// The side of `-`, `*`, `/` and `%` that a sum is: its number, where a row says what it is.
spec fn counted(left: Sum) -> Val {
    match left.parts {
        Some((sum, _)) => sum,
        None => left.val,
    }
}

/// What is told of the parts of a join is told of the join.
#[verifier::spinoff_prover]
proof fn lemma_join_told(join: Join, left: Sum, right: Val, r: Sum)
    requires
        !left.timed,
        match join {
            Join::Point => forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
                told_both(left.val, right, w, at, a, b) ==> told_sum(r, w, at, concatenated(a, b)),
            Join::Plus => {
                ||| forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
                    told_both(left.val, right, w, at, a, b) && reaches(join, a, b) ==> told_sum(
                        r,
                        w,
                        at,
                        added(a, b),
                    )
                ||| left.parts matches Some((sum, texts)) && forall|
                    w: World,
                    at: Scope,
                    a: Meant,
                    b: Meant,
                | #[trigger]
                    told_split(sum, texts, right, w, at, a, b) && reaches(join, a, b) ==> told_sum(
                        r,
                        w,
                        at,
                        added(a, b),
                    )
            },
            _ => {
                forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
                    told_both(counted(left), right, w, at, a, b) && reaches(join, a, b)
                        ==> told_sum(r, w, at, worked(join, a, b))
            },
        },
    ensures
        join_told(join, left, right, r),
{
    hide(added);
    hide(worked);
    hide(concatenated);
    hide(reaches);
    reveal(join_told);
    assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
        told_sides(left, right, w, at, a, b) && reaches(join, a, b) implies told_sum(
        r,
        w,
        at,
        joined_by(join, a, b),
    ) by {
        assert(told_both(left.val, right, w, at, a, b));
        if let Some((sum, texts)) = left.parts {
            assert(a.ty is Num || a.ty is Str);
            assert(told_split(sum, texts, right, w, at, a, b));
        }
        match join {
            Join::Point => {},
            Join::Plus => {},
            _ => {
                if let Some((sum, _)) = left.parts {
                    lemma_worked_split(join, a, b);
                    assert(told_both(counted(left), right, w, at, number_of(a), b));
                    assert(told_sum(r, w, at, worked(join, number_of(a), b)));
                } else {
                    assert(told_both(counted(left), right, w, at, a, b));
                }
            },
        }
    }
}

/// So a difference of numbers is what `-` gives.
#[verifier::spinoff_prover]
proof fn lemma_told_less(r: Sum, left: Val, right: Val, cut: bool)
    requires
        reads_as_number(left) && reads_as_number(right) ==> forall|
            w: World,
            at: Scope,
            a: Meant,
            b: Meant,
            m: Meant,
        | #[trigger]
            told_both(left, right, w, at, a, b) && #[trigger] is_number(
                sum_in(operation(true), a, b),
                m,
            ) ==> told_sum(r, w, at, m),
    ensures
        reads_as_number(left) && reads_as_number(right) ==> forall|
            w: World,
            at: Scope,
            a: Meant,
            b: Meant,
        | #[trigger]
            told_both(left, right, w, at, a, b) && reaches(Join::Minus, a, b) ==> told_sum(
                r,
                w,
                at,
                worked(Join::Minus, a, b),
            ),
{
    assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger]
        told_both(left, right, w, at, a, b) && reaches(Join::Minus, a, b) && reads_as_number(left)
            && reads_as_number(right) implies told_sum(r, w, at, worked(Join::Minus, a, b)) by {
        lemma_less(left, right, w, at, a, b);
        assert(is_number(sum_in(operation(true), a, b), worked(Join::Minus, a, b)));
    }
}

/// `*` and `/` as the module's arithmetic has them.
#[verifier::spinoff_prover]
proof fn lemma_product(join: Join, left: Val, right: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        told_both(left, right, w, at, a, b),
        reads_as_number(left),
        reads_as_number(right),
        join is Times || join is Over,
        reaches(join, a, b),
    ensures
        ({
            let m = worked(join, a, b);
            &&& m.v == if join is Times {
                arithmetic(Operation::Multiply, side(a), side(b))
            } else {
                divide(side(a), side(b), Quotient::Real)
            }
            &&& is_number(m.v, m)
            &&& m.v is Missing || m.v is Int || m.v is Real
        }),
{
    lemma_plain_work(Operation::Multiply, left, right, w, at, a, b);
    lemma_number_side(left, w, at, a);
    lemma_number_side(right, w, at, b);
}

/// `%` as the module has it: of a number above zero.
#[verifier::spinoff_prover]
proof fn lemma_left_over(left: Val, right: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        told_both(left, right, w, at, a, b),
        reads_as_number(left),
        reads_as_number(right),
    ensures
        ({
            let m = worked(Join::Modulo, a, b);
            let v = modulo(side(a), side(b), Whole::Floor);
            &&& m.v == if is_above(b) {
                v
            } else {
                Value::Missing
            }
            &&& is_number(m.v, m)
            &&& m.v is Missing || m.v is Int || m.v is Real
        }),
{
    lemma_plain_work(Operation::Multiply, left, right, w, at, a, b);
    lemma_number_side(left, w, at, a);
    lemma_number_side(right, w, at, b);
}

/// Whether a value is a number above zero.
spec fn is_above(b: Meant) -> bool {
    number_in(b) matches Some(y) && fraction(y).0 > 0
}

/// A comparison with 0 asks that.
#[verifier::spinoff_prover]
proof fn lemma_above(right: Val, w: World, at: Scope, b: Meant)
    requires
        told_val(right, w, at, b),
        reads_as_number(right),
    ensures
        compare_holds(Sign::Gt, b, Meant { v: Value::Int(0), ty: Ty::Num }) == is_above(b),
{
    lemma_number_side(right, w, at, b);
    let zero = Meant { v: Value::Int(0), ty: Ty::Num };
    assert(opentide_semantics::value::one(zero.v) == zero.v);
    if is_single(b) {
        lemma_sure(right, w, at, b);
        if let Some(y) = number_in(b) {
            assert(two_to(1074) > 0) by {
                opentide_semantics::algebra::values::lemma_two_to(1074, 0);
            }
            if let Value::Int(n) = y {
                assert(n * two_to(1074) > 0 <==> n > 0) by (nonlinear_arith)
                    requires
                        two_to(1074) > 0,
                ;
            }
        }
    }
}

/// The 0 that is written.
proof fn lemma_zero(zero: Val, w: World, at: Scope)
    requires
        zero.kind is Num,
        !zero.list,
        zero.whole_of == Some(0i64),
        zero.types == (Types { field: false, num: true, text: false }),
        plainly(zero.term.formal()),
        worth(w, zero.term, at, Value::Int(0)),
    ensures
        told_val(zero, w, at, Meant { v: Value::Int(0), ty: Ty::Num }),
{
    assert(listed(Value::Int(0)) == seq![Value::Int(0)]);
}

/// `%` by a number that is written.
#[verifier::spinoff_prover]
proof fn lemma_by_whole(right: Val, w: World, at: Scope, a: Meant, b: Meant, n: i64)
    requires
        told_val(right, w, at, b),
        right.whole_of == Some(n),
    ensures
        n <= 0 ==> worked(Join::Modulo, a, b) == nothing(),
        n > 0 && reads_as_number(right) ==> is_above(b),
{
    if reads_as_number(right) {
        lemma_number_side(right, w, at, b);
    }
}

} // verus!

#[verus_verify]
impl Lowering<'_> {
    /// `-a`: `0` less the number that it is.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            r.kind is Num && !r.list && r.check is Num,
            cut_free(*final(self), *old(self)) ==> told_less(*value, r),
    )]
    pub(super) fn less_than_zero(&mut self, place: ByteSpan, value: &Val) -> Val {
        proof! { old(self).lemma_aside_self(); }
        if let Some(n) = value.whole_of {
            // One less than every whole number has none above zero.
            let less = if n == i64::MIN { i64::MAX } else { -n };
            let r = Val::whole(less);
            proof! { lemma_less_whole(*value, r, n, less); }
            return r;
        }
        if matches!(what(value), What::Text) {
            let r = no_sum(Kind::Num, Check::Num);
            proof! { lemma_less_text(*value, r); }
            return r.val;
        }
        if may_be_made(value) {
            self.guess(place);
        }
        proof_decl! { let ghost guessed = *self; }
        proof! { self.lemma_aside_self(); }
        if !is_exact(value) {
            self.digits();
        }
        let (zero, other) = (Val::whole(0).term, value.plain());
        proof_decl! { let ghost given = (zero, other); }
        let r = number(
            work(Work::Subtract, zero, other),
            Kind::Num,
            Check::Num,
            value.whole,
        );
        proof! {
            self.lemma_aside_trans(guessed, *old(self));
            if cut_free(*self, *old(self)) {
                lemma_cut_free_chain(*old(self), guessed, *self);
                lemma_less_number(*value, r, given.0, given.1);
            }
        }
        r
    }
}

verus! {

/// `-n` of a whole number that is written.
#[verifier::spinoff_prover]
proof fn lemma_negated_whole(of: Val, w: World, at: Scope, m: Meant, n: i64)
    requires
        told_val(of, w, at, m),
        of.whole_of == Some(n),
        negates(m),
    ensures
        n > i64::MIN,
        negated(m) == (Meant { v: Value::Int(-n), ty: Ty::Num }),
{
    hide(arithmetic);
    let v = Value::Int(n as int);
    assert(m.v == v);
    assert(opentide_semantics::value::one(v) == v);
    assert(!(m.ty is Str) && !(m.ty is Bool));
    assert(number_in(m) == Some(v));
    lemma_times_less(v);
}

/// A whole number times `-1`.
#[verifier::spinoff_prover]
proof fn lemma_times_less(v: Value)
    requires
        v is Int,
    ensures
        arithmetic(Operation::Multiply, v, Value::Int(-1)) == int_value(-v->Int_0),
        arithmetic(Operation::Subtract, Value::Int(0), v) == int_value(-v->Int_0),
{
    hide(fraction);
    let x = v->Int_0;
    assert(opentide_semantics::value::one(v) == v);
    assert(x * -1 == -x) by (nonlinear_arith);
}

/// The same of a double.
#[verifier::spinoff_prover]
proof fn lemma_real_less(v: Value)
    requires
        v is Real,
    ensures
        arithmetic(Operation::Multiply, v, Value::Int(-1)) == arithmetic(
            Operation::Subtract,
            Value::Int(0),
            v,
        ),
{
    hide(real_value);
    assert(opentide_semantics::value::one(v) == v);
    let (m, e) = fraction(v);
    assert(m * -1 == 0 * e + -1 * (m * 1)) by (nonlinear_arith);
    assert(m * -1 == 0 * e + -1 * m * 1) by (nonlinear_arith);
    assert(e * 1 == 1 * e) by (nonlinear_arith);
}

/// `0` less a number is that number times `-1`.
#[verifier::spinoff_prover]
proof fn lemma_negated(of: Val, w: World, at: Scope, m: Meant)
    requires
        told_val(of, w, at, m),
        reads_as_number(of),
        negates(m),
    ensures
        arithmetic(Operation::Subtract, Value::Int(0), side(m)) == negated(m).v,
        is_number(negated(m).v, negated(m)),
        negated(m).v is Missing || negated(m).v is Int || negated(m).v is Real,
{
    hide(arithmetic);
    lemma_number_side(of, w, at, m);
    lemma_plain_zero(of, w, at, m);
    if let Some(x) = number_in(m) {
        lemma_whole_or_not(Operation::Subtract, Value::Int(0), x);
        if x is Int {
            lemma_times_less(x);
        } else {
            lemma_real_less(x);
        }
    }
}

/// `0` less a side is `0` less the number it is.
#[verifier::spinoff_prover]
proof fn lemma_plain_zero(of: Val, w: World, at: Scope, m: Meant)
    requires
        told_val(of, w, at, m),
        reads_as_number(of),
    ensures
        arithmetic(Operation::Subtract, Value::Int(0), side(m)) == match number_in(m) {
            Some(x) => arithmetic(Operation::Subtract, Value::Int(0), x),
            None => Value::Missing,
        },
{
    hide(fraction);
    lemma_number_side(of, w, at, m);
}

/// What is told of `-a` in each of its shapes.
pub(super) open spec fn told_less(value: Val, r: Val) -> bool {
    forall|w: World, at: Scope, m: Meant| #[trigger]
        told_val(value, w, at, m) && negates(m) ==> told_val(r, w, at, negated(m))
}

#[verifier::spinoff_prover]
proof fn lemma_less_whole(value: Val, r: Val, n: i64, k: i64)
    requires
        value.whole_of == Some(n),
        n > i64::MIN ==> k == -n,
        r.whole_of == Some(k),
        r.kind is Num && !r.list,
        r.types == (Types { field: false, num: true, text: false }),
        plainly(r.term.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, Value::Int(k as int)),
    ensures
        told_less(value, r),
{
    hide(negates);
    hide(negated);
    assert forall|w: World, at: Scope, m: Meant| #[trigger]
        told_val(value, w, at, m) && negates(m) implies told_val(r, w, at, negated(m)) by {
        lemma_negated_whole(value, w, at, m, n);
        let v = Value::Int(k as int);
        assert(worth(w, r.term, at, v));
        assert(listed(v) == seq![v]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_less_text(value: Val, r: Sum)
    requires
        sure_text(value),
        r.val.kind is Num,
        !r.timed,
        forall|w: World, at: Scope| #[trigger] told_sum(r, w, at, nothing()),
    ensures
        told_less(value, r.val),
{
    assert forall|w: World, at: Scope, m: Meant| #[trigger]
        told_val(value, w, at, m) && negates(m) implies told_val(r.val, w, at, negated(m)) by {
        if is_single(m) {
            lemma_sure(value, w, at, m);
        }
        assert(told_sum(r, w, at, nothing()));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_less_number(value: Val, r: Val, zero: Term, other: Term)
    requires
        reads_as_number(value),
        r.kind is Num && !r.list && r.whole_of is None,
        r.types == (Types { field: false, num: true, text: false }),
        plainly(r.term.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, zero, at, Value::Int(0)),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, value.term, at, v) ==> worth(w, other, at, super::as_tested(value.kind, v)),
        forall|w: World, at: Scope, a: Value, b: Value| #[trigger]
            two_worth(w, zero, other, at, a, b) ==> worth(
                w,
                r.term,
                at,
                arithmetic(Operation::Subtract, a, b),
            ),
    ensures
        told_less(value, r),
{
    hide(negates);
    hide(negated);
    hide(arithmetic);
    assert forall|w: World, at: Scope, m: Meant| #[trigger]
        told_val(value, w, at, m) && negates(m) implies told_val(r, w, at, negated(m)) by {
        lemma_side(value, w, at, m);
        assert(worth(w, zero, at, Value::Int(0)));
        assert(two_worth(w, zero, other, at, Value::Int(0), side(m)));
        lemma_negated(value, w, at, m);
        lemma_number_told(r, w, at, negated(m).v, negated(m));
    }
}

} // verus!
