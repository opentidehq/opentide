//! What a condition is when the query is planned, before an event is read.

use super::connected::Cond;
#[cfg(verus_keep_ghost)]
use super::connected::{
    answers, every, held, lemma_every_of, lemma_is, lemma_is_true, lemma_negated, lemma_settled,
    lemma_three, one_of_them, turned_answer,
};
#[cfg(verus_keep_ghost)]
use super::listed::lemma_of_nothing;
#[cfg(verus_keep_ghost)]
use super::shape::lemma_more;
#[cfg(verus_keep_ghost)]
use super::shape::{any_mapped, is_condition, is_sure, lemma_sure_mapped, lemma_unmapped};
use super::shape::{fields_in, literal_of, reads_a_sure_field};
#[cfg(verus_keep_ghost)]
use super::shape::{lemma_anywhere_names, lemma_names};
use super::{Lower, names_of, truth};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::Asked;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    anywhere, boxed_run, constant as constant_of, constants, is_order, mapped_in, optional_beside,
    run_with_null, runs, unordered,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{as_double, is_numeric, literal_in, names_a_field, place_of};
use crate::eql::value::Literal;
use crate::form::Predicate;
use crate::index::negated;
#[cfg(verus_keep_ghost)]
use crate::indexed::itself;
#[cfg(verus_keep_ghost)]
use crate::told::true_when;
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
use opentide_eql::reading::{Expr, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{by_units, utf16};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::nearest;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as MeansValue;
use std::cmp::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

/// What a condition is without an event to read.
#[verus_verify]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Settled {
    /// It reads a field.
    No,
    /// It is this for every event.
    Is(bool),
    /// It reads none, or one that may have no mapping, and this lowering does not
    /// say what it is.
    Unsure,
}

/// Whether a condition is the same for every event.
#[verus_spec(r =>
    ensures
        settles(*node, r),
    decreases node, 1nat,
)]
pub fn settled(node: &Expr) -> Settled {
    match &node.says {
        Says::Bool(b) => {
            proof! { lemma_bool_settles(*node, *b); }
            Settled::Is(*b)
        }
        Says::Not(of) => {
            let under = settled(of);
            proof! { lemma_not_settles(*node, **of, under); }
            match under {
                Settled::Is(b) => Settled::Is(!b),
                other => other,
            }
        }
        Says::And(parts) => {
            proof_with! { Ghost(*node) }
            let r = joined(parts, false);
            proof! { lemma_and_settles(*node, parts@, r); }
            r
        }
        Says::Or(parts) => {
            proof_with! { Ghost(*node) }
            let r = joined(parts, true);
            proof! { lemma_or_settles(*node, parts@, r); }
            r
        }
        _ if reads_a_sure_field(node) => {
            proof! { lemma_sure_settles(*node); }
            Settled::No
        }
        Says::Compare(left, sign, right) => {
            let r = compared_literals(left, *sign, right);
            proof! { lemma_compare_settles(*node, **left, *sign, **right, r); }
            r
        }
        _ => Settled::Unsure,
    }
}

/// What a comparison of two literals is.
#[verus_spec(r =>
    ensures
        r is Unsure || r is Is,
        r matches Settled::Is(b) ==> literal_in(*left) is Some && literal_in(*right) is Some
            && forall|q: Asked| #[trigger] constants(q, itself(literal_in(*left)->0), sign, itself(literal_in(*right)->0)) == Some(b),
)]
pub(in crate::eql) fn compared_literals(left: &Expr, sign: Sign, right: &Expr) -> Settled {
    let (Some(a), Some(b)) = (literal_of(left), literal_of(right)) else {
        return Settled::Unsure;
    };
    match known_order(&a, sign, &b) {
        Some(is) => Settled::Is(is),
        None => Settled::Unsure,
    }
}

/// What a comparison of two literals is; `None` for literals of two kinds, and for an order
/// of two that have none.
#[verus_spec(r =>
    ensures
        match r {
            Some(t) => crate::eql::value::of_a_kind(a.means(), b.means()) && forall|q: Asked|
                #[trigger] constants(q, itself(a.means()), sign, itself(b.means())) == Some(t),
            None => !crate::eql::value::of_a_kind(a.means(), b.means()) || a is Bool || a is Null,
        },
)]
#[expect(clippy::collapsible_if, reason = "Verus reads no `let` in a condition")]
pub(super) fn known_order(a: &Literal, sign: Sign, b: &Literal) -> Option<bool> {
    if let Some(order) = numbers_in_order(a, b) {
        proof! {
            assert forall|q: Asked| #[trigger] constants(q, itself(a.means()), sign, itself(b.means())) == Some(holds_in(sign, order)) by {
                lemma_numbers(q, itself(a.means()), sign, itself(b.means()), order);
            }
        }
        return Some(holds_of(sign, order));
    }
    if !matches!(sign, Sign::Eq | Sign::Ne) {
        if let (Literal::Text(x), Literal::Text(y)) = (a, b) {
            let order = texts_in_order(x, y);
            proof! {
                assert forall|q: Asked| #[trigger] constants(q, itself(a.means()), sign, itself(b.means())) == Some(holds_in(sign, order)) by {
                    lemma_units(q, x@, sign, y@, order);
                }
            }
            return Some(holds_of(sign, order));
        }
    }
    let same = same_of_a_kind(a, b);
    proof! {
        if let Some(same) = same {
            assert forall|q: Asked| {
                &&& #[trigger] constants(q, itself(a.means()), sign, itself(b.means())) == Some(same) || !(sign is Eq)
                &&& constants(q, itself(a.means()), sign, itself(b.means())) == Some(!same) || !(sign is Ne)
            } by {
                assert(constants(q, itself(a.means()), Sign::Eq, itself(b.means())) == Some(same));
            }
        }
    }
    match (same, sign) {
        (Some(same), Sign::Eq) => Some(same),
        (Some(same), Sign::Ne) => Some(!same),
        _ => None,
    }
}

/// Whether two literals of one kind that is no number are the same; `None` for
/// numbers, and for literals of two kinds.
#[verus_spec(r =>
    ensures
        r is Some == (crate::eql::value::of_a_kind(left.means(), right.means()) && !(left is Int)
            && !(left is Real)),
        r matches Some(same) ==> forall|q: Asked|
            {
                &&& #[trigger] constants(q, itself(left.means()), Sign::Eq, itself(right.means())) == Some(same)
                &&& constants(q, itself(left.means()), Sign::Ne, itself(right.means())) == Some(!same)
            },
)]
fn same_of_a_kind(left: &Literal, right: &Literal) -> Option<bool> {
    match (left, right) {
        (Literal::Null, Literal::Null) => Some(true),
        (Literal::Text(a), Literal::Text(b)) => Some(a == b),
        (Literal::Bool(a), Literal::Bool(b)) => Some(*a == *b),
        _ => None,
    }
}

/// The order Java puts two numbers in: whole ones exactly, and any others as
/// doubles, minus zero before zero. `None` where one is no number.
#[verus_spec(r => ensures r == order_of_numbers(itself(left.means()), itself(right.means())))]
pub(super) fn numbers_in_order(left: &Literal, right: &Literal) -> Option<Ordering> {
    Some(match (left, right) {
        (Literal::Int(a), Literal::Int(b)) => a.cmp(b),
        (Literal::Int(a), Literal::Real(b, _)) => place(real(*a)).cmp(&place(*b)),
        (Literal::Real(a, _), Literal::Int(b)) => place(*a).cmp(&place(real(*b))),
        (Literal::Real(a, _), Literal::Real(b, _)) => place(*a).cmp(&place(*b)),
        _ => return None,
    })
}

/// The order Java puts two texts in, `String.compareTo`: by UTF-16 code units, which is
/// not the order of code points where a character past U+FFFF stands against one in
/// U+E000 to U+FFFF.
// unproved(library): `encode_utf16` is the standard library's; a unit test holds the order
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == order_of_units(left@, right@))]
pub(super) fn texts_in_order(left: &str, right: &str) -> Ordering {
    left.encode_utf16().cmp(right.encode_utf16())
}

/// The place of a double in Java's order, that of `total_cmp`.
#[verus_spec(r => ensures r as int == place_of(x.to_bits_spec()))]
fn place(x: f64) -> i64 {
    let bits = x.to_bits();
    let sign = 1_u64 << 63;
    proof! { assert(1_u64 << 63 == 0x8000_0000_0000_0000_u64) by (bit_vector); }
    match bits.checked_sub(sign) {
        Some(size) => -i64::try_from(size).unwrap_or(i64::MAX) - 1,
        None => i64::try_from(bits).unwrap_or(i64::MAX),
    }
}

/// A whole number as a double, as Java widens one.
// unproved(library): Verus says nothing of what a cast to a double gives
#[verus_verify(external_body)]
#[verus_spec(r => ensures nearest(n as int, 1) == Some(r.to_bits_spec()))]
#[expect(
    clippy::cast_precision_loss,
    reason = "Java rounds a long it widens in the same way"
)]
pub(super) const fn real(n: i64) -> f64 {
    n as f64
}

/// The same of the parts of a connective, where a part that is `decides` decides
/// the whole.
#[verus_spec(r =>
    with Ghost(node): Ghost<Expr>
    requires
        parts@ == parts_of(node),
    ensures
        joins(parts@, decides, r),
    decreases node, 0nat,
)]
fn joined(parts: &[Expr], decides: bool) -> Settled {
    let (mut found, mut unsure, mut field) = (false, false, false);
    proof! { lemma_parts_smaller(node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            parts@ == parts_of(node),
            forall|i: int| 0 <= i < parts_of(node).len() ==> is_smaller_than(#[trigger] parts_of(node)[i], node),
            found ==> exists|i: int| 0 <= i < n && known(#[trigger] parts@[i], decides),
            !found && !unsure && !field ==> forall|i: int| 0 <= i < n ==> known(#[trigger] parts@[i], !decides),
            !found && !unsure ==> forall|i: int| 0 <= i < n ==> never_known(#[trigger] parts@[i], decides),
            field ==> exists|i: int| 0 <= i < n && never_known(#[trigger] parts@[i], !decides),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(node)[n as int], node)); }
        let part = settled(&parts[n]);
        proof! { lemma_settles(parts@[n as int], part); }
        match part {
            Settled::Is(is) if is == decides => found = true,
            Settled::Is(_) => {}
            Settled::Unsure => unsure = true,
            Settled::No => field = true,
        }
        n += 1;
    }
    if found {
        Settled::Is(decides)
    } else if unsure {
        Settled::Unsure
    } else if field {
        Settled::No
    } else {
        Settled::Is(!decides)
    }
}

/// What Elasticsearch knows of a condition when it plans the query: that it is
/// true of the event it is asked about, or that it is false.
#[verus_verify]
pub(super) struct Planned {
    pub(super) holds: Predicate,
    pub(super) fails: Predicate,
}

/// A part of a connective, lowered.
#[verus_verify]
pub(super) struct Part {
    pub(super) cond: Cond,
    pub(super) known: Planned,
    pub(super) mark: Settled,
}

#[verus_verify]
impl Planned {
    /// What it knows of a condition that is this for every event.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope, no: bool| no != b ==> #[trigger] knows(w, r, at, b, no),
    )]
    pub(super) fn always(b: bool) -> Self {
        let r = Self {
            holds: Predicate::literal(truth(b)),
            fails: Predicate::literal(truth(!b)),
        };
        proof! {
            assert forall|w: World, at: Scope, no: bool| no != b implies #[trigger] knows(w, r, at, b, no) by {
                lemma_is(w, r.holds, at, b);
                lemma_is(w, r.fails, at, !b);
            }
        }
        r
    }

    /// What it knows of one that reads a field an index has.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope| #[trigger] knows(w, r, at, false, false),
    )]
    pub(super) fn never() -> Self {
        let r = Self {
            holds: Predicate::literal(Truth::False),
            fails: Predicate::literal(Truth::False),
        };
        proof! {
            assert forall|w: World, at: Scope| #[trigger] knows(w, r, at, false, false) by {
                lemma_is(w, r.holds, at, false);
                lemma_is(w, r.fails, at, false);
            }
        }
        r
    }
}

/// Whether a comparison holds of two values in an order.
#[verus_spec(r => ensures r == holds_in(sign, order))]
pub(super) const fn holds_of(sign: Sign, order: Ordering) -> bool {
    match sign {
        Sign::Eq => matches!(order, Ordering::Equal),
        Sign::Ne => !matches!(order, Ordering::Equal),
        Sign::Lt => matches!(order, Ordering::Less),
        Sign::Le => !matches!(order, Ordering::Greater),
        Sign::Gt => matches!(order, Ordering::Greater),
        Sign::Ge => !matches!(order, Ordering::Less),
    }
}

#[verus_verify]
impl Lower<'_> {
    /// What is known of a condition without connectives when the query is
    /// planned: its answer, where it reads no field an index has.
    #[verus_spec(r =>
        requires
            !(node.says is And || node.says is Or || node.says is Not),
            settles(*node, mark),
        ensures
            forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger self.fits(q, w, at), meaning::conditions::answer(q, whole, *node)]
                self.fits(q, w, at) && answers(w, *cond, at, meaning::conditions::answer(q, whole, *node))
                    ==> knows(w, r, at, planned(q, whole, *node, true), planned(q, whole, *node, false)),
    )]
    pub(super) fn known(&self, node: &Expr, cond: &Cond, mark: Settled) -> Planned {
        if let Settled::Is(b) = mark {
            let r = Planned::always(b);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                    self.fits(q, w, at) implies #[trigger] knows(w, r, at, planned(q, whole, *node, true), planned(q, whole, *node, false)) by {
                    assert(marked(q, whole, *node, mark));
                    assert(knows(w, r, at, b, !b));
                }
            }
            return r;
        }
        // What reads a field an index has is not known.
        if reads_a_sure_field(node) {
            let r = Planned::never();
            proof! {
                assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                    self.fits(q, w, at) implies #[trigger] knows(w, r, at, planned(q, whole, *node, true), planned(q, whole, *node, false)) by {
                    lemma_sure_mapped(q, *node);
                    lemma_leaf_planned(q, whole, *node);
                }
            }
            return r;
        }
        let fields = fields_in(node);
        let names = names_of(&fields);
        let (mut holds, mut fails) = (Vec::new(), Vec::new());
        proof_decl! { let ghost mut none = None::<Predicate>; }
        if !names.is_empty() {
            let mapped = self.mapped(&names);
            let unmapped = negated(mapped);
            proof! {
                none = Some(unmapped);
                assert forall|q: Asked, w: World, at: Scope|
                    #![trigger self.fits(q, w, at)]
                    self.fits(q, w, at) implies true_when(w, unmapped, at, !any_mapped(q, names@)) by {
                    assert(true_when(w, mapped, at, any_mapped(q, names@)));
                    lemma_negated(w, unmapped, mapped, at, any_mapped(q, names@));
                }
            }
            holds.push(unmapped.again());
            fails.push(unmapped);
        }
        proof_decl! { let ghost first = holds@.len() as int; }
        if let Some(has) = &cond.has {
            holds.push(has.again());
            fails.push(has.again());
        }
        proof_decl! { let ghost second = holds@.len() as int; }
        let truly = Predicate::settle(cond.holds.again());
        let falsely = negated(cond.holds.again());
        proof_decl! { let ghost (true_is, false_is) = (truly, falsely); }
        holds.push(truly);
        fails.push(falsely);
        proof_decl! { let ghost (holds_of, fails_of) = (holds@, fails@); }
        let r = Planned {
            holds: Predicate::all(holds),
            fails: Predicate::all(fails),
        };
        proof! {
            assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger self.fits(q, w, at), meaning::conditions::answer(q, whole, *node)]
                self.fits(q, w, at) && answers(w, *cond, at, meaning::conditions::answer(q, whole, *node))
                    implies knows(w, r, at, planned(q, whole, *node, true), planned(q, whole, *node, false)) by {
                let a = meaning::conditions::answer(q, whole, *node);
                let h = held(w, *cond, at, a);
                let mapped = any_mapped(q, names@);
                lemma_unmapped(q, *node, fields@, names@);
                lemma_leaf_planned(q, whole, *node);
                lemma_is_true(w, *cond, at, a);
                lemma_settled(w, true_is, cond.holds, at, h);
                lemma_negated(w, false_is, cond.holds, at, h);
                let before = if names@.len() > 0 { seq![!mapped] } else { Seq::empty() };
                let has = if cond.has is Some { seq![a is Some] } else { Seq::empty() };
                let yes = before + has + seq![h];
                let no = before + has + seq![!h];
                assert forall|i: int| 0 <= i < holds_of.len() implies {
                    &&& true_when(w, #[trigger] holds_of[i], at, yes[i])
                    &&& true_when(w, fails_of[i], at, no[i])
                } by {
                    if i < first {
                        assert(true_when(w, none->0, at, !mapped));
                    } else if i < second {
                        assert(true_when(w, cond.has->0, at, a is Some));
                    }
                }
                lemma_every_of(w, r.holds, holds_of, at, yes);
                lemma_every_of(w, r.fails, fails_of, at, no);
                lemma_three(before, has, h);
                lemma_three(before, has, !h);
            }
        }
        r
    }
}

verus! {

/// Whether a comparison holds of two values in an order.
pub(super) open(super) spec fn holds_in(sign: Sign, order: Ordering) -> bool {
    match sign {
        Sign::Eq => order is Equal,
        Sign::Ne => !(order is Equal),
        Sign::Lt => order is Less,
        Sign::Le => !(order is Greater),
        Sign::Gt => order is Greater,
        Sign::Ge => !(order is Less),
    }
}

/// The order Java puts two numbers in; `None` where one is no number.
pub(super) open(super) spec fn order_of_numbers(a: MeansValue, b: MeansValue) -> Option<Ordering> {
    if !is_numeric(a) || !is_numeric(b) {
        None
    } else {
        let (x, y) = match (a, b) {
            (MeansValue::Int(x), MeansValue::Int(y)) => (x, y),
            _ => (as_double(a), as_double(b)),
        };
        Some(
            if x < y {
                Ordering::Less
            } else if x == y {
                Ordering::Equal
            } else {
                Ordering::Greater
            },
        )
    }
}

/// The parts of a connective, as its list.
pub(super) open(super) spec fn connected(of: Expr) -> Seq<Expr> {
    match of.says {
        Says::And(all) | Says::Or(all) => all@,
        _ => Seq::empty(),
    }
}

/// Whether what is known of a condition says so: that it is true, and that it is
/// false.
pub(super) open(super) spec fn knows(w: World, r: Planned, at: Scope, yes: bool, no: bool) -> bool {
    &&& true_when(w, r.holds, at, yes)
    &&& true_when(w, r.fails, at, no)
}

/// Whether Elasticsearch knows a condition to be `is` when it plans the query.
pub(super) open(super) spec fn planned(q: Asked, whole: Expr, c: Expr, b: bool) -> bool {
    meaning::conditions::settled(q, whole, c) && meaning::conditions::answer(q, whole, c) == Some(b)
}

/// What a mark says of a condition.
pub(super) open(super) spec fn marked(q: Asked, whole: Expr, c: Expr, mark: Settled) -> bool {
    match mark {
        Settled::Is(b) => planned(q, whole, c, b),
        Settled::No => !planned(q, whole, c, true) && !planned(q, whole, c, false),
        Settled::Unsure => true,
    }
}

/// The same for every query and every condition it stands in.
pub open(super) spec fn settles(node: Expr, mark: Settled) -> bool {
    forall|q: Asked, whole: Expr| #[trigger] marked(q, whole, node, mark)
}

/// What the lowering of a part says.
pub(super) open(super) spec fn lowered(
    w: World,
    part: Part,
    at: Scope,
    a: Option<bool>,
    yes: bool,
    no: bool,
) -> bool {
    &&& answers(w, part.cond, at, a)
    &&& knows(w, part.known, at, yes, no)
    &&& yes ==> a == Some(true)
    &&& no ==> a == Some(false)
    &&& part.mark == Settled::Is(false) ==> no
    &&& !(part.mark is Unsure) && part.mark != Settled::Is(false) ==> !no
}

pub(super) open(super) spec fn lowered_as(
    w: World,
    part: Part,
    at: Scope,
    q: Asked,
    whole: Expr,
    node: Expr,
) -> bool {
    lowered(
        w,
        part,
        at,
        meaning::conditions::answer(q, whole, node),
        planned(q, whole, node, true),
        planned(q, whole, node, false),
    )
}

pub(super) open(super) spec fn lowered_parts(
    w: World,
    parts: Seq<Part>,
    at: Scope,
    a: Seq<Option<bool>>,
    yes: Seq<bool>,
    no: Seq<bool>,
) -> bool {
    &&& a.len() == parts.len() && yes.len() == parts.len() && no.len() == parts.len()
    &&& forall|i: int|
        0 <= i < parts.len() ==> lowered(w, #[trigger] parts[i], at, a[i], yes[i], no[i])
}

pub(super) open(super) spec fn answers_of(q: Asked, whole: Expr, parts: Seq<Expr>) -> Seq<
    Option<bool>,
> {
    Seq::new(parts.len(), |i: int| meaning::conditions::answer(q, whole, parts[i]))
}

pub(super) open(super) spec fn plans_of(q: Asked, whole: Expr, parts: Seq<Expr>, b: bool) -> Seq<
    bool,
> {
    Seq::new(parts.len(), |i: int| planned(q, whole, parts[i], b))
}

pub(super) proof fn lemma_lowered_parts(
    w: World,
    lowered: Seq<Part>,
    at: Scope,
    q: Asked,
    whole: Expr,
    parts: Seq<Expr>,
)
    requires
        lowered.len() == parts.len(),
        forall|i: int|
            0 <= i < lowered.len() ==> #[trigger] lowered_as(w, lowered[i], at, q, whole, parts[i]),
    ensures
        lowered_parts(
            w,
            lowered,
            at,
            answers_of(q, whole, parts),
            plans_of(q, whole, parts, true),
            plans_of(q, whole, parts, false),
        ),
{
    assert forall|i: int| 0 <= i < lowered.len() implies self::lowered(
        w,
        #[trigger] lowered[i],
        at,
        answers_of(q, whole, parts)[i],
        plans_of(q, whole, parts, true)[i],
        plans_of(q, whole, parts, false)[i],
    ) by {
        assert(lowered_as(w, lowered[i], at, q, whole, parts[i]));
    }
}

/// The answer of an `and`, from those of its parts and which are planned false.
pub(super) open(super) spec fn and_answer(a: Seq<Option<bool>>, no: Seq<bool>) -> Option<bool> {
    if one_of_them(no) {
        Some(false)
    } else if exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is None {
        None
    } else {
        Some(forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == Some(true))
    }
}

/// The same of an `or`.
pub(super) open(super) spec fn or_answer(a: Seq<Option<bool>>, no: Seq<bool>) -> Option<bool> {
    if exists|i: int| 0 <= i < a.len() && #[trigger] a[i] == Some(true) {
        Some(true)
    } else if (exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is None) && forall|i: int|
        0 <= i < a.len() ==> (#[trigger] a[i]) is None || no[i] {
        None
    } else {
        Some(false)
    }
}

pub(super) proof fn lemma_and_planned(q: Asked, whole: Expr, c: Expr)
    requires
        c.says is And,
    ensures
        meaning::conditions::answer(q, whole, c) == and_answer(
            answers_of(q, whole, parts_of(c)),
            plans_of(q, whole, parts_of(c), false),
        ),
        planned(q, whole, c, true) == every(plans_of(q, whole, parts_of(c), true)),
        planned(q, whole, c, false) == one_of_them(plans_of(q, whole, parts_of(c), false)),
{
    let parts = parts_of(c);
    let a = answers_of(q, whole, parts);
    let yes = plans_of(q, whole, parts, true);
    let no = plans_of(q, whole, parts, false);
    let all = connected(c);
    assert(all == parts);
    let decided = exists|i: int|
        0 <= i < all.len() && meaning::conditions::settled(q, whole, #[trigger] all[i])
            && meaning::conditions::answer(q, whole, all[i]) == Some(false);
    let open = exists|i: int|
        0 <= i < all.len() && meaning::conditions::answer(q, whole, #[trigger] all[i]) is None;
    let truly = forall|i: int|
        0 <= i < all.len() ==> meaning::conditions::answer(q, whole, #[trigger] all[i]) == Some(
            true,
        );
    let settled = forall|i: int|
        0 <= i < all.len() ==> meaning::conditions::settled(q, whole, #[trigger] all[i]);
    assert(decided == one_of_them(no)) by {
        if decided {
            let i = choose|i: int|
                0 <= i < all.len() && meaning::conditions::settled(q, whole, #[trigger] all[i])
                    && meaning::conditions::answer(q, whole, all[i]) == Some(false);
            assert(no[i]);
        }
        if one_of_them(no) {
            let i = choose|i: int| 0 <= i < no.len() && #[trigger] no[i];
            assert(meaning::conditions::settled(q, whole, all[i]));
        }
    }
    assert(open == exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is None) by {
        if open {
            let i = choose|i: int|
                0 <= i < all.len() && meaning::conditions::answer(
                    q,
                    whole,
                    #[trigger] all[i],
                ) is None;
            assert(a[i] is None);
        }
        if exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is None {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is None;
            assert(meaning::conditions::answer(q, whole, all[i]) is None);
        }
    }
    assert(truly == forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == Some(true)) by {
        if truly {
            assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == Some(true) by {
                assert(meaning::conditions::answer(q, whole, all[i]) == Some(true));
            }
        }
        if forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == Some(true) {
            assert forall|i: int| 0 <= i < all.len() implies meaning::conditions::answer(
                q,
                whole,
                #[trigger] all[i],
            ) == Some(true) by {
                assert(a[i] == Some(true));
            }
        }
    }
    assert(meaning::conditions::settled(q, whole, c) == (decided || settled));
    assert(every(yes) == (settled && truly && !decided)) by {
        if every(yes) {
            assert forall|i: int| 0 <= i < all.len() implies meaning::conditions::settled(
                q,
                whole,
                #[trigger] all[i],
            ) && meaning::conditions::answer(q, whole, all[i]) == Some(true) by {
                assert(yes[i]);
            }
        }
        if settled && truly {
            assert forall|i: int| 0 <= i < yes.len() implies #[trigger] yes[i] by {
                assert(meaning::conditions::settled(q, whole, all[i]));
                assert(meaning::conditions::answer(q, whole, all[i]) == Some(true));
            }
        }
    }
    if !decided && settled && !open && !truly {
        let i = choose|i: int|
            0 <= i < all.len() && meaning::conditions::answer(q, whole, #[trigger] all[i]) != Some(
                true,
            );
        assert(meaning::conditions::settled(q, whole, all[i]));
        assert(meaning::conditions::answer(q, whole, all[i]) == Some(false));
    }
}

pub(super) proof fn lemma_or_planned(q: Asked, whole: Expr, c: Expr)
    requires
        c.says is Or,
    ensures
        meaning::conditions::answer(q, whole, c) == or_answer(
            answers_of(q, whole, parts_of(c)),
            plans_of(q, whole, parts_of(c), false),
        ),
        planned(q, whole, c, true) == one_of_them(plans_of(q, whole, parts_of(c), true)),
        planned(q, whole, c, false) == every(plans_of(q, whole, parts_of(c), false)),
{
    let parts = parts_of(c);
    let a = answers_of(q, whole, parts);
    let yes = plans_of(q, whole, parts, true);
    let no = plans_of(q, whole, parts, false);
    let all = connected(c);
    assert(all == parts);
    let decided = exists|i: int|
        0 <= i < all.len() && meaning::conditions::settled(q, whole, #[trigger] all[i])
            && meaning::conditions::answer(q, whole, all[i]) == Some(true);
    let truly = exists|i: int|
        0 <= i < all.len() && meaning::conditions::answer(q, whole, #[trigger] all[i]) == Some(
            true,
        );
    let open = exists|i: int|
        0 <= i < all.len() && meaning::conditions::answer(q, whole, #[trigger] all[i]) is None;
    let left = forall|i: int|
        0 <= i < all.len() ==> meaning::conditions::answer(q, whole, #[trigger] all[i]) is None
            || meaning::conditions::settled(q, whole, all[i]);
    let settled = forall|i: int|
        0 <= i < all.len() ==> meaning::conditions::settled(q, whole, #[trigger] all[i]);
    assert(truly == exists|i: int| 0 <= i < a.len() && #[trigger] a[i] == Some(true)) by {
        if truly {
            let i = choose|i: int|
                0 <= i < all.len() && meaning::conditions::answer(q, whole, #[trigger] all[i])
                    == Some(true);
            assert(a[i] == Some(true));
        }
        if exists|i: int| 0 <= i < a.len() && #[trigger] a[i] == Some(true) {
            let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == Some(true);
            assert(meaning::conditions::answer(q, whole, all[i]) == Some(true));
        }
    }
    assert(open == exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is None) by {
        if open {
            let i = choose|i: int|
                0 <= i < all.len() && meaning::conditions::answer(
                    q,
                    whole,
                    #[trigger] all[i],
                ) is None;
            assert(a[i] is None);
        }
        if exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is None {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is None;
            assert(meaning::conditions::answer(q, whole, all[i]) is None);
        }
    }
    if !truly {
        assert(left == forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]) is None || no[i]) by {
            if left {
                assert forall|i: int| 0 <= i < a.len() implies (#[trigger] a[i]) is None
                    || no[i] by {
                    let of = meaning::conditions::answer(q, whole, all[i]);
                    assert(of != Some(true));
                    assert(a[i] == of);
                    assert(no[i] == planned(q, whole, all[i], false));
                    if of is Some {
                        assert(meaning::conditions::settled(q, whole, all[i]));
                        assert(of == Some(false));
                    }
                }
            }
            if forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]) is None || no[i] {
                assert forall|i: int| 0 <= i < all.len() implies meaning::conditions::answer(
                    q,
                    whole,
                    #[trigger] all[i],
                ) is None || meaning::conditions::settled(q, whole, all[i]) by {
                    assert(a[i] is None || no[i]);
                }
            }
        }
    }
    assert(meaning::conditions::settled(q, whole, c) == (decided || settled));
    assert(planned(q, whole, c, true) == decided);
    assert(decided == one_of_them(yes)) by {
        if decided {
            let i = choose|i: int|
                0 <= i < all.len() && meaning::conditions::settled(q, whole, #[trigger] all[i])
                    && meaning::conditions::answer(q, whole, all[i]) == Some(true);
            assert(yes[i]);
        }
        if one_of_them(yes) {
            let i = choose|i: int| 0 <= i < yes.len() && #[trigger] yes[i];
            assert(meaning::conditions::settled(q, whole, all[i]));
        }
    }
    assert(every(no) == (settled && !truly && !open)) by {
        if every(no) {
            assert forall|i: int| 0 <= i < all.len() implies meaning::conditions::settled(
                q,
                whole,
                #[trigger] all[i],
            ) && meaning::conditions::answer(q, whole, all[i]) == Some(false) by {
                assert(no[i]);
            }
        }
        if settled && !truly && !open {
            assert forall|i: int| 0 <= i < no.len() implies #[trigger] no[i] by {
                let of = meaning::conditions::answer(q, whole, all[i]);
                assert(meaning::conditions::settled(q, whole, all[i]));
                assert(of != Some(true));
                assert(of is Some);
                assert(of == Some(false));
                assert(no[i] == planned(q, whole, all[i], false));
            }
        }
    }
}

pub(super) proof fn lemma_not_planned(q: Asked, whole: Expr, c: Expr, of: Expr)
    requires
        c.says matches Says::Not(x) && *x == of,
    ensures
        meaning::conditions::answer(q, whole, c) == turned_answer(
            meaning::conditions::answer(q, whole, of),
            true,
        ),
        planned(q, whole, c, true) == planned(q, whole, of, false),
        planned(q, whole, c, false) == planned(q, whole, of, true),
{
}

/// A condition without connectives is planned where it reads no mapped field.
#[verifier::spinoff_prover]
proof fn lemma_leaf_planned(q: Asked, whole: Expr, c: Expr)
    requires
        !(c.says is And || c.says is Or || c.says is Not),
    ensures
        forall|b: bool| #[trigger]
            planned(q, whole, c, b) <==> !mapped_in(q, c) && meaning::conditions::answer(
                q,
                whole,
                c,
            ) == Some(b),
{
    hide(meaning::conditions::answer);
    // `in` with nothing but `null` is planned, and has no answer.
    if let Says::Among { of, how, values, .. } = c.says {
        if how is In && !meaning::conditions::is_condition(*of) && meaning::conditions::lists_null(
            values@,
        ) && forall|i: int|
            0 <= i < values@.len() ==> meaning::conditions::listed_null(#[trigger] values@[i])
                && !meaning::conditions::anywhere(*of, meaning::conditions::scaled_field(q)) {
            lemma_of_nothing(q, whole, c);
        }
    }
}

/// The answer of a condition is planned, or not, as its mark says.
pub(super) proof fn lemma_planned(q: Asked, whole: Expr, c: Expr, mark: Settled)
    requires
        settles(c, mark),
    ensures
        marked(q, whole, c, mark),
{
}

// What is known when the query is planned -------------------------------------
spec fn known(part: Expr, b: bool) -> bool {
    forall|q: Asked, whole: Expr| #[trigger] planned(q, whole, part, b)
}

spec fn never_known(part: Expr, b: bool) -> bool {
    forall|q: Asked, whole: Expr| !#[trigger] planned(q, whole, part, b)
}

/// What a mark says of a connective whose parts are these, one that is
/// `decides` deciding it.
spec fn joins(parts: Seq<Expr>, decides: bool, r: Settled) -> bool {
    match r {
        Settled::Is(b) => if b == decides {
            exists|i: int| 0 <= i < parts.len() && known(#[trigger] parts[i], decides)
        } else {
            forall|i: int| 0 <= i < parts.len() ==> known(#[trigger] parts[i], !decides)
        },
        Settled::No => (forall|i: int|
            0 <= i < parts.len() ==> never_known(#[trigger] parts[i], decides)) && exists|i: int|
            0 <= i < parts.len() && never_known(#[trigger] parts[i], !decides),
        Settled::Unsure => true,
    }
}

proof fn lemma_settles(part: Expr, mark: Settled)
    requires
        settles(part, mark),
    ensures
        mark matches Settled::Is(b) ==> known(part, b) && never_known(part, !b),
        mark is No ==> never_known(part, true) && never_known(part, false),
{
    if let Settled::Is(b) = mark {
        assert forall|q: Asked, whole: Expr| #[trigger] planned(q, whole, part, b) by {
            assert(marked(q, whole, part, mark));
        }
        let other = !b;
        assert forall|q: Asked, whole: Expr| !#[trigger] planned(q, whole, part, other) by {
            assert(marked(q, whole, part, mark));
        }
    }
    if mark is No {
        assert forall|q: Asked, whole: Expr| !#[trigger] planned(q, whole, part, true) by {
            assert(marked(q, whole, part, mark));
        }
        assert forall|q: Asked, whole: Expr| !#[trigger] planned(q, whole, part, false) by {
            assert(marked(q, whole, part, mark));
        }
    }
}

proof fn lemma_bool_settles(node: Expr, b: bool)
    requires
        node.says == Says::Bool(b),
    ensures
        settles(node, Settled::Is(b)),
{
    assert forall|q: Asked, whole: Expr| #[trigger] marked(q, whole, node, Settled::Is(b)) by {
        lemma_leaf_planned(q, whole, node);
        assert(!mapped_in(q, node));
        assert(planned(q, whole, node, b));
    }
}

proof fn lemma_not_settles(node: Expr, of: Expr, under: Settled)
    requires
        node.says matches Says::Not(x) && *x == of,
        settles(of, under),
    ensures
        settles(
            node,
            match under {
                Settled::Is(b) => Settled::Is(!b),
                other => other,
            },
        ),
{
    let r = match under {
        Settled::Is(b) => Settled::Is(!b),
        other => other,
    };
    assert forall|q: Asked, whole: Expr| #[trigger] marked(q, whole, node, r) by {
        assert(marked(q, whole, of, under));
        lemma_not_planned(q, whole, node, of);
    }
}

proof fn lemma_and_settles(node: Expr, parts: Seq<Expr>, r: Settled)
    requires
        node.says matches Says::And(all) && all@ == parts,
        joins(parts, false, r),
    ensures
        settles(node, r),
{
    assert forall|q: Asked, whole: Expr| #[trigger] marked(q, whole, node, r) by {
        lemma_and_planned(q, whole, node);
        assert(parts_of(node) == parts);
        let yes = plans_of(q, whole, parts, true);
        let no = plans_of(q, whole, parts, false);
        match r {
            Settled::Is(b) => {
                if b {
                    assert forall|i: int| 0 <= i < yes.len() implies #[trigger] yes[i] by {
                        assert(known(parts[i], true));
                        assert(planned(q, whole, parts[i], true));
                    }
                } else {
                    let i = choose|i: int|
                        0 <= i < parts.len() && known(#[trigger] parts[i], false);
                    assert(planned(q, whole, parts[i], false));
                    assert(no[i]);
                }
            },
            Settled::No => {
                if one_of_them(no) {
                    let i = choose|i: int| 0 <= i < no.len() && #[trigger] no[i];
                    assert(never_known(parts[i], false));
                    assert(!planned(q, whole, parts[i], false));
                }
                let i = choose|i: int|
                    0 <= i < parts.len() && never_known(#[trigger] parts[i], true);
                assert(!planned(q, whole, parts[i], true));
                assert(!yes[i]);
            },
            Settled::Unsure => {},
        }
    }
}

proof fn lemma_or_settles(node: Expr, parts: Seq<Expr>, r: Settled)
    requires
        node.says matches Says::Or(all) && all@ == parts,
        joins(parts, true, r),
    ensures
        settles(node, r),
{
    assert forall|q: Asked, whole: Expr| #[trigger] marked(q, whole, node, r) by {
        lemma_or_planned(q, whole, node);
        assert(parts_of(node) == parts);
        let yes = plans_of(q, whole, parts, true);
        let no = plans_of(q, whole, parts, false);
        match r {
            Settled::Is(b) => {
                if !b {
                    assert forall|i: int| 0 <= i < no.len() implies #[trigger] no[i] by {
                        assert(known(parts[i], false));
                        assert(planned(q, whole, parts[i], false));
                    }
                } else {
                    let i = choose|i: int| 0 <= i < parts.len() && known(#[trigger] parts[i], true);
                    assert(planned(q, whole, parts[i], true));
                    assert(yes[i]);
                }
            },
            Settled::No => {
                if one_of_them(yes) {
                    let i = choose|i: int| 0 <= i < yes.len() && #[trigger] yes[i];
                    assert(never_known(parts[i], true));
                    assert(!planned(q, whole, parts[i], true));
                }
                let i = choose|i: int|
                    0 <= i < parts.len() && never_known(#[trigger] parts[i], false);
                assert(!planned(q, whole, parts[i], false));
                assert(!no[i]);
            },
            Settled::Unsure => {},
        }
    }
}

proof fn lemma_sure_settles(node: Expr)
    requires
        !(node.says is And || node.says is Or || node.says is Not),
        anywhere(node, is_sure()),
    ensures
        settles(node, Settled::No),
{
    assert forall|q: Asked, whole: Expr| #[trigger] marked(q, whole, node, Settled::No) by {
        lemma_sure_mapped(q, node);
        lemma_leaf_planned(q, whole, node);
    }
}

/// A literal reads no field, and is no condition.
pub(in crate::eql) proof fn lemma_literal_shape(q: Asked, of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        !names_a_field(of),
        !meaning::conditions::is_condition(of),
        !mapped_in(q, of),
        constant_of(q, of) == itself(literal_in(of)->0),
    decreases of,
{
    lemma_parts_smaller(of);
    if let Says::Signed { of: x, .. } = of.says {
        assert(is_smaller_than(*x, of));
        lemma_literal_shape(q, *x);
        assert(parts_of(of) =~= seq![*x]);
    } else {
        assert(parts_of(of) =~= Seq::<Expr>::empty());
    }
}

/// A literal computes nothing.
#[verifier::spinoff_prover]
proof fn lemma_literal_no_run(q: Asked, of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        !run_with_null(of),
        !meaning::conditions::optional_among(of),
        !optional_beside(q, of),
{
    hide(meaning::conditions::has_null);
    hide(meaning::conditions::two_names);
    hide(literal_in);
    hide(mapped_in);
    hide(meaning::conditions::unmapped_in);
    hide(meaning::conditions::is_run);
    lemma_literal_runs_none(of);
    let beside = |x: Expr|
        meaning::conditions::is_run(x) && meaning::conditions::unmapped_in(q, x) && mapped_in(q, x);
    if anywhere(of, beside) {
        lemma_more(of, beside, runs());
    }
}

/// A literal divides nothing, and calls nothing.
proof fn lemma_literal_no_risky(q: Asked, of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        !anywhere(of, meaning::conditions::risky_division(q)),
    decreases of,
{
    lemma_parts_smaller(of);
    if let Says::Signed { of: x, .. } = of.says {
        assert(parts_of(of) =~= seq![*x]);
        lemma_literal_no_risky(q, *x);
    } else {
        assert(parts_of(of) =~= Seq::<Expr>::empty());
    }
}

proof fn lemma_literal_runs_none(of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        !anywhere(of, runs()),
    decreases of,
{
    lemma_parts_smaller(of);
    if let Says::Signed { of: x, .. } = of.says {
        assert(parts_of(of) =~= seq![*x]);
        lemma_literal_runs_none(*x);
    } else {
        assert(parts_of(of) =~= Seq::<Expr>::empty());
    }
}

proof fn lemma_compare_settles(node: Expr, left: Expr, sign: Sign, right: Expr, r: Settled)
    requires
        node.says matches Says::Compare(l, s, o) && *l == left && s == sign && *o == right,
        r is Unsure || r is Is,
        r matches Settled::Is(b) ==> literal_in(left) is Some && literal_in(right) is Some
            && forall|q: Asked| #[trigger]
            constants(q, itself(literal_in(left)->0), sign, itself(literal_in(right)->0)) == Some(
                b,
            ),
    ensures
        settles(node, r),
{
    assert forall|q: Asked, whole: Expr| #[trigger] marked(q, whole, node, r) by {
        if let Settled::Is(b) = r {
            assert(constants(q, itself(literal_in(left)->0), sign, itself(literal_in(right)->0))
                == Some(b));
            lemma_literals_compared(q, whole, node, left, sign, right, b);
        }
    }
}

/// Two literals are compared when the query is planned.
/// A literal with a `null` in it is `null` itself.
proof fn lemma_literal_null(of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        meaning::conditions::has_null(of) ==> meaning::conditions::planned_null(of),
        !meaning::conditions::is_condition(of),
    decreases of,
{
    lemma_parts_smaller(of);
    if let Says::Signed { of: x, .. } = of.says {
        assert(parts_of(of) == seq![*x]);
        lemma_literal_null(*x);
        assert(meaning::conditions::has_null(of) ==> meaning::conditions::has_null(*x));
    } else {
        assert(parts_of(of).len() == 0);
    }
}

/// Literals on both sides go to what is not about a condition or a field.
proof fn lemma_literals_sided(
    q: Asked,
    whole: Expr,
    node: Expr,
    left: Expr,
    sign: Sign,
    right: Expr,
)
    requires
        node.says matches Says::Compare(l, s, o) && *l == left && s == sign && *o == right,
        literal_in(left) is Some,
        literal_in(right) is Some,
        !names_a_field(left),
        !names_a_field(right),
    ensures
        meaning::conditions::comparison(q, whole, node) == meaning::conditions::of_values(
            q,
            whole,
            node.at,
            left,
            sign,
            right,
        ),
{
    hide(meaning::conditions::of_values);
    hide(meaning::conditions::of_condition);
    hide(meaning::conditions::has_null);
    hide(meaning::conditions::planned_null);
    hide(meaning::conditions::is_condition);
    hide(names_a_field);
    hide(meaning::conditions::text_of_sign);
    hide(literal_in);
    lemma_literal_null(left);
    lemma_literal_null(right);
    assert(!(meaning::conditions::has_null(right) && !meaning::conditions::planned_null(right)));
    assert(!meaning::conditions::is_condition(left) && !meaning::conditions::is_condition(right));
    reveal_with_fuel(meaning::conditions::comparison, 2);
    reveal_with_fuel(meaning::conditions::sided, 2);
    assert(meaning::conditions::comparison(q, whole, node) == meaning::conditions::sided(
        q,
        whole,
        node,
        left,
        sign,
        right,
    ));
}

proof fn lemma_literals_compared(
    q: Asked,
    whole: Expr,
    node: Expr,
    left: Expr,
    sign: Sign,
    right: Expr,
    b: bool,
)
    requires
        node.says matches Says::Compare(l, s, o) && *l == left && s == sign && *o == right,
        literal_in(left) is Some,
        literal_in(right) is Some,
        constants(q, itself(literal_in(left)->0), sign, itself(literal_in(right)->0)) == Some(b),
    ensures
        planned(q, whole, node, b),
{
    // Neither side names a field, so what stands beside a constant plays no part.
    hide(meaning::conditions::beside_constant);
    hide(meaning::conditions::call);
    hide(meaning::conditions::constants);
    hide(meaning::conditions::comparison);
    hide(meaning::conditions::of_values);
    hide(literal_in);
    lemma_literal_shape(q, left);
    lemma_literal_shape(q, right);
    lemma_literals_sided(q, whole, node, left, sign, right);
    lemma_literals_values(q, whole, node.at, left, sign, right);
    lemma_compare_answer(q, whole, node);
    lemma_comparison_planned(q, whole, node, left, sign, right, b);
}

/// Two literals compared are two constants.
pub(super) proof fn lemma_literals_values(
    q: Asked,
    whole: Expr,
    at: ByteSpan,
    left: Expr,
    sign: Sign,
    right: Expr,
)
    requires
        literal_in(left) is Some,
        literal_in(right) is Some,
    ensures
        meaning::conditions::of_values(q, whole, at, left, sign, right) == constants(
            q,
            itself(literal_in(left)->0),
            sign,
            itself(literal_in(right)->0),
        ),
{
    lemma_literal_shape(q, left);
    lemma_literal_shape(q, right);
    lemma_literal_null_word(left);
    if unordered(left, sign) {
        assert(literal_in(left)->0 is Null);
    } else {
        lemma_literals_unboxed(q, whole, left, sign, right);
        lemma_literal_unnamed(left);
        lemma_literal_unnamed(right);
        lemma_plain_values(q, whole, at, left, sign, right);
    }
    lemma_literal_null_word(right);
}

/// A literal that is planned as `null` is the word.
proof fn lemma_literal_null_word(of: Expr)
    ensures
        (literal_in(of) matches Some(w) && meaning::conditions::planned_null(of)) ==> literal_in(
            of,
        )->0 is Null,
    decreases of,
{
    lemma_parts_smaller(of);
    if let Says::Signed { of: x, .. } = of.says {
        assert(parts_of(of) =~= seq![*x]);
        lemma_literal_null_word(*x);
    }
}

/// What a comparison answers.
pub(super) proof fn lemma_compare_answer(q: Asked, whole: Expr, node: Expr)
    requires
        node.says is Compare,
    ensures
        meaning::conditions::answer(q, whole, node) == meaning::conditions::comparison(
            q,
            whole,
            node,
        ),
{
}

/// A comparison of what reads no mapped field is planned as what it answers.
proof fn lemma_comparison_planned(
    q: Asked,
    whole: Expr,
    node: Expr,
    left: Expr,
    sign: Sign,
    right: Expr,
    b: bool,
)
    requires
        node.says matches Says::Compare(l, s, o) && *l == left && s == sign && *o == right,
        !names_a_field(left),
        !names_a_field(right),
        !mapped_in(q, left),
        !mapped_in(q, right),
        meaning::conditions::answer(q, whole, node) == Some(b),
    ensures
        planned(q, whole, node, b),
{
    hide(meaning::conditions::answer);
    assert(!mapped_in(q, node)) by {
        assert(parts_of(node) == seq![left, right]);
    }
    lemma_leaf_planned(q, whole, node);
}

/// A literal has no run.
proof fn lemma_literal_unnamed(of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        !meaning::conditions::names_on_the_way(of),
    decreases of,
{
    lemma_parts_smaller(of);
    if let Says::Signed { minus, of: x } = of.says {
        lemma_literal_unnamed(*x);
        assert(parts_of(of) =~= seq![*x]);
    } else {
        assert(parts_of(of) =~= Seq::<Expr>::empty());
    }
}

/// No field stands under the signs of a literal.
proof fn lemma_literal_no_field(of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        meaning::conditions::signed_field(of) is None,
        !names_a_field(of),
    decreases of,
{
    if let Says::Signed { of: x, .. } = of.says {
        assert(is_smaller_than(*x, of));
        lemma_literal_no_field(*x);
    }
}

/// Nothing boxes a comparison of two literals.
#[verifier::spinoff_prover]
proof fn lemma_literals_unboxed(q: Asked, whole: Expr, left: Expr, sign: Sign, right: Expr)
    requires
        literal_in(left) is Some,
        literal_in(right) is Some,
    ensures
        !boxed_run(q, left, sign, right),
        !meaning::conditions::twice_box(q, whole, left, sign, right),
        !meaning::conditions::twice_box(q, whole, right, sign, left),
        !meaning::conditions::computed_beside(q, left, right),
        !meaning::conditions::minus_zero_unknown(q, left, right),
        !meaning::conditions::unsure_text_order(q, left, sign, right),
        !meaning::conditions::scaled_beside(q, left, right),
{
    hide(literal_in);
    hide(meaning::conditions::copied_beside);
    hide(meaning::conditions::boxed_run);
    lemma_literals_no_run(q, left, sign, right);
    assert(!meaning::conditions::copied_beside(left, right)) by {
        lemma_literal_no_copy(left, right);
    }
    reveal(meaning::conditions::unsure_text_order);
    reveal(meaning::conditions::scaled_beside);
    lemma_literal_no_field(left);
    lemma_literal_no_field(right);
    lemma_scaled_none(q, left);
    lemma_scaled_none(q, right);
    lemma_literal_shape(q, left);
    lemma_literal_shape(q, right);
}

/// Two literals are no run.
#[verifier::spinoff_prover]
proof fn lemma_literals_no_run(q: Asked, left: Expr, sign: Sign, right: Expr)
    requires
        literal_in(left) is Some,
        literal_in(right) is Some,
    ensures
        !boxed_run(q, left, sign, right),
{
    hide(literal_in);
    hide(run_with_null);
    hide(meaning::conditions::optional_among);
    hide(optional_beside);
    hide(anywhere);
    hide(meaning::conditions::planned_null);
    hide(unordered);
    hide(names_a_field);
    lemma_literal_no_run(q, left);
    lemma_literal_no_run(q, right);
    lemma_literal_no_risky(q, left);
}

/// A literal copies no field.
proof fn lemma_literal_copies_none(of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        !meaning::conditions::copies_a_field(of),
    decreases of,
{
    lemma_parts_smaller(of);
    if let Says::Signed { of: x, .. } = of.says {
        assert(parts_of(of) =~= seq![*x]);
        lemma_literal_copies_none(*x);
    } else {
        assert(parts_of(of) =~= Seq::<Expr>::empty());
    }
}

proof fn lemma_literal_no_copy(left: Expr, right: Expr)
    requires
        literal_in(left) is Some,
    ensures
        !meaning::conditions::copied_beside(left, right),
{
    lemma_literal_copies_none(left);
}

/// A literal reads no `scaled_float` and computes nothing.
pub(super) proof fn lemma_scaled_none(q: Asked, of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        !meaning::conditions::anywhere(of, meaning::conditions::scaled_field(q)),
    decreases of,
{
    lemma_parts_smaller(of);
    if let Says::Signed { of: x, .. } = of.says {
        assert(parts_of(of) =~= seq![*x]);
        lemma_scaled_none(q, *x);
    } else {
        assert(parts_of(of) =~= Seq::<Expr>::empty());
    }
}

/// Two sides that nothing boxes and no index is asked for.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_plain_values(
    q: Asked,
    whole: Expr,
    at: ByteSpan,
    left: Expr,
    sign: Sign,
    right: Expr,
)
    requires
        literal_in(left) is Some,
        !unordered(left, sign),
        !names_a_field(left),
        !boxed_run(q, left, sign, right),
        !meaning::conditions::twice_box(q, whole, left, sign, right),
        !meaning::conditions::twice_box(q, whole, right, sign, left),
        !meaning::conditions::names_on_the_way(left),
        !meaning::conditions::names_on_the_way(right),
        !meaning::conditions::computed_beside(q, left, right),
        !meaning::conditions::minus_zero_unknown(q, left, right),
        !meaning::conditions::unsure_text_order(q, left, sign, right),
        !meaning::conditions::scaled_beside(q, left, right),
        !mapped_in(q, left),
        !mapped_in(q, right),
    ensures
        meaning::conditions::of_values(q, whole, at, left, sign, right) == constants(
            q,
            constant_of(q, left),
            sign,
            meaning::conditions::planned(q, right),
        ),
{
    hide(meaning::conditions::boxed_run);
    hide(meaning::conditions::twice_box);
    hide(meaning::conditions::computed_beside);
    hide(meaning::conditions::minus_zero_unknown);
    hide(meaning::conditions::beside_constant);
    hide(meaning::conditions::constants);
    hide(meaning::conditions::unsure_order);
    hide(meaning::values::names_a_field);
    hide(meaning::conditions::mapped_in);
    hide(meaning::conditions::names_on_the_way);
    hide(constant_of);
    hide(meaning::conditions::computed_constant);
    hide(literal_in);
    lemma_fieldless_sure(q, left, sign, right);
}

proof fn lemma_fieldless_sure(q: Asked, left: Expr, sign: Sign, right: Expr)
    requires
        !names_a_field(left),
    ensures
        !meaning::conditions::unsure_order(q, left, sign, right),
{
    hide(meaning::values::names_a_field);
}

/// The order Java puts two texts in: by their UTF-16 code units.
pub(super) open(super) spec fn order_of_units(a: Seq<char>, b: Seq<char>) -> Ordering {
    match by_units(utf16(a), utf16(b)) {
        opentide_semantics::value::Order::Before => Ordering::Less,
        opentide_semantics::value::Order::Tied => Ordering::Equal,
        opentide_semantics::value::Order::After => Ordering::Greater,
    }
}

/// Two texts in an order are the constants the planner compares in Java's order.
pub(super) proof fn lemma_units(q: Asked, a: Seq<char>, sign: Sign, b: Seq<char>, order: Ordering)
    requires
        is_order(sign),
        order == order_of_units(a, b),
    ensures
        constants(q, MeansValue::Str(a), sign, MeansValue::Str(b)) == Some(holds_in(sign, order)),
{
    reveal(meaning::conditions::units_ordered);
}

pub(super) proof fn lemma_numbers(
    q: Asked,
    a: MeansValue,
    sign: Sign,
    b: MeansValue,
    order: Ordering,
)
    requires
        order_of_numbers(a, b) == Some(order),
    ensures
        constants(q, a, sign, b) == Some(holds_in(sign, order)),
{
}

} // verus!

#[cfg(test)]
mod tests {
    use super::texts_in_order;
    use std::cmp::Ordering;

    #[test]
    fn texts_are_in_the_order_of_utf16_units() {
        // Code point order puts U+1F600 after U+FF61; its units, D83D DE00, come first.
        assert_eq!(texts_in_order("\u{1F600}", "\u{FF61}"), Ordering::Less);
        assert_eq!(texts_in_order("\u{10000}", "\u{E000}"), Ordering::Less);
        assert_eq!(texts_in_order("\u{FFFF}", "\u{10000}"), Ordering::Greater);
        assert_eq!(texts_in_order("a\u{1F600}", "a\u{E000}"), Ordering::Less);
        assert_eq!(texts_in_order("a", "ab"), Ordering::Less);
        assert_eq!(texts_in_order("ab", "ab"), Ordering::Equal);
        assert_eq!(texts_in_order("", "a"), Ordering::Less);
    }
}
