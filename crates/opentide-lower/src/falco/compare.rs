//! A comparison of a condition as a test. What each operator does with each
//! type and with several values is `filter_compare.cpp` and
//! `sinsp_filtercheck*.cpp`; the profile says it row by row.
//!
//! What is proved: it comes to what [`meaning::comparison`](super::meaning) and
//! [`meaning::existence`](super::meaning) say, for every event, unless a side is
//! past a limit of this lowering; `cut` says which are.
use opentide_falco::expr::{Expr, Span};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one};
use vstd::prelude::*;

use super::asked::{Made, Values, as_written, made, values};
#[cfg(verus_keep_ghost)]
use super::asked::{are_read, is_how, is_written};
use super::constant::because;
#[cfg(verus_keep_ghost)]
use super::constant::is_sized;
use super::field::{Cannot, Kind, Many, Operand, Ty, column_of, operand};
#[cfg(verus_keep_ghost)]
use super::field::{beyond, cannot_be, is_operand, is_side, sort_of};
use super::host::host;
#[cfg(verus_keep_ghost)]
use super::host::{all_argued, comes, lemma_comes_wider, lemma_true_comes};
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use super::limit::nesting;
#[cfg(verus_keep_ghost)]
use super::list::MAX_LISTS;
use super::list::{MAX_ITEMS, Reader, Right};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Asked, Says, Sort, beside_constants, comparison, event, existence, host_says, may_say,
    never_in, type_open, with_a_field, with_a_right, with_a_test, with_constants,
};
use super::operator::{Join, Operator, Sign, cut};
#[cfg(verus_keep_ghost)]
use super::page;
#[cfg(verus_keep_ghost)]
use super::stand::lemma_again;
use super::stand::{Asks, Place, Way, beside, beside_the_constants};
#[cfg(verus_keep_ghost)]
use super::stand::{are_worth, is_worth, op_in, speaks_of, stood, test_in};
use super::{Definitions, MAX_NEST, Text as Page};
#[cfg(verus_keep_ghost)]
use crate::called::all_worth;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Predicate, Term, Unknown, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::pattern::views;
use crate::tested::there_if_empty;
#[cfg(verus_keep_ghost)]
use crate::tested::{against, lemma_there_if_empty_tells};
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_literal_tells, lemma_open_tells, lemma_plain_gives, lemma_present_tells,
    lemma_text_worth, second, tells, there, true_when, worth,
};
use crate::words::{As, Truth};

/// A comparison as a predicate.
#[verus_verify]
pub(super) struct Told {
    pub of: Predicate,
    /// Whether a side is past a limit of this lowering, so that nothing is said
    /// of it.
    pub cut: bool,
    /// Whether that limit is one of `list.rs`'s. It goes with `list.rs`.
    pub long: bool,
}

/// What every part of a comparison is made with.
#[verus_verify]
#[derive(Clone, Copy)]
struct Around<'a> {
    /// The operator as it is written, without its modifier.
    name: &'a str,
    /// The text of the comparison.
    whole: &'a str,
    place: Place<'a>,
}

verus! {

/// Whether a predicate comes to what is said of an event.
pub open spec fn told(w: World, r: Predicate, at: Scope, q: Asked, says: Says) -> bool {
    comes(w, r, at, |b: bool| may_say(q, says, b))
}

/// Terms that have their values everywhere have them for an event.
proof fn lemma_everywhere(w: World, terms: Seq<Term>, row: Record, vs: Seq<Value>)
    requires
        forall|at: Scope| #[trigger] all_worth(w, terms, at, vs),
    ensures
        are_worth(w, terms, row, vs),
{
    let some = Scope { row, ..arbitrary::<Scope>() };
    assert(all_worth(w, terms, some, vs));
    assert forall|i: int| 0 <= i < terms.len() implies is_worth(
        w,
        #[trigger] terms[i],
        row,
        vs[i],
    ) by {
        assert forall|at: Scope| at.row == row implies #[trigger] worth(w, terms[i], at, vs[i]) by {
            assert(all_worth(w, terms, at, vs));
        }
    }
}

/// A side has its value for an event, wherever its term stands.
proof fn lemma_side_worth(of: Operand, d: Definitions, e: Expr, w: World, row: Record)
    requires
        is_operand(of, d, e),
    ensures
        is_worth(w, of.term, row, meaning::value(d, row, e)),
{
    assert forall|at: Scope| at.row == row implies #[trigger] worth(
        w,
        of.term,
        at,
        meaning::value(d, row, e),
    ) by {
        assert(worth(w, of.term, at, meaning::value(d, at.row, e)));
    }
}

/// What stands on the right, as the meaning has it.
spec fn right_in(of: Right<'_>) -> meaning::Right {
    match of {
        Right::Unresolved(name) => meaning::Right::Unresolved(name@),
        Right::Texts(texts) => meaning::Right::Texts(views(texts@)),
        Right::Of(e) => meaning::Right::Of(*e),
    }
}

/// What tells that something holds says so.
proof fn lemma_told(w: World, r: Predicate, at: Scope, q: Asked, holds: bool)
    requires
        true_when(w, r, at, holds),
    ensures
        told(w, r, at, q, Says::Is(holds)),
{
    lemma_true_comes(w, r, at, holds);
    lemma_comes_wider(w, r, at, |b: bool| b == holds, |b: bool| may_say(q, Says::Is(holds), b));
}

} // verus!

#[verus_verify]
impl Around<'_> {
    /// The box of what Falco refuses, by the name of what is wrong.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope| #[trigger] told(w, r, at, q, Says::Refused),
    )]
    fn refused_for(self, of: &Cannot) -> Predicate {
        let whole = Term::text(self.whole);
        let args = vec![Argument::Of(whole)];
        proof_decl! { let ghost given = args@; }
        let r = host(of, args, self.place);
        proof! {
            assert(given =~= seq![Argument::Of(whole)]);
            assert forall|q: Asked, w: World, at: Scope| #[trigger] told(w, r, at, q, Says::Refused) by {
                let here = Asked { env: w.env, own: w.module.tokenizers, rule: q.rule, row: at.row };
                let vs = seq![Value::Str(self.whole@)];
                lemma_text_worth(w, whole, at, self.whole@);
                assert(all_argued(w, given, at, vs));
                assert(speaks_of(here, w, at));
                lemma_comes_wider(w, r, at, |b: bool| host_says(here, beyond(*of), vs, b), |b: bool| may_say(q, Says::Refused, b));
            }
        }
        r
    }

    /// The same by the name of the operator.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope| #[trigger] told(w, r, at, q, Says::Refused),
    )]
    fn refused(self) -> Predicate {
        self.refused_for(&Cannot::new(self.name, Why::Closed, Kind::Refused))
    }

    /// The box of a test with a side that is no term: the host has the event,
    /// and the text of the test.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope| #[trigger] speaks_of(q, w, at) ==>
                told(w, r, at, q, Says::Host(beyond(*of), seq![event(q), Value::Str(self.whole@)])),
    )]
    fn on_event(self, of: &Cannot) -> Predicate {
        let whole = Term::text(self.whole);
        let args = vec![Argument::Row, Argument::Of(whole)];
        proof_decl! { let ghost given = args@; }
        let r = host(of, args, self.place);
        proof! {
            assert(given =~= seq![Argument::Row, Argument::Of(whole)]);
            assert forall|q: Asked, w: World, at: Scope| #[trigger] speaks_of(q, w, at) implies
                told(w, r, at, q, Says::Host(beyond(*of), seq![event(q), Value::Str(self.whole@)])) by {
                let vs = seq![event(q), Value::Str(self.whole@)];
                lemma_text_worth(w, whole, at, self.whole@);
                assert(all_argued(w, given, at, vs));
                lemma_comes_wider(w, r, at, |b: bool| host_says(q, beyond(*of), vs, b), |b: bool| may_say(q, Says::Host(beyond(*of), vs), b));
            }
        }
        r
    }

    /// The box of a test of a side that is a term.
    #[verus_spec(r =>
        requires
            plainly(left.formal()),
        ensures
            forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger speaks_of(q, w, at), is_worth(w, *left, q.row, v)]
                speaks_of(q, w, at) && is_worth(w, *left, q.row, v) ==>
                    told(w, r, at, q, Says::Host(beyond(*of), seq![v, Value::Str(self.whole@)])),
    )]
    fn on_value(self, of: &Cannot, left: &Term) -> Predicate {
        let whole = Term::text(self.whole);
        let value = left.again();
        let args = vec![Argument::Of(value), Argument::Of(whole)];
        proof_decl! { let ghost given = args@; }
        let r = host(of, args, self.place);
        proof! {
            assert(given =~= seq![Argument::Of(value), Argument::Of(whole)]);
            assert forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger speaks_of(q, w, at), is_worth(w, *left, q.row, v)]
                speaks_of(q, w, at) && is_worth(w, *left, q.row, v) implies
                    told(w, r, at, q, Says::Host(beyond(*of), seq![v, Value::Str(self.whole@)])) by {
                let vs = seq![v, Value::Str(self.whole@)];
                lemma_text_worth(w, whole, at, self.whole@);
                assert(worth(w, *left, at, v));
                assert(all_argued(w, given, at, vs));
                lemma_comes_wider(w, r, at, |b: bool| host_says(q, beyond(*of), vs, b), |b: bool| may_say(q, Says::Host(beyond(*of), vs), b));
            }
        }
        r
    }

    /// The same of two sides.
    #[verus_spec(r =>
        requires
            plainly(left.formal()),
            plainly(right.formal()),
        ensures
            forall|q: Asked, w: World, at: Scope, v: Value, u: Value|
                #![trigger speaks_of(q, w, at), is_worth(w, *left, q.row, v), is_worth(w, *right, q.row, u)]
                speaks_of(q, w, at) && is_worth(w, *left, q.row, v) && is_worth(w, *right, q.row, u) ==>
                    told(w, r, at, q, Says::Host(beyond(*of), seq![v, u, Value::Str(self.whole@)])),
    )]
    fn on_two(self, of: &Cannot, left: &Term, right: &Term) -> Predicate {
        let whole = Term::text(self.whole);
        let (value, other) = (left.again(), right.again());
        let args = vec![
            Argument::Of(value),
            Argument::Of(other),
            Argument::Of(whole),
        ];
        proof_decl! { let ghost given = args@; }
        let r = host(of, args, self.place);
        proof! {
            assert(given =~= seq![Argument::Of(value), Argument::Of(other), Argument::Of(whole)]);
            assert forall|q: Asked, w: World, at: Scope, v: Value, u: Value|
                #![trigger speaks_of(q, w, at), is_worth(w, *left, q.row, v), is_worth(w, *right, q.row, u)]
                speaks_of(q, w, at) && is_worth(w, *left, q.row, v) && is_worth(w, *right, q.row, u) implies
                    told(w, r, at, q, Says::Host(beyond(*of), seq![v, u, Value::Str(self.whole@)])) by {
                let vs = seq![v, u, Value::Str(self.whole@)];
                lemma_text_worth(w, whole, at, self.whole@);
                assert(worth(w, *left, at, v));
                assert(worth(w, *right, at, u));
                assert(all_argued(w, given, at, vs));
                lemma_comes_wider(w, r, at, |b: bool| host_says(q, beyond(*of), vs, b), |b: bool| may_say(q, Says::Host(beyond(*of), vs), b));
            }
        }
        r
    }

    /// What is always the same.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope| #[trigger] true_when(w, r, at, false),
    )]
    fn never(self) -> Predicate {
        let lit = Predicate::literal(Truth::False);
        let r = self.place.put(lit);
        proof! {
            assert forall|w: World, at: Scope| #[trigger] true_when(w, r, at, false) by {
                lemma_literal_tells(w, Truth::False, at);
            }
        }
        r
    }

    /// Whether a term has a value; with `empty`, an empty list is one.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==>
                true_when(w, r, at, if empty { !(v is Missing) } else { there(v) }),
    )]
    fn present(self, of: &Term, empty: bool) -> Predicate {
        let tested = of.again();
        let made = if empty {
            there_if_empty(tested)
        } else {
            Predicate::present(tested)
        };
        let r = self.place.put(made);
        proof! {
            assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies
                true_when(w, r, at, if empty { !(v is Missing) } else { there(v) }) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, if empty { !(v is Missing) } else { there(v) }) by {
                    let x = p->Present_0;
                    assert(says_term(of.formal(), x));
                    if empty {
                        lemma_there_if_empty_tells(w, x, at, v);
                    } else {
                        lemma_present_tells(w, x, at, v);
                    }
                }
            }
        }
        r
    }

    /// One of two, as what a name stands for decides.
    #[verus_spec(r =>
        ensures
            is_either(r, why.name(), one, other),
    )]
    fn either(self, why: &Unknown, one: Predicate, other: Predicate) -> Predicate {
        let made = Predicate::open(why, one, other);
        let r = self.place.put(made);
        proof! {
            assert forall|w: World, at: Scope, a: bool, b: bool| #[trigger] true_when(w, one, at, a) && #[trigger] true_when(w, other, at, b) implies
                true_when(w, r, at, if second(w.env, why.name()) { b } else { a }) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, if second(w.env, why.name()) { b } else { a }) by {
                    assert(says(made.formal(), p));
                    let of = p->Open_0;
                    let ps = of.candidates->0;
                    assert(says(one.formal(), ps[0]) && says(other.formal(), ps[1]));
                    lemma_open_tells(w, of, at, a, b);
                }
            }
        }
        r
    }
}

/// What both sides of a test are read as first. Falco refuses a rule that asks
/// an operator on texts of a field of numbers, so a field of no known type holds
/// texts where one is asked, also where the log has a number for it.
#[verus_spec(r =>
    ensures
        r == meaning::read_as(ty, op_in(asks)),
)]
fn read_as(ty: Ty, asks: Asks) -> Option<As> {
    match ty {
        Ty::Number { .. } | Ty::Port => Some(As::Number),
        Ty::Bool => Some(As::Bool),
        Ty::Address => Some(As::Ip),
        Ty::Unknown => match asks {
            Asks::Contains(_)
            | Asks::Prefix
            | Asks::Suffix
            | Asks::Glob(_)
            | Asks::Whole(_)
            | Asks::Lines => Some(As::Str),
            _ => None,
        },
        Ty::Text | Ty::Network | Ty::Bytes => None,
    }
}

/// Whether a field's value is a name in DNS.
#[verus_spec(r =>
    ensures
        r == meaning::is_dns(sort_of(*of)),
)]
fn is_dns(of: &Operand) -> bool {
    match &of.field {
        Some(name) => {
            let name = name.as_str();
            name == "fd.cip.name"
                || name == "fd.sip.name"
                || name == "fd.lip.name"
                || name == "fd.rip.name"
        }
        None => false,
    }
}

/// Whether this is an `in` that released versions of Falco find no value with:
/// they compare the length of the value too, and take it to be 0.
#[verus_spec(r =>
    ensures
        r == never_in(sort_of(*of), sign),
)]
fn finds_none(of: &Operand, sign: Sign) -> bool {
    match (of.many, of.ty) {
        (Many::Ends, Ty::Address) => matches!(sign, Sign::In),
        (Many::Ancestors, Ty::Number { .. }) => matches!(sign, Sign::In | Sign::Intersects),
        _ => false,
    }
}

/// Whether `in` or `intersects` finds none of the values that a transformer
/// made, as released versions do.
#[verus_spec(r =>
    ensures
        r == meaning::keeps_a_nul(
            sort_of(*left),
            sign,
            match right {
                Some(of) => Some(sort_of(*of)),
                None => None,
            },
        ),
)]
fn keeps_a_nul(left: &Operand, sign: Sign, right: Option<&Operand>) -> bool {
    matches!(sign, Sign::In | Sign::Intersects)
        && (left.changed && left.may_list || matches!(right, Some(of) if of.changed))
}

/// Whether libsinsp searches the bytes of an address among those of networks.
#[verus_spec(r =>
    ensures
        r == meaning::searches_bytes(sort_of(*left), op),
)]
fn searches_bytes(left: &Operand, op: Operator) -> bool {
    matches!(left.ty, Ty::Network)
        && matches!(left.many, Many::One)
        && matches!(
            (op.sign, op.modifier),
            (Sign::Eq, Some(Join::Any)) | (Sign::Ne, Some(Join::All))
        )
}

/// The choice of the type of a field that nobody listed.
#[verus_spec(r =>
    ensures
        r.name() == type_open(sort_of(*of).field),
)]
fn type_of_field(of: &Operand) -> Unknown {
    let mut id = "falco:field_type:".to_owned();
    if let Some(name) = &of.field {
        id.push_str(name.as_str());
    }
    proof! { assert(id@ =~= type_open(sort_of(*of).field)); }
    Unknown::new(&id, &because("field_type"))
}

verus! {

/// Whether a predicate is true exactly when a side stands so beside its
/// constants, which all are values.
spec fn is_first(
    r: Predicate,
    d: Definitions,
    left: Operand,
    op: Operator,
    t: meaning::Test,
    of: Seq<Text>,
) -> bool {
    forall|q: Asked, w: World, at: Scope, v: Value|
        #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v)]
        speaks_of(q, w, at) && q.rule == d && is_worth(w, left.term, q.row, v) ==> first_holds(
            q,
            w,
            r,
            at,
            d,
            left,
            op,
            t,
            v,
            of,
        )
}

/// What that says of one event.
spec fn first_holds(
    q: Asked,
    w: World,
    r: Predicate,
    at: Scope,
    d: Definitions,
    left: Operand,
    op: Operator,
    t: meaning::Test,
    v: Value,
    of: Seq<Text>,
) -> bool {
    meaning::constants(q.env, d, left.ty, of) matches meaning::Constants::Are(cs) && true_when(
        w,
        r,
        at,
        beside_constants(q, sort_of(left), op, t, v, cs),
    )
}

/// The same with the type that the constants are written as.
spec fn is_second(
    r: Predicate,
    left: Operand,
    op: Operator,
    t: meaning::Test,
    of: Seq<Text>,
) -> bool {
    forall|q: Asked, w: World, at: Scope, v: Value|
        #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v)]
        speaks_of(q, w, at) && is_worth(w, left.term, q.row, v) ==> second_holds(
            q,
            w,
            r,
            at,
            left,
            op,
            t,
            v,
            of,
        )
}

/// What that says of one event.
spec fn second_holds(
    q: Asked,
    w: World,
    r: Predicate,
    at: Scope,
    left: Operand,
    op: Operator,
    t: meaning::Test,
    v: Value,
    of: Seq<Text>,
) -> bool {
    meaning::as_written(q.env, t, of) matches Some((other, cs)) && true_when(
        w,
        r,
        at,
        beside_constants(q, sort_of(left), op, other, v, cs),
    )
}

/// Whether one of two is true exactly when the one that a name picks is.
spec fn is_either(r: Predicate, id: Text, one: Predicate, other: Predicate) -> bool {
    forall|w: World, at: Scope, a: bool, b: bool| #[trigger]
        true_when(w, one, at, a) && #[trigger] true_when(w, other, at, b) ==> true_when(
            w,
            r,
            at,
            if second(w.env, id) {
                b
            } else {
                a
            },
        )
}

/// Whether a predicate comes to what a test of a side with constants says.
spec fn is_tested(
    r: Predicate,
    d: Definitions,
    left: Operand,
    name: Text,
    op: Operator,
    t: meaning::Test,
    of: Seq<Text>,
    whole: Text,
) -> bool {
    forall|q: Asked, w: World, at: Scope, v: Value|
        #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v)]
        speaks_of(q, w, at) && q.rule == d && is_worth(w, left.term, q.row, v) ==> told(
            w,
            r,
            at,
            q,
            with_a_test(q, sort_of(left), name, op, t, v, of, whole),
        )
}

/// A field of no known type, whose constants are written as another.
proof fn lemma_open_case(
    r: Predicate,
    d: Definitions,
    left: Operand,
    name: Text,
    op: Operator,
    t: meaning::Test,
    of: Seq<Text>,
    whole: Text,
    one: Predicate,
    other: Predicate,
)
    requires
        left.ty is Unknown,
        is_first(one, d, left, op, t, of),
        is_second(other, left, op, t, of),
        is_either(r, type_open(sort_of(left).field), one, other),
    ensures
        is_tested(r, d, left, name, op, t, of, whole),
{
    assert forall|q: Asked, w: World, at: Scope, v: Value|
        #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v)]
        speaks_of(q, w, at) && q.rule == d && is_worth(w, left.term, q.row, v) implies told(
        w,
        r,
        at,
        q,
        with_a_test(q, sort_of(left), name, op, t, v, of, whole),
    ) by {
        assert(first_holds(q, w, one, at, d, left, op, t, v, of));
        assert(second_holds(q, w, other, at, left, op, t, v, of));
        let sort = sort_of(left);
        let cs = meaning::constants(q.env, d, left.ty, of)->Are_0;
        let (t2, cs2) = meaning::as_written(q.env, t, of)->0;
        let (a, b) = (
            beside_constants(q, sort, op, t, v, cs),
            beside_constants(q, sort, op, t2, v, cs2),
        );
        assert(true_when(w, one, at, a) && true_when(w, other, at, b));
        lemma_told(
            w,
            r,
            at,
            q,
            if second(w.env, type_open(sort.field)) {
                b
            } else {
                a
            },
        );
    }
}

/// An `in` that released versions find no value with.
proof fn lemma_never_case(
    r: Predicate,
    d: Definitions,
    left: Operand,
    name: Text,
    op: Operator,
    t: meaning::Test,
    of: Seq<Text>,
    whole: Text,
    one: Predicate,
    never: Predicate,
)
    requires
        left.ty is Unknown ==> forall|w: World, at: Scope| #[trigger]
            is_written(w, at, meaning::as_written(w.env, t, of), None),
        never_in(sort_of(left), op.sign),
        is_first(one, d, left, op, t, of),
        forall|w: World, at: Scope| #[trigger] true_when(w, never, at, false),
        is_either(r, "falco:in_of_numbers"@, one, never),
    ensures
        is_tested(r, d, left, name, op, t, of, whole),
{
    assert forall|q: Asked, w: World, at: Scope, v: Value|
        #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v)]
        speaks_of(q, w, at) && q.rule == d && is_worth(w, left.term, q.row, v) implies told(
        w,
        r,
        at,
        q,
        with_a_test(q, sort_of(left), name, op, t, v, of, whole),
    ) by {
        assert(first_holds(q, w, one, at, d, left, op, t, v, of));
        if left.ty is Unknown {
            assert(is_written(w, at, meaning::as_written(w.env, t, of), None));
        }
        let sort = sort_of(left);
        let cs = meaning::constants(q.env, d, left.ty, of)->Are_0;
        let a = beside_constants(q, sort, op, t, v, cs);
        assert(true_when(w, one, at, a));
        assert(true_when(w, never, at, false));
        lemma_told(
            w,
            r,
            at,
            q,
            if second(w.env, "falco:in_of_numbers"@) {
                false
            } else {
                a
            },
        );
    }
}

/// Any other test.
proof fn lemma_plain_case(
    r: Predicate,
    d: Definitions,
    left: Operand,
    name: Text,
    op: Operator,
    t: meaning::Test,
    of: Seq<Text>,
    whole: Text,
)
    requires
        left.ty is Unknown ==> forall|w: World, at: Scope| #[trigger]
            is_written(w, at, meaning::as_written(w.env, t, of), None),
        !never_in(sort_of(left), op.sign),
        is_first(r, d, left, op, t, of),
    ensures
        is_tested(r, d, left, name, op, t, of, whole),
{
    assert forall|q: Asked, w: World, at: Scope, v: Value|
        #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v)]
        speaks_of(q, w, at) && q.rule == d && is_worth(w, left.term, q.row, v) implies told(
        w,
        r,
        at,
        q,
        with_a_test(q, sort_of(left), name, op, t, v, of, whole),
    ) by {
        assert(first_holds(q, w, r, at, d, left, op, t, v, of));
        if left.ty is Unknown {
            assert(is_written(w, at, meaning::as_written(w.env, t, of), None));
        }
        let sort = sort_of(left);
        let cs = meaning::constants(q.env, d, left.ty, of)->Are_0;
        let a = beside_constants(q, sort, op, t, v, cs);
        assert(true_when(w, r, at, a));
        lemma_told(w, r, at, q, a);
    }
}

} // verus!

#[verus_verify]
impl Around<'_> {
    /// A side beside its constants, or the box where one of them is no value.
    #[verus_spec(r =>
        requires
            plainly(left.term.formal()),
            is_sized(left.ty),
        ensures
            match r {
                Ok(first) => is_first(first, *d, *left, op, test_in(asks, to), views(texts@)),
                Err(r) => is_tested(r, *d, *left, self.name@, op, test_in(asks, to), views(texts@), self.whole@),
            },
    )]
    fn first(
        self,
        d: &Definitions,
        left: &Operand,
        op: Operator,
        asks: Asks,
        to: Option<As>,
        texts: &[String],
    ) -> Result<Predicate, Predicate> {
        let read = values(texts, left.ty, d.complete);
        proof_decl! { let ghost (said, of) = (read, views(texts@)); }
        proof! {
            assert forall|w: World, at: Scope| #[trigger] are_read(w, at, meaning::constants(w.env, *d, left.ty, of), said) by {}
        }
        match read {
            Values::Are(terms) => {
                proof_decl! { let ghost given = terms@; }
                let r = beside_the_constants(left, op, asks, to, terms, self.place);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, v: Value|
                        #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v)]
                        speaks_of(q, w, at) && q.rule == *d && is_worth(w, left.term, q.row, v) implies
                            first_holds(q, w, r, at, *d, *left, op, test_in(asks, to), v, of) by {
                        let cs = meaning::constants(w.env, *d, left.ty, of);
                        assert(are_read(w, at, cs, said));
                        assert forall|there: Scope| #[trigger] all_worth(w, given, there, cs->Are_0) by {
                            assert(are_read(w, there, cs, said));
                        }
                        lemma_everywhere(w, given, q.row, cs->Are_0);
                    }
                }
                Ok(r)
            }
            Values::Refused => {
                let r = self.refused();
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, v: Value|
                        #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v)]
                        speaks_of(q, w, at) && q.rule == *d && is_worth(w, left.term, q.row, v) implies
                            told(w, r, at, q, with_a_test(q, sort_of(*left), self.name@, op, test_in(asks, to), v, of, self.whole@)) by {
                        assert(are_read(w, at, meaning::constants(w.env, *d, left.ty, of), said));
                        assert(told(w, r, at, q, Says::Refused));
                    }
                }
                Err(r)
            }
            Values::TooGreat => {
                let cannot = Cannot::new(self.name, Why::Unsupported, Kind::ByAnything);
                let r = self.on_value(&cannot, &left.term);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, v: Value|
                        #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v)]
                        speaks_of(q, w, at) && q.rule == *d && is_worth(w, left.term, q.row, v) implies
                            told(w, r, at, q, with_a_test(q, sort_of(*left), self.name@, op, test_in(asks, to), v, of, self.whole@)) by {
                        assert(are_read(w, at, meaning::constants(w.env, *d, left.ty, of), said));
                        assert(told(w, r, at, q, Says::Host(beyond(cannot), seq![v, Value::Str(self.whole@)])));
                    }
                }
                Err(r)
            }
            Values::AList(name) => {
                let cannot = Cannot::new(name.as_str(), Why::Unresolved, Kind::ByAnything);
                let r = self.on_value(&cannot, &left.term);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, v: Value|
                        #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v)]
                        speaks_of(q, w, at) && q.rule == *d && is_worth(w, left.term, q.row, v) implies
                            told(w, r, at, q, with_a_test(q, sort_of(*left), self.name@, op, test_in(asks, to), v, of, self.whole@)) by {
                        assert(are_read(w, at, meaning::constants(w.env, *d, left.ty, of), said));
                        assert(told(w, r, at, q, Says::Host(beyond(cannot), seq![v, Value::Str(self.whole@)])));
                    }
                }
                Err(r)
            }
        }
    }

    /// The same with its values read as the type that the constants are written
    /// as; `None` where they are texts.
    #[verus_spec(r =>
        with
            Ghost(to): Ghost<Option<As>>,
        ensures
            match r {
                Some(r) => is_second(r, *left, op, test_in(asks, to), views(texts@)),
                None => forall|w: World, at: Scope| #[trigger] is_written(w, at, meaning::as_written(w.env, test_in(asks, to), views(texts@)), None),
            },
    )]
    fn second(
        self,
        left: &Operand,
        op: Operator,
        asks: Asks,
        texts: &[String],
    ) -> Option<Predicate> {
        let other = as_written(asks, texts);
        proof_decl! { let ghost (written, of) = (other, views(texts@)); }
        let (asks_two, to_two, terms) = other?;
        proof_decl! { let ghost given = terms@; }
        let r = beside_the_constants(left, op, asks_two, to_two, terms, self.place);
        proof! {
            let t = test_in(asks, to);
            assert forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v)]
                speaks_of(q, w, at) && is_worth(w, left.term, q.row, v) implies
                    second_holds(q, w, r, at, *left, op, t, v, of) by {
                let there = meaning::as_written(w.env, t, of);
                assert(is_written(w, at, there, written));
                let (_, cs) = there->0;
                assert forall|here: Scope| #[trigger] all_worth(w, given, here, cs) by {
                    assert(is_written(w, here, there, written));
                }
                lemma_everywhere(w, given, q.row, cs);
            }
        }
        Some(r)
    }

    /// A test of a side with constants.
    #[verus_spec(r =>
        requires
            plainly(left.term.formal()),
            is_sized(left.ty),
        ensures
            is_tested(r, *d, *left, self.name@, op, test_in(asks, to), views(texts@), self.whole@),
    )]
    #[expect(clippy::let_and_return, reason = "a ghost argument needs a `let`")]
    fn with_test(
        self,
        d: &Definitions,
        left: &Operand,
        op: Operator,
        asks: Asks,
        to: Option<As>,
        texts: &[String],
    ) -> Predicate {
        let first = match self.first(d, left, op, asks, to, texts) {
            Ok(first) => first,
            Err(r) => return r,
        };
        let second = if matches!(left.ty, Ty::Unknown) {
            proof_with! { Ghost(to) }
            let second = self.second(left, op, asks, texts);
            second
        } else {
            None
        };
        proof_decl! {
            let ghost (t, of) = (test_in(asks, to), views(texts@));
            let ghost (name, whole) = (self.name@, self.whole@);
        }
        if let Some(second) = second {
            let r = self.either(&type_of_field(left), first, second);
            proof! { lemma_open_case(r, *d, *left, name, op, t, of, whole, first, second); }
            return r;
        }
        if finds_none(left, op.sign) {
            let why = Unknown::new("falco:in_of_numbers", &because("in_of_numbers"));
            let never = self.never();
            let r = self.either(&why, first, never);
            proof! { lemma_never_case(r, *d, *left, name, op, t, of, whole, first, never); }
            return r;
        }
        proof! { lemma_plain_case(first, *d, *left, name, op, t, of, whole); }
        first
    }

    /// A comparison with values the condition writes.
    #[verus_spec(r =>
        requires
            plainly(left.term.formal()),
            is_sized(left.ty),
        ensures
            forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v)]
                speaks_of(q, w, at) && q.rule == *d && is_worth(w, left.term, q.row, v) ==>
                    told(w, r, at, q, with_constants(q, sort_of(*left), self.name@, op, v, views(texts@), self.whole@)),
    )]
    fn constants(
        self,
        d: &Definitions,
        left: &Operand,
        op: Operator,
        texts: Vec<String>,
    ) -> Predicate {
        if !op.allows(left.ty, left.many) || (!op.listed() && texts.len() != 1) {
            proof! { let _ = meaning::allowed(op, sort_of(*left)); }
            return self.refused();
        }
        proof! { let _ = meaning::allowed(op, sort_of(*left)); }
        // A modifier over no values is false, also `allof`.
        if op.modifier.is_some() && texts.is_empty() {
            let r = self.never();
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #[trigger] told(w, r, at, q, Says::Is(false)) by {
                    assert(true_when(w, r, at, false));
                    lemma_told(w, r, at, q, false);
                }
            }
            return r;
        }
        if is_dns(left) {
            // Without the name in the event, the addresses the value has in DNS
            // are asked.
            let of = Cannot::new("fd.sip.name", Why::Closed, Kind::ByAnything);
            return self.on_value(&of, &left.term);
        }
        // It is asked of a listening socket and of no other.
        if matches!(left.many, Many::Nets) && matches!(op.sign, Sign::Intersects) {
            let of = Cannot::new(self.name, Why::Unsupported, Kind::ByAnything);
            return self.on_value(&of, &left.term);
        }
        // A NUL that is not stripped, and bytes that are not compared.
        if keeps_a_nul(left, op.sign, None) || searches_bytes(left, op) {
            let of = Cannot::new(self.name, Why::Unsupported, Kind::ByAnything);
            return self.on_value(&of, &left.term);
        }
        match made(op.sign, left.ty, texts) {
            Made::Refused => self.refused(),
            Made::Beyond => {
                let of = Cannot::new(self.name, Why::Unsupported, Kind::ByAnything);
                self.on_value(&of, &left.term)
            }
            Made::Always => {
                let r = self.present(&left.term, false);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, v: Value|
                        #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v)]
                        speaks_of(q, w, at) && is_worth(w, left.term, q.row, v) implies told(w, r, at, q, Says::Is(there(v))) by {
                        assert(worth(w, left.term, at, v));
                        lemma_told(w, r, at, q, there(v));
                    }
                }
                r
            }
            Made::Test(asks, texts) => {
                self.with_test(d, left, op, asks, read_as(left.ty, asks), texts.as_slice())
            }
        }
    }

    /// `field op val(field)`.
    #[verus_spec(r =>
        requires
            plainly(left.term.formal()),
            plainly(right.term.formal()),
        ensures
            forall|q: Asked, w: World, at: Scope, v: Value, u: Value|
                #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v), is_worth(w, right.term, q.row, u)]
                speaks_of(q, w, at) && is_worth(w, left.term, q.row, v) && is_worth(w, right.term, q.row, u) ==>
                    told(w, r, at, q, with_a_field(q, sort_of(*left), sort_of(*right), self.name@, op, v, u, self.whole@)),
    )]
    fn fields(self, left: &Operand, op: Operator, right: &Operand) -> Predicate {
        if !allowed_beside(op, left, right) {
            return self.refused();
        }
        // A pattern, or digits, that only the event has, and a NUL that stays.
        if matches!(op.sign, Sign::Glob(_) | Sign::HexContains | Sign::HexStarts)
            || keeps_a_nul(left, op.sign, Some(right))
        {
            let of = Cannot::new(self.name, Why::Unsupported, Kind::ByAnything);
            return self.on_two(&of, &left.term, &right.term);
        }
        let none: Vec<String> = Vec::new();
        proof! { assert(views(none@) =~= Seq::empty()); }
        let Made::Test(asks, _) = made(op.sign, left.ty, none) else {
            return self.refused();
        };
        let not = matches!(op.sign, Sign::Ne);
        let way = Way {
            asks,
            to: read_as(left.ty, asks),
            not,
            every: op.sign.asks_every(left.ty, left.many),
            each: not,
            listed: !matches!(left.many, Many::One),
            may_be_empty: false,
        };
        let other = right.term.again();
        let of = vec![other];
        proof_decl! { let ghost given = of@; }
        let value = left.term.again();
        let r = beside(value, way, of, self.place);
        proof! {
            assert(given =~= seq![other]);
            let (some, other_sort) = (sort_of(*left), sort_of(*right));
            assert forall|q: Asked, w: World, at: Scope, v: Value, u: Value|
                #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v), is_worth(w, right.term, q.row, u)]
                speaks_of(q, w, at) && is_worth(w, left.term, q.row, v) && is_worth(w, right.term, q.row, u) implies
                    told(w, r, at, q, with_a_field(q, some, other_sort, self.name@, op, v, u, self.whole@)) by {
                lemma_again(w, left.term, value, q.row, v);
                lemma_again(w, right.term, other, q.row, u);
                assert(are_worth(w, given, q.row, seq![u]));
                let holds = stood(q, way, v, seq![u]);
                assert(true_when(w, r, at, holds));
                lemma_told(w, r, at, q, holds);
                assert(meaning::asks_every(some, op.sign) == way.every);
            }
        }
        r
    }

    /// `field op value`.
    #[verus_spec(r =>
        with
            Ghost(at): Ghost<Span>,
        requires
            self.name@ == meaning::base_of(op@),
            self.whole@ == meaning::wording(page(text), at),
        ensures
            r.cut ==> nesting(*left) > MAX_NEST || nesting(*right) > MAX_NEST
                || r.long, // goes with list.rs
            !r.cut ==> forall|q: Asked, w: World, here: Scope| #[trigger] speaks_of(q, w, here) && q.rule == *d ==>
                told(w, r.of, here, q, comparison(q, page(text), *left, op@, *right, at, MAX_LISTS as nat)),
    )]
    fn compared(
        self,
        d: &Definitions,
        left: &Expr,
        op: &str,
        right: &Expr,
        text: Page<'_>,
        used: &mut Vec<String>,
    ) -> Told {
        proof_decl! { let ghost e = *left; }
        let Some(operator) = Operator::read(op) else {
            return said(self.refused_for(&Cannot::new(op, Why::Closed, Kind::Refused)));
        };
        let left = match operand(d, left, MAX_NEST) {
            Ok(left) => left,
            Err(cannot) => return self.no_side(&cannot),
        };
        let mut reader = Reader {
            definitions: d,
            steps: MAX_ITEMS,
            used: Vec::new(),
        };
        let of = reader.right(right, text, operator.listed());
        *used = reader.used;
        match of {
            Err(Kind::Refused) => {
                said(self.refused_for(&Cannot::new("list", Why::Closed, Kind::Refused)))
            }
            Err(_) => Told {
                of: self.on_event(&Cannot::new("list", Why::Unsupported, Kind::TooDeep)),
                cut: true,
                long: true, // goes with list.rs
            },
            Ok(of) => {
                let r = self.beside_right(d, &left, operator, of);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] speaks_of(q, w, here) && q.rule == *d && !r.cut implies
                        told(w, r.of, here, q, comparison(q, page(text), e, op@, *right, at, MAX_LISTS as nat)) by {
                        lemma_side_worth(left, *d, e, w, q.row);
                    }
                }
                r
            }
        }
    }

    /// The same once what stands on the right is known.
    #[verus_spec(r =>
        requires
            plainly(left.term.formal()),
            is_sized(left.ty),
        ensures
            !r.long,
            r.cut ==> (right matches Right::Of(e) && nesting(*e) > MAX_NEST),
            !r.cut ==> forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v)]
                speaks_of(q, w, at) && q.rule == *d && is_worth(w, left.term, q.row, v) ==>
                    told(w, r.of, at, q, with_a_right(q, sort_of(*left), self.name@, op, v, right_in(right), self.whole@)),
    )]
    fn beside_right(self, d: &Definitions, left: &Operand, op: Operator, right: Right<'_>) -> Told {
        match right {
            Right::Unresolved(name) => {
                let of = Cannot::new(name.as_str(), Why::Unresolved, Kind::ByAnything);
                said(self.on_value(&of, &left.term))
            }
            Right::Texts(texts) => said(self.constants(d, left, op, texts)),
            Right::Of(e) => match operand(d, e, MAX_NEST) {
                Ok(right) => {
                    let r = self.fields(left, op, &right);
                    proof! {
                        assert forall|q: Asked, w: World, at: Scope, v: Value|
                            #![trigger speaks_of(q, w, at), is_worth(w, left.term, q.row, v)]
                            speaks_of(q, w, at) && q.rule == *d && is_worth(w, left.term, q.row, v) implies
                                told(w, r, at, q, with_a_field(q, sort_of(*left), sort_of(right), self.name@, op, v, meaning::value(*d, q.row, *e), self.whole@)) by {
                            lemma_side_worth(right, *d, *e, w, q.row);
                        }
                    }
                    said(r)
                }
                Err(cannot) => self.no_side(&cannot),
            },
        }
    }

    /// The box of a test with a side that is no term.
    #[verus_spec(r =>
        ensures
            r.cut == (of.kind is TooDeep),
            !r.long,
            of.kind is Refused ==> forall|q: Asked, w: World, at: Scope| #[trigger] told(w, r.of, at, q, Says::Refused),
            !(of.kind is Refused) ==> forall|q: Asked, w: World, at: Scope| #[trigger] speaks_of(q, w, at) ==>
                told(w, r.of, at, q, Says::Host(beyond(*of), seq![event(q), Value::Str(self.whole@)])),
    )]
    fn no_side(self, of: &Cannot) -> Told {
        if matches!(of.kind, Kind::Refused) {
            return said(self.refused_for(of));
        }
        Told {
            of: self.on_event(of),
            cut: matches!(of.kind, Kind::TooDeep),
            long: false,
        }
    }

    /// `field exists`.
    #[verus_spec(r =>
        with
            Ghost(text): Ghost<Page<'_>>,
            Ghost(at): Ghost<Span>,
        requires
            self.whole@ == meaning::wording(page(text), at),
        ensures
            !r.long,
            r.cut ==> nesting(*left) > MAX_NEST,
            !r.cut ==> forall|q: Asked, w: World, here: Scope| #[trigger] speaks_of(q, w, here) && q.rule == *d ==>
                told(w, r.of, here, q, existence(q, page(text), *left, at)),
    )]
    fn exists(self, d: &Definitions, left: &Expr) -> Told {
        proof_decl! { let ghost e = *left; }
        let left = match operand(d, left, MAX_NEST) {
            Ok(left) => left,
            Err(cannot) => return self.no_side(&cannot),
        };
        // These are asked of the file descriptor, and are true of one that has
        // no address.
        if matches!(left.many, Many::Ends | Many::Nets) || is_dns(&left) {
            let kind = column_of("fd.type");
            let r = self.present(&kind, false);
            proof! {
                assert forall|q: Asked, w: World, here: Scope| #[trigger] speaks_of(q, w, here) && q.rule == *d implies
                    told(w, r, here, q, existence(q, page(text), e, at)) by {
                    let v = one(column(Value::Map(here.row), "fd.type"@));
                    assert(worth(w, kind, here, v));
                    lemma_told(w, r, here, q, there(v));
                }
            }
            return said(r);
        }
        let r = self.present(&left.term, left.may_be_empty);
        proof! {
            assert forall|q: Asked, w: World, here: Scope| #[trigger] speaks_of(q, w, here) && q.rule == *d implies
                told(w, r, here, q, existence(q, page(text), e, at)) by {
                let v = meaning::value(*d, here.row, e);
                assert(worth(w, left.term, here, v));
                lemma_told(w, r, here, q, if left.may_be_empty { !(v is Missing) } else { there(v) });
            }
        }
        said(r)
    }
}

/// A predicate of which something is said.
#[verus_spec(r =>
    ensures
        r.of == of,
        !r.cut,
        !r.long,
)]
fn said(of: Predicate) -> Told {
    Told {
        of,
        cut: false,
        long: false,
    }
}

/// Whether Falco compares two fields so.
#[verus_spec(r =>
    ensures
        r == meaning::allowed_beside(op, sort_of(*left), sort_of(*right)),
)]
fn allowed_beside(op: Operator, left: &Operand, right: &Operand) -> bool {
    let known = !matches!(left.ty, Ty::Unknown) && !matches!(right.ty, Ty::Unknown);
    let same = same_text(left.declared.as_str(), right.declared.as_str())
        && same_many(left.many, right.many);
    let single = matches!(left.many, Many::One) && matches!(right.many, Many::One);
    op.modifier.is_none()
        && !left.no_rhs
        && !right.no_rhs
        && !matches!(op.sign, Sign::Under | Sign::Regex)
        && !matches!(left.ty, Ty::Network)
        && (!known || same)
        && op.sign.compares(left.ty)
        && (matches!(op.sign, Sign::In | Sign::Intersects) || single)
}

#[verus_spec(r =>
    ensures
        r == (a@ == b@),
)]
fn same_text(a: &str, b: &str) -> bool {
    a == b
}

#[verus_spec(r =>
    ensures
        r == (a == b),
)]
fn same_many(a: Many, b: Many) -> bool {
    matches!(
        (a, b),
        (Many::One, Many::One)
            | (Many::List, Many::List)
            | (Many::Ancestors, Many::Ancestors)
            | (Many::Ends, Many::Ends)
            | (Many::Nets, Many::Nets)
    )
}

/// `field op value` in a text, at a place. `used` gets the names of the lists it
/// reads.
#[verus_spec(r =>
    ensures
        r.cut ==> nesting(*left) > MAX_NEST || nesting(*right) > MAX_NEST
            || r.long, // goes with list.rs
        !r.cut ==> forall|q: Asked, w: World, here: Scope| #[trigger] speaks_of(q, w, here) && q.rule == *d ==>
            told(w, r.of, here, q, comparison(q, page(text), *left, op@, *right, at, MAX_LISTS as nat)),
)]
#[expect(clippy::let_and_return, reason = "a ghost argument needs a `let`")]
pub(super) fn binary(
    d: &Definitions,
    (left, op, right): (&Expr, &str, &Expr),
    text: Page<'_>,
    at: Span,
    place: Place<'_>,
    used: &mut Vec<String>,
) -> Told {
    let (name, _) = cut(op);
    let around = Around {
        name: name.as_str(),
        whole: text.of(at),
        place,
    };
    proof_with! { Ghost(at) }
    let r = around.compared(d, left, op, right, text, used);
    r
}

/// `field exists` in a text, at a place.
#[verus_spec(r =>
    ensures
        !r.long,
        r.cut ==> nesting(*left) > MAX_NEST,
        !r.cut ==> forall|q: Asked, w: World, here: Scope| #[trigger] speaks_of(q, w, here) && q.rule == *d ==>
            told(w, r.of, here, q, existence(q, page(text), *left, at)),
)]
#[expect(clippy::let_and_return, reason = "a ghost argument needs a `let`")]
pub(super) fn unary(
    d: &Definitions,
    left: &Expr,
    text: Page<'_>,
    at: Span,
    place: Place<'_>,
) -> Told {
    let around = Around {
        name: "exists",
        whole: text.of(at),
        place,
    };
    proof_with! { Ghost(text), Ghost(at) }
    let r = around.exists(d, left);
    r
}
