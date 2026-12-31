//! The functions that are filters of what an expression gives: `test()`,
//! `text:contains()`, `text:startsWith()` and `text:endsWith()`.
//!
//! What is proved: the predicate of such a call holds of a row where `meaning` says that
//! the call holds. Their arguments stand one deeper than the call, and are read there. A
//! call that `meaning` says nothing of is left out: it is the vendor's.
use opentide_cql::reading::{Arg, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_pred;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, on_texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{contains, ends, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, says};
#[cfg(verus_keep_ghost)]
use crate::tested::{asking, lemma_made_so_tells};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::As;
use crate::words::{Case, Truth};

use super::compared::text_test;
#[cfg(verus_keep_ghost)]
use super::compared::{as_texts, lemma_as_it_is, lemma_one_passes, lemma_read_as};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, arg_truth, args_of, expr_arg, text_said};
#[cfg(verus_keep_ghost)]
use super::passing::{lemma_binds, passes_as};
#[cfg(verus_keep_ghost)]
use super::seen::one_string;
use super::steps::given;
use super::{Columns, Lowerer};

verus! {

/// Whether one text stands in another as the operator asks; a value without a text has
/// none that does.
spec fn holds_text(op: Op, of: Value, value: Value) -> bool {
    as_text(of) matches Some(s) && as_text(value) matches Some(t) && match op {
        Op::Prefix(_) => starts(s, t),
        Op::Suffix(_) => ends(s, t),
        _ => contains(s, t),
    }
}

/// Whether an operator looks for a text in another, each letter in its case.
spec fn looks(op: Op) -> bool {
    match op {
        Op::Prefix(c) | Op::Suffix(c) | Op::Contains(c) => c.formal() == Case::Exact.formal(),
        _ => false,
    }
}

/// The definition compares the texts of two values, where both have one.
proof fn lemma_texts_of(e: Env, own: Map<Text, Text>, op: means::Op, v: Value, u: Value)
    requires
        op is Prefix || op is Suffix || op is Contains,
        one_string(v),
        one_string(u),
    ensures
        (compare(e, own, asking(op, Case::Exact, Some(As::Str)), v, u) is True) == (as_text(
            v,
        ) matches Some(s) && as_text(u) matches Some(t) && on_texts(
            e,
            own,
            op,
            Case::Exact,
            s,
            t,
        ) is True),
{
    hide(opentide_semantics::text::read_number);
    hide(opentide_semantics::value::keys);
    hide(opentide_semantics::value::key);
    hide(opentide_semantics::test::in_network);
    hide(on_texts);
    lemma_as_it_is(v);
    lemma_as_it_is(u);
    reveal(compare);
}

/// What the test of one text in another says of their values.
proof fn lemma_holds_text(e: Env, own: Map<Text, Text>, op: Op, read: means::Op, v: Value, u: Value)
    requires
        looks(op),
        read == super::compared::meant(op),
        one_string(v),
        one_string(u),
    ensures
        (compare(e, own, asking(read, Case::Exact, Some(As::Str)), v, u) is True) == holds_text(
            op,
            v,
            u,
        ),
{
    hide(compare);
    hide(on_texts);
    lemma_texts_of(e, own, read, v, u);
    if as_text(v) is Some && as_text(u) is Some {
        reveal(on_texts);
    }
}

/// What is settled is true where it was.
proof fn lemma_settles(w: World, of: Predicate, settled: Predicate, at: Scope, holds: bool)
    requires
        true_when(w, of, at, holds),
        forall|p: means::Predicate| #[trigger]
            says(settled.formal(), p) ==> (p matches means::Predicate::Settle(q) && says(
                of.formal(),
                *q,
            )),
    ensures
        true_when(w, settled, at, holds),
{
    assert forall|p: means::Predicate| #[trigger] says(settled.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        let of_it = *p->Settle_0;
        assert(tells(w, of_it, at, holds));
        reveal(tells);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(
            t,
        ) && (t is True <==> holds)) by {
            lemma_pred(w, p, here);
        }
    }
}

/// The names of the functions here, and what they may be given.
proof fn lemma_parameters()
    ensures
        meaning::is_parameter("test"@, "expression"@),
        meaning::is_parameter("text:contains"@, "string"@),
        meaning::is_parameter("text:contains"@, "substring"@),
        meaning::is_parameter("text:startsWith"@, "string"@),
        meaning::is_parameter("text:startsWith"@, "substring"@),
        meaning::is_parameter("text:endsWith"@, "string"@),
        meaning::is_parameter("text:endsWith"@, "substring"@),
        "text:startsWith"@ != "text:contains"@,
        "text:endsWith"@ != "text:contains"@,
        "text:endsWith"@ != "text:startsWith"@,
{
    reveal_strlit("test");
    reveal_strlit("in");
    reveal_strlit("cidr");
    reveal_strlit("wildcard");
    reveal_strlit("text:contains");
    reveal_strlit("text:startsWith");
    reveal_strlit("text:endsWith");
    assert("in"@.len() == 2 && "test"@.len() == 4 && "cidr"@.len() == 4 && "wildcard"@.len() == 8
        && "text:contains"@.len() == 13 && "text:startsWith"@.len() == 15 && "text:endsWith"@.len()
        == 13);
    assert("text:contains"@[5] == 'c' && "text:endsWith"@[5] == 'e');
}

} // verus!
/// Whether an argument is a list written `[…]`, which is no text.
#[verus_spec(r => ensures r == super::asks::is_list(*arg))]
fn listed(arg: &Arg) -> bool {
    match &arg.is {
        Given::Expr(expr) => matches!(expr.is, Kind::Array(_)),
        _ => false,
    }
}

/// Where a function looks for the one text in the other.
#[verus_spec(r =>
    ensures
        looks(r),
        r is Prefix <==> name@ == "text:startsWith"@,
        r is Suffix <==> name@ == "text:endsWith"@,
)]
fn place_of(name: &str) -> Op {
    proof! { lemma_parameters(); }
    if name == "text:startsWith" {
        Op::Prefix(Choice::of(Case::Exact))
    } else if name == "text:endsWith" {
        Op::Suffix(Choice::of(Case::Exact))
    } else {
        Op::Contains(Choice::of(Case::Exact))
    }
}

/// The test of one text in another, both what a term is worth.
#[verus_spec(r =>
    requires
        looks(op),
    ensures
        forall|w: World, s: Scope, u: Value, v: Value|
            #![trigger worth(w, of, s, u), worth(w, value, s, v)]
            worth(w, of, s, u) && worth(w, value, s, v) && one_string(u) && one_string(v)
                ==> true_when(w, r, s, holds_text(op, u, v)),
)]
fn text_in(of: Term, op: Op, value: Term) -> Predicate {
    proof_decl! { let ghost (x, y) = (of, value); }
    let values = vec![value];
    proof_decl! { let ghost all = values@; }
    let r = text_test(of, op, values, Truth::False);
    proof! {
        assert(all =~= seq![y]);
        assert forall|w: World, s: Scope, u: Value, v: Value|
            #![trigger worth(w, x, s, u), worth(w, y, s, v)]
            worth(w, x, s, u) && worth(w, y, s, v) && one_string(u) && one_string(v)
                implies true_when(w, r, s, holds_text(op, u, v)) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, holds_text(op, u, v)) by {
                let t = p->Test_0;
                let how = as_texts(false, Truth::False);
                lemma_made_so_tells(w, p, x, op, all, how, s, u, seq![v]);
                lemma_read_as(op, t);
                lemma_one_passes(w.env, w.module.tokenizers, t.op, Case::Exact, how, u, v);
                lemma_holds_text(w.env, w.module.tokenizers, op, t.op, u, v);
            }
        }
    }
    r
}

#[verus_verify]
impl Lowerer<'_> {
    /// `test()`: "evaluates an arbitrary expression as a boolean value and filters events
    /// when the expression returns true".
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).as_before(*old(self)),
            r matches Some(p) ==> !call.stray && meaning::binds("test"@, args_of(*call))
                && meaning::argument(args_of(*call), "expression"@) is Some
                && passes_as(old(self).place(*cols), p, |q: Asked| Some(arg_truth(q, meaning::argument(args_of(*call), "expression"@)->0, old(self).depth as nat))),
    )]
    pub(super) fn test_holds(&mut self, call: &Call, cols: &Columns) -> Option<Predicate> {
        let parameters = ["expression"];
        if !call.only(&parameters) {
            return None;
        }
        let arg = given(call, "expression")?;
        let Given::Expr(expression) = &arg.is else {
            return None;
        };
        // A filter passes only what is true.
        let inner = self.predicate(expression, cols);
        proof_decl! { let ghost first = inner; }
        let r = Predicate::settle(inner);
        proof! {
            lemma_parameters();
            lemma_binds(*call, "test"@, parameters@);
            let depth = old(self).depth as nat;
            assert forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) implies true_when(w, r, s, arg_truth(q, *arg, depth)) by {
                lemma_settles(w, first, r, s, arg_truth(q, *arg, depth));
            }
        }
        Some(r)
    }

    /// `text:contains()` and the like: "tests if a specific substring is present within a
    /// given string", both "plain text, field values, or results of an expression".
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            0 < old(self).depth < super::DEPTH,
            call.name@ == "text:contains"@ || call.name@ == "text:startsWith"@ || call.name@ == "text:endsWith"@,
        ensures
            final(self).as_before(*old(self)),
            r matches Some(p) ==> !call.stray && meaning::binds(call.name@, args_of(*call))
                && passes_as(old(self).place(*cols), p, |q: Asked| text_said(q, call.name@, args_of(*call), (old(self).depth - 1) as nat)),
    )]
    pub(super) fn text_holds(&mut self, call: &Call, cols: &Columns) -> Option<Predicate> {
        let parameters = ["string", "substring"];
        if !call.only(&parameters) {
            return None;
        }
        let string = given(call, "string")?;
        let substring = given(call, "substring")?;
        if listed(string) || listed(substring) {
            return None;
        }
        let of = self.arg_value(string, cols).0;
        let value = self.arg_value(substring, cols).0;
        proof_decl! { let ghost (x, y) = (of, value); }
        let op = place_of(call.name.as_str());
        let r = text_in(of, op, value);
        proof! {
            lemma_parameters();
            lemma_binds(*call, call.name@, parameters@);
            let depth = old(self).depth as nat;
            let said = |q: Asked| text_said(q, call.name@, args_of(*call), (depth - 1) as nat);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) implies (said(q) matches Some(b) && true_when(w, r, s, b)) by {
                let (u, v) = (expr_arg(q, *string, depth), expr_arg(q, *substring, depth));
                assert(worth(w, x, s, u) && worth(w, y, s, v));
                assert(said(q) == Some(holds_text(op, u, v)));
            }
        }
        Some(r)
    }
}
