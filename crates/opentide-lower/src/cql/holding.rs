//! The functions that are filters of what an expression gives: `test()`,
//! `text:contains()`, `text:startsWith()` and `text:endsWith()`.
//!
//! What is proved: the predicate of such a call holds of a row where `meaning` says that
//! the call holds, and that a call is left to the vendor only where `meaning` says nothing
//! of it. Their arguments stand one deeper than the call, and are read there.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::misfits;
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
use super::meaning::{self, Asked, arg_truth, args_of, boolean, expr_arg, test_said, text_said};
#[cfg(verus_keep_ghost)]
use super::passing::{leaves, lemma_binds, lemma_misfit, passes_as};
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

/// Two values as texts are their texts, where both have one.
proof fn lemma_as_texts(v: Value, u: Value)
    ensures
        opentide_semantics::test::converted(Some(As::Str), v, u) == match (as_text(v), as_text(u)) {
            (Some(s), Some(t)) => Some((Value::Str(s), Value::Str(t))),
            _ => None,
        },
{
    hide(as_text);
    hide(opentide_semantics::number::number);
    hide(opentide_semantics::number::cast);
    hide(opentide_semantics::test::as_number);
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
    hide(opentide_semantics::test::converted);
    hide(opentide_semantics::value::rank);
    hide(opentide_semantics::test::folded);
    hide(on_texts);
    lemma_as_texts(v, u);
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

/// `test()` with an argument twice, or one that is none of its page's, is the vendor's.
proof fn lemma_test_only(call: Call, names: Seq<&str>)
    requires
        names =~= seq!["expression"],
        exists|i: int| #[trigger] misfits(call.args@, names, i),
    ensures
        !meaning::binds("test"@, args_of(call)),
{
    if meaning::binds("test"@, args_of(call)) {
        lemma_parameters();
        let i = choose|i: int| #[trigger] misfits(call.args@, names, i);
        lemma_misfit(call, "test"@, names, i);
        assert(names[0]@ == "expression"@);
    }
}

/// The same of `text:contains()` and the like.
proof fn lemma_text_only(call: Call, names: Seq<&str>)
    requires
        names =~= seq!["string", "substring"],
        call.name@ == "text:contains"@ || call.name@ == "text:startsWith"@ || call.name@
            == "text:endsWith"@,
        exists|i: int| #[trigger] misfits(call.args@, names, i),
    ensures
        !meaning::binds(call.name@, args_of(call)),
{
    if meaning::binds(call.name@, args_of(call)) {
        lemma_parameters();
        let i = choose|i: int| #[trigger] misfits(call.args@, names, i);
        lemma_misfit(call, call.name@, names, i);
        assert(names[0]@ == "string"@ && names[1]@ == "substring"@);
    }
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
            0 < old(self).depth < super::DEPTH,
        ensures
            final(self).as_before(*old(self)),
            r matches Some(p) ==> !call.stray && meaning::binds("test"@, args_of(*call))
                && passes_as(old(self).place(*cols), p, |q: Asked| test_said(q, args_of(*call), (old(self).depth - 1) as nat)),
            r is None ==> leaves(old(self).place(*cols), *call, "test"@, |q: Asked| test_said(q, args_of(*call), (old(self).depth - 1) as nat)),
        decreases meaning::room(old(self).depth as nat), 15nat,
    )]
    pub(super) fn test_holds(&mut self, call: &Call, cols: &Columns) -> Option<Predicate> {
        let parameters = ["expression"];
        if !call.only(&parameters) {
            proof! {
                if !call.stray {
                    lemma_test_only(*call, parameters@);
                }
            }
            return None;
        }
        let arg = given(call, "expression")?;
        let inner = match &arg.is {
            Given::Expr(expression) => self.predicate(expression, cols),
            // "Unquoted strings are interpreted as field names."
            Given::Word(..) => self.word_holds(arg, cols),
            _ => return None,
        };
        // A filter passes only what is true.
        proof_decl! { let ghost first = inner; }
        let r = Predicate::settle(inner);
        proof! {
            lemma_parameters();
            lemma_binds(*call, "test"@, parameters@);
            let depth = old(self).depth as nat;
            let said = |q: Asked| test_said(q, args_of(*call), (depth - 1) as nat);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) implies (said(q) matches Some(b) && true_when(w, r, s, b)) by {
                assert(said(q) == Some(arg_truth(q, *arg, depth)));
                lemma_settles(w, first, r, s, arg_truth(q, *arg, depth));
            }
        }
        Some(r)
    }

    /// Whether an argument that is no expression holds as a condition: whether its value is
    /// `true`.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            !(arg.is is Expr),
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s) ==>
                true_when(w, r, s, arg_truth(q, *arg, old(self).depth as nat)),
        decreases meaning::room(old(self).depth as nat), 12nat,
    )]
    pub(super) fn word_holds(&mut self, arg: &Arg, cols: &Columns) -> Predicate {
        let value = self.arg_value(arg, cols).0;
        proof_decl! { let ghost given = value; }
        let r = self.reads_as(value, "true", arg.at);
        proof! {
            let depth = old(self).depth as nat;
            assert forall|q: Asked, w: World, s: Scope| #[trigger] old(self).place(*cols).sees(q, w, s)
                implies true_when(w, r, s, arg_truth(q, *arg, depth)) by {
                let v = expr_arg(q, *arg, depth);
                assert(worth(w, given, s, v) && one_string(v));
                assert((boolean(v) == Some(true)) == (as_text(v) == Some("true"@)));
            }
        }
        r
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
            r is None ==> leaves(old(self).place(*cols), *call, call.name@, |q: Asked| text_said(q, call.name@, args_of(*call), (old(self).depth - 1) as nat)),
        decreases meaning::room(old(self).depth as nat), 15nat,
    )]
    pub(super) fn text_holds(&mut self, call: &Call, cols: &Columns) -> Option<Predicate> {
        let parameters = ["string", "substring"];
        if !call.only(&parameters) {
            proof! {
                if !call.stray {
                    lemma_text_only(*call, parameters@);
                }
            }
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
