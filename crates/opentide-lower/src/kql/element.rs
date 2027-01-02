//! The element of a list at a number that the query writes (`a[0]`, `split(…)[1]`, #5243).
//!
//! KQL has an element of a list alone: the first element of a number, a text or a bag is null. A
//! column that has a list of one reads as its element, so of a column no module can tell the two.
//!
//! What is proved is what the element comes to ([`picked`]): what the list has there, and of a
//! value that is no list nothing or, for the numbers 0 and -1, the value itself, which the meaning
//! allows only where a column may have the list of it.
//!
//! Verus: pending #5243
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{self, call, function, present, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{self as formal, json_text, shown};
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept::lemma_lacks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, lemma_compared_plain, on_texts, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fits, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth as Said;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case as Folds;
use vstd::prelude::*;

use super::as_list::keeps_its_lists;
#[cfg(verus_keep_ghost)]
use super::as_list::lemma_made_type_of;
use super::convert::{calls, converted, member, whole_of};
use super::first::in_a_list;
#[cfg(verus_keep_ghost)]
use super::meaning::values::{element, indexed, mapped, reading, readings};
#[cfg(verus_keep_ghost)]
use super::meaning::{loose, whole_type};
#[cfg(verus_keep_ghost)]
use super::member::is_member;
#[cfg(verus_keep_ghost)]
use super::own::constant_int;
#[cfg(verus_keep_ghost)]
use super::rows::{lemma_call_is_no_constant, no_constant};
#[cfg(verus_keep_ghost)]
use super::texts::reads::{
    lemma_comes_through, lemma_int_worth, lemma_made_get, lemma_made_slice, lemma_made_to_json,
    lemma_single, lemma_two,
};
use super::types::Type;
use crate::called;
#[cfg(verus_keep_ghost)]
use crate::called::{
    is_mapped, lemma_mapped_worth_any, made_call, mapped_over, over_each, worth_first,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, cases_say, compares, constant_says, each, lemma_read_term, lemma_usual, plainly,
    says, says_term,
};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{comes_to, lemma_settled, may_be, settled};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::{
    lemma_choose_worth_any, lemma_plain_worth_any, lemma_usual_test_may_be, lemma_wider_worth_any,
    lemma_worth_just, usual_test,
};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{
    Comes, called as called_by, chooses, chosen, compared, drawn, in_order, just, nothing_own,
    of_each, tried, worth_any,
};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_tests_tell, one_meets, plain, tests, worth};
use crate::words::{Case, Truth};

/// The name of the value that is looked at once.
#[verus_verify]
const ONE: &str = "it";

verus! {

// ------------------------------------------------------------------ what it comes to
/// What a module's `get` has of a value at a number: a value that is no list is the one element
/// of itself.
pub(in crate::kql) open spec fn item(v: Value, n: int) -> Value {
    element(Value::List(listed(v)), n)
}

/// What the element at a number comes to.
pub(in crate::kql) open spec fn picked(a: Comes, n: int) -> Comes {
    |f: Fate<Value>|
        exists|g: Fate<Value>| #[trigger]
            a(g) && match g {
                Ok(v) => f == Ok::<Value, Stop>(item(v, n)) || (!(v is List) && f == Ok::<
                    Value,
                    Stop,
                >(Value::Missing)),
                Err(stop) => f == Err::<Value, Stop>(stop),
            }
}

/// Whether a term is the element at a number of another.
pub(in crate::kql) open spec fn is_element(of: Term, n: int, r: Term) -> bool {
    &&& no_constant(r.formal())
    &&& forall|w: World, at: Scope, a: Comes|
        #![trigger worth_any(w, of, at, a)]
        worth_any(w, of, at, a) ==> worth_any(w, r, at, picked(a, n))
}

/// What the element comes to is what KQL means by it, of what the query does not write.
pub(in crate::kql) proof fn lemma_picked_means(a: Comes, ty: Type, n: int, out: Fate<Value>)
    requires
        loose(ty),
        picked(a, n)(out),
    ensures
        indexed(a, ty, false, just(Value::Int(n)))(out),
{
    let g = choose|g: Fate<Value>| #[trigger]
        a(g) && match g {
            Ok(v) => out == Ok::<Value, Stop>(item(v, n)) || (!(v is List) && out == Ok::<
                Value,
                Stop,
            >(Value::Missing)),
            Err(stop) => out == Err::<Value, Stop>(stop),
        };
    if let Ok(v) = g {
        let read = readings(just(v), ty, false, true);
        let found = mapped(read, |u: Value| element(u, n));
        let itself = Ok::<Value, Stop>(v);
        assert(just(v)(itself));
        assert(reading(v, true, v));
        assert(read(itself));
        if v is List || out == Ok::<Value, Stop>(Value::Missing) {
            assert(just(element(v, n))(out));
            assert(found(out));
        } else {
            let all = Value::List(seq![one(v)]);
            assert(one(v) == v);
            assert(listed(v) =~= seq![one(v)]);
            assert(reading(v, true, all));
            assert(read(Ok::<Value, Stop>(all)));
            assert(just(element(all, n))(out));
            assert(found(out));
        }
        let k = Ok::<Value, Stop>(Value::Int(n));
        assert(just(Value::Int(n))(k));
        assert(one(Value::Int(n)) == Value::Int(n));
    }
}

// ------------------------------------------------------------------ the functions
/// What `get` has of a value at a whole number.
proof fn lemma_item(v: Value, n: int)
    requires
        fits(n),
    ensures
        function::get(v, Value::Int(n)) == item(v, n),
{
    let at = Value::Int(n);
    assert(one(at) == at);
    assert(opentide_semantics::number::whole(at) == Some(n));
}

/// `get` of a whole number.
pub(in crate::kql) proof fn lemma_get_item_of(
    e: Env,
    v: Value,
    n: int,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        fits(n),
    ensures
        call(e, means::Function::Get, seq![v, Value::Int(n)], false, inner) == Ok::<Value, Stop>(
            item(v, n),
        ),
{
    let f = means::Function::Get;
    let args = seq![v, Value::Int(n)];
    assert(args[0] == v && args[1] == Value::Int(n));
    if v is Missing {
        assert(some_missing(args));
        assert(listed(v)[0] is Missing);
        reveal(call);
    } else {
        assert(!some_missing(args));
        assert(function(e, f, args, inner) == Ok::<Value, Stop>(function::get(v, args[1]))) by {
            reveal(function);
        }
        lemma_item(v, n);
        reveal(call);
    }
}

/// `slice` from the start.
proof fn lemma_slice_all(e: Env, v: Value)
    ensures
        call(e, means::Function::Slice, seq![v, Value::Int(0)], false, nothing_own()) == Ok::<
            Value,
            Stop,
        >(all_of(v)),
{
    let f = means::Function::Slice;
    let args = seq![v, Value::Int(0)];
    assert(args[0] == v && args[1] == Value::Int(0));
    if v is Missing {
        assert(some_missing(args));
        reveal(call);
    } else {
        assert(!some_missing(args));
        assert(opentide_semantics::number::whole(args[1]) == Some(0int));
        assert(function(e, f, args, nothing_own()) == Ok::<Value, Stop>(
            Value::List(function::slice(listed(v), 0, None)),
        )) by {
            reveal(function);
        }
        assert(function::slice(listed(v), 0, None) =~= listed(v));
        reveal(call);
    }
}

/// `get` of a whole number, of a term that may come to several.
pub(in crate::kql) proof fn lemma_get_worth(
    w: World,
    of: Term,
    number: Term,
    r: Term,
    at: Scope,
    a: Comes,
    n: int,
)
    requires
        made_call(r, means::Function::Get, seq![of, number]),
        worth_any(w, of, at, a),
        worth_any(w, number, at, just(Value::Int(n))),
        fits(n),
    ensures
        worth_any(w, r, at, mapped(a, |v: Value| item(v, n))),
{
    let f = means::Function::Get;
    let may = seq![a, just(Value::Int(n))];
    let more = mapped(a, |v: Value| item(v, n));
    assert forall|out: Fate<Value>| #[trigger]
        of_each(may, called_by(w.env, f, false))(out) implies more(out) by {
        let module = called_by(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(may, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(may[0](fates[0]) && may[1](fates[1]));
        lemma_two(fates);
        if let Ok(v) = fates[0] {
            lemma_get_item_of(w.env, v, n, nothing_own());
            assert(just(item(v, n))(out));
        }
    }
    lemma_comes_through(w, r, f, seq![of, number], at, may, more);
}

/// The list that a value is, or that it is the one element of.
proof fn lemma_whole_worth(w: World, of: Term, zero: Term, r: Term, at: Scope, a: Comes)
    requires
        made_call(r, means::Function::Slice, seq![of, zero]),
        worth_any(w, of, at, a),
        worth_any(w, zero, at, just(Value::Int(0))),
    ensures
        worth_any(w, r, at, mapped(a, |v: Value| all_of(v))),
{
    let f = means::Function::Slice;
    let may = seq![a, just(Value::Int(0))];
    let more = mapped(a, |v: Value| all_of(v));
    assert forall|out: Fate<Value>| #[trigger]
        of_each(may, called_by(w.env, f, false))(out) implies more(out) by {
        let module = called_by(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(may, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(may[0](fates[0]) && may[1](fates[1]));
        lemma_two(fates);
        if let Ok(v) = fates[0] {
            lemma_slice_all(w.env, v);
            assert(just(all_of(v))(out));
        }
    }
    lemma_comes_through(w, r, f, seq![of, zero], at, may, more);
}

/// A value as a list, and nothing as nothing.
spec fn all_of(v: Value) -> Value {
    if v is Missing {
        v
    } else {
        Value::List(listed(v))
    }
}

/// A list has the same elements as the value it is made of.
proof fn lemma_same_item(v: Value, n: int)
    ensures
        item(all_of(v), n) == item(v, n),
{
}

/// The constant that such a term writes.
proof fn lemma_number(of: Term, n: int)
    requires
        constant_int(of) == Some(n),
        fits(n),
    ensures
        form::constant(of.formal()) is Some ==> form::constant(of.formal()) == Some(Value::Int(n)),
{
    let j = of.formal();
    reveal(form::constant);
    assert(get(j, "const"@) == Some(formal::Json::Int(n)));
    assert(formal::value_of(formal::Json::Int(n)) == Value::Int(n));
}

/// What has a constant is read as it, or not at all.
pub(in crate::kql) proof fn lemma_read_as_constant(j: formal::Json, x: means::Term)
    requires
        get(j, "const"@) is Some,
        says_term(j, x),
    ensures
        form::constant(j) matches Some(v) && x == means::Term::Const(v),
{
    let deep = lemma_read_term(j, x);
    if get(j, "field"@) is Some {
        let keys = seq!["field"@, "of"@];
        reveal_strlit("field");
        reveal_strlit("const");
        reveal_strlit("of");
        reveal_strlit("at");
        reveal_strlit("via");
        reveal_strlit("written");
        if form::only(j, keys) {
            assert("const"@[0] == 'c' && "const"@.len() == 5);
            assert forall|i: int| 0 <= i < keys.len() implies #[trigger] keys[i] != "const"@ by {
                assert(keys[i][0] != 'c');
            }
            lemma_lacks(j, keys, "const"@);
        }
    }
    reveal(form::term_form);
}

/// A term that is a whole number is worth it wherever it stands.
pub(in crate::kql) proof fn lemma_number_worth(w: World, of: Term, at: Scope, n: int)
    requires
        constant_int(of) == Some(n),
        fits(n),
    ensures
        worth_any(w, of, at, just(Value::Int(n))),
{
    let j = of.formal();
    let is = means::Term::Const(Value::Int(n));
    lemma_number(of, n);
    assert forall|x: means::Term| #[trigger] says_term(j, x) implies x == is by {
        lemma_read_as_constant(j, x);
    }
    lemma_plain_worth_any(w, of, is, at);
}

// ------------------------------------------------------------------ a list, or nothing
/// Whether the JSON of a value begins as a list's does.
pub(in crate::kql) open spec fn bracketed(v: Value) -> bool {
    starts(json_text(shown(v)), "["@)
}

/// The element where the value is a list.
spec fn of_list(v: Value, n: int) -> Value {
    if bracketed(v) {
        item(v, n)
    } else {
        Value::Missing
    }
}

/// A list's does.
pub(in crate::kql) proof fn lemma_list_is_bracketed(v: Value)
    requires
        v is List,
    ensures
        bracketed(v),
{
    reveal_strlit("[");
    let s = json_text(shown(v));
    assert(s[0] == '[');
    assert(s.take(1) =~= "["@);
}

} // verus!

/// The element of a list, and nothing of another value. The value is read once, under a name:
/// what is read twice may differ.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        no_constant(r.formal()),
        constant_int(number) matches Some(n) ==> (fits(n) ==> is_element(of, n, r)),
)]
fn of_a_list(of: Term, number: Term) -> Term {
    let looked_at = Term::element(ONE);
    let shown_args = vec![looked_at.again()];
    proof_decl! { let ghost given_shown = shown_args@; }
    let shown_as = Term::call("to_json", shown_args);
    let bracket = vec![Term::text("[")];
    proof_decl! { let ghost given_bracket = bracket@; }
    let begins = Op::Prefix(Choice::of(Case::Exact));
    proof_decl! { let ghost op = begins; }
    let is_list = Predicate::test(shown_as, begins, bracket, Truth::False);
    let found_args = vec![looked_at, number];
    proof_decl! { let ghost given_found = found_args@; }
    let found = Term::call("get", found_args);
    let cases = vec![(is_list, found)];
    proof_decl! { let ghost given_cases = cases@; }
    let either = Term::choose(cases, None);
    let alone = in_a_list(of);
    let each_one = called::mapped(alone, ONE, either);
    let zero = Term::constant(Constant::Int(0));
    let first_args = vec![each_one, zero];
    proof_decl! { let ghost given_first = first_args@; }
    let r = Term::call("get", first_args);
    proof! {
        assert(given_shown =~= seq![given_shown[0]]);
        assert(given_bracket =~= seq![given_bracket[0]]);
        assert(given_found =~= seq![looked_at, number]);
        assert(given_cases =~= seq![(is_list, found)]);
        assert(given_first =~= seq![each_one, zero]);
        assert(each(given_shown)->List_0 =~= each(seq![looked_at])->List_0);
        lemma_made_to_json(shown_as, seq![looked_at]);
        lemma_made_get(found, given_found);
        lemma_made_get(r, given_first);
        lemma_call_is_no_constant(r, "get"@, each(given_first));
        if constant_int(number) is Some && fits(constant_int(number)->0) {
            let n = constant_int(number)->0;
            let parts = Parts {
                of, number, looked_at, shown_as, bracket: given_bracket[0], op, is_list, found, either,
                alone, each_one, zero,
            };
            assert(are_made(parts));
            assert forall|w: World, at: Scope, a: Comes|
                #![trigger worth_any(w, of, at, a)]
                worth_any(w, of, at, a) implies worth_any(w, r, at, picked(a, n)) by {
                lemma_of_a_list(w, parts, r, at, a, n);
            }
        }
    }
    r
}

/// The element of a column that is read as the row has it: a list or nothing, as it is.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        no_constant(r.formal()),
        constant_int(number) matches Some(n) ==> (fits(n) ==> is_element(of, n, r)),
)]
fn of_a_held_list(of: Term, number: Term) -> Term {
    let typed_args = vec![of.again()];
    proof_decl! { let ghost given_typed = typed_args@; }
    let typed = Term::call("type_of", typed_args);
    let list_text = vec![Term::text("list")];
    proof_decl! { let ghost given_text = list_text@; }
    let same = Op::Eq(None);
    proof_decl! { let ghost op = same; }
    let is_list = Predicate::test(typed, same, list_text, Truth::False);
    let found_args = vec![of, number];
    proof_decl! { let ghost given_found = found_args@; }
    let found = Term::call("get", found_args);
    let cases = vec![(is_list, found)];
    proof_decl! { let ghost given_cases = cases@; }
    let r = Term::choose(cases, None);
    proof! {
        assert(given_typed =~= seq![given_typed[0]]);
        assert(given_text =~= seq![given_text[0]]);
        assert(given_found =~= seq![of, number]);
        assert(given_cases =~= seq![(is_list, found)]);
        assert(each(given_typed)->List_0 =~= each(seq![of])->List_0);
        lemma_made_type_of(typed, seq![of]);
        lemma_made_get(found, given_found);
        if constant_int(number) is Some && fits(constant_int(number)->0) {
            let n = constant_int(number)->0;
            assert forall|w: World, at: Scope, a: Comes|
                #![trigger worth_any(w, of, at, a)]
                worth_any(w, of, at, a) implies worth_any(w, r, at, picked(a, n)) by {
                let text = given_text[0];
                let named = Value::Str("list"@);
                lemma_plain_worth_any(w, text, means::Term::Const(named), at);
                let types = type_of_a(a);
                assert forall|out: Fate<Value>| #[trigger]
                    of_each(seq![a], called_by(w.env, means::Function::TypeOf, false))(out)
                        implies types(out) by {
                    let module = called_by(w.env, means::Function::TypeOf, false);
                    let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
                        drawn(seq![a], fates) && out == match in_order(fates) {
                            Ok(values) => module(values),
                            Err(stop) => Err(stop),
                        };
                    assert(seq![a][0](fates[0]));
                    lemma_single(fates);
                    if let Ok(v) = fates[0] {
                        reveal(call);
                        reveal(function);
                        let args = seq![v];
                        assert(args[0] == v);
                        assert(a(Ok::<Value, Stop>(v)));
                        if !(v is Missing) {
                            assert(!some_missing(args));
                        }
                    }
                }
                lemma_comes_through(
                    w, typed, means::Function::TypeOf, seq![of], at, seq![a], types,
                );
                let b = seq![just(named)];
                assert forall|i: int| 0 <= i < 1 implies worth_any(
                    w, #[trigger] seq![text][i], at, b[i],
                ) by {}
                Truth::False.lemma_reads();
                let shape = usual_test(means::Op::Eq, Folds::Exact, Said::False);
                let when = tried(w.env, w.module.tokenizers, shape, types, b);
                lemma_usual_test_may_be(
                    w, is_list, typed, op, seq![text], Said::False, means::Op::Eq, Folds::Exact,
                    at, types, b,
                );
                lemma_number_worth(w, number, at, n);
                lemma_get_worth(w, of, number, found, at, a, n);
                let got = mapped(a, |v: Value| item(v, n));
                let may = seq![(when, got)];
                lemma_choose_worth_any(w, r, given_cases, None, at, may, None);
                assert forall|out: Fate<Value>| #[trigger] chosen(may, None)(out)
                    implies picked(a, n)(out) by {
                    reveal_with_fuel(chooses, 2);
                    assert(may.drop_first().len() == 0);
                    lemma_held_case(w, shape, a, n, out);
                }
                lemma_wider_worth_any(w, r, at, chosen(may, None), picked(a, n));
            }
        }
    }
    r
}

/// The element of a list with a number. A column that has a list of one reads as
/// its element, so a call that is of a list makes it one again; no module can tell
/// the two, and an array is what a query means that asks for its first element.
/// Where they can be told apart it is a list or nothing: `get` alone would give a
/// value that is no list for the numbers 0 and -1. What `split` gives is always a list
/// and is not asked, as each question takes room that a module has little of.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        no_constant(r.formal()),
        constant_int(number) matches Some(n) ==> is_element(of, n, r),
)]
pub(super) fn nth(of: Term, number: Term) -> Term {
    let place = whole_of(&number);
    let is_past_one = match place {
        // A value that is no list is one element at most.
        Some(n) => n != 0 && n != -1,
        None => false,
    };
    if !keeps_its_lists(of.draft()) {
        let whole_args = vec![of, Term::constant(Constant::Int(0))];
        proof_decl! { let ghost given_whole = whole_args@; }
        let whole = Term::call("slice", whole_args);
        let args = vec![whole, number];
        proof_decl! { let ghost given = args@; }
        let r = Term::call("get", args);
        proof! {
            let zero = given_whole[1];
            assert(given_whole =~= seq![of, zero]);
            assert(given =~= seq![whole, number]);
            lemma_made_slice(whole, given_whole);
            lemma_made_get(r, given);
            lemma_call_is_no_constant(r, "get"@, each(given));
            if let Some(n) = constant_int(number) {
                assert forall|w: World, at: Scope, a: Comes|
                    #![trigger worth_any(w, of, at, a)]
                    worth_any(w, of, at, a) implies worth_any(w, r, at, picked(a, n)) by {
                    lemma_int_worth(w, zero, at, 0);
                    lemma_number_worth(w, number, at, n);
                    lemma_whole_worth(w, of, zero, whole, at, a);
                    let b = mapped(a, |v: Value| all_of(v));
                    lemma_get_worth(w, whole, number, r, at, b, n);
                    let c = mapped(b, |v: Value| item(v, n));
                    assert forall|out: Fate<Value>| #[trigger] c(out) implies picked(a, n)(out) by {
                        lemma_picked_whole(a, n, out);
                    }
                    lemma_wider_worth_any(w, r, at, c, picked(a, n));
                }
            }
        }
        r
    } else if is_past_one || calls(of.draft(), "split") {
        let args = vec![of, number];
        proof_decl! { let ghost given = args@; }
        let r = Term::call("get", args);
        proof! {
            assert(given =~= seq![of, number]);
            lemma_made_get(r, given);
            lemma_call_is_no_constant(r, "get"@, each(given));
            if let Some(n) = constant_int(number) {
                assert forall|w: World, at: Scope, a: Comes|
                    #![trigger worth_any(w, of, at, a)]
                    worth_any(w, of, at, a) implies worth_any(w, r, at, picked(a, n)) by {
                    lemma_number_worth(w, number, at, n);
                    lemma_get_worth(w, of, number, r, at, a, n);
                    let c = mapped(a, |v: Value| item(v, n));
                    assert forall|out: Fate<Value>| #[trigger] c(out) implies picked(a, n)(out) by {
                    }
                    lemma_wider_worth_any(w, r, at, c, picked(a, n));
                }
            }
        }
        r
    } else if crate::form::under(of.draft(), "held").is_some() {
        of_a_held_list(of, number)
    } else {
        of_a_list(of, number)
    }
}

/// `a[b]`: a member of a bag or an element of a list, by what the index is.
#[verus_spec(r =>
    requires
        plainly(index.0.formal()),
    ensures
        plainly(r.formal()),
        finds_element(object, index, r),
)]
pub(super) fn at_index(profile: &Profile, object: Term, index: (Term, Type)) -> Term {
    let (index, ty) = index;
    if ty.is_loose() {
        let is_text = Term::call("type_of", vec![index.again()]);
        let text = vec![Term::text("string")];
        let is_text = Predicate::test(is_text, Op::Eq(None), text, Truth::False);
        let named = member(object.again(), index.again());
        let numbered = nth(object, index);
        Term::choose(vec![(is_text, named)], Some(numbered))
    } else if ty.is_whole() || matches!(ty, Type::Bool) {
        // A `bool` is the index 1 or 0, also into a bag, which has none.
        let index = converted(profile, index, ty, Type::Long);
        nth(object, index)
    } else {
        member(object, converted(profile, index, ty, Type::Str))
    }
}

verus! {

/// Whether a term is `a[b]` for an index that the query writes: a whole number, or a name.
pub(in crate::kql) open spec fn finds_element(of: Term, index: (Term, Type), r: Term) -> bool {
    &&& whole_type(index.1) ==> (constant_int(index.0) matches Some(n) ==> is_element(of, n, r))
    &&& index.1 == Type::Str ==> is_member(of, index.0, r)
}

/// The terms of which [`of_a_list`] makes its own.
#[cfg(verus_keep_ghost)]
ghost struct Parts {
    of: Term,
    number: Term,
    looked_at: Term,
    shown_as: Term,
    bracket: Term,
    op: Op,
    is_list: Predicate,
    found: Term,
    either: Term,
    alone: Term,
    each_one: Term,
    zero: Term,
}

/// The element of all of a value is the value's.
proof fn lemma_picked_whole(a: Comes, n: int, out: Fate<Value>)
    requires
        mapped(mapped(a, |v: Value| all_of(v)), |v: Value| item(v, n))(out),
    ensures
        picked(a, n)(out),
{
    let b = mapped(a, |v: Value| all_of(v));
    let g = choose|g: Fate<Value>| #[trigger]
        b(g) && match g {
            Ok(v) => just(item(v, n))(out),
            Err(stop) => out == Err::<Value, Stop>(stop),
        };
    let h = choose|h: Fate<Value>| #[trigger]
        a(h) && match h {
            Ok(v) => just(all_of(v))(g),
            Err(stop) => g == Err::<Value, Stop>(stop),
        };
    assert(a(h));
    if let Ok(v) = h {
        lemma_same_item(v, n);
    }
}

/// How the terms of [`of_a_list`] are made of each other.
spec fn are_made(p: Parts) -> bool {
    &&& forall|x: means::Term| #[trigger]
        says_term(p.looked_at.formal(), x) ==> x == means::Term::Element("it"@)
    &&& forall|x: means::Term| #[trigger]
        says_term(p.bracket.formal(), x) ==> x == means::Term::Const(Value::Str("["@))
    &&& forall|x: means::Term| #[trigger]
        says_term(p.zero.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
            Constant::Int(0).says(),
            v,
        ))
    &&& made_call(p.shown_as, means::Function::ToJson, seq![p.looked_at])
    &&& p.op matches Op::Prefix(case) && case.formal() == Case::Exact.formal()
    &&& compares(
        p.is_list.formal(),
        p.shown_as.formal(),
        p.op,
        each(seq![p.bracket]),
        Truth::False.formal(),
    )
    &&& made_call(p.found, means::Function::Get, seq![p.looked_at, p.number])
    &&& forall|x: means::Term| #[trigger]
        says_term(p.either.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
            seq![(p.is_list, p.found)],
            ps,
        ) && other is None)
    &&& forall|w: World, at: Scope, a: Comes| #[trigger]
        worth_any(w, p.of, at, a) ==> worth_first(w, p.alone, at, mapped(a, |v: Value| boxed(v)))
    &&& is_mapped(p.each_one, p.alone, "it"@, p.either)
}

/// The JSON of a value that is there, by the name it has.
proof fn lemma_shown_worth(w: World, r: Term, of: Term, at: Scope, v: Value)
    requires
        made_call(r, means::Function::ToJson, seq![of]),
        worth_any(w, of, at, just(v)),
        !(v is Missing),
    ensures
        worth_any(w, r, at, just(Value::Str(json_text(shown(v))))),
{
    let f = means::Function::ToJson;
    let may = seq![just(v)];
    let more = just(Value::Str(json_text(shown(v))));
    assert forall|out: Fate<Value>| #[trigger]
        of_each(may, called_by(w.env, f, false))(out) implies more(out) by {
        let module = called_by(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(may, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(may[0](fates[0]));
        lemma_single(fates);
        reveal(call);
        reveal(function);
        let args = seq![v];
        assert(args[0] == v);
        assert(!some_missing(args));
    }
    lemma_comes_through(w, r, f, seq![of], at, may, more);
}

/// Whether a text begins with the bracket, as the test of a module asks it.
pub(in crate::kql) proof fn lemma_begins(w: World, op: means::Op, v: Text)
    requires
        op is Prefix,
    ensures
        one_meets(
            w.env,
            w.module.tokenizers,
            op,
            Folds::Exact,
            Value::Str(v),
            seq![Value::Str("["@)],
        ) == starts(v, "["@),
{
    let (a, b) = (Value::Str(v), Value::Str("["@));
    let asks = plain(op, Folds::Exact);
    reveal(on_texts);
    assert(one(a) == a && one(b) == b);
    assert(listed(one(a))[0] == a);
    assert(seq![b][0] == b);
    assert((compare(w.env, w.module.tokenizers, asks, a, b) is True) == starts(v, "["@));
}

/// The test that a value is a list.
proof fn lemma_is_list(w: World, p: Parts, at: Scope, v: Value)
    requires
        are_made(p),
        worth_any(w, p.looked_at, at, just(v)),
        !(v is Missing),
    ensures
        may_be(w, p.is_list, at, settled(bracketed(v))),
{
    let text = json_text(shown(v));
    lemma_shown_worth(w, p.shown_as, p.looked_at, at, v);
    lemma_worth_just(w, p.shown_as, at, Value::Str(text));
    lemma_plain_worth_any(w, p.bracket, means::Term::Const(Value::Str("["@)), at);
    lemma_worth_just(w, p.bracket, at, Value::Str("["@));
    let given = seq![p.bracket];
    let values = seq![Value::Str("["@)];
    assert forall|t: means::Predicate| #[trigger] says(p.is_list.formal(), t) implies comes_to(
        w,
        t,
        at,
        settled(bracketed(v)),
    ) by {
        lemma_usual(
            p.is_list.formal(),
            p.shown_as.formal(),
            p.op,
            each(given),
            Truth::False.formal(),
            t,
        );
        Truth::False.lemma_reads();
        Case::Exact.lemma_reads();
        let asks = t->Test_0;
        let all = each(given)->List_0;
        assert(all[0] == given[0].formal());
        assert(tests(t, p.shown_as, p.op, given));
        lemma_tests_tell(w, t, p.shown_as, p.op, given, at, Value::Str(text), values);
        assert(asks.case == means::Choice::Set(Folds::Exact));
        lemma_begins(w, asks.op, text);
        lemma_settled(w, t, at, bracketed(v));
    }
}

/// What is made of the one value, under its name.
proof fn lemma_either(w: World, p: Parts, at: Scope, v: Value, n: int)
    requires
        are_made(p),
        constant_int(p.number) == Some(n),
        fits(n),
        at.elements.contains_key("it"@),
        at.elements["it"@] == v,
        !(v is Missing),
    ensures
        worth(w, p.either, at, of_list(v, n)),
{
    lemma_plain_worth_any(w, p.looked_at, means::Term::Element("it"@), at);
    lemma_is_list(w, p, at, v);
    lemma_number_worth(w, p.number, at, n);
    lemma_get_worth(w, p.looked_at, p.number, p.found, at, just(v), n);
    let found = mapped(just(v), |v: Value| item(v, n));
    let cases = seq![(p.is_list, p.found)];
    let may = seq![(settled(bracketed(v)), found)];
    lemma_choose_worth_any(w, p.either, cases, None, at, may, None);
    let out = just(of_list(v, n));
    assert forall|f: Fate<Value>| #[trigger] chosen(may, None)(f) implies out(f) by {
        reveal_with_fuel(chooses, 2);
        assert(may.drop_first().len() == 0);
    }
    lemma_wider_worth_any(w, p.either, at, chosen(may, None), out);
    lemma_worth_just(w, p.either, at, of_list(v, n));
}

/// What `type_of` may say of a value of `a`: `list` of a list.
spec fn type_of_a(a: Comes) -> Comes {
    |f: Fate<Value>|
        match f {
            Ok(t) => exists|v: Value| #[trigger]
                a(Ok::<Value, Stop>(v)) && (v is List ==> t == Value::Str("list"@)),
            Err(stop) => a(Err(stop)),
        }
}

/// What the `choose` of [`of_a_held_list`] gives is an element: its case fails only for a
/// value that is no list.
proof fn lemma_held_case(w: World, shape: means::Test, a: Comes, n: int, out: Fate<Value>)
    requires
        shape == usual_test(means::Op::Eq, Folds::Exact, Said::False),
        ({
            let when = tried(
                w.env,
                w.module.tokenizers,
                shape,
                type_of_a(a),
                seq![just(Value::Str("list"@))],
            );
            ||| out matches Err(stop) && when(Err(stop))
            ||| when(Ok(Said::True)) && mapped(a, |v: Value| item(v, n))(out)
            ||| (when(Ok(Said::False)) || when(Ok(Said::Unknown))) && out == Ok::<Value, Stop>(
                Value::Missing,
            )
        }),
    ensures
        picked(a, n)(out),
{
    let named = Value::Str("list"@);
    let b = seq![just(named)];
    let when = tried(w.env, w.module.tokenizers, shape, type_of_a(a), b);
    // What each outcome of the test is made of.
    assert forall|said: Fate<Said>| #[trigger] when(said) implies match said {
        Err(stop) => a(Err(stop)),
        Ok(t) => !(t is True) ==> exists|v: Value| #[trigger]
            a(Ok::<Value, Stop>(v)) && !(v is List),
    } by {
        let (f, fates) = choose|f: Fate<Value>, fates: Seq<Fate<Value>>|
            #![trigger type_of_a(a)(f), drawn(b, fates)]
            type_of_a(a)(f) && drawn(b, fates) && said == compared(
                w.env,
                w.module.tokenizers,
                shape,
                f,
                in_order(fates),
            );
        assert(b[0](fates[0]));
        lemma_single(fates);
        if let Ok(t) = f {
            let v = choose|v: Value| #[trigger]
                a(Ok::<Value, Stop>(v)) && (v is List ==> t == named);
            if v is List {
                lemma_named_is_named(w.env, w.module.tokenizers, shape);
            }
        }
    }
    if let Err(stop) = out {
        if when(Err(stop)) {
            assert(a(Err(stop)));
        }
    } else if !mapped(a, |v: Value| item(v, n))(out) {
        assert(when(Ok(Said::False)) || when(Ok(Said::Unknown)));
        let v = choose|v: Value| #[trigger] a(Ok::<Value, Stop>(v)) && !(v is List);
        assert(a(Ok::<Value, Stop>(v)));
    }
}

/// The text `list` is the text `list`, as a test of a module asks it.
proof fn lemma_named_is_named(e: Env, tokenizers: Map<Text, Text>, shape: means::Test)
    requires
        shape == usual_test(means::Op::Eq, Folds::Exact, Said::False),
    ensures
        test(e, tokenizers, shape, Value::Str("list"@), seq![Value::Str("list"@)]) is True,
{
    hide(compare);
    let v = Value::Str("list"@);
    assert(one(v) == v);
    let how = opentide_semantics::env::taken(e, shape.elements);
    assert(opentide_semantics::test::tested_as(v, how) == v);
    assert forall|i: int| 0 <= i < seq![v].len() implies !((#[trigger] seq![v][i]) is List) by {}
    lemma_compared_plain(seq![v], how);
    let each = seq![v].map_values(|x: Value| compare(e, tokenizers, shape, v, x));
    assert(compare(e, tokenizers, shape, v, v) is True) by {
        reveal(compare);
    }
    assert(each =~= seq![Said::True]);
    assert(opentide_semantics::truth::any(each) is True) by {
        assert(each[0] is True);
    }
    reveal(test);
}

/// The list of a value that is there, and the empty one of none.
pub(in crate::kql) open spec fn boxed(v: Value) -> Value {
    Value::List(present(seq![v]))
}

/// What `present` leaves of one value.
pub(in crate::kql) proof fn lemma_present_one(v: Value)
    ensures
        present(seq![v]) =~= if v is Missing {
            Seq::<Value>::empty()
        } else {
            seq![v]
        },
{
    reveal_with_fuel(Seq::filter, 2);
    assert(seq![v].drop_last() =~= Seq::<Value>::empty());
}

/// `list` of one value.
pub(in crate::kql) proof fn lemma_boxed_worth(w: World, r: Term, of: Term, at: Scope, a: Comes)
    requires
        made_call(r, means::Function::List, seq![of]),
        worth_any(w, of, at, a),
    ensures
        worth_any(w, r, at, mapped(a, |v: Value| boxed(v))),
{
    let f = means::Function::List;
    let may = seq![a];
    let more = mapped(a, |v: Value| boxed(v));
    assert forall|out: Fate<Value>| #[trigger]
        of_each(may, called_by(w.env, f, false))(out) implies more(out) by {
        let module = called_by(w.env, f, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(may, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(may[0](fates[0]));
        lemma_single(fates);
        if let Ok(v) = fates[0] {
            reveal(call);
            assert(just(boxed(v))(out));
        }
    }
    lemma_comes_through(w, r, f, seq![of], at, may, more);
}

/// The first of the list of what is made of the one value.
proof fn lemma_first_of_boxed(v: Value, n: int)
    ensures
        item(over_each(boxed(v), |x: Value| of_list(x, n)), 0) == if v is Missing {
            Value::Missing
        } else {
            of_list(v, n)
        },
{
    let f = |x: Value| of_list(x, n);
    lemma_present_one(v);
    if v is Missing {
        assert(listed(boxed(v)).map_values(f) =~= Seq::<Value>::empty());
        reveal_with_fuel(Seq::filter, 1);
        assert(present(Seq::<Value>::empty()) =~= Seq::<Value>::empty());
    } else {
        assert(listed(boxed(v)).map_values(f) =~= seq![of_list(v, n)]);
        lemma_present_one(of_list(v, n));
    }
}

/// The element of a list, looked at under a name.
proof fn lemma_of_a_list(w: World, p: Parts, r: Term, at: Scope, a: Comes, n: int)
    requires
        are_made(p),
        made_call(r, means::Function::Get, seq![p.each_one, p.zero]),
        constant_int(p.number) == Some(n),
        fits(n),
        worth_any(w, p.of, at, a),
    ensures
        worth_any(w, r, at, picked(a, n)),
{
    let b = mapped(a, |v: Value| boxed(v));
    let f = |x: Value| of_list(x, n);
    assert(worth_first(w, p.alone, at, b));
    assert forall|v: Value, i: int|
        b(Ok::<Value, Stop>(v)) && 0 <= i < listed(v).len() implies worth(
        w,
        p.either,
        at.element(0, "it"@, #[trigger] listed(v)[i]),
        f(listed(v)[i]),
    ) by {
        let g = choose|g: Fate<Value>| #[trigger]
            a(g) && match g {
                Ok(u) => just(boxed(u))(Ok::<Value, Stop>(v)),
                Err(stop) => Ok::<Value, Stop>(v) == Err::<Value, Stop>(stop),
            };
        let u = g->Ok_0;
        lemma_present_one(u);
        assert(v == boxed(u));
        lemma_either(w, p, at.element(0, "it"@, u), u, n);
    }
    lemma_mapped_worth_any(w, p.each_one, p.alone, "it"@, p.either, at, b, f);
    let c = mapped_over(b, f);
    lemma_int_worth(w, p.zero, at, 0);
    lemma_get_worth(w, p.each_one, p.zero, r, at, c, 0);
    let d = mapped(c, |v: Value| item(v, 0));
    assert forall|out: Fate<Value>| #[trigger] d(out) implies picked(a, n)(out) by {
        let x = choose|x: Fate<Value>| #[trigger]
            c(x) && match x {
                Ok(v) => just(item(v, 0))(out),
                Err(stop) => out == Err::<Value, Stop>(stop),
            };
        let y = choose|y: Fate<Value>| #[trigger]
            b(y) && match y {
                Ok(v) => x == Ok::<Value, Stop>(over_each(v, f)),
                Err(stop) => x == Err::<Value, Stop>(stop),
            };
        let z = choose|z: Fate<Value>| #[trigger]
            a(z) && match z {
                Ok(v) => just(boxed(v))(y),
                Err(stop) => y == Err::<Value, Stop>(stop),
            };
        assert(a(z));
        if let Ok(v) = z {
            lemma_first_of_boxed(v, n);
            if v is List {
                lemma_list_is_bracketed(v);
            }
        }
    }
    lemma_wider_worth_any(w, r, at, d, picked(a, n));
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{at_index, nth};
    use crate::form::{Constant, Term};
    use crate::kql::profile;
    use crate::kql::types::Type;

    fn number(n: i64) -> Term {
        Term::constant(Constant::Int(n))
    }

    fn shown(of: &Term) -> String {
        format!("{:?}", of.draft())
    }

    /// Of a value that is no list the numbers 0 and -1 would give the value itself.
    #[test]
    fn a_value_is_asked_whether_it_is_a_list_where_a_number_may_be_its_own() {
        let json = || Term::call("parse_json", vec![Term::field("s", None)]);
        for (n, asked) in [(0, true), (-1, true), (1, false), (-2, false)] {
            let made = shown(&nth(json(), number(n)));
            assert_eq!(made.contains("to_json"), asked, "{n}: {made}");
        }
        // What `split` gives is always a list, and a column does not tell.
        let parts = Term::call("split", vec![Term::field("s", None), Term::text(",")]);
        assert!(!shown(&nth(parts, number(0))).contains("to_json"));
        assert!(!shown(&nth(Term::field("d", None), number(0))).contains("to_json"));
    }

    #[test]
    fn an_index_is_a_name_or_a_number_by_its_type() {
        let profile = profile().unwrap();
        let column = |name: &str| Term::field(name, None);
        let at = |index: Term, ty: Type| shown(&at_index(profile, column("d"), (index, ty)));
        let named = at(column("i"), Type::Str);
        let numbered = at(column("i"), Type::Long);
        assert_ne!(named, numbered);
        assert_eq!(numbered, shown(&nth(column("d"), column("i"))));
        // A `bool` is the number 1 or 0, and no name.
        assert!(at(column("i"), Type::Bool).contains("slice"));
        // What may be either is asked, and is a name where it is a text.
        let either = at(column("i"), Type::Dyn);
        let (name_at, number_at) = (either.find(&named), either.find(&numbered));
        assert!(
            either.contains("type_of") && name_at.is_some() && name_at < number_at,
            "{either}"
        );
    }
}
