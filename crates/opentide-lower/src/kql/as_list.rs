//! A value that a function reads as a list (`array_length`, `set_union`, #6021).
//!
//! The MIR reads a value that is no list as a list of one, and KQL does not. Where a term keeps
//! its lists ([`keeps_its_lists`]) it can be told apart: what is no list is an empty one,
//! nothing, or an empty bag. A column read by `field` has a list of one as its element, and of
//! it nothing can be told, so it stays as it is. The walk reads a column by `held` where a list
//! is asked of it.
//!
//! What is proved is that the term comes to what the meaning says of such an argument
//! ([`as_listed`]).
//!
//! Verus: pending #5243
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{self as formal, entries, value_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case as Folds;
use vstd::prelude::*;

use opentide_mir::{Json, Kind as Is};

use super::convert::calls;
#[cfg(verus_keep_ghost)]
use super::element::{boxed, lemma_get_worth, lemma_present_one};
use super::first::in_a_list;
#[cfg(verus_keep_ghost)]
use super::meaning::calls::{as_listed, list_or};
#[cfg(verus_keep_ghost)]
use super::meaning::loose;
#[cfg(verus_keep_ghost)]
use super::meaning::values::mapped;
#[cfg(verus_keep_ghost)]
use super::own::constant_in;
#[cfg(verus_keep_ghost)]
use super::rows::{lemma_call_is_no_constant, no_constant};
#[cfg(verus_keep_ghost)]
use super::texts::reads::{lemma_int_worth, lemma_made_get};
use super::types::Type;
use crate::called;
#[cfg(verus_keep_ghost)]
use crate::called::{
    is_mapped, lemma_called, lemma_calls, lemma_mapped_worth_any, made_call, mapped_over,
    over_each, worth_first,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Predicate, Term, list, object, under};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, cases_say, compares, constant_says, each, lemma_usual,
    listed as listed_json, plainly, says, says_term, with_members,
};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{comes_to, lemma_settled, may_be, settled};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::{
    lemma_choose_worth_any, lemma_plain_worth_any, lemma_wider_worth_any, lemma_worth_just,
};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, chooses, chosen, just, worth_any};
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_present_tells, lemma_tests_tell, lemma_type_gives, one_meets, plain, tests, there,
    type_said, worth,
};
use crate::words::Truth;

/// The name of the value that is looked at once.
#[verus_verify]
const ONE: &str = "it";

verus! {

// ------------------------------------------------------------------ what is no list
/// What a function reads of a value that is no list: nothing, an empty list, or a value that
/// is none and that its row tells from one, an empty bag.
#[derive(Clone, Copy)]
pub(in crate::kql) enum Unlisted {
    Nothing,
    Empty,
    Bag,
}

// ------------------------------------------------------------------ what the terms are
/// A call of `type_of`.
pub(in crate::kql) proof fn lemma_made_type_of(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("type_of"@, each(args)),
    ensures
        made_call(r, means::Function::TypeOf, args),
{
    reveal_strlit("type_of");
    reveal_strlit("list_map");
    reveal_strlit("list_filter");
    lemma_calls("type_of"@, each(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::TypeOf
        && crate::made::terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "type_of"@, each(args), x);
        reveal(form::function_form);
    }
}

/// The terms of which [`told_apart`] makes its own.
#[cfg(verus_keep_ghost)]
ghost struct Parts {
    kind: Unlisted,
    of: Term,
    looked_at: Term,
    value: Term,
    typed: Term,
    list_text: Term,
    op: Op,
    is_list: Predicate,
    is_there: Predicate,
    nothing: Term,
    cases: Seq<(Predicate, Term)>,
    either: Term,
    alone: Term,
    each_one: Term,
}

/// The value that stands for one that is no list, where one does.
spec fn no_list(kind: Unlisted) -> Value {
    if kind is Bag {
        Value::Map(Seq::empty())
    } else {
        Value::List(Seq::empty())
    }
}

/// How the terms of [`told_apart`] are made of each other.
spec fn are_made(p: Parts) -> bool {
    &&& forall|x: means::Term| #[trigger]
        says_term(p.looked_at.formal(), x) ==> x == means::Term::Element("it"@)
    &&& forall|x: means::Term| #[trigger]
        says_term(p.value.formal(), x) ==> x == means::Term::Element("it"@)
    &&& forall|x: means::Term| #[trigger]
        says_term(p.list_text.formal(), x) ==> x == means::Term::Const(Value::Str("list"@))
    &&& forall|x: means::Term| #[trigger]
        says_term(p.nothing.formal(), x) ==> x == means::Term::Const(no_list(p.kind))
    &&& made_call(p.typed, means::Function::TypeOf, seq![p.looked_at])
    &&& p.op matches Op::Eq(None)
    &&& compares(
        p.is_list.formal(),
        p.typed.formal(),
        p.op,
        each(seq![p.list_text]),
        Truth::False.formal(),
    )
    &&& forall|x: means::Predicate| #[trigger]
        says(p.is_there.formal(), x) ==> (x matches means::Predicate::Present(y, e) && says_term(
            p.looked_at.formal(),
            y,
        ) && e == means::Choice::Set(false))
    &&& p.cases == if !(p.kind is Nothing) {
        seq![(p.is_list, p.value), (p.is_there, p.nothing)]
    } else {
        seq![(p.is_list, p.value)]
    }
    &&& forall|x: means::Term| #[trigger]
        says_term(p.either.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
            p.cases,
            ps,
        ) && other is None)
    &&& forall|w: World, at: Scope, a: Comes| #[trigger]
        worth_any(w, p.of, at, a) ==> worth_first(w, p.alone, at, mapped(a, |v: Value| boxed(v)))
    &&& is_mapped(p.each_one, p.alone, "it"@, p.either)
}

/// Whether the type of a value is `list`, as the test of a module asks it.
proof fn lemma_is_list(w: World, p: Parts, at: Scope, v: Value)
    requires
        are_made(p),
        worth(w, p.looked_at, at, v),
        !(v is Missing),
    ensures
        may_be(w, p.is_list, at, settled(v is List)),
{
    let kind = type_said(v);
    assert forall|x: means::Term| #[trigger]
        says_term(p.typed.formal(), x) implies crate::told::gives(w, x, at, kind) by {
        let xs = x->Call_1;
        let written = each(seq![p.looked_at])->List_0;
        assert(written[0] == p.looked_at.formal());
        assert(says_term(written[0], xs[0]));
        lemma_type_gives(w, xs, at, v);
    }
    assert(worth(w, p.typed, at, kind));
    lemma_plain_worth_any(w, p.list_text, means::Term::Const(Value::Str("list"@)), at);
    lemma_worth_just(w, p.list_text, at, Value::Str("list"@));
    let given = seq![p.list_text];
    let values = seq![Value::Str("list"@)];
    reveal_strlit("list");
    reveal_strlit("map");
    reveal_strlit("string");
    reveal_strlit("bool");
    reveal_strlit("int");
    reveal_strlit("real");
    reveal_strlit("time");
    reveal_strlit("duration");
    reveal_strlit("ip");
    assert forall|t: means::Predicate| #[trigger] says(p.is_list.formal(), t) implies comes_to(
        w,
        t,
        at,
        settled(v is List),
    ) by {
        lemma_usual(
            p.is_list.formal(),
            p.typed.formal(),
            p.op,
            each(given),
            Truth::False.formal(),
            t,
        );
        Truth::False.lemma_reads();
        let asks = t->Test_0;
        let all = each(given)->List_0;
        assert(all[0] == given[0].formal());
        assert(tests(t, p.typed, p.op, given));
        lemma_tests_tell(w, t, p.typed, p.op, given, at, kind, values);
        assert(asks.case == means::Choice::Set(Folds::Exact));
        lemma_named_list(w, asks.op, v);
        lemma_settled(w, t, at, v is List);
    }
}

/// `type_of` of a value is `list` for a list alone.
proof fn lemma_named_list(w: World, op: means::Op, v: Value)
    requires
        op is Eq,
        !(v is Missing),
    ensures
        one_meets(
            w.env,
            w.module.tokenizers,
            op,
            Folds::Exact,
            type_said(v),
            seq![Value::Str("list"@)],
        ) == (v is List),
{
    reveal_strlit("list");
    reveal_strlit("map");
    reveal_strlit("string");
    reveal_strlit("bool");
    reveal_strlit("int");
    reveal_strlit("real");
    reveal_strlit("time");
    reveal_strlit("duration");
    reveal_strlit("ip");
    let (a, b) = (type_said(v), Value::Str("list"@));
    let asks = plain(op, Folds::Exact);
    reveal(compare);
    assert(one(a) == a && one(b) == b);
    assert(listed(one(a))[0] == a);
    assert(seq![b][0] == b);
    assert((compare(w.env, w.module.tokenizers, asks, a, b) is True) == (v is List));
}

/// What is made of the one value, under its name: the value where it is a list, and of any
/// other the empty list or nothing.
proof fn lemma_either(w: World, p: Parts, at: Scope, v: Value)
    requires
        are_made(p),
        at.elements.contains_key("it"@),
        at.elements["it"@] == v,
        !(v is Missing),
    ensures
        worth(w, p.either, at, list_or(p.kind, v)),
{
    lemma_plain_worth_any(w, p.looked_at, means::Term::Element("it"@), at);
    lemma_worth_just(w, p.looked_at, at, v);
    lemma_plain_worth_any(w, p.value, means::Term::Element("it"@), at);
    lemma_is_list(w, p, at, v);
    assert forall|x: means::Predicate| #[trigger] says(p.is_there.formal(), x) implies comes_to(
        w,
        x,
        at,
        settled(there(v)),
    ) by {
        lemma_present_tells(w, x->Present_0, at, v);
        lemma_settled(w, x, at, there(v));
    }
    let first = (settled(v is List), just(v));
    let may = if !(p.kind is Nothing) {
        seq![first, (settled(there(v)), just(no_list(p.kind)))]
    } else {
        seq![first]
    };
    lemma_plain_worth_any(w, p.nothing, means::Term::Const(no_list(p.kind)), at);
    lemma_choose_worth_any(w, p.either, p.cases, None, at, may, None);
    let out = just(list_or(p.kind, v));
    assert forall|f: Fate<Value>| #[trigger] chosen(may, None)(f) implies out(f) by {
        reveal_with_fuel(chooses, 3);
        assert(may.drop_first().len() == if !(p.kind is Nothing) {
            1int
        } else {
            0
        });
        if !(p.kind is Nothing) {
            assert(may.drop_first().drop_first().len() == 0);
        }
    }
    lemma_wider_worth_any(w, p.either, at, chosen(may, None), out);
    lemma_worth_just(w, p.either, at, list_or(p.kind, v));
}

/// The first of the list of what is made of the one value.
proof fn lemma_first_of_boxed(kind: Unlisted, v: Value)
    ensures
        super::element::item(over_each(boxed(v), |x: Value| list_or(kind, x)), 0) == list_or(
            kind,
            v,
        ),
{
    let make = |x: Value| list_or(kind, x);
    lemma_present_one(v);
    if v is Missing {
        assert(listed(boxed(v)).map_values(make) =~= Seq::<Value>::empty());
        assert(present(Seq::<Value>::empty()) =~= Seq::<Value>::empty());
    } else {
        assert(listed(boxed(v)).map_values(make) =~= seq![list_or(kind, v)]);
        lemma_present_one(list_or(kind, v));
    }
}

/// What the whole of them comes to.
proof fn lemma_told_apart(w: World, p: Parts, zero: Term, r: Term, at: Scope, a: Comes)
    requires
        are_made(p),
        made_call(r, means::Function::Get, seq![p.each_one, zero]),
        worth_any(w, zero, at, just(Value::Int(0))),
        worth_any(w, p.of, at, a),
    ensures
        worth_any(w, r, at, mapped(a, |v: Value| list_or(p.kind, v))),
{
    let boxes = mapped(a, |v: Value| boxed(v));
    let make = |x: Value| list_or(p.kind, x);
    assert forall|v: Value, i: int|
        boxes(Ok::<Value, Stop>(v)) && 0 <= i < listed(v).len() implies worth(
        w,
        p.either,
        at.element(0, "it"@, #[trigger] listed(v)[i]),
        make(listed(v)[i]),
    ) by {
        let g = choose|g: Fate<Value>| #[trigger]
            a(g) && match g {
                Ok(u) => just(boxed(u))(Ok::<Value, Stop>(v)),
                Err(stop) => Ok::<Value, Stop>(v) == Err::<Value, Stop>(stop),
            };
        let u = g->Ok_0;
        assert(v == boxed(u));
        lemma_present_one(u);
        assert(listed(v)[i] == u && !(u is Missing));
        let there = at.element(0, "it"@, listed(v)[i]);
        lemma_either(w, p, there, u);
    }
    lemma_mapped_worth_any(w, p.each_one, p.alone, "it"@, p.either, at, boxes, make);
    let over = mapped_over(boxes, make);
    lemma_get_worth(w, p.each_one, zero, r, at, over, 0);
    let found = mapped(over, |v: Value| super::element::item(v, 0));
    let more = mapped(a, |v: Value| list_or(p.kind, v));
    assert forall|out: Fate<Value>| #[trigger] found(out) implies more(out) by {
        let g = choose|g: Fate<Value>| #[trigger]
            over(g) && match g {
                Ok(v) => just(super::element::item(v, 0))(out),
                Err(stop) => out == Err::<Value, Stop>(stop),
            };
        let h = choose|h: Fate<Value>| #[trigger]
            boxes(h) && match h {
                Ok(v) => g == Ok::<Value, Stop>(over_each(v, make)),
                Err(stop) => g == Err::<Value, Stop>(stop),
            };
        let k = choose|k: Fate<Value>| #[trigger]
            a(k) && match k {
                Ok(v) => just(boxed(v))(h),
                Err(stop) => h == Err::<Value, Stop>(stop),
            };
        assert(a(k));
        if let Ok(v) = k {
            lemma_first_of_boxed(p.kind, v);
            assert(just(list_or(p.kind, v))(out));
        }
    }
    lemma_wider_worth_any(w, r, at, found, more);
}

/// A constant that is written as a list or as null is read as one.
proof fn lemma_written_list(of: Term)
    requires
        get(of.formal(), "const"@) matches Some(j) && (j is List || j is Null),
    ensures
        constant_in(of) matches Some(v) ==> v is List || v is Missing,
{
    let j = of.formal();
    reveal(form::constant);
    if get(j, "type"@) is None {
        let v = get(j, "const"@)->0;
        assert(form::constant(j) == Some(value_of(v)));
    }
}

/// One that is written otherwise is no list.
proof fn lemma_written_other(of: Term)
    requires
        get(of.formal(), "const"@) matches Some(j) && !(j is List || j is Null),
    ensures
        constant_in(of) matches Some(v) ==> !(v is List),
{
    reveal(form::constant);
}

} // verus!

/// The value where it is a list, nothing where it is missing, and where it is anything else
/// what `kind` says of it. The value is read once, under a name: what is read twice may differ.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        no_constant(r.formal()),
        forall|w: World, at: Scope, a: Comes|
            #![trigger worth_any(w, of, at, a)]
            worth_any(w, of, at, a) ==> worth_any(w, r, at, mapped(a, |v: Value| list_or(kind, v))),
)]
fn told_apart(of: Term, kind: Unlisted) -> Term {
    let looked_at = Term::element(ONE);
    let typed_args = vec![looked_at.again()];
    proof_decl! { let ghost given_typed = typed_args@; }
    let typed = Term::call("type_of", typed_args);
    let list_text = vec![Term::text("list")];
    proof_decl! { let ghost given_text = list_text@; }
    let same = Op::Eq(None);
    proof_decl! { let ghost op = same; }
    let is_list = Predicate::test(typed, same, list_text, Truth::False);
    let is_there = Predicate::present(looked_at.again());
    let none: Vec<crate::form::Json> = Vec::new();
    let members = Vec::<(&str, crate::form::Json)>::new();
    proof_decl! { let ghost given_members = members@; }
    let nothing = match kind {
        Unlisted::Bag => Term::constant(Constant::Json(object(members))),
        _ => Term::constant(Constant::Json(list(none))),
    };
    let value = looked_at.again();
    proof_decl! { let ghost given_value = value; }
    let mut cases = vec![(is_list, value)];
    if !matches!(kind, Unlisted::Nothing) {
        cases.push((is_there, nothing));
    }
    proof_decl! { let ghost given_cases = cases@; }
    let either = Term::choose(cases, None);
    let alone = in_a_list(of);
    let each_one = called::mapped(alone, ONE, either);
    let zero = Term::constant(Constant::Int(0));
    let first_args = vec![each_one, zero];
    proof_decl! { let ghost given_first = first_args@; }
    let r = Term::call("get", first_args);
    proof! {
        assert(given_typed =~= seq![given_typed[0]]);
        assert(given_text =~= seq![given_text[0]]);
        assert(given_first =~= seq![each_one, zero]);
        assert(each(given_typed)->List_0 =~= each(seq![looked_at])->List_0);
        lemma_made_type_of(typed, seq![looked_at]);
        lemma_made_get(r, given_first);
        lemma_call_is_no_constant(r, "get"@, each(given_first));
        let parts = Parts {
            kind, of, looked_at, value: given_value, typed, list_text: given_text[0], op, is_list, is_there, nothing,
            cases: given_cases, either, alone, each_one,
        };
        assert(given_cases =~= if !(kind is Nothing) {
            seq![(is_list, given_value), (is_there, nothing)]
        } else {
            seq![(is_list, given_value)]
        });
        assert forall|x: means::Term| #[trigger] says_term(nothing.formal(), x) implies x
            == means::Term::Const(no_list(kind)) by {
            assert(value_of(listed_json(none@))->List_0 =~= Seq::<Value>::empty());
            assert(given_members =~= Seq::empty());
            let written = with_members(Seq::empty())->Object_0;
            assert(written.len() == 0);
            assert(entries(written).len() == 0);
            assert(value_of(with_members(Seq::empty()))->Map_0 =~= Seq::empty());
        }
        assert(are_made(parts));
        assert forall|w: World, at: Scope, a: Comes|
            #![trigger worth_any(w, of, at, a)]
            worth_any(w, of, at, a) implies worth_any(w, r, at, mapped(a, |v: Value| list_or(kind, v))) by {
            lemma_int_worth(w, zero, at, 0);
            lemma_told_apart(w, parts, zero, r, at, a);
        }
    }
    r
}

/// Whether what a term gives that is a list in KQL is a list here too, so that it may be asked
/// whether it is one. A column read by `field` has a list of one as its element; `held`, a
/// constant, a box and what cuts a text have what they have. What passes values on keeps its
/// lists where each value that it passes on does, and so does what is parsed from the text of
/// values: the text of one that has lost a list has lost it too.
// unproved(pending #5243): the meaning allows a value that is no list, and a list of one, to be
// read either way, so the cases hold this choice and no proof does
#[verus_verify(external_body)]
pub(super) fn keeps_its_lists(of: &Json) -> bool {
    if ["held", "const", "box", "element"]
        .iter()
        .any(|key| under(of, key).is_some())
    {
        return true;
    }
    if let Some(cases) = under(of, "choose") {
        let Is::List(cases) = &cases.kind else {
            return false;
        };
        let each = cases.iter().all(|case| match &case.kind {
            Is::List(case) => case.last().is_some_and(keeps_its_lists),
            _ => false,
        });
        return each && under(of, "else").is_none_or(keeps_its_lists);
    }
    let Some(args) = under(of, "args") else {
        return false;
    };
    let Is::List(args) = &args.kind else {
        return false;
    };
    let first = args.first();
    let all = || args.iter().all(keeps_its_lists);
    if calls(of, "split") || calls(of, "capture") {
        true
    } else if calls(of, "parse_json") {
        first.is_none_or(writes_its_lists)
    } else if calls(of, "get") {
        // `member` reads a bag through `least`.
        first.is_some_and(|bag| {
            let bag = match under(bag, "args") {
                Some(Json {
                    kind: Is::List(one),
                    ..
                }) if calls(bag, "least") => one.first().unwrap_or(bag),
                _ => bag,
            };
            keeps_its_lists(bag)
        })
    } else if calls(of, "slice") || calls(of, "least") || calls(of, "list_map") {
        let made = under(of, "do").is_none_or(keeps_its_lists);
        first.is_some_and(keeps_its_lists) && made
    } else if calls(of, "coalesce") {
        // A text read as JSON, and itself where it is none: that is no list.
        first.is_some_and(|read| calls(read, "parse_json")) || all()
    } else if calls(of, "list")
        || calls(of, "list_zip")
        || calls(of, "list_concat")
        || calls(of, "list_distinct")
    {
        all()
    } else {
        false
    }
}

/// Whether the text that a term gives writes each list of what it was made of: a `to_json` of
/// a value that keeps its lists, or texts put together of such.
// unproved(pending #5243): the meaning allows a value that is no list, and a list of one, to be
// read either way, so the cases hold this choice and no proof does
#[verus_verify(external_body)]
fn writes_its_lists(of: &Json) -> bool {
    if under(of, "field").is_some() {
        // A column that holds a text is read as it is.
        return true;
    }
    if let Some(cases) = under(of, "choose") {
        let Is::List(cases) = &cases.kind else {
            return true;
        };
        let each = cases.iter().all(|case| match &case.kind {
            Is::List(case) => case.last().is_some_and(writes_its_lists),
            _ => true,
        });
        return each && under(of, "else").is_none_or(writes_its_lists);
    }
    let Some(Json {
        kind: Is::List(args),
        ..
    }) = under(of, "args")
    else {
        return true;
    };
    if calls(of, "to_json") {
        args.first().is_none_or(keeps_its_lists)
    } else {
        args.iter().all(writes_its_lists) && under(of, "do").is_none_or(writes_its_lists)
    }
}

/// Whether a term is a list whatever the data: what `split`, `slice` or `list` give.
#[verus_verify]
fn is_made_a_list(of: &Term) -> bool {
    calls(of.draft(), "split") || calls(of.draft(), "slice") || calls(of.draft(), "list")
}

/// An argument that KQL reads as a list (#6021): of a value that is no list, what `kind` says.
/// A value of no loose type, one that may have lost a list of one ([`keeps_its_lists`]), and
/// what is a list whatever the data stay as they are.
#[verus_spec(r =>
    ensures
        r == of || no_constant(r.formal()),
        plainly(of.formal()) ==> plainly(r.formal()),
        forall|w: World, at: Scope, a: Comes|
            #![trigger worth_any(w, of, at, a)]
            worth_any(w, of, at, a) ==> worth_any(
                w,
                r,
                at,
                as_listed(kind, a, ty, constant_in(of)),
            ),
)]
pub(super) fn as_list(of: Term, ty: Type, kind: Unlisted) -> Term {
    if !ty.is_loose() {
        proof! {
            assert forall|w: World, at: Scope, a: Comes|
                #![trigger worth_any(w, of, at, a)]
                worth_any(w, of, at, a) implies worth_any(w, of, at, as_listed(kind, a, ty, constant_in(of))) by {
                lemma_wider_worth_any(w, of, at, a, as_listed(kind, a, ty, constant_in(of)));
            }
        }
        return of;
    }
    // A constant tells what it is.
    let stays = match of.as_constant() {
        Some((value, _)) => {
            let is_a_list = matches!(value.kind, Is::List(_) | Is::Null);
            proof! {
                if is_a_list {
                    lemma_written_list(of);
                } else {
                    lemma_written_other(of);
                }
            }
            is_a_list
        }
        None => !keeps_its_lists(of.draft()) || is_made_a_list(&of),
    };
    if stays {
        proof! {
            assert forall|w: World, at: Scope, a: Comes|
                #![trigger worth_any(w, of, at, a)]
                worth_any(w, of, at, a) implies worth_any(w, of, at, as_listed(kind, a, ty, constant_in(of))) by {
                lemma_wider_worth_any(w, of, at, a, as_listed(kind, a, ty, constant_in(of)));
            }
        }
        of
    } else {
        proof_decl! { let ghost whole = of; }
        let r = told_apart(of, kind);
        proof! {
            assert forall|w: World, at: Scope, a: Comes|
                #![trigger worth_any(w, whole, at, a)]
                worth_any(w, whole, at, a) implies worth_any(w, r, at, as_listed(kind, a, ty, constant_in(whole))) by {
                let more = mapped(a, |v: Value| list_or(kind, v));
                lemma_wider_worth_any(w, r, at, more, as_listed(kind, a, ty, constant_in(whole)));
            }
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use super::{Unlisted, as_list};
    use crate::form::{Constant, Term, list, object};
    use crate::kql::types::Type;

    fn made(of: Term) -> String {
        format!("{:?}", as_list(of, Type::Dyn, Unlisted::Empty).draft())
    }

    fn call(name: &str, of: Term) -> Term {
        Term::call(name, vec![of])
    }

    fn column() -> Term {
        Term::field("s", None)
    }

    #[test]
    fn what_a_term_made_is_asked_whether_it_is_a_list() {
        let parsed = || call("parse_json", column());
        let held = || Term::held("s", None);
        let member = || Term::call("get", vec![held(), Term::text("a")]);
        let bag = || {
            let member = crate::form::text("b");
            Term::constant(Constant::Json(object(vec![("a", member)])))
        };
        for of in [parsed(), member(), bag()] {
            let within = format!("{:?}", of.draft());
            let all = made(of);
            assert!(all.contains("type_of") && all.contains(&within), "{all}");
        }
        // A member of a column that is read as a value may have lost a list of one, and so
        // may what is parsed from its text.
        let lost = || Term::call("get", vec![column(), Term::text("a")]);
        let written = call("parse_json", call("to_json", column()));
        for of in [lost(), written] {
            let within = format!("{:?}", of.draft());
            assert_eq!(made(of), within);
        }
        // Of no loose type it is no list that KQL has.
        let typed = || call("parse_json", column());
        assert_eq!(
            format!("{:?}", as_list(typed(), Type::Str, Unlisted::Empty).draft()),
            format!("{:?}", typed().draft())
        );
    }

    #[test]
    fn a_column_and_what_is_a_list_anyway_stay_as_they_are() {
        let constant = || Term::constant(Constant::Json(list(Vec::new())));
        let parts = || Term::call("split", vec![column(), Term::text(",")]);
        for of in [column, parts, constant] {
            assert_eq!(made(of()), format!("{:?}", of().draft()));
        }
    }
}
