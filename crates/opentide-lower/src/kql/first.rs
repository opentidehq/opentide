//! The list of one that a value is already the first of (`get(list_map(list(x)), 0)`, #5243).
//!
//! What a row of the profile writes once ([`crate::fill::once`]) and the element of a list
//! ([`super::element`]) are both that, and an element of such a value takes the list as it is. A
//! list made of its first element would say the same and make a module of a query that looks into
//! JSON in JSON too large.
//!
//! Verus: pending #5243
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
use opentide_mir::{DEEPEST, Json, Kind as Is};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, each as each_fate};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, present, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{inner_of, lemma_call, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed as values_in};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::element::{boxed, item, lemma_boxed_worth, lemma_get_item_of, lemma_present_one};
#[cfg(verus_keep_ghost)]
use super::meaning::values::mapped;
#[cfg(verus_keep_ghost)]
use super::texts::reads::lemma_made_list;
#[cfg(verus_keep_ghost)]
use crate::called::{calls, lemma_called, lemma_worth_first, worth_first};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Term, copy, under};
#[cfg(verus_keep_ghost)]
use crate::made::{each, lemma_json, listed, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, comes, just, worth_any};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, lemma_each};

verus! {

// ------------------------------------------------------------------ the shape
/// Whether a draft is a call of this function on one thing.
spec fn of_a_thing(j: formal::Json, name: Text, args: formal::Json) -> bool {
    calls(j, name, args) && args is List && args->List_0.len() == 1
}

/// Whether a draft is a list of one value, or that with something made of its element, so many
/// times at most.
spec fn of_one(j: formal::Json, n: nat) -> bool
    decreases n,
{
    ||| exists|args: formal::Json| #[trigger] of_a_thing(j, "list"@, args)
    ||| n > 0 && exists|args: formal::Json| #[trigger]
        of_a_thing(j, "list_map"@, args) && of_one(args->List_0[0], (n - 1) as nat)
}

/// Whether a draft has these two members and no other, but for where the query writes it.
spec fn has_two(j: formal::Json, a: Text, b: Text) -> bool {
    j matches formal::Json::Object(of) && forall|i: int|
        0 <= i < of.len() ==> is_own(#[trigger] of[i], a, b)
}

/// Whether a member is one of these two, or says where the draft is written.
spec fn is_own(one: (Text, formal::Json), a: Text, b: Text) -> bool {
    ||| one.0 == a
    ||| one.0 == b
    ||| one.0 == "at"@ && form::is_span(one.1)
    ||| one.0 == "via"@ && form::is_via(one.1)
}

/// Whether a key is one of an expansion's.
spec fn is_step_key(k: Text) -> bool {
    k == "name"@ || k == "at"@ || k == "definition"@
}

/// Whether a draft is an expansion, with its name.
spec fn is_a_step(j: formal::Json) -> bool {
    form::exactly(j, seq!["name"@, "at"@, "definition"@]) && form::need(
        j,
        "name"@,
        |v: formal::Json| form::a_name(v),
    ) is Some
}

/// Whether a draft is the first element of another.
spec fn is_first_of(j: formal::Json, all: formal::Json) -> bool {
    &&& has_two(j, "call"@, "args"@)
    &&& exists|args: formal::Json| #[trigger]
        calls(j, "get"@, args) && args is List && args->List_0.len() == 2 && args->List_0[0] == all
            && is_zero(args->List_0[1])
}

/// Whether a draft writes 0 and nothing else.
spec fn is_zero(j: formal::Json) -> bool {
    has_two(j, "const"@, "const"@) && get(j, "const"@) == Some(formal::Json::Int(0))
}

// ------------------------------------------------------------------ what it gives
/// Whether a value is a list of one at most, whose element is there.
spec fn is_lone(v: Value) -> bool {
    v matches Value::List(of) && of.len() <= 1 && (of.len() == 1 ==> !(of[0] is Missing))
}

/// What is there of one value at most.
proof fn lemma_lone(of: Seq<Value>)
    requires
        of.len() <= 1,
    ensures
        is_lone(Value::List(present(of))),
{
    if of.len() == 1 {
        lemma_present_one(of[0]);
        assert(of =~= seq![of[0]]);
    } else {
        assert(of =~= Seq::<Value>::empty());
        reveal_with_fuel(Seq::filter, 1);
    }
}

/// The function of a call of `list` is that.
proof fn lemma_reads_list(j: formal::Json, args: formal::Json, deep: nat, f: means::Function)
    requires
        calls(j, "list"@, args),
        form::function_form(form::readers(deep), j) == Some(f),
    ensures
        f is List,
{
    crate::kql::texts::reads::each_reveal!();
    reveal(form::function_form);
}

/// And of `list_map`.
proof fn lemma_reads_map(j: formal::Json, args: formal::Json, deep: nat, f: means::Function)
    requires
        calls(j, "list_map"@, args),
        form::function_form(form::readers(deep), j) == Some(f),
    ensures
        f is ListMap,
{
    crate::kql::texts::reads::each_reveal!();
    reveal(form::function_form);
    reveal(form::list_map_form);
}

/// Such a list has one element at most, wherever it stands.
proof fn lemma_gives_lone(w: World, j: formal::Json, n: nat, x: means::Term, here: Scope)
    requires
        of_one(j, n),
        says_term(j, x),
    ensures
        term(w, x, here) matches Ok(v) ==> is_lone(v),
    decreases n,
{
    let plain = exists|args: formal::Json| #[trigger] of_a_thing(j, "list"@, args);
    let name = if plain {
        "list"@
    } else {
        "list_map"@
    };
    let args = if plain {
        choose|args: formal::Json| #[trigger] of_a_thing(j, "list"@, args)
    } else {
        choose|args: formal::Json| #[trigger]
            of_a_thing(j, "list_map"@, args) && of_one(args->List_0[0], (n - 1) as nat)
    };
    let deep = lemma_called(j, name, args, x);
    let (f, xs) = (x->Call_0, x->Call_1);
    if plain {
        lemma_reads_list(j, args, deep, f);
    } else {
        lemma_reads_map(j, args, deep, f);
    }
    lemma_call(w, f, xs, false, here);
    let part = nth_term(w, xs, here);
    lemma_each(1, part);
    if let Ok(values) = each_fate(1, part) {
        let inner = inner_of(w, f, here.part(1));
        assert(part(0) == Ok::<Value, Stop>(values[0]));
        assert(values =~= seq![values[0]]);
        if plain {
            lemma_list_of(w.env, values[0], inner);
        } else {
            assert(says_term(args->List_0[0], xs[0]));
            lemma_gives_lone(w, args->List_0[0], (n - 1) as nat, xs[0], here.part(0));
            lemma_map_of(w.env, f, values[0], inner);
        }
    }
}

/// `list` of one value.
proof fn lemma_list_of(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, means::Function::List, seq![v], false, inner) matches Ok(r) ==> is_lone(r),
{
    reveal(call);
    lemma_lone(seq![v]);
}

/// `list_map` of a list of one at most.
proof fn lemma_map_of(
    e: Env,
    f: means::Function,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f is ListMap,
        is_lone(v),
    ensures
        call(e, f, seq![v], false, inner) matches Ok(r) ==> is_lone(r),
{
    let args = seq![v];
    assert(args[0] == v);
    assert(!some_missing(args));
    let makes = |i: int| inner(i, values_in(v)[i]);
    lemma_each(values_in(v).len(), makes);
    if let Ok(made) = each_fate(values_in(v).len(), makes) {
        lemma_lone(made);
    }
    reveal(call);
    reveal(opentide_semantics::function::function);
}

// ------------------------------------------------------------------ the first of it
/// A 0 is read as it, by the readers of any depth.
proof fn lemma_reads_zero(j: formal::Json, deep: nat)
    requires
        is_zero(j),
        deep > 0,
    ensures
        (form::readers(deep).term)(j) == Some(means::Term::Const(Value::Int(0))),
{
    reveal_strlit("const");
    reveal_strlit("field");
    reveal_strlit("type");
    reveal_strlit("from");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    assert(get(j, "field"@) is None && get(j, "type"@) is None && get(j, "from"@) is None) by {
        lemma_no_other(j, "const"@, "const"@);
    }
    let keys = seq!["const"@, "type"@, "from"@];
    assert(keys[0] == "const"@);
    lemma_only_two(j, "const"@, "const"@, keys);
    assert(formal::value_of(formal::Json::Int(0)) == Value::Int(0));
    reveal(form::constant);
    reveal(form::term_form);
    reveal(form::readers);
}

/// What has two members has no other.
proof fn lemma_no_other(j: formal::Json, a: Text, b: Text)
    requires
        has_two(j, a, b),
    ensures
        forall|k: Text|
            k != a && k != b && k != "at"@ && k != "via"@ ==> #[trigger] get(j, k) is None,
        a != "at"@ && b != "at"@ ==> (get(j, "at"@) matches Some(v) ==> form::is_span(v)),
        a != "via"@ && b != "via"@ ==> (get(j, "via"@) matches Some(v) ==> form::is_via(v)),
{
    reveal_strlit("at");
    reveal_strlit("via");
    let of = j->Object_0;
    assert forall|k: Text| #[trigger] get(j, k) is Some implies exists|i: int|
        0 <= i < of.len() && (#[trigger] of[i]).0 == k && of[i].1 == get(j, k)->0 by {
        opentide_semantics::ordered::lemma_member(of, k);
    }
}

/// Nor is it anything but what a node with these keys may be.
proof fn lemma_only_two(j: formal::Json, a: Text, b: Text, keys: Seq<Text>)
    requires
        has_two(j, a, b),
        keys.contains(a),
        keys.contains(b),
        a != "at"@ && b != "at"@ && a != "via"@ && b != "via"@ && a != "written"@ && b
            != "written"@,
    ensures
        form::only(j, keys),
{
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    lemma_no_other(j, a, b);
    let all = keys + seq!["at"@, "via"@, "written"@];
    let of = j->Object_0;
    let n = keys.len() as int;
    assert(all[n] == "at"@ && all[n + 1] == "via"@);
    assert forall|i: int| 0 <= i < of.len() implies all.contains((#[trigger] of[i]).0) by {
        assert(is_own(of[i], a, b));
        let k = of[i].0;
        if k == a || k == b {
            let at = choose|at: int| 0 <= at < keys.len() && keys[at] == k;
            assert(all[at] == k);
        }
    }
    reveal(form::exactly);
    reveal(form::only);
}

/// The first of a list is read where the list is.
proof fn lemma_reads_first(j: formal::Json, all: formal::Json, x: means::Term)
    requires
        is_first_of(j, all),
        says_term(all, x),
    ensures
        says_term(
            j,
            means::Term::Call(
                means::Function::Get,
                seq![x, means::Term::Const(Value::Int(0))],
                false,
            ),
        ),
{
    let args = choose|args: formal::Json| #[trigger]
        calls(j, "get"@, args) && args is List && args->List_0.len() == 2 && args->List_0[0] == all
            && is_zero(args->List_0[1]);
    let of = args->List_0;
    reveal(says_term);
    let deep = choose|deep: nat| (#[trigger] form::readers(deep).term)(all) == Some(x);
    assert(deep > 0) by {
        reveal(form::readers);
    }
    let r = form::readers(deep);
    lemma_reads_zero(of[1], deep);
    lemma_reads_get(j, args, r);
    let xs = seq![x, means::Term::Const(Value::Int(0))];
    assert(of.map_values(|v: formal::Json| (r.term)(v)->0) =~= xs);
    assert(form::all_of(args, r.term) == Some(xs));
    let is = means::Term::Call(means::Function::Get, xs, false);
    assert(form::term_form(r, j) == Some(is)) by {
        reveal(form::term_form);
    }
    assert((form::readers(deep + 1).term)(j) == Some(is)) by {
        reveal(form::readers);
    }
}

/// `get` with no options is read as it.
proof fn lemma_reads_get(j: formal::Json, args: formal::Json, r: form::Readers)
    requires
        calls(j, "get"@, args),
        has_two(j, "call"@, "args"@),
    ensures
        form::function_form(r, j) == Some(means::Function::Get),
{
    crate::kql::texts::reads::each_reveal!();
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    lemma_no_other(j, "call"@, "args"@);
    let keys = form::call_keys(Seq::empty());
    assert(keys[0] == "call"@ && keys[1] == "args"@);
    lemma_only_two(j, "call"@, "args"@, keys);
    reveal(form::function_form);
}

/// The list that a value is the first of comes to the list of the value.
proof fn lemma_first(
    w: World,
    of: formal::Json,
    all: Term,
    n: nat,
    at: Scope,
    a: Comes,
    given: Term,
)
    requires
        given.formal() == of,
        is_first_of(of, all.formal()),
        of_one(all.formal(), n),
        worth_any(w, given, at, a),
    ensures
        worth_first(w, all, at, mapped(a, |v: Value| boxed(v))),
{
    let more = mapped(a, |v: Value| boxed(v));
    let get = means::Function::Get;
    assert forall|x: means::Term, here: Scope|
        #![trigger says_term(all.formal(), x), here.part(0)]
        says_term(all.formal(), x) && alike(here, at) implies more(term(w, x, here.part(0))) by {
        let zero = means::Term::Const(Value::Int(0));
        let xs = seq![x, zero];
        let whole = means::Term::Call(get, xs, false);
        lemma_reads_first(of, all.formal(), x);
        assert(comes(w, whole, at, a));
        reveal(comes);
        let out = term(w, whole, here);
        assert(a(out));
        lemma_call(w, get, xs, false, here);
        let part = nth_term(w, xs, here);
        let fate = term(w, x, here.part(0));
        assert(part(0) == fate);
        assert(part(1) == Ok::<Value, Stop>(Value::Int(0))) by {
            reveal(term);
        }
        reveal_with_fuel(each_fate, 3);
        lemma_gives_lone(w, all.formal(), n, x, here.part(0));
        match fate {
            Err(stop) => {
                assert(out == Err::<Value, Stop>(stop));
            },
            Ok(v) => {
                assert(each_fate(2, part)->Ok_0 =~= seq![v, Value::Int(0)]);
                lemma_get_item_of(w.env, v, 0, inner_of(w, get, here.part(2)));
                let first = item(v, 0);
                assert(out == Ok::<Value, Stop>(first));
                lemma_present_one(first);
                assert(v->List_0 =~= present(seq![first]));
                assert(just(boxed(first))(fate));
            },
        }
    }
}

} // verus!

/// The arguments of a draft that is a call of this function and says nothing of how it reads
/// them.
#[verus_spec(r =>
    ensures
        r matches Some(args) ==> calls(json(*of), name@, listed(args@)),
)]
fn arguments<'j>(of: &'j Json, name: &str) -> Option<&'j [Json]> {
    proof! { lemma_json(*of); }
    let Is::Object(_) = &of.kind else {
        return None;
    };
    match under(of, "call") {
        Some(Json {
            kind: Is::Str(called),
            ..
        }) if called.as_str() == name => {}
        _ => return None,
    }
    if under(of, "lists").is_some() || under(of, "field").is_some() || under(of, "const").is_some()
    {
        return None;
    }
    let args = under(of, "args")?;
    proof! { lemma_json(*args); }
    match &args.kind {
        Is::List(args) => Some(args.as_slice()),
        _ => None,
    }
}

/// Whether a draft has these two members and no other, but for where the query writes it.
#[verus_spec(r =>
    ensures
        r ==> has_two(json(*of), a@, b@),
)]
fn has_only(of: &Json, a: &str, b: &str) -> bool {
    let Is::Object(members) = &of.kind else {
        return false;
    };
    proof! { lemma_json(*of); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= members@.len(),
            forall|k: int| 0 <= k < i ==> is_own(((#[trigger] members@[k]).0@, json(members@[k].1)), a@, b@),
        decreases members@.len() - i,
    ))]
    while i < members.len() {
        let name = members[i].0.as_str();
        let is_own = name == a
            || name == b
            || (name == "at" && is_span(&members[i].1))
            || (name == "via" && is_steps(&members[i].1));
        if !is_own {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a draft is a place in the query.
#[verus_spec(r =>
    ensures
        r ==> form::is_span(json(*of)),
)]
fn is_span(of: &Json) -> bool {
    proof! { lemma_json(*of); }
    match &of.kind {
        Is::List(ends) if ends.len() == 2 => {
            proof! { lemma_json(ends@[0]); lemma_json(ends@[1]); }
            matches!((&ends[0].kind, &ends[1].kind), (Is::Int(a), Is::Int(b)) if *a >= 0 && *b >= 0)
        }
        _ => false,
    }
}

/// Whether a draft is the expansions around a part, each with its name.
#[verus_spec(r =>
    ensures
        r ==> form::is_via(json(*of)),
)]
fn is_steps(of: &Json) -> bool {
    let Is::List(steps) = &of.kind else {
        return false;
    };
    proof! { lemma_json(*of); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps@.len(),
            forall|k: int| 0 <= k < i ==> is_a_step(json(#[trigger] steps@[k])),
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        if !is_step(&steps[i]) {
            return false;
        }
        i += 1;
    }
    proof! {
        let all = json(*of)->List_0;
        assert forall|k: int| 0 <= k < all.len() implies is_a_step(#[trigger] all[k]) by {
            assert(all[k] == json(steps@[k]));
        }
    }
    true
}

/// Whether a draft is one of them.
#[verus_spec(r =>
    ensures
        r ==> is_a_step(json(*of)),
)]
fn is_step(of: &Json) -> bool {
    let is_named = match under(of, "name") {
        Some(Json {
            kind: Is::Str(name),
            ..
        }) => !name.as_str().is_empty(),
        _ => false,
    };
    let Is::Object(members) = &of.kind else {
        return false;
    };
    proof! { lemma_json(*of); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= members@.len(),
            forall|k: int| 0 <= k < i ==> is_step_key((#[trigger] members@[k]).0@),
        decreases members@.len() - i,
    ))]
    while i < members.len() {
        let name = members[i].0.as_str();
        if name != "name" && name != "at" && name != "definition" {
            return false;
        }
        i += 1;
    }
    proof! {
        let keys = seq!["name"@, "at"@, "definition"@];
        assert(keys[0] == "name"@ && keys[1] == "at"@ && keys[2] == "definition"@);
        reveal(form::exactly);
    }
    is_named
}

/// Whether a draft is a list of one value, or that with something made of its element.
#[verus_spec(r =>
    ensures
        r ==> of_one(json(*of), left as nat),
    decreases left,
)]
fn is_of_one(of: &Json, left: usize) -> bool {
    #[expect(
        clippy::collapsible_if,
        reason = "Verus has no `let` in a longer condition"
    )]
    if let Some(args) = arguments(of, "list") {
        if args.len() == 1 {
            proof! { assert(of_a_thing(json(*of), "list"@, listed(args@))); }
            return true;
        }
    }
    if left == 0 {
        return false;
    }
    match arguments(of, "list_map") {
        Some(args) if args.len() == 1 => {
            proof! {
                assert(of_a_thing(json(*of), "list_map"@, listed(args@)));
                assert(listed(args@)->List_0[0] == json(args@[0]));
            }
            is_of_one(&args[0], left - 1)
        }
        _ => false,
    }
}

/// The list of one that a value is the first of.
#[verus_spec(r =>
    ensures
        r matches Some(all) ==> is_first_of(json(*of), json(*all)) && of_one(json(*all), DEEPEST as nat),
)]
fn list_it_is_first_of(of: &Json) -> Option<&Json> {
    let [all, number] = arguments(of, "get")? else {
        return None;
    };
    let is_zero = match under(number, "const") {
        Some(Json {
            kind: Is::Int(0), ..
        }) => has_only(number, "const", "const"),
        _ => false,
    };
    if is_zero && has_only(of, "call", "args") && is_of_one(all, DEEPEST) {
        Some(all)
    } else {
        None
    }
}

/// The list of one value, which is taken as it is where the value is the first of it.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Comes| #[trigger] worth_any(w, of, at, a)
            ==> worth_first(w, r, at, mapped(a, |v: Value| boxed(v))),
)]
pub(super) fn in_a_list(of: Term) -> Term {
    match list_it_is_first_of(of.draft()) {
        Some(all) => {
            let r = Term::from_json(copy(all));
            proof! {
                assert forall|w: World, at: Scope, a: Comes| #[trigger] worth_any(w, of, at, a)
                    implies worth_first(w, r, at, mapped(a, |v: Value| boxed(v))) by {
                    lemma_first(w, of.formal(), r, DEEPEST as nat, at, a, of);
                }
            }
            r
        }
        None => {
            let args = vec![of];
            proof_decl! { let ghost given = args@; }
            let r = Term::call("list", args);
            proof! {
                assert(given =~= seq![of]);
                lemma_made_list(r, given);
                assert forall|w: World, at: Scope, a: Comes| #[trigger] worth_any(w, of, at, a)
                    implies worth_first(w, r, at, mapped(a, |v: Value| boxed(v))) by {
                    lemma_boxed_worth(w, r, of, at, a);
                    lemma_worth_first(w, r, at, mapped(a, |v: Value| boxed(v)));
                }
            }
            r
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{DEEPEST, in_a_list};
    use crate::form::{Constant, Term};

    /// What stands for the list of a value.
    fn listed(of: Term) -> String {
        format!("{:?}", in_a_list(of).draft())
    }

    /// The first of a list.
    fn first(all: Term) -> Term {
        Term::call("get", vec![all, Term::constant(Constant::Int(0))])
    }

    #[test]
    fn the_first_of_a_list_of_one_stands_for_it_as_that_list() {
        let one = || Term::call("list", vec![Term::field("s", None)]);
        assert_eq!(listed(first(one())), format!("{:?}", one().draft()));
    }

    #[test]
    fn any_other_value_is_put_in_a_list() {
        let field = |name: &str| Term::field(name, None);
        let two = || Term::call("list", vec![field("s"), field("t")]);
        let second = Term::call(
            "get",
            vec![
                Term::call("list", vec![field("s")]),
                Term::constant(Constant::Int(1)),
            ],
        );
        for (of, why) in [
            (field("s"), "a column"),
            (
                first(field("s")),
                "the first of a column, which may hold two",
            ),
            (first(two()), "the first of two"),
            (second, "the second of one"),
        ] {
            let within = format!("{:?}", of.draft());
            let all = listed(of);
            assert!(
                all.contains("list") && all.contains(&within),
                "{why}: {all}"
            );
            assert_ne!(all, within, "{why}");
        }
    }

    #[test]
    fn a_list_is_looked_for_as_deep_as_a_module_goes() {
        let deep = |levels: usize| {
            let one = Term::call("list", vec![Term::field("s", None)]);
            (0..levels).fold(one, |of, _| Term::call("list", vec![first(of)]))
        };
        let shallow = format!("{:?}", deep(2).draft());
        assert_eq!(listed(first(deep(2))), shallow);
        assert!(!listed(first(deep(DEEPEST + 1))).is_empty());
    }
}
