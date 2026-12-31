//! An argument that a function writes several times, written once where it is
//! large: a list of one element is mapped to the result, and the element is a
//! list of the argument, so that one without a value has a result too. A query
//! with such calls inside each other would else double with each.
//!
//! What is proved: [`bound`] over what [`held`] gives has the value that the
//! result has over the arguments themselves, also for one without a value.
//! [`held_as`] says what `held` gives and [`lemma_held`] what that is worth;
//! `bound`'s own contract takes a result that is right wherever each element
//! holds a list that begins with what is held.

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::exactly;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, get as item, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{inner_of, lemma_call as lemma_call_term, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::decimal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use opentide_mir::{Json, Kind as Is};

#[cfg(verus_keep_ghost)]
use super::once_proof::lemma_mapped_one;
#[cfg(verus_keep_ghost)]
use super::texts_proof::{lemma_call_as_read, lemma_function_get};
use super::value::Val;
#[cfg(verus_keep_ghost)]
use crate::called::lemma_calls;
use crate::fill::is_small;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Term, copy, put, under};
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, each as each_formal, lemma_call, lemma_json, lemma_read_term, lemma_there,
    lemma_under, plainly, put_in, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_each, lemma_plain_gives, worth};
#[cfg(verus_keep_ghost)]
use opentide_mir::json;

/// An argument of more parts than this is held. One that is written out costs no
/// level of nesting, and holding it costs several of the few that a module may
/// nest, so that usual nesting is written out. As a held argument is one element
/// however large it is, what calls inside each other give stays in proportion to
/// their number.
#[verus_verify]
const MOST_WRITTEN_AGAIN: usize = 500;

/// The large arguments of a call, each with the name of the element that holds it.
pub(super) type Held = Vec<(String, Term)>;

/// The names of keys and functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The name of the element that holds the argument at a place.
pub open spec fn once_name(place: int) -> Text {
    "once"@ + decimal(place as nat)
}

/// The list of one value, or of none.
pub open spec fn listed_one(v: Value) -> Value {
    Value::List(present(seq![v]))
}

/// Whether a value is a list whose first value is `v`: where there is none, an
/// empty list or one that begins with a `null`.
pub open spec fn heads(of: Value, v: Value) -> bool {
    of is List && item(of, Value::Int(0)) == v
}

/// Whether a term, as JSON writes it, has such a list wherever it stands as an
/// argument of a call: at the first part of any place.
pub open spec fn stays_heads(w: World, of: formal::Json, at: Scope, v: Value) -> bool {
    forall|here: Scope, x: means::Term|
        #![trigger says_term(of, x), elsewhere(here, at)]
        elsewhere(here, at) && says_term(of, x) ==> (term(w, x, here.part(0)) matches Ok(u)
            && heads(u, v))
}

/// What is mapped over for a held argument, as JSON writes it: a list of the one
/// list that the element then holds.
pub open spec fn mapped_json(holds: formal::Json) -> formal::Json {
    call_json("list"@, formal::Json::List(seq![holds]))
}

/// What a term reads that is the first of the element of a name.
pub open spec fn got(r: Term, name: Text) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && f
            == means::Function::Get && xs == seq![
            means::Term::Element(name),
            means::Term::Const(Value::Int(0)),
        ])
}

/// Whether a scope has what is held: under each name a list that begins with its
/// value.
pub open spec fn holding(here: Scope, held: Seq<(String, Term)>, values: Seq<Value>) -> bool {
    forall|k: int|
        0 <= k < held.len() ==> here.elements.contains_key((#[trigger] held[k]).0@) && heads(
            here.elements[held[k].0@],
            values[k],
        )
}

/// No name holds two arguments.
pub open spec fn distinct(held: Seq<(String, Term)>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < held.len() ==> (#[trigger] held[i]).0@ != (#[trigger] held[j]).0@
}

/// What [`held`] gives: the arguments, each as it was or as what the element
/// that holds it has, with the type and the rest of the argument, and those
/// that are held.
pub open spec fn held_as(of: Seq<Val>, r: Seq<Val>, held: Seq<(String, Term)>) -> bool {
    &&& r.len() == of.len()
    &&& distinct(held)
    &&& forall|i: int|
        0 <= i < of.len() ==> {
            &&& (#[trigger] r[i]).ty == of[i].ty && r[i].one == of[i].one
            &&& plainly(of[i].term.formal()) ==> plainly(r[i].term.formal())
            &&& r[i].term.formal() == of[i].term.formal() || got(r[i].term, once_name(i)) && exists|
                k: int,
            |
                0 <= k < held.len() && (#[trigger] held[k]).0@ == once_name(i)
        }
    &&& forall|k: int|
        0 <= k < held.len() ==> exists|i: int|
            0 <= i < of.len() && (#[trigger] held[k]).0@ == once_name(i) && held[k].1.formal() == (
            #[trigger] of[i]).term.formal()
}

/// Two places have two names.
proof fn lemma_names(i: int, j: int)
    requires
        0 <= i,
        0 <= j,
        once_name(i) == once_name(j),
    ensures
        i == j,
{
    lemma_decimal(i as nat);
    lemma_decimal(j as nat);
    let start = "once"@;
    assert((start + decimal(i as nat)).skip(start.len() as int) =~= decimal(i as nat));
    assert((start + decimal(j as nat)).skip(start.len() as int) =~= decimal(j as nat));
}

/// What `held` gives is worth what the arguments are, wherever the elements
/// hold the values of those it holds.
pub proof fn lemma_held(
    w: World,
    at: Scope,
    of: Seq<Val>,
    r: Seq<Val>,
    held: Seq<(String, Term)>,
    values: Seq<Value>,
) -> (kept: Seq<Value>)
    requires
        held_as(of, r, held),
        values.len() == of.len(),
        forall|i: int|
            0 <= i < of.len() ==> plainly((#[trigger] of[i]).term.formal()) && stays_worth(
                w,
                of[i].term,
                at,
                values[i],
            ),
    ensures
        kept.len() == held.len(),
        forall|k: int|
            0 <= k < held.len() ==> plainly((#[trigger] held[k]).1.formal()) && stays_worth(
                w,
                held[k].1,
                at,
                kept[k],
            ),
        forall|here: Scope, i: int|
            #![trigger worth(w, r[i].term, here, values[i])]
            elsewhere(here, at) && holding(here, held, kept) && 0 <= i < of.len() ==> worth(
                w,
                r[i].term,
                here,
                values[i],
            ),
{
    let place = |k: int|
        choose|i: int|
            0 <= i < of.len() && held[k].0@ == once_name(i) && held[k].1.formal() == (
            #[trigger] of[i]).term.formal();
    let kept = Seq::new(held.len(), |k: int| values[place(k)]);
    assert forall|k: int| 0 <= k < held.len() implies plainly((#[trigger] held[k]).1.formal())
        && stays_worth(w, held[k].1, at, kept[k]) by {
        let i = place(k);
        assert(0 <= i < of.len() && held[k].1.formal() == of[i].term.formal());
        assert(stays_worth(w, of[i].term, at, values[i]));
        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
            w,
            held[k].1,
            here,
            kept[k],
        ) by {
            assert(worth(w, of[i].term, here, values[i]));
        }
    }
    assert forall|here: Scope, i: int|
        #![trigger worth(w, r[i].term, here, values[i])]
        elsewhere(here, at) && holding(here, held, kept) && 0 <= i < of.len() implies worth(
        w,
        r[i].term,
        here,
        values[i],
    ) by {
        assert(stays_worth(w, of[i].term, at, values[i]));
        assert(worth(w, of[i].term, here, values[i]));
        if r[i].term.formal() != of[i].term.formal() {
            let k = choose|k: int| 0 <= k < held.len() && (#[trigger] held[k]).0@ == once_name(i);
            let n = place(k);
            assert(0 <= n < of.len() && held[k].0@ == once_name(n));
            lemma_names(i, n);
            assert(heads(here.elements[held[k].0@], values[i]));
            lemma_element_get(w, once_name(i), r[i].term, here, values[i]);
        }
    }
    kept
}

/// The first of the element is the first of its list.
#[verifier::spinoff_prover]
proof fn lemma_element_get(w: World, name: Text, r: Term, at: Scope, v: Value)
    requires
        got(r, name),
        at.elements.contains_key(name),
        heads(at.elements[name], v),
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        reveal(gives);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(
            u,
        ) && u == v) by {
            let xs = seq![means::Term::Element(name), means::Term::Const(Value::Int(0))];
            let f = means::Function::Get;
            assert(x == means::Term::Call(f, xs, false));
            lemma_call_term(w, f, xs, false, here);
            let each_of = nth_term(w, xs, here);
            lemma_each(2, each_of);
            let list = at.elements[name];
            lemma_read_plainly(w, xs[0], here.part(0), list);
            lemma_read_plainly(w, xs[1], here.part(1), Value::Int(0));
            assert(each_of(0) == Ok::<Value, Stop>(list));
            assert(each_of(1) == Ok::<Value, Stop>(Value::Int(0)));
            assert(each(2, each_of)->Ok_0 =~= seq![list, Value::Int(0)]);
            let inner = inner_of(w, f, here.part(2));
            lemma_get_call(w.env, list, inner);
        }
    }
}

/// `get` of a list and of 0 is the first of the list.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_get_call(e: Env, of: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        of is List,
    ensures
        call(e, means::Function::Get, seq![of, Value::Int(0)], false, inner) == Ok::<Value, Stop>(
            item(of, Value::Int(0)),
        ),
{
    reveal(call);
    reveal(function);
}

/// A constant or an element has its value.
pub(super) proof fn lemma_read_plainly(w: World, x: means::Term, at: Scope, v: Value)
    requires
        match x {
            means::Term::Const(c) => v == c,
            means::Term::Element(name) => at.elements.contains_key(name) && v == at.elements[name],
            _ => false,
        },
    ensures
        term(w, x, at) == Ok::<Value, Stop>(v),
{
    lemma_plain_gives(w, x, at, v);
    reveal(gives);
    assert(alike(at, at));
}

/// What `list` keeps of one value.
proof fn lemma_listed(v: Value)
    ensures
        present(seq![v]) =~= if v is Missing {
            Seq::<Value>::empty()
        } else {
            seq![v]
        },
{
    reveal_with_fuel(Seq::filter, 2);
    assert(seq![v].drop_last() =~= Seq::empty());
}

/// The list of one value begins with it.
proof fn lemma_heads_one(v: Value)
    ensures
        heads(listed_one(v), v),
{
    lemma_listed(v);
}

/// `list` of a term has a list that begins with the term's value.
proof fn lemma_list_heads(w: World, r: Term, of: Term, at: Scope, v: Value)
    requires
        r.formal() == call_json("list"@, formal::Json::List(seq![of.formal()])),
        stays_worth(w, of, at, v),
    ensures
        stays_heads(w, r.formal(), at, v),
{
    assert forall|here: Scope, x: means::Term|
        #![trigger says_term(r.formal(), x), elsewhere(here, at)]
        elsewhere(here, at) && says_term(r.formal(), x) implies (term(
        w,
        x,
        here.part(0),
    ) matches Ok(u) && heads(u, v)) by {
        let args = seq![of.formal()];
        lemma_named("list"@, args, x);
        let xs = lemma_read_of("list"@, args, x);
        assert(says_term(args[0], xs[0]));
        let stands = here.part(0);
        assert(elsewhere(stands, at));
        let inside = stands.part(0);
        assert(elsewhere(inside, at));
        assert(worth(w, of, inside, v));
        assert(gives(w, xs[0], inside, v));
        assert(term(w, xs[0], inside) == Ok::<Value, Stop>(v)) by {
            reveal(gives);
            assert(alike(inside, inside));
        }
        let list_of = means::Function::List;
        assert(x == means::Term::Call(list_of, xs, false));
        lemma_call_term(w, list_of, xs, false, stands);
        let each_of = nth_term(w, xs, stands);
        lemma_each(1, each_of);
        assert(each_of(0) == Ok::<Value, Stop>(v));
        assert(each(xs.len(), each_of)->Ok_0 =~= seq![v]);
        reveal(call);
        reveal(function);
        lemma_heads_one(v);
    }
}

/// A call without options is read as its function of its arguments.
proof fn lemma_read_of(name: Text, args: Seq<formal::Json>, x: means::Term) -> (xs: Seq<
    means::Term,
>)
    requires
        says_term(call_json(name, formal::Json::List(args)), x),
    ensures
        x matches means::Term::Call(_, of, false) && of == xs,
        xs.len() == args.len(),
        forall|i: int| 0 <= i < args.len() ==> says_term(#[trigger] args[i], xs[i]),
{
    lemma_call(name, formal::Json::List(args), x);
    x->Call_1
}

/// It is no constant, no column and no predicate.
pub(crate) open spec fn unvalued(of: Term) -> bool {
    get(of.formal(), "const"@) is None && get(of.formal(), "field"@) is None && get(
        of.formal(),
        "bool"@,
    ) is None
}

/// A call is no constant, no column and no predicate.
proof fn lemma_no_value(name: Text, args: formal::Json)
    ensures
        get(call_json(name, args), "const"@) is None,
        get(call_json(name, args), "field"@) is None,
        get(call_json(name, args), "bool"@) is None,
{
    reveal_strlit("bool");
    reveal_strlit("const");
    reveal_strlit("field");
    reveal_strlit("call");
    reveal_strlit("args");
    lemma_calls(name, args);
    assert("const"@[0] != "call"@[1] && "const"@.len() != "args"@.len());
    assert("field"@[0] != "call"@[0] && "field"@[0] != "args"@[0]);
    assert("bool"@[0] != "call"@[0] && "bool"@[0] != "args"@[0]);
}

/// A call of `list` or `get` is that function.
proof fn lemma_named(name: Text, args: Seq<formal::Json>, x: means::Term)
    requires
        name == "list"@ || name == "get"@,
        says_term(call_json(name, formal::Json::List(args)), x),
    ensures
        x matches means::Term::Call(f, _, false) && f == if name == "list"@ {
            means::Function::List
        } else {
            means::Function::Get
        },
{
    lemma_call(name, formal::Json::List(args), x);
    let j = call_json(name, formal::Json::List(args));
    let deep = choose|deep: nat| #[trigger]
        form::function_form(form::readers(deep), j) == Some(x->Call_0);
    assert(form::function_form(form::readers(deep), j) == Some(x->Call_0)) by {
        reveal(crate::made::says_function);
    }
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode" "hex_decode" "hash" "args" "call"];
    reveal(form::function_form);
    reveal_with_fuel(member, 3);
    let of = j->Object_0;
    assert(of.drop_last().drop_last() =~= Seq::empty());
    assert(get(j, "call"@) == Some(formal::Json::Str(name)));
}

/// What [`bound`] writes around a result for one held argument has the result's
/// value, where the result has it with any list that begins with what is held in
/// the element.
proof fn lemma_wrap(
    w: World,
    holds: Term,
    name: Text,
    body: Term,
    mapped: formal::Json,
    first: Term,
    r: Term,
    at: Scope,
    kept: Value,
    v: Value,
)
    requires
        name.len() > 0,
        stays_heads(w, holds.formal(), at, kept),
        exists|named: formal::Json|
            {
                &&& #[trigger] put_in(
                    call_json("list_map"@, formal::Json::List(seq![mapped_json(holds.formal())])),
                    "as"@,
                    formal::Json::Str(name),
                    named,
                )
                &&& put_in(named, "do"@, body.formal(), mapped)
            },
        forall|x: means::Term| #[trigger]
            says_term(first.formal(), x) ==> x == means::Term::Const(Value::Int(0)),
        r.formal() == call_json("get"@, formal::Json::List(seq![mapped, first.formal()])),
        forall|here: Scope, list: Value|
            #![trigger worth(w, body, here, v), heads(list, kept)]
            elsewhere(here, at) && heads(list, kept) && here.elements == at.elements.insert(
                name,
                list,
            ) ==> worth(w, body, here, v),
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        reveal(gives);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(
            u,
        ) && u == v) by {
            lemma_wrap_at(w, holds, name, body, mapped, first, x, at, here, kept, v, r);
        }
    }
}

/// The same of one reading at one place.
#[verifier::spinoff_prover]
proof fn lemma_wrap_at(
    w: World,
    holds: Term,
    name: Text,
    body: Term,
    mapped: formal::Json,
    first: Term,
    x: means::Term,
    at: Scope,
    here: Scope,
    kept: Value,
    v: Value,
    r: Term,
)
    requires
        name.len() > 0,
        stays_heads(w, holds.formal(), at, kept),
        exists|named: formal::Json|
            {
                &&& #[trigger] put_in(
                    call_json("list_map"@, formal::Json::List(seq![mapped_json(holds.formal())])),
                    "as"@,
                    formal::Json::Str(name),
                    named,
                )
                &&& put_in(named, "do"@, body.formal(), mapped)
            },
        forall|y: means::Term| #[trigger]
            says_term(first.formal(), y) ==> y == means::Term::Const(Value::Int(0)),
        r.formal() == call_json("get"@, formal::Json::List(seq![mapped, first.formal()])),
        says_term(r.formal(), x),
        forall|there: Scope, list: Value|
            #![trigger worth(w, body, there, v), heads(list, kept)]
            elsewhere(there, at) && heads(list, kept) && there.elements == at.elements.insert(
                name,
                list,
            ) ==> worth(w, body, there, v),
        alike(here, at),
    ensures
        term(w, x, here) == Ok::<Value, Stop>(v),
{
    let outer = seq![mapped, first.formal()];
    lemma_named("get"@, outer, x);
    let xs = lemma_read_of("get"@, outer, x);
    let m = xs[0];
    assert(says_term(outer[0], xs[0]) && says_term(outer[1], xs[1]));
    assert(xs[1] == means::Term::Const(Value::Int(0)));

    // The list mapped over.
    let listed = mapped_json(holds.formal());
    let (make, ys) = lemma_map_read(name, listed, body.formal(), mapped, m);
    let y = ys[0];
    lemma_named("list"@, seq![holds.formal()], y);
    let zs = lemma_read_of("list"@, seq![holds.formal()], y);
    let z = zs[0];
    assert(says_term(seq![holds.formal()][0], zs[0]));

    let get_of = means::Function::Get;
    assert(x == means::Term::Call(get_of, xs, false));
    let map_of = m->Call_0;
    assert(m == means::Term::Call(map_of, ys, false));
    let list_of = means::Function::List;
    assert(y == means::Term::Call(list_of, zs, false));

    let in_m = here.part(0);
    let in_y = in_m.part(0);
    assert(zs =~= seq![z]);
    let list = lemma_lists_value(w, holds, z, at, in_y, kept, y, zs);
    lemma_map_value(w, name, body, m, ys, map_of, make, at, in_m, list, kept, v);

    // Its first.
    lemma_call_term(w, get_of, xs, false, here);
    let at_x = nth_term(w, xs, here);
    lemma_each(2, at_x);
    lemma_read_plainly(w, xs[1], here.part(1), Value::Int(0));
    assert(term(w, m, here.part(0)) == Ok::<Value, Stop>(listed_one(v)));
    assert(at_x(0) == Ok::<Value, Stop>(listed_one(v)));
    assert(at_x(1) == Ok::<Value, Stop>(Value::Int(0)));
    assert(each(2, at_x)->Ok_0 =~= seq![listed_one(v), Value::Int(0)]);
    lemma_first_of_one(w, each(2, at_x)->Ok_0, v);
}

/// `get` of a value as a list, at its start, is that value.
#[verifier::spinoff_prover]
proof fn lemma_first_of_one(w: World, pair: Seq<Value>, v: Value)
    requires
        pair == seq![listed_one(v), Value::Int(0)],
    ensures
        forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, means::Function::Get, pair, false, inner) == Ok::<Value, Stop>(v),
{
    lemma_listed(v);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, means::Function::Get, pair, false, inner) == Ok::<Value, Stop>(v) by {
        lemma_call_as_read(w.env, means::Function::Get, pair, inner);
        lemma_function_get(w.env, pair, inner);
    }
}

/// `list` of the list of the argument is one value: that list.
#[verifier::spinoff_prover]
proof fn lemma_lists_value(
    w: World,
    holds: Term,
    z: means::Term,
    at: Scope,
    in_y: Scope,
    kept: Value,
    y: means::Term,
    zs: Seq<means::Term>,
) -> (list: Value)
    requires
        stays_heads(w, holds.formal(), at, kept),
        says_term(holds.formal(), z),
        elsewhere(in_y, at),
        zs == seq![z],
        y == means::Term::Call(means::Function::List, zs, false),
    ensures
        heads(list, kept),
        term(w, y, in_y) == Ok::<Value, Stop>(Value::List(seq![list])),
{
    let list_of = means::Function::List;
    let in_z = in_y.part(0);
    assert(elsewhere(in_z, at));
    assert(elsewhere(in_y, at));
    assert(term(w, z, in_z) matches Ok(u) && heads(u, kept));
    let list = term(w, z, in_z)->Ok_0;
    lemma_call_term(w, list_of, zs, false, in_y);
    let at_z = nth_term(w, zs, in_y);
    lemma_each(1, at_z);
    assert(at_z(0) == Ok::<Value, Stop>(list));
    assert(each(zs.len(), at_z)->Ok_0 =~= seq![list]);
    lemma_listed(list);
    reveal(call);
    reveal(function);
    list
}

/// The result mapped over the one element is the list of its value, or of none.
#[verifier::spinoff_prover]
proof fn lemma_map_value(
    w: World,
    name: Text,
    body: Term,
    m: means::Term,
    ys: Seq<means::Term>,
    map_of: means::Function,
    make: Box<means::Term>,
    at: Scope,
    in_m: Scope,
    list: Value,
    kept: Value,
    v: Value,
)
    requires
        heads(list, kept),
        ys.len() == 1,
        m == means::Term::Call(map_of, ys, false),
        map_of == (means::Function::ListMap { name, make }),
        says_term(body.formal(), *make),
        elsewhere(in_m, at),
        in_m.elements == at.elements,
        term(w, ys[0], in_m.part(0)) == Ok::<Value, Stop>(Value::List(seq![list])),
        forall|there: Scope, held: Value|
            #![trigger worth(w, body, there, v), heads(held, kept)]
            elsewhere(there, at) && heads(held, kept) && there.elements == at.elements.insert(
                name,
                held,
            ) ==> worth(w, body, there, v),
    ensures
        term(w, m, in_m) == Ok::<Value, Stop>(listed_one(v)),
{
    let items = seq![list];
    lemma_call_term(w, map_of, ys, false, in_m);
    let at_y = nth_term(w, ys, in_m);
    lemma_each(1, at_y);
    assert(at_y(0) == Ok::<Value, Stop>(Value::List(items)));
    assert(each(ys.len(), at_y)->Ok_0 =~= seq![Value::List(items)]);
    let inner = inner_of(w, map_of, in_m.part(1));
    let bound_at = in_m.part(1).element(0, name, list);
    assert(elsewhere(bound_at, at));
    assert(bound_at.elements =~= at.elements.insert(name, list));
    assert(worth(w, body, bound_at, v));
    assert(gives(w, *make, bound_at, v));
    assert(term(w, *make, bound_at) == Ok::<Value, Stop>(v)) by {
        reveal(gives);
        assert(alike(bound_at, bound_at));
    }
    assert(inner(0, list) == term(w, *make, bound_at));
    let over = |i: int| inner(i, Value::List(items)->List_0[i]);
    lemma_each(1, over);
    assert(over(0) == Ok::<Value, Stop>(v));
    assert(each(1, over)->Ok_0 =~= seq![v]);
    lemma_listed(v);
    reveal(call);
    reveal(function);
}

/// `list_map` with a name and a result is read as that.
proof fn lemma_map_read(
    name: Text,
    listed: formal::Json,
    body: formal::Json,
    mapped: formal::Json,
    x: means::Term,
) -> (r: (Box<means::Term>, Seq<means::Term>))
    requires
        name.len() > 0,
        says_term(mapped, x),
        exists|named: formal::Json|
            {
                &&& #[trigger] put_in(
                    call_json("list_map"@, formal::Json::List(seq![listed])),
                    "as"@,
                    formal::Json::Str(name),
                    named,
                )
                &&& put_in(named, "do"@, body, mapped)
            },
    ensures
        x matches means::Term::Call(f, xs, false) && xs == r.1 && f == (means::Function::ListMap {
            name,
            make: r.0,
        }),
        says_term(body, *r.0),
        r.1.len() == 1,
        says_term(listed, r.1[0]),
{
    letters!["call" "args" "as" "do" "field" "const" "lists" "list_map" "list_filter" "bin" "choose"
        "bool" "scalar" "run" "param" "element" "row" "box" "open"];
    let args = formal::Json::List(seq![listed]);
    let plain = call_json("list_map"@, args);
    let named = choose|named: formal::Json|
        {
            &&& #[trigger] put_in(plain, "as"@, formal::Json::Str(name), named)
            &&& put_in(named, "do"@, body, mapped)
        };
    let of = seq![("call"@, formal::Json::Str("list_map"@)), ("args"@, args)];
    lemma_there(of, 0);
    lemma_there(of, 1);
    lemma_under(of, "field"@, -1);
    lemma_under(of, "const"@, -1);
    lemma_under(of, "lists"@, -1);
    assert(get(mapped, "call"@) == get(named, "call"@));
    assert(get(mapped, "args"@) == get(named, "args"@));
    assert(get(mapped, "field"@) == get(named, "field"@));
    assert(get(mapped, "const"@) == get(named, "const"@));
    assert(get(mapped, "lists"@) == get(named, "lists"@));
    assert(get(mapped, "as"@) == get(named, "as"@));
    let deep = lemma_read_term(mapped, x);
    let readers = form::readers(deep);
    reveal(form::term_form);
    let f = form::function_form(readers, mapped);
    assert(f is Some);
    reveal(form::function_form);
    assert(f == form::list_map_form(readers, mapped));
    reveal(form::list_map_form);
    let make = f->0->ListMap_make;
    assert((readers.term)(body) == Some(*make));
    assert(says_term(body, *make)) by {
        reveal(says_term);
        assert((form::readers(deep).term)(body) == Some(*make));
    }
    let xs = x->Call_1;
    reveal(says_term);
    assert((form::readers(deep).term)(listed) == Some(xs[0]));
    (make, xs)
}

} // verus!
/// The name of the element of the argument at a place: its digits after
/// `once`.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r@ == once_name(place as int),
)]
fn name_of(place: usize) -> String {
    let mut name = "once".to_owned();
    push_digits(&mut name, place);
    name
}

/// The decimal digits of a number, written after what is there.
#[verus_verify]
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + decimal(number as nat),
    decreases number,
)]
fn push_digits(out: &mut String, number: usize) {
    if number >= 10 {
        push_digits(out, number / 10);
    }
    #[expect(clippy::cast_possible_truncation, reason = "a digit fits a byte")]
    let digit = (b'0' + (number % 10) as u8) as char;
    out.push(digit);
    proof! { assert(final(out)@ =~= old(out)@ + decimal(number as nat)); }
}

/// Arguments, each large one as what the element that holds it has, and those
/// that are held, to write around the result (`bound`).
#[verus_verify]
#[verus_spec(r =>
    ensures
        held_as(of@, r.0@, r.1@),
)]
pub(super) fn held(of: Vec<Val>) -> (Vec<Val>, Held) {
    let mut values: Vec<Val> = Vec::with_capacity(of.len());
    let mut held: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= of.len(),
                values@.len() == i,
                held_as(of@.take(i as int), values@, held@),
                named_below(held@, i as int),
            decreases of.len() - i,
        )
    )]
    while i < of.len() {
        proof_decl! {
            let ghost before = values@;
            let ghost kept = held@;
        }
        if of[i].term.as_constant().is_none() && !is_small(of[i].term.draft(), MOST_WRITTEN_AGAIN) {
            let name = name_of(i);
            let element = Term::element(&name);
            let zero = first();
            proof_decl! {
                let ghost named = element;
                let ghost index = zero;
            }
            let two = vec![element, zero];
            proof! { assert(two@ =~= seq![named, index]); }
            let got_it = Term::call("get", two);
            proof! {
                lemma_got(got_it, named, index, once_name(i as int));
            }
            proof_decl! { let ghost pushed = held@; }
            values.push(Val {
                term: got_it,
                ty: of[i].ty,
                one: of[i].one,
            });
            held.push((name, of[i].term.again()));
            proof! { assert(held@.drop_last() =~= pushed); }
        } else {
            values.push(of[i].again());
        }
        proof! {
            assert(values@.take(i as int) =~= before);
            assert(of@.take(i as int + 1).take(i as int) =~= of@.take(i as int));
            lemma_step(of@, i as int, before, kept, values@, held@);
        }
        i += 1;
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    (values, held)
}

verus! {

/// `get` of the element and of 0 reads as that.
proof fn lemma_got(r: Term, element: Term, zero: Term, name: Text)
    requires
        r.formal() == call_json("get"@, each_formal(seq![element, zero])),
        forall|x: means::Term| #[trigger]
            says_term(element.formal(), x) ==> x == means::Term::Element(name),
        forall|x: means::Term| #[trigger]
            says_term(zero.formal(), x) ==> x == means::Term::Const(Value::Int(0)),
    ensures
        got(r, name),
{
    lemma_two(element, zero);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(f, xs, false) && f == means::Function::Get && xs == seq![
        means::Term::Element(name),
        means::Term::Const(Value::Int(0)),
    ]) by {
        let args = seq![element.formal(), zero.formal()];
        lemma_named("get"@, args, x);
        let xs = lemma_read_of("get"@, args, x);
        assert(says_term(args[0], xs[0]) && says_term(args[1], xs[1]));
        assert(xs =~= seq![means::Term::Element(name), means::Term::Const(Value::Int(0))]);
    }
}

/// Whether each name is that of a place before `n`.
pub open spec fn named_below(held: Seq<(String, Term)>, n: int) -> bool {
    forall|k: int| 0 <= k < held.len() ==> #[trigger] below(held[k].0@, n)
}

/// Whether a name is that of a place before `n`.
pub open spec fn below(name: Text, n: int) -> bool {
    exists|p: int| 0 <= p < n && name == #[trigger] once_name(p)
}

/// One argument more keeps what [`held_as`] says of those before it.
proof fn lemma_step(
    of: Seq<Val>,
    i: int,
    before: Seq<Val>,
    kept: Seq<(String, Term)>,
    after: Seq<Val>,
    held: Seq<(String, Term)>,
)
    requires
        0 <= i < of.len(),
        before.len() == i,
        held_as(of.take(i), before, kept),
        named_below(kept, i),
        after.len() == i + 1,
        after.take(i) == before,
        after[i].ty == of[i].ty && after[i].one == of[i].one,
        plainly(of[i].term.formal()) ==> plainly(after[i].term.formal()),
        after[i].term.formal() == of[i].term.formal() && held == kept || got(
            after[i].term,
            once_name(i),
        ) && held.len() == kept.len() + 1 && held.drop_last() == kept && held.last().0@
            == once_name(i) && held.last().1.formal() == of[i].term.formal(),
    ensures
        held_as(of.take(i + 1), after, held),
        named_below(held, i + 1),
{
    let next = of.take(i + 1);
    assert forall|k: int| 0 <= k < held.len() implies #[trigger] below(held[k].0@, i + 1) by {
        if k < kept.len() {
            assert(held[k] == kept[k]);
            assert(below(kept[k].0@, i));
            let p = choose|p: int| 0 <= p < i && kept[k].0@ == #[trigger] once_name(p);
            assert(held[k].0@ == once_name(p));
        } else {
            assert(held[k].0@ == once_name(i));
        }
    }
    assert(distinct(held)) by {
        assert forall|a: int, b: int| 0 <= a < b < held.len() implies (#[trigger] held[a]).0@ != (
        #[trigger] held[b]).0@ by {
            if b < kept.len() {
                assert(held[a] == kept[a] && held[b] == kept[b]);
            } else {
                assert(held[a] == kept[a]);
                assert(below(kept[a].0@, i));
                let p = choose|p: int| 0 <= p < i && kept[a].0@ == #[trigger] once_name(p);
                assert(held[b].0@ == once_name(i));
                if held[a].0@ == held[b].0@ {
                    lemma_names(p, i);
                }
            }
        }
    }
    assert forall|n: int| 0 <= n < next.len() implies {
        &&& (#[trigger] after[n]).ty == next[n].ty && after[n].one == next[n].one
        &&& plainly(next[n].term.formal()) ==> plainly(after[n].term.formal())
        &&& after[n].term.formal() == next[n].term.formal() || got(after[n].term, once_name(n))
            && exists|k: int| 0 <= k < held.len() && (#[trigger] held[k]).0@ == once_name(n)
    } by {
        if n < i {
            assert(after[n] == after.take(i)[n]);
            assert(next[n] == of.take(i)[n]);
            if after[n].term.formal() != next[n].term.formal() {
                let k = choose|k: int|
                    0 <= k < kept.len() && (#[trigger] kept[k]).0@ == once_name(n);
                assert(held[k] == kept[k]);
            }
        } else if held != kept && after[n].term.formal() != next[n].term.formal() {
            assert(held[kept.len() as int].0@ == once_name(n));
        }
    }
    assert forall|k: int| 0 <= k < held.len() implies exists|n: int|
        0 <= n < next.len() && (#[trigger] held[k]).0@ == once_name(n) && held[k].1.formal() == (
        #[trigger] next[n]).term.formal() by {
        if k < kept.len() {
            assert(held[k] == kept[k]);
            let n = choose|n: int|
                0 <= n < of.take(i).len() && kept[k].0@ == once_name(n) && kept[k].1.formal() == (
                #[trigger] of.take(i)[n]).term.formal();
            assert(next[n] == of.take(i)[n]);
        } else {
            assert(next[i] == of[i]);
        }
    }
}

} // verus!
/// One argument, as `held` does.
#[verus_verify]
#[verus_spec(r =>
    ensures
        held_as(seq![*of], seq![r.0], r.1@),
)]
pub(super) fn held_one(of: &Val) -> (Val, Held) {
    let again = of.again();
    proof_decl! { let ghost second = again; }
    let given = vec![again];
    proof! { assert(given@ =~= seq![second]); }
    let (mut values, held) = held(given);
    proof! { lemma_one_of(*of, second, values@, held@); }
    let value = match values.pop() {
        Some(value) => value,
        None => of.again(),
    };
    (value, held)
}

verus! {

/// What holds of a value once more holds of the value.
proof fn lemma_one_of(of: Val, again: Val, r: Seq<Val>, held: Seq<(String, Term)>)
    requires
        again.ty == of.ty,
        again.one == of.one,
        again.term.formal() == of.term.formal(),
        held_as(seq![again], r, held),
    ensures
        r.len() == 1,
        held_as(seq![of], r, held),
        r =~= seq![r[0]],
{
    assert(seq![of][0] == of);
    assert(seq![again][0] == again);
    assert forall|k: int| 0 <= k < held.len() implies exists|n: int|
        0 <= n < 1 && (#[trigger] held[k]).0@ == once_name(n) && held[k].1.formal() == (
        #[trigger] seq![of][n]).term.formal() by {
        let n = choose|n: int|
            0 <= n < 1 && held[k].0@ == once_name(n) && held[k].1.formal() == (#[trigger] seq![
                again,
            ][n]).term.formal();
        assert(n == 0);
    }
}

} // verus!
/// A result over what was held. The list of an argument without a value is
/// empty, but it is an element, so the result is asked there as well.
///
/// The result has a value wherever the elements hold what is held
/// ([`premises`]), and then so has this everywhere.
#[verus_verify]
#[verus_spec(r =>
    ensures
        plainly(body.formal()) ==> plainly(r.formal()),
        held@.len() == 0 ==> r.formal() == body.formal(),
        held@.len() > 0 ==> unvalued(r),
        // What is written around a result is a call, so it is no constant and
        // no column where the result is none.
        get(body.formal(), "const"@) is None && get(body.formal(), "field"@) is None
            ==> get(r.formal(), "const"@) is None && get(r.formal(), "field"@) is None,
        get(body.formal(), "bool"@) is None ==> get(r.formal(), "bool"@) is None,
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value|
            #[trigger] premises(w, body, held@, at, kept, v) ==> stays_worth(w, r, at, v),
)]
#[expect(clippy::too_many_lines, reason = "one loop and what its proof takes")]
pub(super) fn bound(body: Term, held: Held) -> Term {
    proof_decl! {
        let ghost all = held@;
        let ghost first_body = body;
    }
    let mut body = body;
    let mut held = held;
    proof! {
        lemma_start(first_body, all);
        assert(held@ =~= all.take(all.len() as int));
    }
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                held@.len() <= all.len(),
                held@ == all.take(held@.len() as int),
                plainly(first_body.formal()) ==> plainly(body.formal()),
                get(first_body.formal(), "const"@) is None && get(first_body.formal(), "field"@)
                    is None ==> get(body.formal(), "const"@) is None && get(body.formal(), "field"@)
                    is None,
                wraps(first_body, body, all, held@.len() as int),
                get(first_body.formal(), "bool"@) is None ==> get(body.formal(), "bool"@) is None,
                held@.len() == all.len() ==> body == first_body,
                held@.len() < all.len() ==> unvalued(body),
            decreases held@.len(),
        )
    )]
    while !held.is_empty() {
        proof_decl! { let ghost before = held@; }
        if let Some((name, of)) = held.pop() {
            proof_decl! {
                let ghost inside = body;
                let ghost argument = of;
            }
            let holds = listed(of);
            proof_decl! { let ghost held_list = holds; }
            let one = vec![holds];
            proof! { assert(one@ =~= seq![held_list]); }
            let listed = Term::call("list", one);
            proof_decl! { let ghost outer_list = listed; }
            let one = vec![listed];
            proof! { assert(one@ =~= seq![outer_list]); }
            let plain = Term::call("list_map", one);
            proof_decl! { let ghost mapped_first = plain; }
            let named = plain.with("as", name.as_str());
            proof_decl! { let ghost mapped_named = named; }
            let mapped = named.with("do", body);
            let zero = first();
            proof_decl! {
                let ghost wrapping = mapped;
                let ghost index = zero;
            }
            let two = vec![mapped, zero];
            proof! { assert(two@ =~= seq![wrapping, index]); }
            body = Term::call("get", two);
            proof! {
                lemma_two(wrapping, index);
                let two_of = formal::Json::List(seq![wrapping.formal(), index.formal()]);
                lemma_one_of_them(held_list);
                lemma_one_of_them(outer_list);
                assert(mapped_first.formal() == call_json(
                    "list_map"@,
                    formal::Json::List(seq![mapped_json(held_list.formal())]),
                ));
                assert(put_in(
                    call_json(
                        "list_map"@,
                        formal::Json::List(seq![mapped_json(held_list.formal())]),
                    ),
                    "as"@,
                    formal::Json::Str(name@),
                    mapped_named.formal(),
                ));
                assert(before.len() == held@.len() + 1);
                assert(all[held@.len() as int] == (name, argument)) by {
                    assert(all.take(before.len() as int)[held@.len() as int] == (name, argument));
                }
                lemma_wraps(
                    first_body,
                    inside,
                    held_list,
                    body,
                    all,
                    held@.len() as int,
                    wrapping.formal(),
                    index,
                    mapped_named.formal(),
                );
                assert(held@ =~= all.take(held@.len() as int));
                lemma_call_plain(body, "get"@, two_of);
                lemma_no_value("get"@, two_of);
                reveal_strlit("const");
                reveal_strlit("field");
                reveal_strlit("call");
                reveal_strlit("args");
                reveal_strlit("bool");
                lemma_calls("get"@, two_of);
            }
        }
    }
    proof! {
        assert forall|w: World, at: Scope, kept: Seq<Value>, v: Value|
            #[trigger] premises(w, first_body, all, at, kept, v) implies stays_worth(
            w,
            body,
            at,
            v,
        ) by {
            lemma_wrapped_all(w, at, kept, v, first_body, body, all);
        }
    }
    body
}

/// The list of an argument, empty where it has no value.
///
/// An argument that `bound` wrote is the first of a list of one value at most.
/// Its list is then that list itself, which saves four levels of nesting on each
/// call inside another: the list of the first of it has the same first value.
#[verus_verify]
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger]
            stays_worth(w, of, at, v) ==> stays_heads(w, r.formal(), at, v),
)]
fn listed(of: Term) -> Term {
    match mapped_one(of.draft()) {
        Some(list) => Term::from_json(list),
        None => {
            proof_decl! { let ghost argument = of; }
            let one = vec![of];
            proof! { assert(one@ =~= seq![argument]); }
            let r = Term::call("list", one);
            proof! {
                lemma_one_of_them(argument);
                assert forall|w: World, at: Scope, v: Value| #[trigger]
                    stays_worth(w, argument, at, v) implies stays_heads(w, r.formal(), at, v) by {
                    lemma_list_heads(w, r, argument, at, v);
                }
            }
            r
        }
    }
}

/// The list that a term is the first of, where that list maps a list of one
/// argument. It keeps the place of the term.
///
/// It gives one only for a term that says no more than its function, its
/// arguments and its place, and whose second argument is the constant 0 and
/// nothing else, as [`first`] writes it.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(list) ==> forall|w: World, term: Term, at: Scope, v: Value|
            term.formal() == json(*of) && #[trigger] stays_worth(w, term, at, v) ==> stays_heads(
                w,
                json(list),
                at,
                v,
            ),
)]
fn mapped_one(of: &Json) -> Option<Json> {
    let args = arguments(of, "get")?;
    let keys = ["call", "args", "at"];
    if args.len() != 2 || !only_keys(of, keys.as_slice()) {
        return None;
    }
    let (list, place) = (&args[0], &args[1]);
    let sources = arguments(list, "list_map")?;
    if sources.len() != 1 || arguments(&sources[0], "list")?.len() != 1 {
        return None;
    }
    let constant = ["const"];
    let is_first = match under(place, "const") {
        Some(value) => matches!(value.kind, Is::Int(0)),
        None => false,
    };
    if !is_first || !only_keys(place, constant.as_slice()) {
        return None;
    }
    let mut mapped = copy(list);
    if let Some(at) = under(of, "at") {
        // A key twice is no module.
        if under(&mapped, "at").is_some() {
            return None;
        }
        put(&mut mapped, "at", copy(at));
    }
    proof! {
        assert(keys@.map_values(|k: &str| k@) =~= seq!["call"@, "args"@, "at"@]);
        assert(constant@.map_values(|k: &str| k@) =~= seq!["const"@]);
        let written = get(json(*of), "args"@)->Some_0->List_0;
        assert(written =~= seq![json(*list), json(*place)]);
        let source = get(json(*list), "args"@)->Some_0->List_0;
        assert(source =~= seq![json(sources@[0])]);
        lemma_mapped_one(json(*of), json(*list), json(*place), json(sources@[0]), json(mapped));
    }
    Some(mapped)
}

/// Whether a term is an object with no key but these.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r ==> exactly(json(*of), keys@.map_values(|k: &str| k@)),
)]
fn only_keys(of: &Json, keys: &[&str]) -> bool {
    let Is::Object(members) = &of.kind else {
        return false;
    };
    proof! { lemma_json(*of); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= members@.len(),
            forall|m: int|
                0 <= m < i ==> keys@.map_values(|k: &str| k@).contains(
                    #[trigger] members@[m].0@,
                ),
        decreases members@.len() - i,
    ))]
    while i < members.len() {
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < members@.len(),
                k <= keys@.len(),
            decreases keys@.len() - k,
        ))]
        while k < keys.len() && members[i].0.as_str() != keys[k] {
            k += 1;
        }
        if k == keys.len() {
            return false;
        }
        proof! {
            assert(keys@.map_values(|k: &str| k@)[k as int] == members@[i as int].0@);
        }
        i += 1;
    }
    proof! {
        reveal(form::exactly);
        let of_them = json(*of)->Object_0;
        assert forall|m: int| 0 <= m < of_them.len() implies keys@.map_values(
            |k: &str| k@,
        ).contains((#[trigger] of_them[m]).0) by {
            assert(of_them[m].0 == members@[m].0@);
        }
    }
    true
}

/// The arguments of a term that calls a function.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(args) ==> get(json(*of), "call"@) == Some(formal::Json::Str(function@))
            && (get(json(*of), "args"@) matches Some(formal::Json::List(written)) && written.len()
            == args@.len() && forall|i: int|
            0 <= i < args@.len() ==> #[trigger] written[i] == json(args@[i])),
)]
fn arguments<'j>(of: &'j Json, function: &str) -> Option<&'j [Json]> {
    match (&under(of, "call")?.kind, &under(of, "args")?.kind) {
        (Is::Str(call), Is::List(args)) if call.as_str() == function => Some(args),
        _ => None,
    }
}

verus! {

/// What the loop of [`bound`] keeps: the result so far is right wherever the
/// elements hold the first `n` of what is held.
pub open spec fn wraps(body: Term, wrapped: Term, held: Seq<(String, Term)>, n: int) -> bool {
    forall|w: World, at: Scope, kept: Seq<Value>, v: Value|
        #![trigger right_under(w, wrapped, held.take(n), at, kept, v)]
        premises(w, body, held, at, kept, v) ==> right_under(w, wrapped, held.take(n), at, kept, v)
}

/// What [`bound`]'s contract takes: each held term has its value in `kept`, and
/// the result has `v` wherever the elements hold those.
pub open spec fn premises(
    w: World,
    body: Term,
    held: Seq<(String, Term)>,
    at: Scope,
    kept: Seq<Value>,
    v: Value,
) -> bool {
    &&& kept.len() == held.len()
    &&& distinct(held)
    &&& forall|k: int|
        0 <= k < held.len() ==> stays_worth(w, (#[trigger] held[k]).1, at, kept[k])
            && held[k].0@.len() > 0
    &&& forall|here: Scope|
        #![trigger worth(w, body, here, v)]
        elsewhere(here, at) && holding(here, held, kept) ==> worth(w, body, here, v)
}

/// A term has a value wherever the elements hold what is held.
pub open spec fn right_under(
    w: World,
    of: Term,
    held: Seq<(String, Term)>,
    at: Scope,
    kept: Seq<Value>,
    v: Value,
) -> bool {
    forall|here: Scope|
        #![trigger worth(w, of, here, v)]
        elsewhere(here, at) && holding(here, held, kept) ==> worth(w, of, here, v)
}

/// The arguments of a call of one, as JSON writes them.
proof fn lemma_one_of_them(of: Term)
    ensures
        each_formal(seq![of]) == formal::Json::List(seq![of.formal()]),
{
    assert(each_formal(seq![of])->List_0 =~= seq![of.formal()]);
}

/// The same of two.
proof fn lemma_two(first: Term, second: Term)
    ensures
        each_formal(seq![first, second]) == formal::Json::List(
            seq![first.formal(), second.formal()],
        ),
{
    assert(each_formal(seq![first, second])->List_0 =~= seq![first.formal(), second.formal()]);
}

/// Before a wrap the result is the one that is taken.
proof fn lemma_start(body: Term, held: Seq<(String, Term)>)
    ensures
        wraps(body, body, held, held.len() as int),
{
    assert(held.take(held.len() as int) =~= held);
}

/// One wrap takes one name out of what the elements have to hold.
proof fn lemma_wraps(
    body: Term,
    inside: Term,
    holds: Term,
    r: Term,
    held: Seq<(String, Term)>,
    n: int,
    mapped: formal::Json,
    first: Term,
    named: formal::Json,
)
    requires
        0 <= n < held.len(),
        wraps(body, inside, held, n + 1),
        forall|w: World, at: Scope, v: Value| #[trigger]
            stays_worth(w, held[n].1, at, v) ==> stays_heads(w, holds.formal(), at, v),
        put_in(
            call_json("list_map"@, formal::Json::List(seq![mapped_json(holds.formal())])),
            "as"@,
            formal::Json::Str(held[n].0@),
            named,
        ),
        put_in(named, "do"@, inside.formal(), mapped),
        forall|x: means::Term| #[trigger]
            says_term(first.formal(), x) ==> x == means::Term::Const(Value::Int(0)),
        r.formal() == call_json("get"@, formal::Json::List(seq![mapped, first.formal()])),
    ensures
        wraps(body, r, held, n),
{
    assert forall|w: World, at: Scope, kept: Seq<Value>, v: Value|
        #![trigger right_under(w, r, held.take(n), at, kept, v)]
        premises(w, body, held, at, kept, v) implies right_under(
        w,
        r,
        held.take(n),
        at,
        kept,
        v,
    ) by {
        assert(right_under(w, inside, held.take(n + 1), at, kept, v));
        let name = held[n].0@;
        assert forall|here: Scope|
            #![trigger worth(w, r, here, v)]
            elsewhere(here, at) && holding(here, held.take(n), kept) implies worth(
            w,
            r,
            here,
            v,
        ) by {
            assert(stays_worth(w, held[n].1, at, kept[n]));
            assert(stays_heads(w, holds.formal(), at, kept[n]));
            assert(stays_heads(w, holds.formal(), here, kept[n])) by {
                assert forall|there: Scope, x: means::Term|
                    #![trigger says_term(holds.formal(), x), elsewhere(there, here)]
                    elsewhere(there, here) && says_term(holds.formal(), x) implies (term(
                    w,
                    x,
                    there.part(0),
                ) matches Ok(u) && heads(u, kept[n])) by {
                    assert(elsewhere(there, at));
                }
            }
            assert forall|there: Scope, list: Value|
                #![trigger worth(w, inside, there, v), heads(list, kept[n])]
                elsewhere(there, here) && heads(list, kept[n]) && there.elements
                    == here.elements.insert(name, list) implies worth(w, inside, there, v) by {
                assert(elsewhere(there, at));
                assert forall|k: int|
                    0 <= k < held.take(n + 1).len() implies there.elements.contains_key(
                    (#[trigger] held.take(n + 1)[k]).0@,
                ) && heads(there.elements[held.take(n + 1)[k].0@], kept[k]) by {
                    if k < n {
                        assert(held.take(n)[k] == held[k]);
                        assert(held[k].0@ != held[n].0@);
                    }
                }
                assert(holding(there, held.take(n + 1), kept));
            }
            lemma_wrap(w, holds, name, inside, mapped, first, r, here, kept[n], v);
        }
    }
}

/// With no name left to hold, the result is right everywhere.
proof fn lemma_wrapped_all(
    w: World,
    at: Scope,
    kept: Seq<Value>,
    v: Value,
    body: Term,
    r: Term,
    held: Seq<(String, Term)>,
)
    requires
        wraps(body, r, held, 0),
        premises(w, body, held, at, kept, v),
    ensures
        stays_worth(w, r, at, v),
{
    assert(right_under(w, r, held.take(0), at, kept, v));
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, r, here, v) by {
        assert(holding(here, held.take(0), kept));
    }
}

/// A call has the shape of a term.
proof fn lemma_call_plain(of: Term, name: Text, args: formal::Json)
    requires
        of.formal() == call_json(name, args),
    ensures
        plainly(of.formal()),
{
    letters!["call" "args" "row"];
    let members = seq![("call"@, formal::Json::Str(name)), ("args"@, args)];
    lemma_under(members, "row"@, -1);
}

} // verus!
/// The place of the first of a list.
#[verus_verify]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> x == means::Term::Const(Value::Int(0)),
)]
fn first() -> Term {
    let r = Term::constant(Constant::Int(0));
    proof! { lemma_zero(r); }
    r
}

verus! {

/// The constant 0 is read as 0.
proof fn lemma_zero(r: Term)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Const(v)
                && crate::made::constant_says(Constant::Int(0).says(), v)),
    ensures
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> x == means::Term::Const(Value::Int(0)),
{
}

} // verus!

#[cfg(test)]
mod tests {
    use opentide_core::ByteSpan;
    use opentide_mir::Kind as Is;

    use super::{first, mapped_one, name_of};
    use crate::form::{Constant, Term, under};

    #[test]
    fn an_element_is_named_by_the_digits_of_its_place() {
        assert_eq!(name_of(0), "once0");
        assert_eq!(name_of(12), "once12");
    }

    /// The first of a list of one argument, mapped, is that list.
    #[test]
    fn the_list_of_a_held_result_is_the_one_it_is_the_first_of() {
        let source = Term::call("list", vec![Term::text("a")]);
        let mapped = Term::call("list_map", vec![source])
            .with("as", "v")
            .with("do", Term::element("v"));
        let result = Term::call("get", vec![mapped, first()]);
        let list = mapped_one(result.draft());
        let call = list.as_ref().and_then(|list| under(list, "call"));
        assert!(matches!(call.map(|call| &call.kind), Some(Is::Str(name)) if name == "list_map"));
        let other = Term::call("get", vec![Term::element("v"), first()]);
        assert!(mapped_one(other.draft()).is_none());
    }

    /// The first of a mapped list of one argument.
    fn of_one(index: Term) -> Term {
        let source = Term::call("list", vec![Term::text("a")]);
        let mapped = Term::call("list_map", vec![source])
            .with("as", "v")
            .with("do", Term::element("v"));
        Term::call("get", vec![mapped, index])
    }

    #[test]
    fn a_list_keeps_the_place_of_the_term_it_is_taken_from() {
        let placed = of_one(first()).at(ByteSpan { start: 1, end: 2 }, &[]);
        let list = mapped_one(placed.draft());
        assert!(list.is_some_and(|list| under(&list, "at").is_some()));
    }

    /// A term that says more than its function, its arguments and its place, or
    /// whose second argument is not the plain 0, is left as it is.
    #[test]
    fn a_term_that_says_more_keeps_its_own_list() {
        let each = of_one(first()).with("lists", "each");
        assert!(mapped_one(each.draft()).is_none());
        let second = of_one(Term::constant(Constant::Int(1)));
        assert!(mapped_one(second.draft()).is_none());
        let placed = of_one(first().at(ByteSpan { start: 1, end: 2 }, &[]));
        assert!(mapped_one(placed.draft()).is_none());
    }
}
