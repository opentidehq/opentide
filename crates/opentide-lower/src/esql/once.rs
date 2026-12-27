//! An argument that a function writes several times, written once where it is
//! large: a list of one element is mapped to the result, and the element is a
//! list of the argument, so that one without a value has a result too. A query
//! with such calls inside each other would else double with each.
//!
//! What is proved: [`bound`] over what [`held`] gives has the value that the
//! result has over the arguments themselves, also for one without a value.
//! [`held_as`] says what `held` gives and [`lemma_held`] what that is worth;
//! `bound`'s own contract takes a result that is right wherever the elements
//! hold what is held.

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, present};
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

use super::value::Val;
#[cfg(verus_keep_ghost)]
use crate::called::lemma_calls;
use crate::fill::{MOST_COPIED, is_small};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, each as each_formal, lemma_call, lemma_read_term, lemma_there, lemma_under, plainly,
    put_in, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_each, lemma_plain_gives, worth};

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

/// The list that the element of a held argument holds, as JSON writes the term
/// that is mapped over.
pub open spec fn mapped_json(of: formal::Json) -> formal::Json {
    call_json("list"@, formal::Json::List(seq![call_json("list"@, formal::Json::List(seq![of]))]))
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

/// Whether a scope has what is held: under each name the list of its value.
pub open spec fn holding(here: Scope, held: Seq<(String, Term)>, values: Seq<Value>) -> bool {
    forall|k: int|
        0 <= k < held.len() ==> here.elements.contains_key((#[trigger] held[k]).0@)
            && here.elements[held[k].0@] == listed_one(values[k])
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
            assert(here.elements[held[k].0@] == listed_one(values[i]));
            lemma_element_get(w, once_name(i), r[i].term, here, values[i]);
        }
    }
    kept
}

/// The first of the element is the value in its list, `missing` of none.
#[verifier::spinoff_prover]
proof fn lemma_element_get(w: World, name: Text, r: Term, at: Scope, v: Value)
    requires
        got(r, name),
        at.elements.contains_key(name),
        at.elements[name] == listed_one(v),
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
            lemma_read_plainly(w, xs[0], here.part(0), listed_one(v));
            lemma_read_plainly(w, xs[1], here.part(1), Value::Int(0));
            assert(each_of(0) == Ok::<Value, Stop>(listed_one(v)));
            assert(each_of(1) == Ok::<Value, Stop>(Value::Int(0)));
            assert(each(2, each_of)->Ok_0 =~= seq![listed_one(v), Value::Int(0)]);
            reveal(call);
            reveal(function);
            lemma_listed(v);
        }
    }
}

/// A constant or an element has its value.
proof fn lemma_read_plainly(w: World, x: means::Term, at: Scope, v: Value)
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

/// It is no constant and no column.
pub(crate) open spec fn unvalued(of: Term) -> bool {
    get(of.formal(), "const"@) is None && get(of.formal(), "field"@) is None
}

/// A call is no constant and no column.
proof fn lemma_no_value(name: Text, args: formal::Json)
    ensures
        get(call_json(name, args), "const"@) is None,
        get(call_json(name, args), "field"@) is None,
{
    reveal_strlit("const");
    reveal_strlit("field");
    reveal_strlit("call");
    reveal_strlit("args");
    lemma_calls(name, args);
    assert("const"@[0] != "call"@[1] && "const"@.len() != "args"@.len());
    assert("field"@[0] != "call"@[0] && "field"@[0] != "args"@[0]);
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
/// value, where the result has it with the list of the argument in the element.
proof fn lemma_wrap(
    w: World,
    of: Term,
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
        stays_worth(w, of, at, kept),
        exists|named: formal::Json|
            {
                &&& #[trigger] put_in(
                    call_json("list_map"@, formal::Json::List(seq![mapped_json(of.formal())])),
                    "as"@,
                    formal::Json::Str(name),
                    named,
                )
                &&& put_in(named, "do"@, body.formal(), mapped)
            },
        forall|x: means::Term| #[trigger]
            says_term(first.formal(), x) ==> x == means::Term::Const(Value::Int(0)),
        r.formal() == call_json("get"@, formal::Json::List(seq![mapped, first.formal()])),
        forall|here: Scope|
            #![trigger worth(w, body, here, v)]
            elsewhere(here, at) && here.elements == at.elements.insert(name, listed_one(kept))
                ==> worth(w, body, here, v),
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
            lemma_wrap_at(w, of, name, body, mapped, first, x, at, here, kept, v, r);
        }
    }
}

/// The same of one reading at one place.
#[verifier::spinoff_prover]
proof fn lemma_wrap_at(
    w: World,
    of: Term,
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
        stays_worth(w, of, at, kept),
        exists|named: formal::Json|
            {
                &&& #[trigger] put_in(
                    call_json("list_map"@, formal::Json::List(seq![mapped_json(of.formal())])),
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
        forall|there: Scope|
            #![trigger worth(w, body, there, v)]
            elsewhere(there, at) && there.elements == at.elements.insert(name, listed_one(kept))
                ==> worth(w, body, there, v),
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
    let holds = call_json("list"@, formal::Json::List(seq![of.formal()]));
    let listed = mapped_json(of.formal());
    let (make, ys) = lemma_map_read(name, listed, body.formal(), mapped, m);
    let y = ys[0];
    assert(listed == call_json("list"@, formal::Json::List(seq![holds])));
    lemma_named("list"@, seq![holds], y);
    let zs = lemma_read_of("list"@, seq![holds], y);
    let z = zs[0];
    assert(says_term(seq![holds][0], zs[0]));
    lemma_named("list"@, seq![of.formal()], z);
    let os = lemma_read_of("list"@, seq![of.formal()], z);
    let o = os[0];
    assert(says_term(seq![of.formal()][0], os[0]));

    let get_of = means::Function::Get;
    assert(x == means::Term::Call(get_of, xs, false));
    let map_of = m->Call_0;
    assert(m == means::Term::Call(map_of, ys, false));
    let list_of = means::Function::List;
    assert(y == means::Term::Call(list_of, zs, false));
    assert(z == means::Term::Call(list_of, os, false));

    let get_of = means::Function::Get;
    assert(x == means::Term::Call(get_of, xs, false));
    let map_of = m->Call_0;
    assert(m == means::Term::Call(map_of, ys, false));
    let list_of = means::Function::List;
    assert(y == means::Term::Call(list_of, zs, false));
    assert(z == means::Term::Call(list_of, os, false));

    let in_m = here.part(0);
    let in_y = in_m.part(0);
    assert(os =~= seq![o]);
    assert(zs =~= seq![z]);
    lemma_lists_value(w, of, o, at, in_y, kept, y, z, zs, os);
    lemma_map_value(w, name, body, m, ys, map_of, make, at, in_m, kept, v);

    // Its first.
    lemma_call_term(w, get_of, xs, false, here);
    let at_x = nth_term(w, xs, here);
    lemma_each(2, at_x);
    lemma_read_plainly(w, xs[1], here.part(1), Value::Int(0));
    assert(term(w, m, here.part(0)) == Ok::<Value, Stop>(listed_one(v)));
    assert(at_x(0) == Ok::<Value, Stop>(listed_one(v)));
    assert(at_x(1) == Ok::<Value, Stop>(Value::Int(0)));
    assert(each(2, at_x)->Ok_0 =~= seq![listed_one(v), Value::Int(0)]);
    reveal(call);
    reveal(function);
    lemma_listed(v);
}

/// `list` of the list of the argument is one value: that list.
#[verifier::spinoff_prover]
proof fn lemma_lists_value(
    w: World,
    of: Term,
    o: means::Term,
    at: Scope,
    in_y: Scope,
    kept: Value,
    y: means::Term,
    z: means::Term,
    zs: Seq<means::Term>,
    os: Seq<means::Term>,
)
    requires
        stays_worth(w, of, at, kept),
        says_term(of.formal(), o),
        elsewhere(in_y, at),
        os == seq![o],
        zs == seq![z],
        y == means::Term::Call(means::Function::List, zs, false),
        z == means::Term::Call(means::Function::List, os, false),
    ensures
        term(w, y, in_y) == Ok::<Value, Stop>(Value::List(seq![listed_one(kept)])),
{
    let list_of = means::Function::List;
    let in_z = in_y.part(0);
    let in_o = in_z.part(0);
    assert(elsewhere(in_o, at));
    assert(worth(w, of, in_o, kept));
    assert(gives(w, o, in_o, kept));
    assert(term(w, o, in_o) == Ok::<Value, Stop>(kept)) by {
        reveal(gives);
        assert(alike(in_o, in_o));
    }
    lemma_call_term(w, list_of, os, false, in_z);
    let at_o = nth_term(w, os, in_z);
    lemma_each(1, at_o);
    assert(at_o(0) == Ok::<Value, Stop>(kept));
    assert(each(os.len(), at_o)->Ok_0 =~= seq![kept]);
    assert(term(w, z, in_z) == Ok::<Value, Stop>(listed_one(kept))) by {
        reveal(call);
        reveal(function);
    }
    lemma_call_term(w, list_of, zs, false, in_y);
    let at_z = nth_term(w, zs, in_y);
    lemma_each(1, at_z);
    assert(at_z(0) == Ok::<Value, Stop>(listed_one(kept)));
    assert(each(zs.len(), at_z)->Ok_0 =~= seq![listed_one(kept)]);
    lemma_listed(listed_one(kept));
    reveal(call);
    reveal(function);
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
    kept: Value,
    v: Value,
)
    requires
        ys.len() == 1,
        m == means::Term::Call(map_of, ys, false),
        map_of == (means::Function::ListMap { name, make }),
        says_term(body.formal(), *make),
        elsewhere(in_m, at),
        in_m.elements == at.elements,
        term(w, ys[0], in_m.part(0)) == Ok::<Value, Stop>(Value::List(seq![listed_one(kept)])),
        forall|there: Scope|
            #![trigger worth(w, body, there, v)]
            elsewhere(there, at) && there.elements == at.elements.insert(name, listed_one(kept))
                ==> worth(w, body, there, v),
    ensures
        term(w, m, in_m) == Ok::<Value, Stop>(listed_one(v)),
{
    let items = seq![listed_one(kept)];
    lemma_call_term(w, map_of, ys, false, in_m);
    let at_y = nth_term(w, ys, in_m);
    lemma_each(1, at_y);
    assert(at_y(0) == Ok::<Value, Stop>(Value::List(items)));
    assert(each(ys.len(), at_y)->Ok_0 =~= seq![Value::List(items)]);
    let inner = inner_of(w, map_of, in_m.part(1));
    let bound_at = in_m.part(1).element(0, name, listed_one(kept));
    assert(elsewhere(bound_at, at));
    assert(bound_at.elements =~= at.elements.insert(name, listed_one(kept)));
    assert(worth(w, body, bound_at, v));
    assert(gives(w, *make, bound_at, v));
    assert(term(w, *make, bound_at) == Ok::<Value, Stop>(v)) by {
        reveal(gives);
        assert(alike(bound_at, bound_at));
    }
    assert(inner(0, listed_one(kept)) == term(w, *make, bound_at));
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

/// The name of the element of the argument at a place.
/// It is its digits after `once`, which `std` writes and Verus does not say.
// unproved(library): the digits `to_string` writes.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == once_name(place as int),
)]
fn name_of(place: usize) -> String {
    let mut name = String::from("once");
    name.push_str(&place.to_string());
    name
}

} // verus!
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
        if of[i].term.as_constant().is_none() && !is_small(of[i].term.draft(), MOST_COPIED) {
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
            let one = vec![of];
            proof! { assert(one@ =~= seq![argument]); }
            let holds = Term::call("list", one);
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
                lemma_one_of_them(argument);
                lemma_one_of_them(held_list);
                lemma_one_of_them(outer_list);
                assert(mapped_first.formal() == call_json(
                    "list_map"@,
                    formal::Json::List(seq![mapped_json(argument.formal())]),
                ));
                assert(put_in(
                    call_json(
                        "list_map"@,
                        formal::Json::List(seq![mapped_json(argument.formal())]),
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
        put_in(
            call_json("list_map"@, formal::Json::List(seq![mapped_json(held[n].1.formal())])),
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
        let of = held[n].1;
        assert forall|here: Scope|
            #![trigger worth(w, r, here, v)]
            elsewhere(here, at) && holding(here, held.take(n), kept) implies worth(
            w,
            r,
            here,
            v,
        ) by {
            assert(stays_worth(w, held[n].1, at, kept[n]));
            assert forall|there: Scope| #[trigger] elsewhere(there, here) implies worth(
                w,
                of,
                there,
                kept[n],
            ) by {
                assert(elsewhere(there, at));
            }
            assert forall|there: Scope|
                #![trigger worth(w, inside, there, v)]
                elsewhere(there, here) && there.elements == here.elements.insert(
                    name,
                    listed_one(kept[n]),
                ) implies worth(w, inside, there, v) by {
                assert(elsewhere(there, at));
                assert forall|k: int|
                    0 <= k < held.take(n + 1).len() implies there.elements.contains_key(
                    (#[trigger] held.take(n + 1)[k]).0@,
                ) && there.elements[held.take(n + 1)[k].0@] == listed_one(kept[k]) by {
                    if k < n {
                        assert(held.take(n)[k] == held[k]);
                        assert(held[k].0@ != held[n].0@);
                    }
                }
                assert(holding(there, held.take(n + 1), kept));
            }
            lemma_wrap(w, of, name, inside, mapped, first, r, here, kept[n], v);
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
    use super::name_of;

    #[test]
    fn an_element_is_named_by_the_digits_of_its_place() {
        assert_eq!(name_of(0), "once0");
        assert_eq!(name_of(12), "once12");
    }
}
