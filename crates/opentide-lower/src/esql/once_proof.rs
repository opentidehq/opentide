//! Verus: the list that `once::mapped_one` takes out of a term begins with the
//! term's value. The term is read from the list's reading, so what stops the one
//! from being read stops the other.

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
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::once::{heads, lemma_get_call, lemma_read_plainly, stays_heads};
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_read_term, put_in, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::filled::stays_worth;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_each, worth};

/// The names of keys and functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// What the last member of a name is under is one of the members.
proof fn lemma_has_member(of: Seq<(Text, formal::Json)>, name: Text) -> (i: int)
    requires
        member(of, name) is Some,
    ensures
        0 <= i < of.len(),
        of[i].0 == name,
    decreases of.len(),
{
    if of.last().0 == name {
        of.len() - 1
    } else {
        lemma_has_member(of.drop_last(), name)
    }
}

/// An object with no key but these has nothing under another.
proof fn lemma_no_member(j: formal::Json, keys: Seq<Text>, name: Text)
    requires
        form::exactly(j, keys),
        !keys.contains(name),
    ensures
        get(j, name) is None,
{
    reveal(form::exactly);
    if get(j, name) is Some {
        let i = lemma_has_member(j->Object_0, name);
    }
}

/// The function that a call of `list`, `get` or `list_map` is read as.
proof fn lemma_function_of(r: form::Readers, j: formal::Json, name: Text)
    requires
        get(j, "call"@) == Some(formal::Json::Str(name)),
        name == "list"@ || name == "get"@ || name == "list_map"@,
    ensures
        form::function_form(r, j) == if name == "list_map"@ {
            form::list_map_form(r, j)
        } else if name == "list"@ {
            form::plain(j, means::Function::List)
        } else {
            form::plain(j, means::Function::Get)
        },
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode" "hex_decode" "hash"];
    reveal(form::function_form);
}

/// A term with a `call` is read as a call, so it has no `field` and no `const`.
proof fn lemma_read_call(r: form::Readers, j: formal::Json, x: means::Term)
    requires
        form::term_form(r, j) == Some(x),
        get(j, "call"@) is Some,
    ensures
        x matches means::Term::Call(f, _, _) && form::function_form(r, j) == Some(f),
        x matches means::Term::Call(_, xs, _) && form::need(
            j,
            "args"@,
            |v: formal::Json| form::all_of(v, r.term),
        ) == Some(xs),
        get(j, "field"@) is None,
        get(j, "const"@) is None,
{
    reveal(form::term_form);
    reveal(form::only);
    letters!["call" "field" "of" "const" "type" "from" "at" "via" "written"];
    let around = seq!["at"@, "via"@, "written"@];
    if get(j, "field"@) is Some {
        let keys = seq!["field"@, "of"@] + around;
        assert(!keys.contains("call"@)) by {
            assert forall|i: int| 0 <= i < keys.len() implies keys[i] != "call"@ by {
                assert(keys[i].len() != 4 || keys[i][0] != 'c');
            }
        }
        if form::exactly(j, keys) {
            lemma_no_member(j, keys, "call"@);
        }
    } else if get(j, "const"@) is Some {
        let keys = seq!["const"@, "type"@, "from"@] + around;
        assert(!keys.contains("call"@)) by {
            assert forall|i: int| 0 <= i < keys.len() implies keys[i] != "call"@ by {
                assert(keys[i].len() != 4 || keys[i][0] != 'c');
            }
        }
        if form::exactly(j, keys) {
            lemma_no_member(j, keys, "call"@);
        }
    }
}

/// A `list_map` without its place is read as it was with it.
proof fn lemma_unplaced(
    r: form::Readers,
    list: formal::Json,
    place: formal::Json,
    out: formal::Json,
    x: means::Term,
)
    requires
        get(list, "call"@) == Some(formal::Json::Str("list_map"@)),
        get(list, "at"@) is None,
        put_in(list, "at"@, place, out),
        form::term_form(r, out) == Some(x),
    ensures
        form::term_form(r, list) == Some(x),
{
    letters!["call" "args" "at" "as" "do" "lists" "field" "const" "via" "written" "list_map"];
    assert(get(out, "call"@) == get(list, "call"@));
    assert(get(out, "args"@) == get(list, "args"@));
    assert(get(out, "as"@) == get(list, "as"@));
    assert(get(out, "do"@) == get(list, "do"@));
    assert(get(out, "lists"@) == get(list, "lists"@));
    assert(get(out, "field"@) == get(list, "field"@)) by {
        assert("field"@.len() != "at"@.len());
    }
    assert(get(out, "const"@) == get(list, "const"@)) by {
        assert("const"@.len() != "at"@.len());
    }
    assert(get(out, "via"@) == get(list, "via"@)) by {
        assert("via"@[0] != "at"@[0]);
    }
    assert(get(out, "written"@) == get(list, "written"@));
    lemma_read_call(r, out, x);
    lemma_function_of(r, out, "list_map"@);
    lemma_function_of(r, list, "list_map"@);
    reveal(form::list_map_form);
    reveal(form::only);
    assert(form::list_map_form(r, list) == form::list_map_form(r, out));
    reveal(form::term_form);
}

/// An object whose one key is `const`, with 0 under it, is read as 0.
proof fn lemma_zero_read(r: form::Readers, place: formal::Json)
    requires
        get(place, "const"@) == Some(formal::Json::Int(0)),
        form::exactly(place, seq!["const"@]),
    ensures
        form::term_form(r, place) == Some(means::Term::Const(Value::Int(0))),
{
    letters!["const" "type" "from" "field" "at" "via" "written"];
    let keys = seq!["const"@];
    assert forall|name: Text| name != "const"@ implies #[trigger] get(place, name) is None by {
        assert(!keys.contains(name));
        lemma_no_member(place, keys, name);
    }
    assert("field"@[0] != "const"@[0]);
    assert("type"@.len() != "const"@.len());
    assert("from"@.len() != "const"@.len());
    assert("at"@.len() != "const"@.len());
    assert("via"@.len() != "const"@.len());
    assert("written"@.len() != "const"@.len());
    let all = seq!["const"@, "type"@, "from"@] + seq!["at"@, "via"@, "written"@];
    assert(form::exactly(place, all)) by {
        reveal(form::exactly);
        let of = place->Object_0;
        assert forall|i: int| 0 <= i < of.len() implies all.contains((#[trigger] of[i]).0) by {
            assert(keys.contains(of[i].0));
            assert(all[0] == of[i].0);
        }
    }
    reveal(form::term_form);
    reveal(form::only);
    reveal(form::constant);
}

/// What reads the list that [`super::once::mapped_one`] gives reads the term it
/// was taken from, as the first of that list.
#[verifier::spinoff_prover]
proof fn lemma_mapped_read(
    of: formal::Json,
    list: formal::Json,
    place: formal::Json,
    source: formal::Json,
    out: formal::Json,
    x: means::Term,
) -> (whole: means::Term)
    requires
        get(of, "call"@) == Some(formal::Json::Str("get"@)),
        get(of, "args"@) == Some(formal::Json::List(seq![list, place])),
        form::exactly(of, seq!["call"@, "args"@, "at"@]),
        get(place, "const"@) == Some(formal::Json::Int(0)),
        form::exactly(place, seq!["const"@]),
        get(list, "call"@) == Some(formal::Json::Str("list_map"@)),
        get(list, "args"@) == Some(formal::Json::List(seq![source])),
        get(source, "call"@) == Some(formal::Json::Str("list"@)),
        get(of, "at"@) matches Some(at) ==> get(list, "at"@) is None && put_in(
            list,
            "at"@,
            at,
            out,
        ),
        get(of, "at"@) is None ==> out == list,
        says_term(out, x),
    ensures
        says_term(of, whole),
        whole == means::Term::Call(
            means::Function::Get,
            seq![x, means::Term::Const(Value::Int(0))],
            false,
        ),
        x matches means::Term::Call(f, xs, _) && f is ListMap && xs.len() == 1 && (
        xs[0] matches means::Term::Call(g, _, _) && g == means::Function::List),
{
    letters!["call" "args" "lists" "at" "via" "written" "field" "const" "list" "list_map" "get"];
    let deep = lemma_read_term(out, x);
    let r = form::readers(deep);
    assert(get(out, "call"@) == get(list, "call"@) && get(out, "args"@) == get(list, "args"@)) by {
        assert("call"@.len() != "at"@.len() && "args"@.len() != "at"@.len());
    }
    lemma_read_call(r, out, x);
    lemma_function_of(r, out, "list_map"@);
    let xs = x->Call_1;
    assert(seq![source][0] == source);
    assert((r.term)(source) is Some && xs.len() == 1 && xs[0] == (r.term)(source)->0);
    reveal(form::readers);
    assert(deep > 0);
    let inner = form::readers((deep - 1) as nat);
    assert(form::term_form(inner, source) == Some(xs[0]));
    lemma_read_call(inner, source, xs[0]);
    lemma_function_of(inner, source, "list"@);
    assert(x->Call_0 is ListMap) by {
        reveal(form::list_map_form);
    }
    if get(of, "at"@) is Some {
        lemma_unplaced(r, list, get(of, "at"@)->0, out, x);
    }
    assert(form::term_form(r, list) == Some(x));
    lemma_zero_read(r, place);
    let zero = means::Term::Const(Value::Int(0));
    let whole = means::Term::Call(means::Function::Get, seq![x, zero], false);
    let up = form::readers(deep + 1);
    assert((up.term)(list) == Some(x));
    assert((up.term)(place) == Some(zero));
    // The keys of the term are those of a call.
    let around = seq!["at"@, "via"@, "written"@];
    let allowed = form::call_keys(Seq::empty()) + around;
    let given = seq!["call"@, "args"@, "at"@];
    assert(form::exactly(of, allowed)) by {
        reveal(form::exactly);
        let members = of->Object_0;
        assert forall|i: int| 0 <= i < members.len() implies allowed.contains(
            (#[trigger] members[i]).0,
        ) by {
            assert(given.contains(members[i].0));
            let k = choose|k: int| 0 <= k < given.len() && given[k] == members[i].0;
            if k == 0 {
                assert(allowed[0] == members[i].0);
            } else if k == 1 {
                assert(allowed[1] == members[i].0);
            } else {
                assert(allowed[3] == members[i].0);
            }
        }
    }
    assert forall|name: Text| #[trigger] given.contains(name) || get(of, name) is None by {
        if !given.contains(name) {
            lemma_no_member(of, given, name);
        }
    }
    assert(!given.contains("via"@) && !given.contains("written"@) && !given.contains("lists"@)
        && !given.contains("field"@) && !given.contains("const"@)) by {
        assert forall|i: int| 0 <= i < given.len() implies given[i] != "via"@ && given[i]
            != "written"@ && given[i] != "lists"@ && given[i] != "field"@ && given[i]
            != "const"@ by {
            assert(given[i].len() == 4 || given[i].len() == 2);
            assert("call"@[0] != "via"@[0]);
        }
    }
    // Its place is one, as the list's is.
    assert(get(of, "at"@) matches Some(at) ==> form::is_span(at)) by {
        reveal(form::list_map_form);
        reveal(form::only);
    }
    lemma_function_of(up, of, "get"@);
    reveal(form::only);
    assert(form::function_form(up, of) == Some(means::Function::Get));
    let written = seq![list, place];
    assert(form::all_of(formal::Json::List(written), up.term) == Some(seq![x, zero])) by {
        assert forall|i: int| 0 <= i < written.len() implies (up.term)(
            #[trigger] written[i],
        ) is Some by {
            assert(i == 0 || i == 1);
        }
        assert(written.map_values(|v: formal::Json| (up.term)(v)->0) =~= seq![x, zero]);
    }
    assert(form::term_form(up, of) == Some(whole)) by {
        reveal(form::term_form);
    }
    assert(says_term(of, whole)) by {
        reveal(says_term);
        assert((form::readers(deep + 2).term)(of) == Some(whole));
    }
    whole
}

/// Where the first of a mapped list has a value, the list begins with it.
#[verifier::spinoff_prover]
proof fn lemma_mapped_value(w: World, x: means::Term, whole: means::Term, here: Scope, v: Value)
    requires
        x matches means::Term::Call(f, xs, _) && f is ListMap && xs.len() == 1 && (
        xs[0] matches means::Term::Call(g, _, _) && g == means::Function::List),
        whole == means::Term::Call(
            means::Function::Get,
            seq![x, means::Term::Const(Value::Int(0))],
            false,
        ),
        term(w, whole, here) == Ok::<Value, Stop>(v),
    ensures
        term(w, x, here.part(0)) matches Ok(u) && heads(u, v),
{
    let get_of = means::Function::Get;
    let ys = seq![x, means::Term::Const(Value::Int(0))];
    lemma_call_term(w, get_of, ys, false, here);
    let at_whole = nth_term(w, ys, here);
    lemma_each(2, at_whole);
    let values = each(2, at_whole)->Ok_0;
    assert(at_whole(0) == Ok::<Value, Stop>(values[0]));
    assert(at_whole(1) == Ok::<Value, Stop>(values[1]));
    lemma_read_plainly(w, ys[1], here.part(1), Value::Int(0));
    let u = values[0];
    assert(values =~= seq![u, Value::Int(0)]);
    // What is mapped over is a list, and so is what it is mapped to.
    let (f, xs, lists) = (x->Call_0, x->Call_1, x->Call_2);
    let stands = here.part(0);
    lemma_call_term(w, f, xs, lists, stands);
    let at_x = nth_term(w, xs, stands);
    lemma_each(1, at_x);
    let sources = each(1, at_x)->Ok_0;
    let (g, zs, others) = (xs[0]->Call_0, xs[0]->Call_1, xs[0]->Call_2);
    lemma_call_term(w, g, zs, others, stands.part(0));
    assert(at_x(0) == Ok::<Value, Stop>(sources[0]));
    assert(sources[0] is List) by {
        reveal(call);
    }
    assert(sources =~= seq![sources[0]]);
    assert(u is List) by {
        reveal(call);
        reveal(function);
    }
    lemma_get_call(w.env, u, inner_of(w, get_of, here.part(2)));
}

/// The list of one argument, mapped, begins with the value of the term that is
/// its first, wherever the list stands.
pub(super) proof fn lemma_mapped_one(
    of: formal::Json,
    list: formal::Json,
    place: formal::Json,
    source: formal::Json,
    out: formal::Json,
)
    requires
        get(of, "call"@) == Some(formal::Json::Str("get"@)),
        get(of, "args"@) == Some(formal::Json::List(seq![list, place])),
        form::exactly(of, seq!["call"@, "args"@, "at"@]),
        get(place, "const"@) == Some(formal::Json::Int(0)),
        form::exactly(place, seq!["const"@]),
        get(list, "call"@) == Some(formal::Json::Str("list_map"@)),
        get(list, "args"@) == Some(formal::Json::List(seq![source])),
        get(source, "call"@) == Some(formal::Json::Str("list"@)),
        get(of, "at"@) matches Some(at) ==> get(list, "at"@) is None && put_in(
            list,
            "at"@,
            at,
            out,
        ),
        get(of, "at"@) is None ==> out == list,
    ensures
        forall|w: World, whole: Term, at: Scope, v: Value|
            whole.formal() == of && #[trigger] stays_worth(w, whole, at, v) ==> stays_heads(
                w,
                out,
                at,
                v,
            ),
{
    assert forall|w: World, whole: Term, at: Scope, v: Value|
        whole.formal() == of && #[trigger] stays_worth(w, whole, at, v) implies stays_heads(
        w,
        out,
        at,
        v,
    ) by {
        assert forall|here: Scope, x: means::Term|
            #![trigger says_term(out, x), crate::told::filled::elsewhere(here, at)]
            crate::told::filled::elsewhere(here, at) && says_term(out, x) implies (term(
            w,
            x,
            here.part(0),
        ) matches Ok(u) && heads(u, v)) by {
            let read = lemma_mapped_read(of, list, place, source, out, x);
            assert(worth(w, whole, here, v));
            assert(gives(w, read, here, v));
            assert(term(w, read, here) == Ok::<Value, Stop>(v)) by {
                reveal(gives);
                assert(crate::told::alike(here, here));
            }
            lemma_mapped_value(w, x, read, here, v);
        }
    }
}

} // verus!
