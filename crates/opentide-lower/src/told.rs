//! What a predicate of a module tells of a row: the shared part of each
//! language's proof, for its connectives and its tests.
//!
//! A language says what holds as a `bool`, and the proof shows that the module's
//! predicate is true exactly then (`tells`). One that is false and one that is
//! unknown are the same to a filter, so a language whose conditions have two
//! values says no more; one that has three states its own third.
//!
//! Only ghost code: a normal build has none of it, but for the check that a
//! template is tidy (`filled`).
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get as canonical_get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Ask, Env, Fate, Reply, RunId, Scope, Site, Stop, Table, Tuple, each, each_row, is_order,
    picked, taken,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{filter_is, keep_is, saying};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{admits, must_agree};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    call, function, get, some_list, some_missing, sorted, type_name,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    By, Group, Groups, KeyedBy, Placed, RowKey, all_rows, as_keys, as_ordered, choices,
    different_keys, grouped_by, in_picked_order, joined_by, keys_of, lacks, ordered, passing,
    place_of, places, product, read_all, row_keys, those, times_in, with_row,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{
    World, keyed, ordering, over_elements, pred, reads, reply, table, term, visible,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{
    inner_of, lemma_arguments, lemma_bool, lemma_box, lemma_call, lemma_const, lemma_element,
    lemma_field, lemma_open_pred, lemma_pred, lemma_run, nth_argument, nth_pred, nth_term,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, lemma_compared_plain, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, all, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Key, Order, Record, Text, Value, column, leaves, listed, one, own,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{
    Case, Depends, Elements, KeepTies, OnFailure, PastKeep, Quantor, Repeats, WordPart,
};
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::clock::{lemma_length, lemma_time};
#[cfg(verus_keep_ghost)]
use crate::form::{Choice, Constant, Op, Predicate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, case_says, constant_says, each_says, op_says, plainly, says,
    says_function, says_term,
};

#[cfg(verus_keep_ghost)]
pub mod algebra;
#[cfg(verus_keep_ghost)]
pub mod applied;
#[cfg(verus_keep_ghost)]
pub mod arranged;
#[cfg(verus_keep_ghost)]
pub mod asked;
#[cfg(verus_keep_ghost)]
pub mod besides;
#[cfg(verus_keep_ghost)]
pub mod best;
#[cfg(verus_keep_ghost)]
pub mod deduped;
#[cfg(verus_keep_ghost)]
pub mod doubles;
#[cfg(verus_keep_ghost)]
pub mod either;
#[cfg(verus_keep_ghost)]
pub mod ends;
#[cfg(verus_keep_ghost)]
pub mod exact;
#[cfg(verus_keep_ghost)]
pub mod expanded;
#[cfg(verus_keep_ghost)]
pub mod fields;
pub mod filled;
#[cfg(verus_keep_ghost)]
pub mod firsts;
#[cfg(verus_keep_ghost)]
pub mod firsts_of_one;
#[cfg(verus_keep_ghost)]
pub mod folded;
#[cfg(verus_keep_ghost)]
pub mod groups;
#[cfg(verus_keep_ghost)]
pub mod joined;
#[cfg(verus_keep_ghost)]
pub mod keyed;
#[cfg(verus_keep_ghost)]
pub mod lists;
#[cfg(verus_keep_ghost)]
pub mod lookup;
#[cfg(verus_keep_ghost)]
pub mod many;
#[cfg(verus_keep_ghost)]
pub mod met;
#[cfg(verus_keep_ghost)]
pub mod orders;
#[cfg(verus_keep_ghost)]
pub mod outcomes;
#[cfg(verus_keep_ghost)]
pub mod partitioned;
#[cfg(verus_keep_ghost)]
pub mod parts;
#[cfg(verus_keep_ghost)]
pub mod passing;
#[cfg(verus_keep_ghost)]
pub mod pending;
#[cfg(verus_keep_ghost)]
pub mod plans;
#[cfg(verus_keep_ghost)]
pub mod repeated;
#[cfg(verus_keep_ghost)]
pub mod rows;
#[cfg(verus_keep_ghost)]
pub mod sequences;
#[cfg(verus_keep_ghost)]
pub mod unordered;
#[cfg(verus_keep_ghost)]
pub mod windowed;
#[cfg(verus_keep_ghost)]
pub mod windows;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether the same can be read in two places of a module.
pub open spec fn alike(a: Scope, b: Scope) -> bool {
    a.row == b.row && a.of == b.of && a.params == b.params && a.elements == b.elements
}

/// Whether a predicate always gives a truth value, true exactly when `holds`,
/// wherever in the module it stands. One that stops its row or its run tells
/// nothing: a row lost that way would be a wrong translation nobody sees.
#[verifier::opaque]
pub open spec fn tells(w: World, p: means::Predicate, at: Scope, holds: bool) -> bool {
    forall|here: Scope| #[trigger]
        alike(here, at) ==> (pred(w, p, here) matches Ok(t) && (t is True <==> holds))
}

/// Whether a term always has this value, in the same way.
#[verifier::opaque]
pub open spec fn gives(w: World, x: means::Term, at: Scope, v: Value) -> bool {
    forall|here: Scope| #[trigger] alike(here, at) ==> (term(w, x, here) matches Ok(u) && u == v)
}

/// What each of some has, where none of them stops the run.
pub proof fn lemma_each<T>(n: nat, f: spec_fn(int) -> Fate<T>)
    ensures
        each(n, f) matches Ok(of) ==> of.len() == n && forall|i: int|
            0 <= i < n ==> f(i) == Ok::<T, _>(#[trigger] of[i]),
        (forall|i: int| 0 <= i < n ==> (#[trigger] f(i)) is Ok) ==> each(n, f) is Ok,
    decreases n,
{
    if n > 0 {
        lemma_each((n - 1) as nat, f);
    }
}

/// `all` holds when each of its parts does.
pub proof fn lemma_all_tells(w: World, ps: Seq<means::Predicate>, at: Scope, hold: Seq<bool>)
    requires
        ps.len() == hold.len(),
        forall|i: int| 0 <= i < ps.len() ==> tells(w, #[trigger] ps[i], at, hold[i]),
    ensures
        tells(w, means::Predicate::All(ps), at, forall|i: int| 0 <= i < hold.len() ==> hold[i]),
{
    reveal(tells);
    let holds = forall|i: int| 0 <= i < hold.len() ==> hold[i];
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::All(ps),
        here,
    ) matches Ok(t) && (t is True <==> holds)) by {
        lemma_pred(w, means::Predicate::All(ps), here);
        lemma_parts(w, ps, at, here, hold);
        if let Ok(of) = each(ps.len(), nth_pred(w, ps, here)) {
            if holds {
                assert forall|t: Truth| of.contains(t) implies t is True by {
                    let i = choose|i: int| 0 <= i < of.len() && of[i] == t;
                    assert(hold[i]);
                }
            } else {
                let i = choose|i: int| 0 <= i < hold.len() && !hold[i];
                assert(of.contains(of[i]));
            }
        }
    }
}

/// `any` holds when one of its parts does.
pub proof fn lemma_any_tells(w: World, ps: Seq<means::Predicate>, at: Scope, hold: Seq<bool>)
    requires
        ps.len() == hold.len(),
        forall|i: int| 0 <= i < ps.len() ==> tells(w, #[trigger] ps[i], at, hold[i]),
    ensures
        tells(w, means::Predicate::Any(ps), at, exists|i: int| 0 <= i < hold.len() && hold[i]),
{
    reveal(tells);
    let holds = exists|i: int| 0 <= i < hold.len() && hold[i];
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::Any(ps),
        here,
    ) matches Ok(t) && (t is True <==> holds)) by {
        lemma_pred(w, means::Predicate::Any(ps), here);
        lemma_parts(w, ps, at, here, hold);
        if let Ok(of) = each(ps.len(), nth_pred(w, ps, here)) {
            if holds {
                let i = choose|i: int| 0 <= i < hold.len() && hold[i];
                assert(of.contains(of[i]));
            } else if of.contains(Truth::True) {
                let i = choose|i: int| 0 <= i < of.len() && of[i] == Truth::True;
                assert(hold[i]);
            }
        }
    }
}

/// What each part of a connective says.
proof fn lemma_parts(w: World, ps: Seq<means::Predicate>, at: Scope, here: Scope, hold: Seq<bool>)
    requires
        alike(here, at),
        ps.len() == hold.len(),
        forall|i: int| 0 <= i < ps.len() ==> tells(w, #[trigger] ps[i], at, hold[i]),
    ensures
        each(ps.len(), nth_pred(w, ps, here)) matches Ok(of) && of.len() == ps.len() && forall|
            i: int,
        |
            0 <= i < of.len() ==> ((#[trigger] of[i]) is True <==> hold[i]),
{
    reveal(tells);
    let f = nth_pred(w, ps, here);
    lemma_each(ps.len(), f);
    assert forall|i: int| 0 <= i < ps.len() implies (#[trigger] f(i)) is Ok by {
        assert(alike(here.part(i as nat), at));
        assert(tells(w, ps[i], at, hold[i]));
    }
    if let Ok(of) = each(ps.len(), f) {
        assert forall|i: int| 0 <= i < of.len() implies ((#[trigger] of[i]) is True
            <==> hold[i]) by {
            assert(alike(here.part(i as nat), at));
            assert(tells(w, ps[i], at, hold[i]));
            assert(f(i) == Ok::<Truth, opentide_semantics::env::Stop>(of[i]));
        }
    }
}

/// `not` of what is settled holds when its part does not.
pub proof fn lemma_not_tells(w: World, p: means::Predicate, at: Scope, holds: bool)
    requires
        tells(w, p, at, holds),
    ensures
        tells(
            w,
            means::Predicate::Not(Box::new(means::Predicate::Settle(Box::new(p)))),
            at,
            !holds,
        ),
{
    reveal(tells);
    let inner = means::Predicate::Settle(Box::new(p));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::Not(Box::new(inner)),
        here,
    ) matches Ok(t) && (t is True <==> !holds)) by {
        lemma_pred(w, inner, here);
        lemma_pred(w, means::Predicate::Not(Box::new(inner)), here);
    }
}

/// What is settled holds when its part does.
pub proof fn lemma_settle_tells(w: World, p: means::Predicate, at: Scope, holds: bool)
    requires
        tells(w, p, at, holds),
    ensures
        tells(w, means::Predicate::Settle(Box::new(p)), at, holds),
{
    reveal(tells);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::Settle(Box::new(p)),
        here,
    ) matches Ok(t) && (t is True <==> holds)) by {
        lemma_pred(w, means::Predicate::Settle(Box::new(p)), here);
    }
}

/// `some` holds when an element of the value does; of no value it is unknown.
pub proof fn lemma_some_tells(
    w: World,
    x: means::Term,
    name: Text,
    p: means::Predicate,
    at: Scope,
    v: Value,
    hold: spec_fn(Value) -> bool,
)
    requires
        gives(w, x, at, v),
        forall|i: int, here: Scope|
            0 <= i < listed(v).len() && alike(here, at) ==> tells(
                w,
                p,
                #[trigger] here.element(i as nat, name, listed(v)[i]),
                hold(listed(v)[i]),
            ),
    ensures
        tells(
            w,
            means::Predicate::Some(x, name, Box::new(p)),
            at,
            !(v is Missing) && exists|i: int|
                0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i]),
        ),
{
    reveal(tells);
    reveal(gives);
    let holds = !(v is Missing) && exists|i: int|
        0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i]);
    let whole = means::Predicate::Some(x, name, Box::new(p));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, whole, here) matches Ok(
        t,
    ) && (t is True <==> holds)) by {
        lemma_pred(w, whole, here);
        reveal(over_elements);
        assert(alike(here.part(0), at));
        let says = saying(w, p);
        let f = |i: int| says(here.part(1).element(i as nat, name, listed(v)[i]));
        lemma_each(listed(v).len(), f);
        assert forall|i: int| 0 <= i < listed(v).len() implies (#[trigger] f(i)) is Ok by {
            assert(alike(here.part(1), at));
            let there = here.part(1).element(i as nat, name, listed(v)[i]);
            assert(tells(w, p, there, hold(listed(v)[i])));
            assert(alike(there, there));
        }
        if term(w, x, here.part(0)) is Ok && !(v is Missing) {
            if let Ok(of) = each(listed(v).len(), f) {
                assert(over_elements(term(w, x, here.part(0)), name, says, here) == Ok::<
                    Option<Seq<Truth>>,
                    opentide_semantics::env::Stop,
                >(Some(of)));
                assert forall|i: int| 0 <= i < of.len() implies ((#[trigger] of[i]) is True
                    <==> hold(listed(v)[i])) by {
                    assert(alike(here.part(1), at));
                    let there = here.part(1).element(i as nat, name, listed(v)[i]);
                    assert(tells(w, p, there, hold(listed(v)[i])));
                    assert(alike(there, there));
                    assert(f(i) == Ok::<Truth, opentide_semantics::env::Stop>(of[i]));
                }
                if holds {
                    let i = choose|i: int|
                        0 <= i < listed(v).len() && hold(#[trigger] listed(v)[i]);
                    assert(of.contains(of[i]));
                } else if of.contains(Truth::True) {
                    let i = choose|i: int| 0 <= i < of.len() && of[i] == Truth::True;
                    assert(hold(listed(v)[i]));
                }
            }
        }
    }
}

/// What a value has under a key.
pub open spec fn child(v: Value, key: Text) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        get(v, Value::Str(key))
    }
}

/// The function `get` is read as itself.
pub proof fn lemma_get_named(args: formal::Json, f: means::Function)
    requires
        says_function(call_json("get"@, args), f),
    ensures
        f is Get,
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode" "hex_decode" "hash" "args"];
    reveal(says_function);
    reveal(form::function_form);
    reveal_with_fuel(member, 3);
    let j = call_json("get"@, args);
    let of = j->Object_0;
    assert(of.drop_last().drop_last() =~= Seq::empty());
    assert(canonical_get(j, "call"@) == Some(formal::Json::Str("get"@)));
}

/// What a map has under a name.
proof fn lemma_call_get(
    e: Env,
    v: Value,
    key: Text,
    each_element: bool,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        call(e, means::Function::Get, seq![v, Value::Str(key)], each_element, inner) == Ok::<
            Value,
            Stop,
        >(child(v, key)),
{
    reveal(call);
    let of = seq![v, Value::Str(key)];
    if v is Missing {
        assert(of[0] is Missing);
        assert(some_missing(of));
    } else {
        assert(!some_missing(of));
        lemma_get(e, of, inner);
    }
}

proof fn lemma_get(e: Env, of: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, means::Function::Get, of, inner) == Ok::<Value, Stop>(get(of[0], of[1])),
{
    reveal(function);
}

/// `get` of a value and a key gives what is under it.
pub proof fn lemma_get_gives(
    w: World,
    xs: Seq<means::Term>,
    each_element: bool,
    at: Scope,
    v: Value,
    key: Text,
)
    requires
        xs.len() == 2,
        gives(w, xs[0], at, v),
        gives(w, xs[1], at, Value::Str(key)),
    ensures
        gives(w, means::Term::Call(means::Function::Get, xs, each_element), at, child(v, key)),
{
    reveal(gives);
    let x = means::Term::Call(means::Function::Get, xs, each_element);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == child(v, key)) by {
        lemma_call(w, means::Function::Get, xs, each_element, here);
        let f = nth_term(w, xs, here);
        lemma_each(2, f);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        assert(f(0) is Ok && f(1) is Ok);
        if let Ok(of) = each(2, f) {
            assert(f(0) == Ok::<Value, Stop>(of[0]));
            assert(f(1) == Ok::<Value, Stop>(of[1]));
            assert(of =~= seq![v, Value::Str(key)]);
            lemma_call_get(
                w.env,
                v,
                key,
                each_element,
                inner_of(w, means::Function::Get, here.part(2)),
            );
        }
    }
}

/// A term that is a value of the row, a constant or the element.
pub proof fn lemma_plain_gives(w: World, x: means::Term, at: Scope, v: Value)
    requires
        match x {
            means::Term::Field(name, None) => v == one(column(Value::Map(at.row), name)),
            means::Term::Const(c) => v == c,
            means::Term::Element(name) => at.elements.contains_key(name) && v == at.elements[name],
            _ => false,
        },
    ensures
        gives(w, x, at, v),
{
    reveal(gives);
    broadcast use {lemma_field, lemma_const, lemma_element};

}

/// What a vendor's call answers for these values, one whose answer depends on
/// nothing else. A module's box of it is asked under its own place and terms,
/// and what `admits` says of an environment makes that no difference.
pub open spec fn answer(e: Env, name: Text, args: Seq<Value>) -> Value {
    let call = means::Opaque {
        name,
        args: Seq::empty(),
        reads: Depends::Args,
        repeats: Repeats::Always,
        on_failure: Some(OnFailure::Missing),
        holds: None,
    };
    let site = Site { run: RunId::Nth(0), way: Seq::empty() };
    match (e.boxes)(Ask { call, args, inputs: Seq::empty(), site }) {
        Reply::Gives(v) => v,
        Reply::Fails(_) => Value::Missing,
    }
}

/// Whether an argument has this value: the row's visible part, or a term's.
pub open spec fn argument_gives(w: World, of: means::Argument, at: Scope, v: Value) -> bool {
    match of {
        means::Argument::Row => v == Value::Map(visible(at.row)),
        means::Argument::Term(_, x) => gives(w, x, at, v),
    }
}

/// A box that only its arguments decide has the vendor's answer for them.
pub proof fn lemma_box_gives(w: World, call: means::Opaque, at: Scope, args: Seq<Value>)
    requires
        admits(w.module, w.env),
        call.reads is Args,
        call.repeats is Always,
        call.on_failure == Some(OnFailure::Missing),
        call.holds is None,
        call.args.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> argument_gives(w, #[trigger] call.args[i], at, args[i]),
    ensures
        gives(w, means::Term::Opaque(call), at, answer(w.env, call.name, args)),
{
    reveal(gives);
    let x = means::Term::Opaque(call);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == answer(w.env, call.name, args)) by {
        let f = nth_argument(w, call.args, here);
        lemma_box(w, call, here);
        lemma_each(args.len(), f);
        reveal(term);
        reveal(reply);
        lemma_arguments(w, call.args, here);
        assert forall|i: int| 0 <= i < args.len() implies #[trigger] f(i) == Ok::<Value, Stop>(
            args[i],
        ) by {
            assert(argument_gives(w, call.args[i], at, args[i]));
            assert(alike(here.part(i as nat), at));
        }
        if let Ok(of) = each(args.len(), f) {
            assert forall|i: int| 0 <= i < of.len() implies of[i] == args[i] by {
                assert(f(i) == Ok::<Value, Stop>(of[i]));
            }
            assert(of =~= args);
            let plain = means::Opaque { args: Seq::empty(), ..call };
            let site = Site { run: RunId::Nth(0), way: Seq::empty() };
            let a = Ask { call, args, inputs: Seq::empty(), site: here.site };
            let b = Ask { call: plain, args, inputs: Seq::empty(), site };
            assert(must_agree(a, b));
            assert((w.env.boxes)(a) == (w.env.boxes)(b));
        }
    }
}

/// Whether an environment takes the second of two candidates.
pub open spec fn second(e: Env, id: Text) -> bool {
    (e.opened)(id).nth == 1
}

/// `every` holds when all elements of the value do; of no value it is unknown.
pub proof fn lemma_every_tells(
    w: World,
    x: means::Term,
    name: Text,
    p: means::Predicate,
    at: Scope,
    v: Value,
    hold: spec_fn(Value) -> bool,
)
    requires
        gives(w, x, at, v),
        forall|i: int, here: Scope|
            0 <= i < listed(v).len() && alike(here, at) ==> tells(
                w,
                p,
                #[trigger] here.element(i as nat, name, listed(v)[i]),
                hold(listed(v)[i]),
            ),
    ensures
        tells(
            w,
            means::Predicate::Every(x, name, Box::new(p)),
            at,
            !(v is Missing) && forall|i: int|
                0 <= i < listed(v).len() ==> hold(#[trigger] listed(v)[i]),
        ),
{
    reveal(tells);
    reveal(gives);
    let holds = !(v is Missing) && forall|i: int|
        0 <= i < listed(v).len() ==> hold(#[trigger] listed(v)[i]);
    let whole = means::Predicate::Every(x, name, Box::new(p));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, whole, here) matches Ok(
        t,
    ) && (t is True <==> holds)) by {
        lemma_pred(w, whole, here);
        reveal(over_elements);
        assert(alike(here.part(0), at));
        let says = saying(w, p);
        let f = |i: int| says(here.part(1).element(i as nat, name, listed(v)[i]));
        lemma_each(listed(v).len(), f);
        assert forall|i: int| 0 <= i < listed(v).len() implies (#[trigger] f(i)) is Ok by {
            assert(alike(here.part(1), at));
            let there = here.part(1).element(i as nat, name, listed(v)[i]);
            assert(tells(w, p, there, hold(listed(v)[i])));
            assert(alike(there, there));
        }
        if term(w, x, here.part(0)) is Ok && !(v is Missing) {
            if let Ok(of) = each(listed(v).len(), f) {
                assert(over_elements(term(w, x, here.part(0)), name, says, here) == Ok::<
                    Option<Seq<Truth>>,
                    opentide_semantics::env::Stop,
                >(Some(of)));
                assert forall|i: int| 0 <= i < of.len() implies ((#[trigger] of[i]) is True
                    <==> hold(listed(v)[i])) by {
                    assert(alike(here.part(1), at));
                    let there = here.part(1).element(i as nat, name, listed(v)[i]);
                    assert(tells(w, p, there, hold(listed(v)[i])));
                    assert(alike(there, there));
                    assert(f(i) == Ok::<Truth, opentide_semantics::env::Stop>(of[i]));
                }
                if holds {
                    assert forall|t: Truth| of.contains(t) implies t is True by {
                        let i = choose|i: int| 0 <= i < of.len() && of[i] == t;
                        assert(hold(listed(v)[i]));
                    }
                } else {
                    let i = choose|i: int|
                        0 <= i < listed(v).len() && !hold(#[trigger] listed(v)[i]);
                    assert(of.contains(of[i]));
                }
            }
        }
    }
}

/// One of two predicates tells what the one that is taken tells.
pub proof fn lemma_open_tells(
    w: World,
    open: means::Open<means::Predicate>,
    at: Scope,
    one: bool,
    other: bool,
)
    requires
        open.candidates matches Some(of) && of.len() == 2 && tells(w, of[0], at, one) && tells(
            w,
            of[1],
            at,
            other,
        ),
    ensures
        tells(
            w,
            means::Predicate::Open(open),
            at,
            if second(w.env, open.id) {
                other
            } else {
                one
            },
        ),
{
    reveal(tells);
    broadcast use lemma_open_pred;

}

/// What is always the same.
pub proof fn lemma_literal_tells(w: World, of: Truth, at: Scope)
    ensures
        tells(w, means::Predicate::Lit(of), at, of is True),
{
    reveal(tells);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::Lit(of),
        here,
    ) matches Ok(t) && (t is True <==> of is True)) by {
        lemma_pred(w, means::Predicate::Lit(of), here);
    }
}

/// Whether there is a value: an empty list is none.
pub open spec fn there(v: Value) -> bool {
    !(v is Missing) && v != Value::List(Seq::empty())
}

/// `present` holds when there is a value.
pub proof fn lemma_present_tells(w: World, x: means::Term, at: Scope, v: Value)
    requires
        gives(w, x, at, v),
    ensures
        tells(w, means::Predicate::Present(x, means::Choice::Set(false)), at, there(v)),
{
    reveal(tells);
    reveal(gives);
    let p = means::Predicate::Present(x, means::Choice::Set(false));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(t)
        && (t is True <==> there(v))) by {
        lemma_pred(w, p, here);
    }
}

/// `not` of `present` holds when there is no value: `present` is never unknown,
/// so it needs no `settle`.
pub proof fn lemma_not_present_tells(w: World, x: means::Term, at: Scope, v: Value)
    requires
        gives(w, x, at, v),
    ensures
        tells(
            w,
            means::Predicate::Not(
                Box::new(means::Predicate::Present(x, means::Choice::Set(false))),
            ),
            at,
            !there(v),
        ),
{
    reveal(tells);
    reveal(gives);
    let p = means::Predicate::Present(x, means::Choice::Set(false));
    let q = means::Predicate::Not(Box::new(p));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, q, here) matches Ok(t)
        && (t is True <==> !there(v))) by {
        lemma_pred(w, p, here);
        lemma_pred(w, q, here);
    }
}

/// `truth` holds when the value is `true`.
pub proof fn lemma_truth_tells(w: World, x: means::Term, at: Scope, v: Value)
    requires
        gives(w, x, at, v),
    ensures
        tells(w, means::Predicate::Truth(x), at, one(v) == Value::Bool(true)),
{
    reveal(tells);
    reveal(gives);
    let p = means::Predicate::Truth(x);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(t)
        && (t is True <==> one(v) == Value::Bool(true))) by {
        lemma_pred(w, p, here);
    }
}

/// Whether one value meets another under a test's operator, letter case and
/// conversion.
pub open spec fn meets(w: World, p: means::Test, a: Value, b: Value) -> bool {
    compare(w.env, w.module.tokenizers, p, a, b) is True
}

/// Whether a test asks what most do: one of the values of the one side against
/// one of the other, and nothing of what is missing.
pub open spec fn usual(p: means::Test) -> bool {
    &&& p.matches == means::Choice::Set(Quantor::Any)
    &&& p.elements == means::Choice::Set(Elements::Any)
    &&& p.negated == means::Choice::Set(false)
    &&& p.missing == means::Choice::Set(Truth::False)
    &&& p.both_missing == means::Choice::Set(Truth::False)
}

/// Values that are no lists stand for themselves.
pub proof fn lemma_compared(values: Seq<Value>)
    requires
        forall|i: int| 0 <= i < values.len() ==> !((#[trigger] values[i]) is List),
    ensures
        compared_with(values, Elements::Any) =~= values,
{
    lemma_compared_plain(values, Elements::Any);
}

/// A test holds when one of the values meets one of those it is given, none of
/// which is a list.
pub proof fn lemma_test_tells(w: World, p: means::Test, at: Scope, v: Value, values: Seq<Value>)
    requires
        usual(p),
        gives(w, p.test, at, v),
        p.values.len() == values.len(),
        forall|i: int|
            0 <= i < values.len() ==> gives(w, #[trigger] p.values[i], at, values[i]) && !(
            values[i] is List),
    ensures
        tells(
            w,
            means::Predicate::Test(p),
            at,
            exists|i: int, j: int|
                0 <= i < listed(one(v)).len() && 0 <= j < values.len() && #[trigger] meets(
                    w,
                    p,
                    listed(one(v))[i],
                    values[j],
                ),
        ),
{
    reveal(tells);
    reveal(gives);
    let all = listed(one(v));
    let holds = exists|i: int, j: int|
        0 <= i < all.len() && 0 <= j < values.len() && #[trigger] meets(w, p, all[i], values[j]);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::Test(p),
        here,
    ) matches Ok(t) && (t is True <==> holds)) by {
        lemma_pred(w, means::Predicate::Test(p), here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        let f = nth_term(w, p.values, here.part(1));
        lemma_each(values.len(), f);
        assert forall|i: int| 0 <= i < values.len() implies (#[trigger] f(i)) is Ok by {
            assert(alike(here.part(1).part(i as nat), at));
            assert(gives(w, p.values[i], at, values[i]));
        }
        if let Ok(of) = each(values.len(), f) {
            assert forall|i: int| 0 <= i < of.len() implies of[i] == values[i] by {
                assert(f(i) == Ok::<Value, Stop>(of[i]));
                assert(alike(here.part(1).part(i as nat), at));
                assert(gives(w, p.values[i], at, values[i]));
            }
            assert(of =~= values);
            lemma_compared(values);
            lemma_test_holds(w, p, v, values);
        }
    }
}

/// What one value says beside those a test is given.
spec fn beside(w: World, p: means::Test, t: Value, values: Seq<Value>) -> Truth {
    any(values.map_values(|v: Value| compare(w.env, w.module.tokenizers, p, t, v)))
}

/// It is true when the value meets one of them.
proof fn lemma_beside(w: World, p: means::Test, t: Value, values: Seq<Value>)
    ensures
        beside(w, p, t, values) is True == (exists|j: int|
            0 <= j < values.len() && #[trigger] meets(w, p, t, values[j])),
{
    hide(compare);
    let each = values.map_values(|v: Value| compare(w.env, w.module.tokenizers, p, t, v));
    if each.contains(Truth::True) {
        let j = choose|j: int| 0 <= j < each.len() && each[j] == Truth::True;
        assert(meets(w, p, t, values[j]));
    }
    if exists|j: int| 0 <= j < values.len() && #[trigger] meets(w, p, t, values[j]) {
        let j = choose|j: int| 0 <= j < values.len() && #[trigger] meets(w, p, t, values[j]);
        assert(each.contains(each[j]));
    }
}

/// A test in those words.
proof fn lemma_test_spelled(
    w: World,
    p: means::Test,
    v: Value,
    values: Seq<Value>,
    against: Seq<Value>,
)
    requires
        usual(p),
        against == compared_with(values, Elements::Any),
    ensures
        test(w.env, w.module.tokenizers, p, v, values) is True ==> !(one(v) is Missing && exists|
            i: int,
        |
            0 <= i < against.len() && (#[trigger] against[i]) is Missing),
        !(one(v) is Missing && exists|i: int|
            0 <= i < against.len() && (#[trigger] against[i]) is Missing) ==> test(
            w.env,
            w.module.tokenizers,
            p,
            v,
            values,
        ) is True == match one(v) {
            Value::List(items) => any(
                items.map_values(|t: Value| beside(w, p, t, against)),
            ) is True,
            other => beside(w, p, other, against) is True,
        },
{
    hide(compare);
    hide(any);
    reveal(test);
    let own = w.module.tokenizers;
    let matching = |t: Value|
        {
            let each = against.map_values(|v: Value| compare(w.env, own, p, t, v));
            if taken(w.env, p.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    let says = |t: Value| beside(w, p, t, against);
    assert(matching =~= says);
    if one(v) is List && one(v)->List_0.len() == 0 {
        reveal(any);
        assert(one(v)->List_0.map_values(says) =~= Seq::empty());
    }
    // With no values nothing is true, whatever is tested.

    if against.len() == 0 {
        reveal(any);
        assert forall|t: Value| #[trigger] says(t) is False by {
            assert(against.map_values(|v: Value| compare(w.env, own, p, t, v)) =~= Seq::empty());
        }
        if let Value::List(items) = one(v) {
            let each = items.map_values(says);
            assert(!each.contains(Truth::True));
        }
    }
}

/// Nothing meets what is missing.
proof fn lemma_nothing_meets(w: World, p: means::Test, b: Value)
    ensures
        !meets(w, p, Value::Missing, b),
{
}

/// The same of the values themselves, a list standing for what it has.
pub proof fn lemma_test_holds(w: World, p: means::Test, v: Value, values: Seq<Value>)
    requires
        usual(p),
    ensures
        (test(w.env, w.module.tokenizers, p, v, values) is True) == (exists|i: int, j: int|
            0 <= i < listed(one(v)).len() && 0 <= j < compared_with(values, Elements::Any).len()
                && #[trigger] meets(
                w,
                p,
                listed(one(v))[i],
                compared_with(values, Elements::Any)[j],
            )),
{
    hide(compare);
    hide(meets);
    let against = compared_with(values, Elements::Any);
    lemma_test_spelled(w, p, v, values, against);
    let all = listed(one(v));
    let holds = exists|i: int, j: int|
        0 <= i < all.len() && 0 <= j < against.len() && #[trigger] meets(w, p, all[i], against[j]);
    let said = all.map_values(|t: Value| beside(w, p, t, against));
    assert(any(said) is True == holds) by {
        if any(said) is True {
            let i = choose|i: int| 0 <= i < said.len() && said[i] == Truth::True;
            lemma_beside(w, p, all[i], against);
            let j = choose|j: int|
                0 <= j < against.len() && #[trigger] meets(w, p, all[i], against[j]);
            assert(meets(w, p, all[i], against[j]));
        }
        if holds {
            let (i, j) = choose|i: int, j: int|
                0 <= i < all.len() && 0 <= j < against.len() && #[trigger] meets(
                    w,
                    p,
                    all[i],
                    against[j],
                );
            lemma_beside(w, p, all[i], against);
            assert(said.contains(said[i]));
        }
    }
    if !(one(v) is List) {
        assert(all =~= seq![one(v)]);
        assert(said =~= seq![beside(w, p, one(v), against)]);
        assert(said.contains(said[0]));
        if one(v) is Missing && holds {
            let (i, j) = choose|i: int, j: int|
                0 <= i < all.len() && 0 <= j < against.len() && #[trigger] meets(
                    w,
                    p,
                    all[i],
                    against[j],
                );
            lemma_nothing_meets(w, p, against[j]);
        }
    }
}

/// Whether a term asks a call, which nothing but its arguments decides, of
/// these terms. It says nothing of one that has not the shape of a term
/// (`plainly`), so who uses it shows that each has.
pub open spec fn asks(x: means::Term, name: Seq<char>, args: Seq<Term>) -> bool {
    &&& x matches means::Term::Opaque(call)
    &&& call.name == name
    &&& call.reads is Args
    &&& call.repeats is Always
    &&& call.on_failure == Some(OnFailure::Missing)
    &&& call.holds is None
    &&& call.args.len() == args.len()
    &&& forall|i: int|
        0 <= i < args.len() && plainly((#[trigger] args[i]).formal()) ==> (
        call.args[i] matches means::Argument::Term(None, t) && says_term(args[i].formal(), t))
}

/// Whether a predicate is the usual test of a term against these.
pub open spec fn tests(p: means::Predicate, of: Term, op: Op, values: Seq<Term>) -> bool {
    &&& p matches means::Predicate::Test(p)
    &&& usual(p)
    &&& p.convert is None
    &&& says_term(of.formal(), p.test)
    &&& op_says(op, p.op)
    &&& case_says(op, p.case)
    &&& p.values.len() == values.len()
    &&& forall|i: int|
        0 <= i < values.len() ==> says_term((#[trigger] values[i]).formal(), p.values[i])
}

/// Whether a predicate is one of these, or that one itself.
pub open spec fn one_of(p: means::Predicate, of: Seq<Predicate>) -> bool {
    if of.len() == 0 {
        p == means::Predicate::Lit(Truth::False)
    } else if of.len() == 1 {
        says(of[0].formal(), p)
    } else {
        p matches means::Predicate::Any(ps) && each_says(of, ps)
    }
}

/// Whether a term of a draft has this value, if the definition reads it at all,
/// which `seal` checks.
pub open spec fn worth(w: World, of: Term, at: Scope, v: Value) -> bool {
    forall|x: means::Term| #[trigger] says_term(of.formal(), x) ==> gives(w, x, at, v)
}

/// Whether a predicate of a draft is true exactly when `holds`, if the
/// definition reads it at all, which `seal` checks.
pub open spec fn true_when(w: World, of: Predicate, at: Scope, holds: bool) -> bool {
    forall|p: means::Predicate| #[trigger] says(of.formal(), p) ==> tells(w, p, at, holds)
}

/// The box of a call has the vendor's answer for the values of its arguments.
pub proof fn lemma_asks_worth(
    w: World,
    x: means::Term,
    name: Text,
    args: Seq<Term>,
    at: Scope,
    values: Seq<Value>,
)
    requires
        admits(w.module, w.env),
        asks(x, name, args),
        args.len() == values.len(),
        forall|i: int|
            0 <= i < args.len() ==> plainly((#[trigger] args[i]).formal()) && worth(
                w,
                args[i],
                at,
                values[i],
            ),
    ensures
        gives(w, x, at, answer(w.env, name, values)),
{
    let call = x->Opaque_0;
    assert forall|i: int| 0 <= i < values.len() implies ((
    #[trigger] call.args[i]) matches means::Argument::Term(_, t) && gives(w, t, at, values[i])) by {
        assert(plainly(args[i].formal()));
        assert(worth(w, args[i], at, values[i]));
    }
    lemma_box_gives(w, call, at, values);
}

/// Whether a value is met by one of these under an operator: one of its values,
/// where it has several, as the profiles say under "lists".
pub open spec fn one_meets(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    v: Value,
    values: Seq<Value>,
) -> bool {
    exists|i: int, j: int|
        0 <= i < listed(one(v)).len() && 0 <= j < values.len() && #[trigger] compare(
            e,
            own,
            plain(op, case),
            listed(one(v))[i],
            values[j],
        ) is True
}

/// A test that has only an operator and a letter case.
pub open spec fn plain(op: means::Op, case: Case) -> means::Test {
    means::Test {
        test: means::Term::Now,
        op,
        values: Seq::empty(),
        matches: means::Choice::Set(Quantor::Any),
        case: means::Choice::Set(case),
        convert: None,
        elements: means::Choice::Set(Elements::Any),
        negated: means::Choice::Set(false),
        missing: means::Choice::Set(Truth::False),
        both_missing: means::Choice::Set(Truth::False),
    }
}

/// The usual test of a value holds when one of its values meets one of those
/// it is given.
pub proof fn lemma_tests_tell(
    w: World,
    p: means::Predicate,
    of: Term,
    op: Op,
    given: Seq<Term>,
    at: Scope,
    v: Value,
    values: Seq<Value>,
)
    requires
        tests(p, of, op, given),
        worth(w, of, at, v),
        given.len() == values.len(),
        forall|i: int|
            0 <= i < given.len() ==> worth(w, #[trigger] given[i], at, values[i]) && !(
            values[i] is List),
    ensures
        p matches means::Predicate::Test(t) && tells(
            w,
            p,
            at,
            one_meets(w.env, w.module.tokenizers, t.op, taken(w.env, t.case), v, values),
        ),
{
    let t = p->Test_0;
    assert forall|i: int| 0 <= i < values.len() implies gives(
        w,
        #[trigger] t.values[i],
        at,
        values[i],
    ) && !(values[i] is List) by {
        assert(worth(w, given[i], at, values[i]));
    }
    lemma_test_tells(w, t, at, v, values);
    let same = plain(t.op, taken(w.env, t.case));
    assert forall|a: Value, b: Value| #[trigger]
        compare(w.env, w.module.tokenizers, same, a, b) == compare(
            w.env,
            w.module.tokenizers,
            t,
            a,
            b,
        ) by {}
    let all = listed(one(v));
    if exists|i: int, j: int|
        0 <= i < all.len() && 0 <= j < values.len() && #[trigger] meets(w, t, all[i], values[j]) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < all.len() && 0 <= j < values.len() && #[trigger] meets(
                w,
                t,
                all[i],
                values[j],
            );
        assert(compare(w.env, w.module.tokenizers, same, all[i], values[j]) is True);
    }
    if one_meets(w.env, w.module.tokenizers, t.op, taken(w.env, t.case), v, values) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < all.len() && 0 <= j < values.len() && #[trigger] compare(
                w.env,
                w.module.tokenizers,
                same,
                all[i],
                values[j],
            ) is True;
        assert(meets(w, t, all[i], values[j]));
    }
}

/// One of some holds when one of them does, and none where there are none.
pub proof fn lemma_one_of_tells(
    w: World,
    p: means::Predicate,
    of: Seq<Predicate>,
    at: Scope,
    hold: Seq<bool>,
)
    requires
        one_of(p, of),
        of.len() == hold.len(),
        forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], at, hold[i]),
    ensures
        tells(w, p, at, exists|i: int| 0 <= i < hold.len() && hold[i]),
{
    if of.len() == 0 {
        lemma_literal_tells(w, Truth::False, at);
    } else if of.len() == 1 {
        assert(true_when(w, of[0], at, hold[0]));
        assert(hold[0] == exists|i: int| 0 <= i < hold.len() && hold[i]);
    } else {
        let ps = p->Any_0;
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
            assert(true_when(w, of[i], at, hold[i]));
        }
        lemma_any_tells(w, ps, at, hold);
    }
}

/// A predicate as a value is `true` or `false` where it is settled.
pub proof fn lemma_settled_gives(w: World, p: means::Predicate, at: Scope, holds: bool)
    requires
        tells(w, p, at, holds),
    ensures
        gives(
            w,
            means::Term::Bool(Box::new(means::Predicate::Settle(Box::new(p)))),
            at,
            Value::Bool(holds),
        ),
{
    reveal(tells);
    reveal(gives);
    let inner = means::Predicate::Settle(Box::new(p));
    let x = means::Term::Bool(Box::new(inner));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == Value::Bool(holds)) by {
        lemma_bool(w, Box::new(inner), here);
        lemma_pred(w, inner, here);
    }
}

/// Every value of the row, a module's own columns left out.
pub proof fn lemma_row_gives(w: World, at: Scope)
    ensures
        gives(
            w,
            means::Term::Row,
            at,
            Value::List(leaves(Value::Map(at.row.filter(|c: (Text, Value)| !own(c.0))))),
        ),
{
    reveal(gives);
    broadcast use lemma_run;

}

/// What only the vendor can say: "a box". It holds where the vendor says so.
pub open spec fn says_so(e: Env, name: Text, args: Seq<Value>) -> bool {
    one(answer(e, name, args)) == Value::Bool(true)
}

/// Whether a predicate is a settled box of a whole clause.
pub open spec fn box_of(p: means::Predicate, name: Text, args: Seq<Term>) -> bool {
    p matches means::Predicate::Settle(of) && (*of matches means::Predicate::Truth(x) && asks(
        x,
        name,
        args,
    ))
}

/// Such a box holds where the vendor says so.
pub proof fn lemma_box_of(
    w: World,
    at: Scope,
    p: means::Predicate,
    name: Text,
    args: Seq<Term>,
    values: Seq<Value>,
)
    requires
        admits(w.module, w.env),
        box_of(p, name, args),
        args.len() == values.len(),
        forall|i: int|
            0 <= i < args.len() ==> plainly((#[trigger] args[i]).formal()) && worth(
                w,
                args[i],
                at,
                values[i],
            ),
    ensures
        tells(w, p, at, says_so(w.env, name, values)),
{
    let of = *p->Settle_0;
    let x = of->Truth_0;
    lemma_asks_worth(w, x, name, args, at, values);
    lemma_truth_tells(w, x, at, answer(w.env, name, values));
    lemma_settle_tells(w, of, at, says_so(w.env, name, values));
}

/// Whether a term asks a call of the event, each column by its name, and then of
/// these terms, which nothing but its arguments decides.
pub open spec fn asks_of_event(x: means::Term, name: Seq<char>, args: Seq<Term>) -> bool {
    &&& x matches means::Term::Opaque(call)
    &&& call.name == name
    &&& call.reads is Args
    &&& call.repeats is Always
    &&& call.on_failure == Some(OnFailure::Missing)
    &&& call.holds is None
    &&& call.args.len() == args.len() + 1
    &&& call.args[0] is Row
    &&& forall|i: int|
        0 <= i < args.len() && plainly((#[trigger] args[i]).formal()) ==> (call.args[i
            + 1] matches means::Argument::Term(None, t) && says_term(args[i].formal(), t))
}

/// Whether a predicate is a settled box of the event and these terms.
pub open spec fn box_of_event(p: means::Predicate, name: Text, args: Seq<Term>) -> bool {
    p matches means::Predicate::Settle(of) && (*of matches means::Predicate::Truth(x)
        && asks_of_event(x, name, args))
}

/// Whether each term has its value.
pub open spec fn each_worth(w: World, terms: Seq<Term>, at: Scope, values: Seq<Value>) -> bool {
    &&& terms.len() == values.len()
    &&& forall|i: int|
        0 <= i < terms.len() ==> plainly((#[trigger] terms[i]).formal()) && worth(
            w,
            terms[i],
            at,
            values[i],
        )
}

/// What a box of the event is given: the row's columns by their names, and then
/// the values.
pub open spec fn of_event(row: Record, values: Seq<Value>) -> Seq<Value> {
    seq![Value::Map(visible(row))] + values
}

/// Such a box holds where the vendor says so of the event and the values.
pub proof fn lemma_box_of_event(
    w: World,
    at: Scope,
    p: means::Predicate,
    name: Text,
    args: Seq<Term>,
    values: Seq<Value>,
)
    requires
        admits(w.module, w.env),
        box_of_event(p, name, args),
        each_worth(w, args, at, values),
    ensures
        tells(w, p, at, says_so(w.env, name, of_event(at.row, values))),
{
    let of = *p->Settle_0;
    let x = of->Truth_0;
    let call = x->Opaque_0;
    let all = of_event(at.row, values);
    assert forall|i: int| 0 <= i < all.len() implies argument_gives(
        w,
        #[trigger] call.args[i],
        at,
        all[i],
    ) by {
        if i > 0 {
            let k = i - 1;
            assert(plainly(args[k].formal()));
            assert(worth(w, args[k], at, values[k]));
            assert(call.args[k + 1] == call.args[i]);
        }
    }
    lemma_box_gives(w, call, at, all);
    lemma_truth_tells(w, x, at, answer(w.env, name, all));
    lemma_settle_tells(w, of, at, says_so(w.env, name, all));
}

/// A text the query writes is worth itself.
pub proof fn lemma_text_worth(w: World, of: Term, at: Scope, text: Text)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Const(Value::Str(text)),
    ensures
        worth(w, of, at, Value::Str(text)),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
        w,
        x,
        at,
        Value::Str(text),
    ) by {
        lemma_plain_gives(w, x, at, Value::Str(text));
    }
}

/// An operator on words, as its options are written.
pub proof fn lemma_word_op(
    case: Case,
    tokenizer: Choice<&'static str>,
    part: WordPart,
    op: Op,
    p: means::Test,
)
    requires
        op matches Op::Word(c, t, w) && c.formal() == case.formal() && t == tokenizer && w == part,
        tokenizer.formal() == formal::Json::Str("uax29"@),
        op_says(op, p.op),
        case_says(op, p.case),
    ensures
        p.op == means::Op::Word(means::Choice::Set("uax29"@), means::Choice::Set(part)),
        p.case == means::Choice::Set(case),
{
    case.lemma_reads();
    part.lemma_reads();
    reveal_strlit("uax29");
}

/// An operator on a regular expression.
pub proof fn lemma_regex_op(case: Case, op: Op, p: means::Test)
    requires
        op matches Op::Regex(c, _, _, _) && c.formal() == case.formal(),
        op_says(op, p.op),
        case_says(op, p.case),
    ensures
        op matches Op::Regex(_, dialect, flags, span) && p.op == means::Op::Regex(
            means::Choice::Set(dialect),
            flags@,
            means::Choice::Set(span),
        ),
        p.case == means::Choice::Set(case),
{
    case.lemma_reads();
    if let Op::Regex(_, dialect, _, span) = op {
        dialect.lemma_reads();
        span.lemma_reads();
    }
}

/// The value a constant is.
pub open spec fn value_in(of: Constant) -> Option<Value> {
    match of {
        Constant::Missing => Some(Value::Missing),
        Constant::Bool(is) => Some(Value::Bool(is)),
        Constant::Int(n) => Some(Value::Int(n as int)),
        Constant::Real(x) => Some(Value::Real(x.to_bits_spec())),
        Constant::Text(text) => Some(Value::Str(text@)),
        Constant::Time(at) => Some(Value::Time(at as int)),
        Constant::Duration(d) => Some(Value::Duration(d.0 as int)),
        // As it is written.
        Constant::Ip(_) | Constant::Json(_) => None,
    }
}

/// What a constant with its type is written as.
pub proof fn lemma_typed(of: formal::Json, kind: Text)
    ensures
        ({
            let j = formal::Json::Object(seq![("const"@, of), ("type"@, formal::Json::Str(kind))]);
            &&& canonical_get(j, "type"@) == Some(formal::Json::Str(kind))
            &&& canonical_get(j, "const"@) == Some(of)
        }),
        "time"@ != "duration"@ && "time"@ != "real"@ && "time"@ != "ip"@,
        "duration"@ != "real"@ && "duration"@ != "ip"@,
{
    letters!["const" "type" "time" "duration" "real" "ip"];
    let j = formal::Json::Object(seq![("const"@, of), ("type"@, formal::Json::Str(kind))]);
    let all = j->Object_0;
    reveal_with_fuel(member, 3);
    assert(all.last() == ("type"@, formal::Json::Str(kind)));
    assert(all.drop_last().last() == ("const"@, of));
    assert("type"@[0] != "const"@[0]);
    assert("time"@[0] != "real"@[0]);
}

/// A constant is read as its value.
pub proof fn lemma_constant_is(of: Constant, v: Value)
    requires
        value_in(of) is Some,
        constant_says(of.says(), v),
    ensures
        Some(v) == value_in(of),
{
    match of {
        Constant::Time(n) => lemma_time(n as int),
        Constant::Duration(d) => lemma_length(d.0 as int),
        _ => {},
    }
    if let Some(kind) = of.says().1 {
        lemma_typed(of.says().0, kind);
    }
    reveal(form::constant);
}

/// A constant under `const`, and its type under `type`, are read as its value.
pub proof fn lemma_constant_read(of: Constant, j: formal::Json)
    requires
        value_in(of) is Some,
        canonical_get(j, "const"@) == Some(of.says().0),
        canonical_get(j, "type"@) == match of.says().1 {
            Some(kind) => Some(formal::Json::Str(kind)),
            None => None,
        },
    ensures
        form::constant(j) == value_in(of),
{
    match of {
        Constant::Time(n) => lemma_time(n as int),
        Constant::Duration(d) => lemma_length(d.0 as int),
        _ => {},
    }
    if let Some(kind) = of.says().1 {
        lemma_typed(of.says().0, kind);
    }
    reveal(form::constant);
}

/// A constant is worth its value.
pub proof fn lemma_constant_worth(w: World, of: Constant, term: Term, at: Scope)
    requires
        value_in(of) is Some,
        forall|x: means::Term| #[trigger]
            says_term(term.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                of.says(),
                v,
            )),
    ensures
        worth(w, term, at, value_in(of)->0),
{
    let v = value_in(of)->0;
    assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        lemma_constant_is(of, x->Const_0);
        lemma_plain_gives(w, x, at, v);
    }
}

/// The functions that a call without options is read as.
pub open spec fn known(name: Text) -> Option<means::Function> {
    if name == "type_of"@ {
        Some(means::Function::TypeOf)
    } else if name == "add"@ {
        Some(means::Function::Add)
    } else if name == "subtract"@ {
        Some(means::Function::Subtract)
    } else {
        None
    }
}

/// A call of one of them is one.
pub proof fn lemma_known(name: Text, args: formal::Json, f: means::Function)
    requires
        known(name) is Some,
        says_function(call_json(name, args), f),
    ensures
        Some(f) == known(name),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode" "hex_decode" "hash" "args"];
    reveal(says_function);
    reveal(form::function_form);
    reveal_with_fuel(member, 3);
    let j = call_json(name, args);
    let of = j->Object_0;
    assert(of.drop_last().drop_last() =~= Seq::empty());
    assert(canonical_get(j, "call"@) == Some(formal::Json::Str(name)));
}

/// What `type_of` gives: "a function gives `missing` when an argument is".
pub open spec fn type_said(v: Value) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        Value::Str(type_name(v))
    }
}

/// The type of a value.
proof fn lemma_call_type(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, means::Function::TypeOf, seq![v], false, inner) == Ok::<Value, Stop>(type_said(v)),
{
    reveal(call);
    assert(seq![v][0] == v);
    lemma_type(e, seq![v], inner);
}

proof fn lemma_type(e: Env, of: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, means::Function::TypeOf, of, inner) == Ok::<Value, Stop>(
            Value::Str(type_name(of[0])),
        ),
{
    reveal(function);
}

/// One of the two that move a time.
pub open spec fn mover(adds: bool) -> means::Function {
    if adds {
        means::Function::Add
    } else {
        means::Function::Subtract
    }
}

/// The time it moves to.
pub open spec fn moves(adds: bool, v: Value, by: Value) -> Value {
    arithmetic(
        if adds {
            Operation::Add
        } else {
            Operation::Subtract
        },
        v,
        by,
    )
}

/// A sum or a difference of two values.
proof fn lemma_call_moved(
    e: Env,
    adds: bool,
    v: Value,
    by: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        !(v is List) && !(by is List) && !(by is Missing),
    ensures
        call(e, mover(adds), seq![v, by], false, inner) == Ok::<Value, Stop>(moves(adds, v, by)),
{
    reveal(call);
    let of = seq![v, by];
    assert(of.map_values(|v: Value| one(v)) =~= of);
    if v is Missing {
        assert(of[0] is Missing);
        assert(some_missing(of));
    } else {
        assert(!some_missing(of));
        assert(!some_list(of, 0));
        assert(!some_list(of, 1));
        if adds {
            lemma_add(e, of, inner);
        } else {
            lemma_subtract(e, of, inner);
        }
    }
}

proof fn lemma_add(e: Env, of: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, means::Function::Add, of, inner) == Ok::<Value, Stop>(
            arithmetic(Operation::Add, of[0], of[1]),
        ),
{
    reveal(function);
}

proof fn lemma_subtract(e: Env, of: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, means::Function::Subtract, of, inner) == Ok::<Value, Stop>(
            arithmetic(Operation::Subtract, of[0], of[1]),
        ),
{
    reveal(function);
}

/// The type of a value, as `type_of` gives it.
pub proof fn lemma_type_gives(w: World, xs: Seq<means::Term>, at: Scope, v: Value)
    requires
        xs.len() == 1,
        gives(w, xs[0], at, v),
    ensures
        gives(w, means::Term::Call(means::Function::TypeOf, xs, false), at, type_said(v)),
{
    reveal(gives);
    let x = means::Term::Call(means::Function::TypeOf, xs, false);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == type_said(v)) by {
        lemma_call(w, means::Function::TypeOf, xs, false, here);
        let f = nth_term(w, xs, here);
        lemma_each(1, f);
        assert(alike(here.part(0), at));
        assert(f(0) is Ok);
        if let Ok(of) = each(1, f) {
            assert(f(0) == Ok::<Value, Stop>(of[0]));
            assert(of =~= seq![v]);
            lemma_call_type(w.env, v, inner_of(w, means::Function::TypeOf, here.part(1)));
        }
    }
}

/// A sum or a difference.
pub proof fn lemma_moved_gives(
    w: World,
    adds: bool,
    xs: Seq<means::Term>,
    at: Scope,
    v: Value,
    by: Value,
)
    requires
        xs.len() == 2,
        gives(w, xs[0], at, v),
        gives(w, xs[1], at, by),
        !(v is List) && !(by is List) && !(by is Missing),
    ensures
        gives(w, means::Term::Call(mover(adds), xs, false), at, moves(adds, v, by)),
{
    reveal(gives);
    let g = mover(adds);
    let x = means::Term::Call(g, xs, false);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == moves(adds, v, by)) by {
        lemma_call(w, g, xs, false, here);
        let f = nth_term(w, xs, here);
        lemma_each(2, f);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        assert(f(0) is Ok && f(1) is Ok);
        if let Ok(of) = each(2, f) {
            assert(f(0) == Ok::<Value, Stop>(of[0]));
            assert(f(1) == Ok::<Value, Stop>(of[1]));
            assert(of =~= seq![v, by]);
            lemma_call_moved(w.env, adds, v, by, inner_of(w, g, here.part(2)));
        }
    }
}

/// The rows of a table that are so, in their order, each as it was.
pub open spec fn kept(rows: Table, holds: spec_fn(Record) -> bool) -> Table {
    rows.filter(|one: Tuple| holds(one.row))
}

/// "The rows whose predicate is true": a filter gives those of its input that its
/// predicate tells are so, and stops only where its input does.
pub proof fn lemma_filter_tells(w: World, p: means::Plan, at: Scope, holds: spec_fn(Record) -> bool)
    requires
        p matches means::Plan::Filter { condition, .. } && forall|here: Scope| #[trigger]
            tells(w, condition, here, holds(here.row)),
    ensures
        p matches means::Plan::Filter { input, .. } && table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(kept(rows, holds)),
        },
{
    filter_is(w, p, at);
    if let means::Plan::Filter { input, condition } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let (all, says) = (all_rows(rows), saying(w, condition));
            let f = |k: int|
                match says(at.part(9).on(all[k] as nat, rows[all[k]].row)) {
                    Ok(Truth::True) => Ok(seq![all[k]]),
                    Ok(_) => Ok(Seq::empty()),
                    Err(stop) => Err(stop),
                };
            assert forall|k: int| 0 <= k < rows.len() implies #[trigger] f(k) == Ok::<
                Seq<int>,
                Stop,
            >(
                if holds(rows[k].row) {
                    seq![k]
                } else {
                    Seq::empty()
                },
            ) by {
                let here = at.part(9).on(k as nat, rows[k].row);
                assert(tells(w, condition, here, holds(here.row)));
                reveal(tells);
                assert(alike(here, here));
            }
            lemma_kept(rows, holds, f, rows.len());
            assert(rows.take(rows.len() as int) =~= rows);
            assert(passing(says, rows, all, at.part(9)) == each_row(rows.len(), f));
            reveal(opentide_semantics::nodes::filter);
        }
    }
}

/// The numbers of the rows that are so give those rows.
proof fn lemma_kept(
    rows: Table,
    holds: spec_fn(Record) -> bool,
    f: spec_fn(int) -> Fate<Seq<int>>,
    n: nat,
)
    requires
        n <= rows.len(),
        forall|k: int|
            0 <= k < rows.len() ==> #[trigger] f(k) == Ok::<Seq<int>, Stop>(
                if holds(rows[k].row) {
                    seq![k]
                } else {
                    Seq::empty()
                },
            ),
    ensures
        each_row(n, f) matches Ok(of) && those(rows, of) == kept(rows.take(n as int), holds),
    decreases n,
{
    reveal(Seq::filter);
    if n == 0 {
        assert(those(rows, Seq::empty()) =~= kept(rows.take(0), holds));
    } else {
        let k = n - 1;
        lemma_kept(rows, holds, f, k as nat);
        assert(rows.take(n as int).drop_last() =~= rows.take(k));
        assert(rows.take(n as int).last() == rows[k]);
        assert(f(k) is Ok);
        let before = each_row(k as nat, f)->Ok_0;
        let of = each_row(n, f)->Ok_0;
        assert(those(rows, of) =~= if holds(rows[k].row) {
            those(rows, before).push(rows[k])
        } else {
            those(rows, before)
        });
    }
}

} // verus!

verus! {

/// Rows that are kept twice are those that are so both times.
pub proof fn lemma_kept_twice(
    rows: Table,
    first: spec_fn(Record) -> bool,
    then: spec_fn(Record) -> bool,
)
    ensures
        kept(kept(rows, first), then) == kept(rows, |row: Record| first(row) && then(row)),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        lemma_kept_twice(rows.drop_last(), first, then);
        let so_far = kept(rows.drop_last(), first);
        assert(so_far.push(rows.last()).drop_last() =~= so_far);
    }
}

/// Where every row is so, all are kept.
pub proof fn lemma_kept_all(rows: Table, holds: spec_fn(Record) -> bool)
    requires
        forall|row: Record| #[trigger] holds(row),
    ensures
        kept(rows, holds) == rows,
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        lemma_kept_all(rows.drop_last(), holds);
        assert(holds(rows.last().row));
        assert(rows.drop_last().push(rows.last()) =~= rows);
    }
}

/// The first `n` rows in an order, or all there are.
pub open spec fn first_in(rows: Table, order: Seq<int>, n: nat) -> Table {
    Seq::new(
        if n < rows.len() {
            n
        } else {
            rows.len()
        },
        |i: int| rows[order[i]],
    )
}

/// "The first n rows": with no `per` and no order, a `keep` that lets no tie stay
/// gives the first `n` rows of its input in an order that the engine picks, and
/// stops only where its input does.
pub proof fn lemma_keep_first_tells(w: World, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Keep { per, order, ties, past, .. } && per.terms.len() == 0 && order
            == means::Choice::Set(Seq::<means::OrderKey>::empty()) && ties == means::Choice::Set(
            KeepTies::Pick,
        ) && past == means::Choice::Set(PastKeep::Cut),
    ensures
        p matches means::Plan::Keep { input, n, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|order: Seq<int>| #[trigger]
                is_order(order, rows.len()) && out == first_in(rows, order, taken(w.env, n)),
        },
{
    keep_is(w, p, at);
    if let means::Plan::Keep { input, n, per, order, ties, past } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let (by, keys) = (ordering(w, order), keyed(w, per));
            reveal(keyed);
            reveal(ordering);
            reveal(opentide_semantics::meaning::by);
            reveal(reads);
            assert(keys.terms =~= Seq::empty());
            assert(by =~= Seq::empty());
            lemma_first_rows(w.env, rows, taken(w.env, n), keys, at.part(9));
        }
    }
}

/// A `keep` of no rows, with no `per` and no order, that fails past its number: it gives no row
/// where its input has none, and stops the run where it has one.
pub proof fn lemma_keep_none_tells(w: World, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Keep { n, per, order, past, .. } && n == means::Choice::Set(0nat)
            && per.terms.len() == 0 && order == means::Choice::Set(Seq::<means::OrderKey>::empty())
            && past == means::Choice::Set(PastKeep::Fail),
    ensures
        p matches means::Plan::Keep { input, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => if rows.len() == 0 {
                table(w, p, at) matches Ok(out) && out.len() == 0
            } else {
                table(w, p, at) == Err::<Table, Stop>(Stop::Run)
            },
        },
{
    keep_is(w, p, at);
    if let means::Plan::Keep { input, n, per, order, ties, past } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let (by, keys) = (ordering(w, order), keyed(w, per));
            reveal(keyed);
            reveal(ordering);
            reveal(opentide_semantics::meaning::by);
            reveal(reads);
            assert(keys.terms =~= Seq::empty());
            assert(by =~= Seq::empty());
            reveal(nodes::keep);
            reveal_with_fuel(each_row, 2);
            let here = at.part(9);
            let len = rows.len();
            lemma_one_group(keys, rows, here.part(0), len);
            if len > 0 {
                let all = Seq::new(len, |i: int| i);
                lemma_ordered_by_nothing(w.env, rows, all, here.part(1));
            }
        }
    }
}

/// The same of the node's table.
proof fn lemma_first_rows(e: Env, rows: Table, n: nat, per: KeyedBy, at: Scope)
    requires
        per.terms.len() == 0,
    ensures
        nodes::keep(e, rows, n, per, Seq::empty(), KeepTies::Pick, PastKeep::Cut, at) matches Ok(
            out,
        ) && exists|order: Seq<int>| #[trigger]
            is_order(order, rows.len()) && out == first_in(rows, order, n),
{
    reveal(nodes::keep);
    reveal_with_fuel(each_row, 2);
    let len = rows.len();
    lemma_one_group(per, rows, at.part(0), len);
    let order = picked(e, at.part(1).site, len);
    assert(is_order(order, len)) by {
        assert(is_order(Seq::new(len, |i: int| i), len));
    }
    let want = first_in(rows, order, n);
    let out = nodes::keep(e, rows, n, per, Seq::empty(), KeepTies::Pick, PastKeep::Cut, at);
    if len == 0 {
        assert(out->Ok_0 =~= want);
    } else {
        let all = Seq::new(len, |i: int| i);
        lemma_ordered_by_nothing(e, rows, all, at.part(1));
        assert(out->Ok_0 =~= want);
    }
    assert(is_order(order, len) && out->Ok_0 == want);
}

/// With no key, every row is in one group, in the input's order.
proof fn lemma_one_group(by: KeyedBy, rows: Table, at: Scope, n: nat)
    requires
        by.terms.len() == 0,
        n <= rows.len(),
    ensures
        grouped_by(by, rows, at, n) == Ok::<Groups, Stop>(
            Groups {
                groups: if n == 0 {
                    Seq::empty()
                } else {
                    seq![Group { values: Seq::empty(), rows: Seq::new(n, |i: int| i) }]
                },
                alone: Seq::empty(),
            },
        ),
    decreases n,
{
    if n > 0 {
        let i = (n - 1) as nat;
        lemma_one_group(by, rows, at, i);
        lemma_no_keys(by, at.on(i, rows[i as int].row));
        let one = seq![Some(Seq::<Value>::empty())];
        assert(one.drop_last() =~= Seq::<RowKey>::empty());
        reveal_with_fuel(with_row, 2);
        reveal_with_fuel(joined_by, 2);
        let empty = Groups { groups: Seq::empty(), alone: Seq::empty() };
        if i == 0 {
            assert(Seq::new(n, |i: int| i) =~= seq![0int]);
            assert(with_row(empty, one, i as int).groups =~= seq![
                Group { values: Seq::empty(), rows: Seq::new(n, |i: int| i) },
            ]);
        } else {
            let group = Group { values: Seq::empty(), rows: Seq::new(i, |i: int| i) };
            let before = Groups { groups: seq![group], alone: Seq::empty() };
            assert(group.rows.push(i as int) =~= Seq::new(n, |i: int| i));
            assert(with_row(before, one, i as int).groups =~= seq![
                Group { values: Seq::empty(), rows: Seq::new(n, |i: int| i) },
            ]);
        }
    }
}

/// A row with no key has the one key of no values.
proof fn lemma_no_keys(by: KeyedBy, at: Scope)
    requires
        by.terms.len() == 0,
    ensures
        row_keys(by, at) == Ok::<Seq<RowKey>, Stop>(seq![Some(Seq::<Value>::empty())]),
{
    let none = Seq::<Value>::empty();
    let each_one = seq![Some(none)];
    assert(read_all(by.terms, at) == Ok::<Seq<Value>, Stop>(none));
    let columns = none.map_values(|v: Value| choices(v, by.list));
    assert(columns =~= Seq::<Seq<Value>>::empty());
    let ways = product(columns);
    assert(ways =~= seq![none]);
    assert(ways.drop_last() =~= Seq::<Seq<Value>>::empty());
    reveal_with_fuel(different_keys, 2);
    assert(different_keys(ways) =~= seq![none]);
    reveal_with_fuel(Seq::filter, 2);
    assert(!lacks(none));
    assert(seq![none].filter(|k: Seq<Value>| !lacks(k)) =~= seq![none]);
    assert(keys_of(by, none) =~= each_one);
}

/// Rows in an order of no keys stand as the engine picks them.
proof fn lemma_ordered_by_nothing(e: Env, rows: Table, all: Seq<int>, at: Scope)
    requires
        all == Seq::new(rows.len(), |i: int| i),
    ensures
        ordered(e, Seq::empty(), rows, all, at) == Ok::<Seq<Placed>, Stop>(
            Seq::new(
                rows.len(),
                |k: int| Placed { row: picked(e, at.site, rows.len())[k], place: Seq::empty() },
            ),
        ),
{
    let len = rows.len();
    let order = picked(e, at.site, len);
    assert(is_order(order, len)) by {
        assert(is_order(Seq::new(len, |i: int| i), len));
    }
    assert forall|i: int| 0 <= i < order.len() implies 0 <= #[trigger] order[i] < len by {}
    lemma_as_ordered(order, len);
    let by = Seq::<By>::empty();
    let place = |k: int|
        match place_of(by, at.on(order[k] as nat, rows[order[k]].row)) {
            Ok(place) => Ok(seq![Placed { row: order[k], place }]),
            Err(stop) => Err(stop),
        };
    let found = Seq::new(len, |k: int| Placed { row: order[k], place: Seq::empty() });
    assert forall|k: int| 0 <= k < len implies #[trigger] place(k) == Ok::<Seq<Placed>, Stop>(
        seq![found[k]],
    ) by {
        let here = at.on(order[k] as nat, rows[order[k]].row);
        assert(by.map_values(|b: By| b.term) =~= Seq::empty());
        assert(as_keys(Seq::<Value>::empty()) =~= Seq::empty());
        assert(place_of(by, here) == Ok::<Seq<Key>, Stop>(Seq::empty()));
    }
    lemma_each_one(len, place, found);
    let tied = |a: Placed, b: Placed| places(by, a.place, b.place, by.len());
    assert forall|a: Placed, b: Placed| !(#[trigger] tied(a, b) is After) by {
        reveal_with_fuel(places, 1);
    }
    lemma_sorted_tied(found, tied);
    assert(found.take(len as int) =~= found);
    assert(in_picked_order(e, rows, all, at) == order);
    assert(each_row(len, place) == Ok::<Seq<Placed>, Stop>(found));
    assert(sorted(found, tied) == found);
}

/// Where each passes, a filter leaves all.
pub proof fn lemma_all_stay<T>(of: Seq<T>, passes: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> passes(#[trigger] of[i]),
    ensures
        of.filter(passes) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies passes(#[trigger] rest[i]) by {
            assert(rest[i] == of[i]);
        }
        lemma_all_stay(rest, passes);
        assert(passes(of[of.len() - 1]));
        assert(rest.push(of.last()) =~= of);
    }
}

/// Where each number below `n` gives one row, the rows are those, in order.
pub proof fn lemma_each_one<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>, of: Seq<T>)
    requires
        n <= of.len(),
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == Ok::<Seq<T>, Stop>(seq![of[k]]),
    ensures
        each_row(n, f) == Ok::<Seq<T>, Stop>(of.take(n as int)),
    decreases n,
{
    if n == 0 {
        assert(of.take(0) =~= Seq::<T>::empty());
    } else {
        let k = (n - 1) as nat;
        lemma_each_one(k, f, of);
        assert(f(k as int) == Ok::<Seq<T>, Stop>(seq![of[k as int]]));
        assert(of.take(k as int) + seq![of[k as int]] =~= of.take(n as int));
    }
}

/// Items of which none comes after another stay as they are.
proof fn lemma_sorted_tied<T>(items: Seq<T>, by: spec_fn(T, T) -> Order)
    requires
        forall|a: T, b: T| !(#[trigger] by(a, b) is After),
    ensures
        sorted(items, by) == items,
    decreases items.len(),
{
    if items.len() > 0 {
        let rest = items.drop_last();
        lemma_sorted_tied(rest, by);
        assert(rest.len() > 0 ==> !(by(rest.last(), items.last()) is After));
        assert(rest.push(items.last()) =~= items);
    }
}

/// An order of `n` things holds each of their numbers once.
pub(crate) proof fn lemma_is_order(s: Seq<int>, n: nat)
    requires
        is_order(s, n),
    ensures
        s.no_duplicates(),
        forall|j: int| #[trigger] s.contains(j) <==> 0 <= j < n,
{
    assert forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j implies s[i]
        != s[j] by {
        if i < j {
            assert(s[i] != s[j]);
        } else {
            assert(s[j] != s[i]);
        }
    }
    s.unique_seq_to_set();
    let all = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(s.to_set().subset_of(all)) by {
        assert forall|x: int| #[trigger] s.to_set().contains(x) implies all.contains(x) by {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(0 <= s[i] < n);
        }
    }
    vstd::set_lib::lemma_subset_equality(s.to_set(), all);
    assert forall|j: int| #[trigger] s.contains(j) <==> 0 <= j < n by {
        assert(s.contains(j) <==> s.to_set().contains(j));
        assert(all.contains(j) <==> 0 <= j < n);
    }
}

/// Where each of the numbers stands once among all rows, the rows in the picked
/// order are that order.
proof fn lemma_as_ordered(order: Seq<int>, len: nat)
    requires
        forall|i: int| 0 <= i < order.len() ==> 0 <= #[trigger] order[i] < len,
    ensures
        as_ordered(order, Seq::new(len, |i: int| i)) == order,
    decreases order.len(),
{
    if order.len() > 0 {
        let rest = order.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies 0 <= #[trigger] rest[i] < len by {
            assert(rest[i] == order[i]);
        }
        lemma_as_ordered(rest, len);
        let last = order.last();
        assert(last == order[order.len() - 1]);
        lemma_once(len, last);
        assert(Seq::new(1, |k: int| last) =~= seq![last]);
        assert(rest + seq![last] =~= order);
    }
}

/// A number below `n` stands once among the numbers below `n`.
proof fn lemma_once(n: nat, x: int)
    requires
        0 <= x,
    ensures
        times_in(Seq::new(n, |i: int| i), x) == if x < n {
            1nat
        } else {
            0nat
        },
    decreases n,
{
    if n > 0 {
        let k = (n - 1) as nat;
        assert(Seq::new(n, |i: int| i).drop_last() =~= Seq::new(k, |i: int| i));
        lemma_once(k, x);
    }
}

} // verus!
