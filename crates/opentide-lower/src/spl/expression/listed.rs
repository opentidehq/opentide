//! The parts of a list as terms: one place, several, how they are ordered, and a list as
//! Splunk has one, which is its value where it has one and nothing where it has none.
use super::choose::unless_empty;
#[cfg(verus_keep_ghost)]
use super::texts_said::lemma_without;
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, comes_out, how_many, lemma_call_worth};
use crate::called::{plain_call, size};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
use crate::spl::table::whole;
#[cfg(verus_keep_ghost)]
use crate::told::{there, worth};
#[cfg(verus_keep_ghost)]
use crate::worked::two_worth;
use crate::worked::{Work, first_there, work};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    call, different, extreme, function, get, position_of, present, slice, some_list, some_missing,
    sorted,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Function;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::whole as whole_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, key, keys, listed, one};
use vstd::prelude::*;

/// The names of the functions of the module that are called here.
#[cfg(verus_keep_ghost)]
#[allow(unused_macros, reason = "the erased proofs are its only users")]
macro_rules! called_here {
    () => { letters!["split" "join" "size" "list" "get" "concat" "least" "slice" "list_sort"
        "list_distinct" "list_concat" "list_zip" "index_of"] };
}

verus! {

// ---- What each gives
/// The one value of a list that has one, and of what is no list.
pub(super) open spec fn only(v: Value) -> Value {
    if one(v) is List {
        Value::Missing
    } else {
        one(v)
    }
}

/// The value at a place, from the end where that is negative.
pub(super) open spec fn at_place(v: Value, at: int) -> Value {
    let i = if at < 0 {
        at + listed(v).len()
    } else {
        at
    };
    if !(v is Missing) && 0 <= i < listed(v).len() {
        listed(v)[i]
    } else {
        Value::Missing
    }
}

/// Some values as Splunk has them: none is nothing, and one is that value.
pub(super) open spec fn held_as(items: Seq<Value>) -> Value {
    if items.len() == 0 {
        Value::Missing
    } else if items.len() == 1 {
        items[0]
    } else {
        Value::List(items)
    }
}

/// The same of a list of a module's.
pub(super) open spec fn shaped(v: Value) -> Value {
    match v {
        Value::List(items) => held_as(items),
        _ => v,
    }
}

/// Whether no value of a list is a list or nothing.
pub(super) open spec fn is_flat(v: Value) -> bool {
    v matches Value::List(items) ==> forall|i: int|
        0 <= i < items.len() ==> !(#[trigger] items[i] is List) && !(items[i] is Missing)
}

/// A function of the values, for what has some.
pub(super) open spec fn of_all(v: Value, f: spec_fn(Seq<Value>) -> Seq<Value>) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        Value::List(f(listed(v)))
    }
}

/// A module's order of values.
pub(super) open spec fn by_key() -> spec_fn(Seq<Value>) -> Seq<Value> {
    |of: Seq<Value>| sorted(of, |a: Value, b: Value| keys(key(a), key(b)))
}

/// A module's values without repeats.
pub(super) open spec fn once() -> spec_fn(Seq<Value>) -> Seq<Value> {
    |of: Seq<Value>| different(of)
}

// ---- That the functions give it
proof fn lemma_least(e: Env, v: Value)
    ensures
        comes_out(e, Function::Least, seq![v], only(v)),
{
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, Function::Least, seq![v], false, inner) == Ok::<Value, Stop>(only(v)) by {
        reveal(call);
        let ones = seq![v].map_values(|v: Value| one(v));
        assert(ones =~= seq![one(v)]);
        assert(ones =~= Seq::<Value>::empty().push(one(v)));
        let f = |v: Value| !(v is Missing);
        reveal_with_fuel(Seq::filter, 2);
        assert(ones.drop_last() =~= Seq::<Value>::empty());
        let left = present(ones);
        if one(v) is Missing {
            assert(left =~= Seq::<Value>::empty());
        } else {
            assert(left =~= seq![one(v)]);
            assert(left[0] == one(v));
        }
    }
}

/// [`lemma_get`] of the function alone, which the solver has to read by itself.
#[verifier::spinoff_prover]
proof fn lemma_taken(e: Env, v: Value, at: int, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        fits(at),
        !(v is Missing),
    ensures
        function(e, Function::Get, seq![v, Value::Int(at)], inner) == Ok::<Value, Stop>(
            at_place(v, at),
        ),
{
    reveal(function);
    let args = seq![v, Value::Int(at)];
    assert(args[0] == v && args[1] == Value::Int(at));
    lemma_whole(at);
}

proof fn lemma_get(e: Env, v: Value, at: int)
    requires
        fits(at),
    ensures
        comes_out(e, Function::Get, seq![v, Value::Int(at)], at_place(v, at)),
{
    let args = seq![v, Value::Int(at)];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, Function::Get, args, false, inner) == Ok::<Value, Stop>(at_place(v, at)) by {
        reveal(call);
        assert(args[0] == v && args[1] == Value::Int(at));
        if v is Missing {
            assert(some_missing(args));
        } else {
            assert(!some_missing(args));
            lemma_taken(e, v, at, inner);
        }
    }
}

/// A whole number is one.
proof fn lemma_whole(n: int)
    requires
        fits(n),
    ensures
        whole_of(Value::Int(n)) == Some(n),
        one(Value::Int(n)) == Value::Int(n),
{
}

/// The part of a list from one place on, or so many from there.
pub(super) open spec fn sliced(v: Value, from: int, many: Option<int>) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        Value::List(slice(listed(v), from, many))
    }
}

/// [`lemma_slice`] of the function alone, which the solver has to read by itself.
#[verifier::spinoff_prover]
proof fn lemma_rest(e: Env, v: Value, from: int, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        fits(from),
    ensures
        function(e, Function::Slice, seq![v, Value::Int(from)], inner) == Ok::<Value, Stop>(
            Value::List(slice(listed(v), from, None)),
        ),
{
    hide(slice);
    reveal(function);
    let args = seq![v, Value::Int(from)];
    assert(args.len() == 2 && args[0] == v && args[1] == Value::Int(from));
    lemma_whole(from);
}

proof fn lemma_slice(e: Env, v: Value, from: int)
    requires
        fits(from),
    ensures
        comes_out(e, Function::Slice, seq![v, Value::Int(from)], sliced(v, from, None)),
{
    let args = seq![v, Value::Int(from)];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, Function::Slice, args, false, inner) == Ok::<Value, Stop>(
            sliced(v, from, None),
        ) by {
        reveal(call);
        assert(args[0] == v && args[1] == Value::Int(from));
        if v is Missing {
            assert(some_missing(args));
        } else {
            assert(!some_missing(args));
            lemma_rest(e, v, from, inner);
        }
    }
}

/// [`lemma_slice_of`] of the function alone, which the solver has to read by itself.
#[verifier::spinoff_prover]
proof fn lemma_part(
    e: Env,
    v: Value,
    from: int,
    many: int,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        fits(from),
        fits(many),
    ensures
        function(e, Function::Slice, seq![v, Value::Int(from), Value::Int(many)], inner) == Ok::<
            Value,
            Stop,
        >(Value::List(slice(listed(v), from, Some(many)))),
{
    hide(slice);
    reveal(function);
    let args = seq![v, Value::Int(from), Value::Int(many)];
    assert(args.len() == 3 && args[0] == v && args[1] == Value::Int(from) && args[2] == Value::Int(
        many,
    ));
    lemma_whole(from);
    lemma_whole(many);
}

proof fn lemma_slice_of(e: Env, v: Value, from: int, many: int)
    requires
        fits(from),
        fits(many),
    ensures
        comes_out(
            e,
            Function::Slice,
            seq![v, Value::Int(from), Value::Int(many)],
            sliced(v, from, Some(many)),
        ),
{
    let args = seq![v, Value::Int(from), Value::Int(many)];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, Function::Slice, args, false, inner) == Ok::<Value, Stop>(
            sliced(v, from, Some(many)),
        ) by {
        reveal(call);
        assert(args[0] == v && args[1] == Value::Int(from) && args[2] == Value::Int(many));
        if v is Missing {
            assert(some_missing(args));
        } else {
            assert(!some_missing(args));
            lemma_part(e, v, from, many, inner);
        }
    }
}

/// A part of nothing is nothing, however long.
proof fn lemma_slice_none(e: Env, from: Value, many: Value)
    ensures
        comes_out(e, Function::Slice, seq![Value::Missing, from, many], Value::Missing),
{
    let args = seq![Value::Missing, from, many];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, Function::Slice, args, false, inner) == Ok::<Value, Stop>(Value::Missing) by {
        reveal(call);
        assert(args[0] is Missing);
        assert(some_missing(args));
    }
}

proof fn lemma_sort(e: Env, v: Value)
    ensures
        comes_out(e, Function::ListSort, seq![v], of_all(v, by_key())),
{
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, Function::ListSort, seq![v], false, inner) == Ok::<Value, Stop>(
            of_all(v, by_key()),
        ) by {
        reveal(call);
        reveal(function);
        assert(seq![v][0] == v);
    }
}

proof fn lemma_distinct(e: Env, v: Value)
    ensures
        comes_out(e, Function::ListDistinct, seq![v], of_all(v, once())),
{
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, Function::ListDistinct, seq![v], false, inner) == Ok::<Value, Stop>(
            of_all(v, once()),
        ) by {
        reveal(call);
        reveal(function);
        assert(seq![v][0] == v);
    }
}

/// Where a value first stands in a list.
pub(super) open spec fn stands_at(v: Value, what: Value) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        position_of(listed(v), what, 0)
    }
}

/// [`lemma_index`] of the function alone, which the solver has to read by itself.
#[verifier::spinoff_prover]
proof fn lemma_position(e: Env, v: Value, what: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        !(v is Str),
    ensures
        function(e, Function::IndexOf, seq![v, what], inner) == Ok::<Value, Stop>(
            position_of(listed(v), what, 0),
        ),
{
    reveal(function);
    let args = seq![v, what];
    assert(args[0] == v && args[1] == what);
}

proof fn lemma_index(e: Env, v: Value, what: Value)
    requires
        !(v is Str),
        !(what is Missing),
    ensures
        comes_out(e, Function::IndexOf, seq![v, what], stands_at(v, what)),
{
    let args = seq![v, what];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, Function::IndexOf, args, false, inner) == Ok::<Value, Stop>(stands_at(v, what)) by {
        reveal(call);
        assert(args[0] == v && args[1] == what);
        if v is Missing {
            assert(some_missing(args));
        } else {
            assert(!some_missing(args));
            lemma_position(e, v, what, inner);
        }
    }
}

/// Those of some values one after another.
pub(super) open spec fn in_a_row(of: Seq<Value>) -> Seq<Value> {
    present(of.map_values(|v: Value| listed(v)).flatten())
}

proof fn lemma_appended(e: Env, of: Seq<Value>)
    ensures
        comes_out(e, Function::ListConcat, of, Value::List(in_a_row(of))),
{
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, Function::ListConcat, of, false, inner) == Ok::<Value, Stop>(
            Value::List(in_a_row(of)),
        ) by {
        reveal(call);
    }
}

} // verus!

// ---- As terms
/// The one value of a list that has one; nothing for one that has none or several.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, only(v)),
)]
pub(super) fn least(of: Term) -> Term {
    proof! { called_here!(); }
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let r = plain_call("least", args);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, only(v)) by {
            lemma_least(w.env, v);
            lemma_call_worth(w, r, Function::Least, given, at, seq![v], only(v));
        }
    }
    r
}

/// The value at a place.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, at_place(v, place as int)),
)]
pub(super) fn placed_at(of: Term, place: i64) -> Term {
    proof! { called_here!(); }
    let args = vec![of, whole(place)];
    proof_decl! { let ghost given = args@; }
    let r = plain_call("get", args);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, at_place(v, place as int)) by {
            lemma_get(w.env, v, place as int);
            assert(worth(w, given[1], at, Value::Int(place as int)));
            lemma_call_worth(w, r, Function::Get, given, at, seq![v, Value::Int(place as int)], at_place(v, place as int));
        }
    }
    r
}

/// The values from a place on.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, sliced(v, from as int, None)),
)]
fn on_from(of: Term, from: i64) -> Term {
    proof! { called_here!(); }
    let args = vec![of, whole(from)];
    proof_decl! { let ghost given = args@; }
    let r = plain_call("slice", args);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, sliced(v, from as int, None)) by {
            lemma_slice(w.env, v, from as int);
            assert(worth(w, given[1], at, Value::Int(from as int)));
            lemma_call_worth(w, r, Function::Slice, given, at, seq![v, Value::Int(from as int)], sliced(v, from as int, None));
        }
    }
    r
}

/// So many values from a place on.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value, n: int| fits(n) && #[trigger] two_worth(w, of, many, at, v, Value::Int(n))
            ==> worth(w, r, at, sliced(v, from as int, Some(n))),
        forall|w: World, at: Scope, n: Value| #[trigger] two_worth(w, of, many, at, Value::Missing, n)
            ==> worth(w, r, at, Value::Missing),
)]
fn so_many_from(of: Term, from: i64, many: Term) -> Term {
    proof! { called_here!(); }
    let args = vec![of, whole(from), many];
    proof_decl! { let ghost given = args@; }
    let r = plain_call("slice", args);
    proof! {
        assert forall|w: World, at: Scope, v: Value, n: int| fits(n) && #[trigger] two_worth(w, of, many, at, v, Value::Int(n))
            implies worth(w, r, at, sliced(v, from as int, Some(n))) by {
            lemma_slice_of(w.env, v, from as int, n);
            assert(worth(w, given[1], at, Value::Int(from as int)));
            lemma_call_worth(w, r, Function::Slice, given, at, seq![v, Value::Int(from as int), Value::Int(n)], sliced(v, from as int, Some(n)));
        }
        assert forall|w: World, at: Scope, n: Value| #[trigger] two_worth(w, of, many, at, Value::Missing, n)
            implies worth(w, r, at, Value::Missing) by {
            lemma_slice_none(w.env, Value::Int(from as int), n);
            assert(worth(w, given[1], at, Value::Int(from as int)));
            lemma_call_worth(w, r, Function::Slice, given, at, seq![Value::Missing, Value::Int(from as int), n], Value::Missing);
        }
    }
    r
}

/// The values of a list in the module's order.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, of_all(v, by_key())),
)]
pub(super) fn in_order(of: Term) -> Term {
    proof! { called_here!(); }
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let r = plain_call("list_sort", args);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, of_all(v, by_key())) by {
            lemma_sort(w.env, v);
            lemma_call_worth(w, r, Function::ListSort, given, at, seq![v], of_all(v, by_key()));
        }
    }
    r
}

/// The values of a list, each once.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, of_all(v, once())),
)]
pub(super) fn each_once(of: Term) -> Term {
    proof! { called_here!(); }
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let r = plain_call("list_distinct", args);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, of_all(v, once())) by {
            lemma_distinct(w.env, v);
            lemma_call_worth(w, r, Function::ListDistinct, given, at, seq![v], of_all(v, once()));
        }
    }
    r
}

/// Where a value first stands in a list that is no text.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value, u: Value| #[trigger] two_worth(w, of, what, at, v, u) && !(v is Str) && !(u is Missing)
            ==> worth(w, r, at, stands_at(v, u)),
)]
pub(super) fn index_of(of: Term, what: Term) -> Term {
    proof! { called_here!(); }
    let args = vec![of, what];
    proof_decl! { let ghost given = args@; }
    let r = plain_call("index_of", args);
    proof! {
        assert forall|w: World, at: Scope, v: Value, u: Value| #[trigger] two_worth(w, of, what, at, v, u) && !(v is Str) && !(u is Missing)
            implies worth(w, r, at, stands_at(v, u)) by {
            lemma_index(w.env, v, u);
            lemma_call_worth(w, r, Function::IndexOf, given, at, seq![v, u], stands_at(v, u));
        }
    }
    r
}

/// The values of several one after another.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, vs: Seq<Value>| #[trigger] all_worth(w, of@, at, vs) ==> worth(w, r, at, Value::List(in_a_row(vs))),
)]
pub(super) fn appended(of: Vec<Term>) -> Term {
    proof! { called_here!(); }
    proof_decl! { let ghost given = of@; }
    let r = plain_call("list_concat", of);
    proof! {
        assert forall|w: World, at: Scope, vs: Seq<Value>| #[trigger] all_worth(w, given, at, vs) implies worth(w, r, at, Value::List(in_a_row(vs))) by {
            lemma_appended(w.env, vs);
            lemma_call_worth(w, r, Function::ListConcat, given, at, vs, Value::List(in_a_row(vs)));
        }
    }
    r
}

/// A list as Splunk has it: one of one value is that value, and one of none is nothing.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, list, at, v) && is_flat(v) ==> worth(w, r, at, shaped(v)),
)]
pub(super) fn as_held(list: Term) -> Term {
    let same = list.again();
    let single = least(same);
    let several = unless_empty(list);
    let r = first_there(single, several);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, list, at, v) && is_flat(v) implies worth(w, r, at, shaped(v)) by {
            assert(worth(w, same, at, v));
            let rest = if there(v) { v } else { Value::Missing };
            assert(two_worth(w, single, several, at, only(v), rest));
            if let Value::List(items) = v {
                reveal_with_fuel(one, 2);
                if items.len() == 0 {
                    assert(items =~= Seq::<Value>::empty());
                }
            }
        }
    }
    r
}

verus! {

/// The values from one place to another, both taken.
pub(super) open spec fn cut_out(items: Seq<Value>, first: int, last: int) -> Seq<Value> {
    let len = items.len() as int;
    let i = if first >= 0 {
        first
    } else {
        first + len
    };
    let j = if last >= 0 {
        last
    } else {
        last + len
    };
    let from = if i < 0 {
        0
    } else {
        i
    };
    let to = if j > len - 1 {
        len - 1
    } else {
        j
    };
    if from > to {
        Seq::empty()
    } else {
        items.subrange(from, to + 1)
    }
}

/// The places of a part whose first is not behind its last, of one sign, or from the start
/// up to one that is counted from the end.
pub(in crate::spl) open spec fn in_line(first: int, last: int) -> bool {
    if first >= 0 {
        last < 0 || first <= last
    } else {
        last < 0 && first <= last
    }
}

/// The same of a value.
pub(super) open spec fn part_from(v: Value, first: int, last: int) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        Value::List(cut_out(listed(v), first, last))
    }
}

/// How each part is cut.
proof fn lemma_cut(items: Seq<Value>, first: int, last: int)
    requires
        in_line(first, last),
    ensures
        last == -1 || last >= items.len() ==> slice(items, first, None) =~= cut_out(
            items,
            first,
            last,
        ),
        first >= 0 && last >= 0 ==> slice(items, first, Some(last - first + 1)) =~= cut_out(
            items,
            first,
            last,
        ),
        last < 0 ==> ({
            let head = slice(items, 0, Some(items.len() + last + 1));
            &&& first >= 0 ==> slice(head, first, None) =~= cut_out(items, first, last)
            &&& first < 0 ==> slice(head, first - last - 1, None) =~= cut_out(items, first, last)
        }),
{
}

} // verus!

/// The values up to a place that is counted from the end.
#[verus_spec(r =>
    requires
        i64::MIN < last < -1,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && listed(v).len() <= i64::MAX
            ==> worth(w, r, at, sliced(v, 0, Some(listed(v).len() + last + 1))),
)]
fn up_to(of: Term, last: i64) -> Term {
    let same = of.again();
    let long = size(same);
    let less = whole(-(last + 1));
    let many = work(Work::Subtract, long, less);
    let r = so_many_from(of, 0, many);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && listed(v).len() <= i64::MAX
            implies worth(w, r, at, sliced(v, 0, Some(listed(v).len() + last + 1))) by {
            assert(worth(w, same, at, v));
            assert(worth(w, long, at, how_many(v)));
            assert(two_worth(w, long, less, at, how_many(v), Value::Int(-(last + 1))));
            let n = listed(v).len() + last + 1;
            if v is Missing {
                let u = Work::Subtract.gives(Value::Missing, Value::Int(-(last + 1)));
                assert(worth(w, many, at, u));
                assert(two_worth(w, of, many, at, v, u));
            } else {
                lemma_without(listed(v).len() as int, -(last + 1));
                assert(worth(w, many, at, Value::Int(n)));
                assert(two_worth(w, of, many, at, v, Value::Int(n)));
            }
        }
    }
    r
}

/// The values from one place of a list to another, both included.
#[verus_spec(r =>
    requires
        in_line(first as int, last as int),
        first > i64::MIN && last > i64::MIN,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && listed(v).len() <= i64::MAX
            ==> worth(w, r, at, part_from(v, first as int, last as int)),
)]
pub(super) fn part_of(of: Term, first: i64, last: i64) -> Term {
    if last == -1 || last == i64::MAX {
        let r = on_from(of, first);
        proof! {
            assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && listed(v).len() <= i64::MAX
                implies worth(w, r, at, part_from(v, first as int, last as int)) by {
                lemma_cut(listed(v), first as int, last as int);
            }
        }
        return r;
    }
    if last >= 0 {
        let many = whole(last - first + 1);
        proof_decl! { let ghost n = last - first + 1; }
        let r = so_many_from(of, first, many);
        proof! {
            assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && listed(v).len() <= i64::MAX
                implies worth(w, r, at, part_from(v, first as int, last as int)) by {
                lemma_cut(listed(v), first as int, last as int);
                assert(two_worth(w, of, many, at, v, Value::Int(n)));
            }
        }
        return r;
    }
    let head = up_to(of, last);
    proof_decl! { let ghost cut = head; }
    let r = on_from(head, if first >= 0 { first } else { first - last - 1 });
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && listed(v).len() <= i64::MAX
            implies worth(w, r, at, part_from(v, first as int, last as int)) by {
            lemma_cut(listed(v), first as int, last as int);
            assert(worth(w, cut, at, sliced(v, 0, Some(listed(v).len() + last + 1))));
        }
    }
    r
}
