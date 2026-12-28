//! The field that an entry tests: as it is, with every dash as a `-`, or a part of the time that
//! it holds.
//!
//! What is proved: the term has the value that `meaning` gives the field, each value of a field of
//! several read by itself.
use opentide_semantics::words::DatePart;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, Sym, dash_read, dashed, each_read, field_of, is_dash, is_nothing, is_there, itself,
    part_of, part_read, text_in, with_one_dash, zone_of,
};
use super::unknown;
use crate::form::{Choice, Json, Term, Value as _, text};
#[cfg(verus_keep_ghost)]
use crate::made::{
    self, Reads as _, lemma_absent, lemma_read_term, lemma_there, says_term, written,
};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_each, lemma_plain_gives, worth};
use crate::words::Kind;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, readers};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    call, function, group_text, present, reads_lists, some_list, some_missing, swapped,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{inner_of, lemma_call, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Fraction, OnFail};

/// The names of keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// A function of one value that is asked of each value of a list.
pub(super) open spec fn reads_one(f: means::Function) -> bool {
    f is Replace || f is DatePart || f is Lower || (f matches means::Function::Cast { to, .. } && !(
    to is List))
}

/// What a function gives for one value beside its other arguments.
pub(super) open spec fn of_one(
    e: Env,
    f: means::Function,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
    read: spec_fn(Value) -> Value,
) -> bool {
    forall|a: Value|
        !(a is Missing) && !(a is List) ==> {
            &&& function(e, f, #[trigger] args.update(0, a), inner) == Ok::<Value, Stop>(read(a))
            &&& !(read(a) is List)
        }
}

/// Values none of which is a list, listed one after the other, are they.
pub(super) proof fn lemma_flat(of: Seq<Value>)
    requires
        forall|i: int| 0 <= i < of.len() ==> !((#[trigger] of[i]) is List),
    ensures
        of.map_values(|v: Value| listed(v)).flatten() == of,
    decreases of.len(),
{
    let all = of.map_values(|v: Value| listed(v));
    if of.len() == 0 {
        assert(all =~= Seq::empty());
        assert(all.flatten() =~= of);
    } else {
        let less = of.drop_last();
        lemma_flat(less);
        all.lemma_flatten_and_flatten_alt_are_equivalent();
        let some = less.map_values(|v: Value| listed(v));
        some.lemma_flatten_and_flatten_alt_are_equivalent();
        assert(all.drop_last() =~= some);
        assert(all.last() =~= seq![of.last()]);
        assert(all.flatten() =~= of);
    }
}

/// A call that reads each value of a list by itself.
pub(super) proof fn lemma_call_each(
    e: Env,
    f: means::Function,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
    read: spec_fn(Value) -> Value,
)
    requires
        reads_one(f),
        args.len() > 0,
        forall|i: int|
            0 < i < args.len() ==> !((#[trigger] args[i]) is Missing) && !(args[i] is List),
        of_one(e, f, args, inner, read),
    ensures
        call(e, f, args, true, inner) == Ok::<Value, Stop>(each_read(args[0], read)),
{
    reveal(call);
    let v = one(args[0]);
    let ones = args.map_values(|v: Value| one(v));
    assert(ones =~= args.update(0, v));
    if v is Missing {
        assert(ones[0] is Missing);
        assert(some_missing(ones));
    } else {
        assert(!some_missing(ones));
        if let Value::List(items) = v {
            assert(ones[0] is List);
            assert(some_list(ones, 0));
            assert(!some_list(ones, 1));
            let g = |i: int|
                if one(items[i]) is Missing || one(items[i]) is List {
                    Ok::<Value, Stop>(Value::Missing)
                } else {
                    function(e, f, ones.update(0, one(items[i])), inner)
                };
            let h = |item: Value|
                if one(item) is Missing || one(item) is List {
                    Value::Missing
                } else {
                    read(one(item))
                };
            let all = items.map_values(h);
            assert forall|i: int| 0 <= i < items.len() implies #[trigger] g(i) == Ok::<Value, Stop>(
                all[i],
            ) && !(all[i] is List) by {
                assert(ones.update(0, one(items[i])) =~= args.update(0, one(items[i])));
            }
            lemma_each(items.len(), g);
            if let Ok(found) = each(items.len(), g) {
                assert forall|i: int| 0 <= i < items.len() implies found[i] == all[i] by {
                    assert(g(i) == Ok::<Value, Stop>(found[i]));
                }
                assert(found =~= all);
            }
            lemma_flat(all);
            assert(call(e, f, args, true, inner) == Ok::<Value, Stop>(Value::List(present(all))));
        } else {
            assert(!some_list(ones, 0));
            assert(call(e, f, args, true, inner) == function(e, f, ones, inner));
        }
    }
}

/// The same of a term, whose other arguments are constants.
proof fn lemma_reads_each(
    w: World,
    f: means::Function,
    xs: Seq<means::Term>,
    at: Scope,
    args: Seq<Value>,
    read: spec_fn(Value) -> Value,
)
    requires
        reads_one(f),
        args.len() == xs.len(),
        args.len() > 0,
        forall|i: int| 0 <= i < args.len() ==> gives(w, #[trigger] xs[i], at, args[i]),
        forall|i: int|
            0 < i < args.len() ==> !((#[trigger] args[i]) is Missing) && !(args[i] is List),
        forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            of_one(w.env, f, args, inner, read),
    ensures
        gives(w, means::Term::Call(f, xs, true), at, each_read(args[0], read)),
{
    let x = means::Term::Call(f, xs, true);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == each_read(args[0], read)) by {
        lemma_call(w, f, xs, true, here);
        let g = nth_term(w, xs, here);
        lemma_each(xs.len(), g);
        assert forall|i: int| 0 <= i < xs.len() implies #[trigger] g(i) == Ok::<Value, Stop>(
            args[i],
        ) by {
            assert(gives(w, xs[i], at, args[i]));
            assert(alike(here.part(i as nat), at));
            reveal(gives);
        }
        if let Ok(of) = each(xs.len(), g) {
            assert forall|i: int| 0 <= i < args.len() implies of[i] == args[i] by {
                assert(g(i) == Ok::<Value, Stop>(of[i]));
            }
            assert(of =~= args);
        }
        let inner = inner_of(w, f, here.part(xs.len()));
        assert(of_one(w.env, f, args, inner, read));
        lemma_call_each(w.env, f, args, inner, read);
    }
    reveal(gives);
}

/// The JSON of a call that reads each value of a list.
pub(super) open spec fn each_json(
    name: Text,
    args: formal::Json,
    more: Seq<(Text, formal::Json)>,
) -> formal::Json {
    formal::Json::Object(
        seq![
            ("call"@, formal::Json::Str(name)),
            ("args"@, args),
            ("lists"@, formal::Json::Str("each"@)),
        ] + more,
    )
}

/// How the calls that are made here are read.
proof fn lemma_each_read_so(
    name: Text,
    args: formal::Json,
    more: Seq<(Text, formal::Json)>,
    x: means::Term,
) -> (f: means::Function)
    requires
        says_term(each_json(name, args, more), x),
        name == "replace"@ && more.len() == 0 || name == "cast"@ && more == seq![
            ("to"@, Kind::Time.formal()),
        ] || name == "date_part"@ && more.len() == 2 && more[0].0 == "part"@ && more[1].0
            == "zone"@,
    ensures
        x matches means::Term::Call(g, xs, true) && g == f && made::terms_say(args, xs),
        name == "replace"@ ==> f == (means::Function::Replace {
            dialect: None,
            case: means::Choice::Set(Case::Exact),
            first: means::Choice::Set(false),
        }),
        name == "cast"@ ==> f == (means::Function::Cast {
            to: Kind::Time,
            on_fail: means::Choice::Set(OnFail::Missing),
            unit: None,
            fraction: means::Choice::Set(Fraction::Cut),
        }),
        name == "date_part"@ ==> (f matches means::Function::DatePart { part, zone }
            && form::word_of::<DatePart>(more[0].1) == Some(part) && form::name_option(more[1].1)
            == Some(zone)),
{
    letters!["field" "const" "call" "choose" "bool" "scalar" "run" "param" "element" "row" "box" "open"
        "args" "lists" "each" "to" "part" "zone" "dialect" "flags" "case" "first" "on_fail" "unit" "fraction"
        "lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate"
        "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round"
        "least" "greatest" "coalesce" "bin" "date_diff" "date_part"];
    let j = each_json(name, args, more);
    let of = j->Object_0;
    let deep = lemma_read_term(j, x);
    lemma_absent(of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    lemma_there(of, 2);
    if of.len() > 3 {
        lemma_there(of, 3);
    }
    if of.len() > 4 {
        lemma_there(of, 4);
    }
    reveal(form::term_form);
    reveal(says_term);
    reveal(form::function_form);
    let r = readers(deep);
    let f = form::function_form(r, j)->0;
    if name == "replace"@ {
        reveal(form::replace_form);
        assert(form::function_form(r, j) == form::replace_form(r, j));
    } else if name == "cast"@ {
        reveal(form::cast_form);
        assert(form::function_form(r, j) == form::cast_form(r, j));
        Kind::Time.lemma_reads();
    } else {
        reveal(form::date_part_form);
        assert(form::function_form(r, j) == form::date_part_form(r, j));
    }
    f
}

/// One dash of a text as `-`.
pub(super) open spec fn swap(of: Text, dash: char) -> Text {
    of.map_values(
        |c: char|
            if c == dash {
                '-'
            } else {
                c
            },
    )
}

/// `replace` of one character by another turns each.
proof fn lemma_swapped(of: Text, dash: char)
    ensures
        swapped(of, seq![dash], seq!['-'], Case::Exact, false) == swap(of, dash),
    decreases of.len(),
{
    use opentide_semantics::function::alike as found;
    use opentide_semantics::text::fold;

    let (what, new) = (seq![dash], seq!['-']);
    if of.len() == 0 {
        assert(swap(of, dash) =~= of);
    } else {
        let rest = of.skip(1);
        lemma_swapped(rest, dash);
        assert(swap(of, dash) =~= swap(seq![of[0]], dash) + swap(rest, dash));
        assert(of.take(1) =~= seq![of[0]]);
        if of[0] == dash {
            assert(found(of, what, Case::Exact, 1) == Some(1nat));
            assert(swap(seq![of[0]], dash) =~= new);
        } else {
            assert(of.take(1)[0] != what[0]);
            lemma_never(of, what, 2);
            assert(found(of, what, Case::Exact, 1) is None);
            assert(swap(seq![of[0]], dash) =~= seq![of[0]]);
        }
    }
}

/// A longer text is not one character.
proof fn lemma_never(of: Text, what: Text, n: nat)
    requires
        what.len() == 1,
        n >= 2,
    ensures
        opentide_semantics::function::alike(of, what, Case::Exact, n) is None,
    decreases of.len() + 1 - n,
{
    if n <= of.len() {
        assert(of.take(n as int).len() == n);
        lemma_never(of, what, n + 1);
    }
}

/// A value with one dash as `-`.
pub(super) open spec fn swap_one(dash: char) -> spec_fn(Value) -> Value {
    |a: Value| Value::Str(swap(group_text(as_text(a)), dash))
}

/// `replace` reads one value so.
proof fn lemma_swaps(e: Env, dash: char, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        of_one(
            e,
            means::Function::Replace {
                dialect: None,
                case: means::Choice::Set(Case::Exact),
                first: means::Choice::Set(false),
            },
            seq![v, Value::Str(seq![dash]), Value::Str(seq!['-'])],
            inner,
            swap_one(dash),
        ),
{
    let f = means::Function::Replace {
        dialect: None,
        case: means::Choice::Set(Case::Exact),
        first: means::Choice::Set(false),
    };
    let args = seq![v, Value::Str(seq![dash]), Value::Str(seq!['-'])];
    assert forall|a: Value| !(a is Missing) && !(a is List) implies {
        &&& function(e, f, #[trigger] args.update(0, a), inner) == Ok::<Value, Stop>(
            swap_one(dash)(a),
        )
        &&& !(swap_one(dash)(a) is List)
    } by {
        reveal(function);
        lemma_swapped(group_text(as_text(a)), dash);
    }
}

/// Two readings of each value, one after the other.
pub(super) proof fn lemma_read_twice(
    v: Value,
    one_way: spec_fn(Value) -> Value,
    other: spec_fn(Value) -> Value,
    both: spec_fn(Value) -> Value,
)
    requires
        forall|a: Value|
            !(a is Missing) && !(a is List) ==> !(#[trigger] one_way(a) is List) && both(a)
                == if one_way(a) is Missing {
                Value::Missing
            } else {
                other(one_way(a))
            },
        forall|a: Value|
            !(a is Missing) && !(a is List) && !(#[trigger] one_way(a) is Missing) ==> !(other(
                one_way(a),
            ) is Missing),
    ensures
        one(each_read(each_read(v, one_way), other)) == one(each_read(v, both)),
{
    if let Value::List(items) = one(v) {
        let read = |f: spec_fn(Value) -> Value|
            |item: Value|
                if one(item) is Missing || one(item) is List {
                    Value::Missing
                } else {
                    f(one(item))
                };
        let first = present(items.map_values(read(one_way)));
        lemma_present_twice(items, read(one_way), read(other), read(both));
        assert(each_read(v, one_way) == Value::List(first));
        assert(each_read(v, both) == Value::List(present(items.map_values(read(both)))));
        lemma_present(items.map_values(read(one_way)));
        if first.len() == 1 {
            assert(!(first[0] is Missing));
            let i = choose|i: int|
                0 <= i < items.len() && first[0] == #[trigger] items.map_values(read(one_way))[i];
            assert(!(first[0] is List));
            assert(one(first[0]) == first[0]);
            let all = first.map_values(read(other));
            assert(all =~= seq![read(other)(first[0])]);
            lemma_present_one(read(other)(first[0]));
        } else {
            assert(each_read(Value::List(first), other) == Value::List(
                present(first.map_values(read(other))),
            ));
        }
    }
}

/// What is there, one more.
proof fn lemma_present_push(of: Seq<Value>, v: Value)
    ensures
        present(of.push(v)) == if v is Missing {
            present(of)
        } else {
            present(of).push(v)
        },
{
    reveal_with_fuel(Seq::filter, 2);
    assert(of.push(v).drop_last() =~= of);
}

/// The same of one.
proof fn lemma_present_one(v: Value)
    ensures
        present(seq![v]) == if v is Missing {
            Seq::empty()
        } else {
            seq![v]
        },
{
    let none = Seq::<Value>::empty();
    assert(none.push(v) =~= seq![v]);
    lemma_present_push(none, v);
    assert(present(none) =~= none) by {
        reveal_with_fuel(Seq::filter, 1);
    }
}

/// What is there was there before.
proof fn lemma_present(of: Seq<Value>)
    ensures
        forall|k: int|
            0 <= k < present(of).len() ==> !((#[trigger] present(of)[k]) is Missing) && exists|
                i: int,
            |
                0 <= i < of.len() && present(of)[k] == #[trigger] of[i],
    decreases of.len(),
{
    if of.len() > 0 {
        let less = of.drop_last();
        lemma_present(less);
        assert(less.push(of.last()) =~= of);
        lemma_present_push(less, of.last());
        assert forall|k: int| 0 <= k < present(of).len() implies !((#[trigger] present(
            of,
        )[k]) is Missing) && exists|i: int|
            0 <= i < of.len() && present(of)[k] == #[trigger] of[i] by {
            if k < present(less).len() {
                let i = choose|i: int|
                    0 <= i < less.len() && present(less)[k] == #[trigger] less[i];
                assert(of[i] == less[i]);
            } else {
                assert(of[of.len() - 1] == of.last());
            }
        }
    } else {
        reveal_with_fuel(Seq::filter, 1);
    }
}

/// Reading each, leaving out what is not there, and reading each again.
proof fn lemma_present_twice(
    items: Seq<Value>,
    a: spec_fn(Value) -> Value,
    b: spec_fn(Value) -> Value,
    both: spec_fn(Value) -> Value,
)
    requires
        forall|v: Value| #[trigger]
            both(v) == if a(v) is Missing {
                Value::Missing
            } else {
                b(a(v))
            },
    ensures
        present(present(items.map_values(a)).map_values(b)) == present(items.map_values(both)),
    decreases items.len(),
{
    if items.len() == 0 {
        reveal_with_fuel(Seq::filter, 1);
        assert(items.map_values(a) =~= Seq::empty());
        assert(items.map_values(both) =~= Seq::empty());
        assert(present(items.map_values(a)).map_values(b) =~= Seq::empty());
    } else {
        let (less, v) = (items.drop_last(), items.last());
        lemma_present_twice(less, a, b, both);
        assert(items.map_values(a) =~= less.map_values(a).push(a(v)));
        assert(items.map_values(both) =~= less.map_values(both).push(both(v)));
        lemma_present_push(less.map_values(a), a(v));
        lemma_present_push(less.map_values(both), both(v));
        if !(a(v) is Missing) {
            let done = present(less.map_values(a));
            assert(done.push(a(v)).map_values(b) =~= done.map_values(b).push(b(a(v))));
            lemma_present_push(done.map_values(b), b(a(v)));
        }
    }
}

/// The dashes that are not a `-`.
pub(super) open spec fn others() -> Seq<char> {
    seq!['/', '\u{2013}', '\u{2014}', '\u{2015}']
}

/// A text with the first `n` of them as `-`.
pub(super) open spec fn swap_all(of: Text, n: nat) -> Text
    decreases n,
{
    if n == 0 {
        of
    } else {
        swap(swap_all(of, (n - 1) as nat), others()[n - 1])
    }
}

/// All four are every dash.
proof fn lemma_swap_all(of: Text)
    ensures
        swap_all(of, 4) == text_in(dashed(itself(of))),
{
    reveal_with_fuel(swap_all, 5);
    assert(swap_all(of, 4) =~= text_in(dashed(itself(of))));
}

/// A value with the first `n` of the others as `-`, after `replace` has made it a text.
spec fn swapped_one(n: nat) -> spec_fn(Value) -> Value {
    |a: Value| Value::Str(swap_all(group_text(as_text(a)), n))
}

/// One more of them.
proof fn lemma_one_more(v: Value, n: nat)
    ensures
        one(each_read(each_read(v, swapped_one(n)), swap_one(others()[n as int]))) == one(
            each_read(v, swapped_one(n + 1)),
        ),
{
    lemma_read_twice(v, swapped_one(n), swap_one(others()[n as int]), swapped_one(n + 1));
}

/// A reading depends on nothing but what one value is.
proof fn lemma_read_one(v: Value, u: Value, read: spec_fn(Value) -> Value)
    requires
        one(v) == one(u),
    ensures
        each_read(v, read) == each_read(u, read),
{
}

/// Whether a term has a value that is one with this, and is there where this is.
pub(super) open spec fn as_one(w: World, of: Term, at: Scope, v: Value) -> bool {
    exists|u: Value| #[trigger]
        worth(w, of, at, u) && one(u) == one(v) && is_there(u) == is_there(v)
}

/// What is read so is there unless it is nothing.
proof fn lemma_read_there(v: Value, read: spec_fn(Value) -> Value)
    requires
        forall|a: Value| !(a is Missing) && !(a is List) ==> !(#[trigger] read(a) is List),
    ensures
        is_there(each_read(v, read)) == !is_nothing(each_read(v, read)),
{
    lemma_one_is_one(v);
    let all = each_read(v, read);
    match one(v) {
        Value::List(items) => {
            let each = items.map_values(
                |item: Value|
                    if one(item) is Missing || one(item) is List {
                        Value::Missing
                    } else {
                        read(one(item))
                    },
            );
            let of = present(each);
            lemma_present(each);
            assert(all == Value::List(of));
            assert forall|k: int| 0 <= k < of.len() implies !((#[trigger] of[k]) is Missing) && !(
            of[k] is List) by {
                let i = choose|i: int| 0 <= i < each.len() && of[k] == #[trigger] each[i];
                assert(each[i] == read(one(items[i])));
            }
            if of.len() == 0 {
                assert(of =~= Seq::empty());
            } else if of.len() == 1 {
                assert(one(all) == one(of[0]));
                assert(one(of[0]) == of[0]);
            } else {
                assert(one(all) == all);
            }
        },
        Value::Missing => {},
        a => {
            assert(all == read(a));
            assert(one(all) == all);
        },
    }
}

} // verus!

/// A function that reads each value of a list by itself.
#[verus_spec(r =>
    ensures
        r.formal() == each_json(function@, made::each(args@), written(more@)),
)]
fn each_of(function: &str, args: Vec<Term>, more: Vec<(&str, Json)>) -> Term {
    let mut options = vec![("lists", text("each"))];
    proof_decl! { let ghost (first, rest) = (options@, more@); }
    let mut more = more;
    options.append(&mut more);
    let r = Term::call_with(function, args, options);
    proof! {
        assert(written(first + rest) =~= written(first) + written(rest));
        assert(r.formal()->Object_0 =~= each_json(function@, made::each(args@), written(rest))->Object_0);
    }
    r
}

/// A field with one of its dashes as a `-`.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, each_read(v, swap_one(dash))),
)]
fn swapped_in(of: Term, dash: char) -> Term {
    let mut what = String::new();
    what.push(dash);
    let args = vec![of, Term::text(&what), Term::text("-")];
    proof_decl! { let ghost all = args@; }
    let r = each_of("replace", args, Vec::new());
    proof! {
        reveal_strlit("-");
        assert(what@ =~= seq![dash]);
        assert("-"@ =~= seq!['-']);
        let j = made::each(all);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, each_read(v, swap_one(dash))) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, each_read(v, swap_one(dash))) by {
                let f = lemma_each_read_so("replace"@, j, Seq::empty(), x);
                let xs = x->Call_1;
                let values = seq![v, Value::Str(seq![dash]), Value::Str(seq!['-'])];
                let parts = j->List_0;
                assert(parts[0] == all[0].formal() && parts[1] == all[1].formal() && parts[2] == all[2].formal());
                assert(says_term(parts[0], xs[0]) && says_term(parts[1], xs[1]) && says_term(parts[2], xs[2]));
                lemma_plain_gives(w, xs[1], at, values[1]);
                lemma_plain_gives(w, xs[2], at, values[2]);
                assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] of_one(w.env, f, values, inner, swap_one(dash)) by {
                    lemma_swaps(w.env, dash, v, inner);
                }
                lemma_reads_each(w, f, xs, at, values, swap_one(dash));
            }
        }
    }
    r
}

/// A field with every dash as a `-`.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> as_one(w, r, at, with_one_dash(v)),
)]
pub(super) fn one_dash(of: Term) -> Term {
    let a = swapped_in(of, '/');
    let b = swapped_in(a, '\u{2013}');
    let c = swapped_in(b, '\u{2014}');
    let d = swapped_in(c, '\u{2015}');
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies as_one(w, d, at, with_one_dash(v)) by {
            let o = others();
            let (v1, u1) = (each_read(v, swap_one(o[0])), each_read(v, swapped_one(1)));
            assert(worth(w, a, at, v1));
            assert(one(v1) == one(u1)) by {
                reveal_with_fuel(swap_all, 2);
                lemma_alike_reads(v, swap_one(o[0]), swapped_one(1));
            }
            let (v2, u2) = (each_read(v1, swap_one(o[1])), each_read(v, swapped_one(2)));
            assert(worth(w, b, at, v2));
            lemma_read_one(v1, u1, swap_one(o[1]));
            lemma_one_more(v, 1);
            let (v3, u3) = (each_read(v2, swap_one(o[2])), each_read(v, swapped_one(3)));
            assert(worth(w, c, at, v3));
            lemma_read_one(v2, u2, swap_one(o[2]));
            lemma_one_more(v, 2);
            let (v4, u4) = (each_read(v3, swap_one(o[3])), each_read(v, swapped_one(4)));
            assert(worth(w, d, at, v4));
            lemma_read_one(v3, u3, swap_one(o[3]));
            lemma_one_more(v, 3);
            lemma_dashes_read(v);
            lemma_read_there(v3, swap_one(o[3]));
            lemma_read_there(v, dash_read());
            lemma_one_is_one(v4);
            lemma_one_is_one(with_one_dash(v));
        }
    }
    d
}

/// A part of the time that a field holds, on the clock of the log.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[verus_spec(r =>
    ensures
        forall|q: Asked, w: World, at: Scope, v: Value| w.env == q.env && #[trigger] as_one(w, of, at, v) ==> as_one(w, r, at, #[trigger] each_read(v, part_read(q, part))),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub(super) fn part_in(of: Term, part: DatePart) -> Term {
    let time = as_time(of);
    let zone = Choice::<&str>::any(&unknown("time_zone"));
    let args = vec![time];
    let more = vec![("part", part.json()), ("zone", zone.json())];
    proof_decl! { let ghost (all, options) = (args@, written(more@)); }
    let r = each_of("date_part", args, more);
    proof! {
        assert(options =~= seq![("part"@, part.formal()), ("zone"@, zone.formal())]);
        lemma_part_call(of, all, part, zone, r);
    }
    r
}

/// A field as a time, where it holds one.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, each_read(v, to_time())),
)]
fn as_time(of: Term) -> Term {
    let args = vec![of];
    let more = vec![("to", Kind::Time.json())];
    proof_decl! { let ghost (all, options) = (args@, written(more@)); }
    let r = each_of("cast", args, more);
    proof! {
        assert(options =~= seq![("to"@, Kind::Time.formal())]);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, each_read(v, to_time())) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, each_read(v, to_time())) by {
                lemma_time_gives(w, all, at, v, x);
            }
        }
    }
    r
}

verus! {

/// One value as a time.
pub(super) open spec fn to_time() -> spec_fn(Value) -> Value {
    |a: Value| cast(a, Kind::Time, None, Fraction::Cut)
}

/// A part of one time.
pub(super) open spec fn of_time(q: Asked, part: DatePart) -> spec_fn(Value) -> Value {
    |a: Value|
        match a {
            Value::Time(at) => Value::Int(
                opentide_semantics::function::date_part(at, part, zone_of(q)),
            ),
            _ => Value::Missing,
        }
}

/// A cast to a time gives a time or nothing.
proof fn lemma_cast(a: Value)
    ensures
        to_time()(a) is Time || to_time()(a) is Missing,
{
}

/// Reading a time, and then its part.
proof fn lemma_part_twice(q: Asked, part: DatePart, v: Value)
    ensures
        one(each_read(each_read(v, to_time()), of_time(q, part))) == one(
            each_read(v, part_read(q, part)),
        ),
{
    assert forall|a: Value| !(a is Missing) && !(a is List) implies !(#[trigger] to_time()(
        a,
    ) is List) by {
        lemma_cast(a);
    }
    assert forall|a: Value|
        !(a is Missing) && !(a is List) && !(#[trigger] to_time()(a) is Missing) implies !(of_time(
        q,
        part,
    )(to_time()(a)) is Missing) by {
        lemma_cast(a);
    }
    lemma_read_twice(v, to_time(), of_time(q, part), part_read(q, part));
}

/// The part of the time of a value that is one with another is the part that the other's time has.
proof fn lemma_part_of(q: Asked, part: DatePart, v: Value, u: Value)
    requires
        one(u) == one(v),
    ensures
        ({
            let out = each_read(each_read(u, to_time()), of_time(q, part));
            let read = each_read(v, part_read(q, part));
            one(out) == one(read) && is_there(out) == is_there(read)
        }),
{
    lemma_read_one(v, u, part_read(q, part));
    lemma_part_twice(q, part, u);
    lemma_read_there(each_read(u, to_time()), of_time(q, part));
    lemma_read_there(u, part_read(q, part));
}

/// The call of `date_part` is worth the part of the time that its field holds.
proof fn lemma_part_worth(
    q: Asked,
    w: World,
    of: Term,
    all: Seq<Term>,
    part: DatePart,
    zone: Choice<&str>,
    at: Scope,
    v: Value,
    r: Term,
)
    requires
        w.env == q.env,
        as_one(w, of, at, v),
        all.len() == 1,
        forall|u: Value| #[trigger]
            worth(w, of, at, u) ==> worth(w, all[0], at, each_read(u, to_time())),
        exists|why: crate::form::Unknown|
            zone.formal() == #[trigger] made::open_json(why, formal::Json::Str("any"@))
                && why.name() == "sigma:"@ + "time_zone"@,
        r.formal() == each_json(
            "date_part"@,
            made::each(all),
            seq![("part"@, part.formal()), ("zone"@, zone.formal())],
        ),
    ensures
        as_one(w, r, at, each_read(v, part_read(q, part))),
{
    let u = choose|u: Value| #[trigger]
        worth(w, of, at, u) && one(u) == one(v) && is_there(u) == is_there(v);
    let t = each_read(u, to_time());
    assert(worth(w, all[0], at, t));
    let out = each_read(t, of_time(q, part));
    assert(worth(w, r, at, out)) by {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
            w,
            x,
            at,
            out,
        ) by {
            lemma_part_gives(q, w, all, part, zone, at, t, x);
        }
    }
    lemma_part_of(q, part, v, u);
}

/// The same for every value of the field, however the query is read.
proof fn lemma_part_call(of: Term, all: Seq<Term>, part: DatePart, zone: Choice<&str>, r: Term)
    requires
        all.len() == 1,
        forall|w: World, at: Scope, u: Value| #[trigger]
            worth(w, of, at, u) ==> worth(w, all[0], at, each_read(u, to_time())),
        exists|why: crate::form::Unknown|
            zone.formal() == #[trigger] made::open_json(why, formal::Json::Str("any"@))
                && why.name() == "sigma:"@ + "time_zone"@,
        r.formal() == each_json(
            "date_part"@,
            made::each(all),
            seq![("part"@, part.formal()), ("zone"@, zone.formal())],
        ),
    ensures
        forall|q: Asked, w: World, at: Scope, v: Value|
            w.env == q.env && #[trigger] as_one(w, of, at, v) ==> as_one(
                w,
                r,
                at,
                #[trigger] each_read(v, part_read(q, part)),
            ),
{
    assert forall|q: Asked, w: World, at: Scope, v: Value|
        w.env == q.env && #[trigger] as_one(w, of, at, v) implies as_one(
        w,
        r,
        at,
        #[trigger] each_read(v, part_read(q, part)),
    ) by {
        lemma_part_worth(q, w, of, all, part, zone, at, v, r);
    }
}

/// What `cast` gives.
proof fn lemma_time_gives(w: World, args: Seq<Term>, at: Scope, v: Value, x: means::Term)
    requires
        args.len() == 1,
        worth(w, args[0], at, v),
        says_term(each_json("cast"@, made::each(args), seq![("to"@, Kind::Time.formal())]), x),
    ensures
        gives(w, x, at, each_read(v, to_time())),
{
    let j = made::each(args);
    let f = lemma_each_read_so("cast"@, j, seq![("to"@, Kind::Time.formal())], x);
    let xs = x->Call_1;
    assert(j->List_0[0] == args[0].formal());
    let values = seq![v];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        of_one(w.env, f, values, inner, to_time()) by {
        assert forall|a: Value| !(a is Missing) && !(a is List) implies {
            &&& function(w.env, f, #[trigger] values.update(0, a), inner) == Ok::<Value, Stop>(
                to_time()(a),
            )
            &&& !(to_time()(a) is List)
        } by {
            lemma_cast(a);
            reveal(function);
        }
    }
    lemma_reads_each(w, f, xs, at, values, to_time());
}

/// What `date_part` gives.
proof fn lemma_part_gives(
    q: Asked,
    w: World,
    args: Seq<Term>,
    part: DatePart,
    zone: Choice<&str>,
    at: Scope,
    v: Value,
    x: means::Term,
)
    requires
        w.env == q.env,
        args.len() == 1,
        worth(w, args[0], at, v),
        exists|why: crate::form::Unknown|
            zone.formal() == #[trigger] made::open_json(why, formal::Json::Str("any"@))
                && why.name() == "sigma:"@ + "time_zone"@,
        says_term(
            each_json(
                "date_part"@,
                made::each(args),
                seq![("part"@, part.formal()), ("zone"@, zone.formal())],
            ),
            x,
        ),
    ensures
        gives(w, x, at, each_read(v, of_time(q, part))),
{
    let j = made::each(args);
    let more = seq![("part"@, part.formal()), ("zone"@, zone.formal())];
    let f = lemma_each_read_so("date_part"@, j, more, x);
    let xs = x->Call_1;
    assert(j->List_0[0] == args[0].formal());
    let values = seq![v];
    part.lemma_reads();
    let why = choose|why: crate::form::Unknown|
        zone.formal() == #[trigger] made::open_json(why, formal::Json::Str("any"@)) && why.name()
            == "sigma:"@ + "time_zone"@;
    lemma_any_name(why, f->DatePart_zone);
    assert("sigma:"@ + "time_zone"@ =~= "sigma:time_zone"@) by {
        letters!["sigma:" "time_zone" "sigma:time_zone"];
    }
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        of_one(w.env, f, values, inner, of_time(q, part)) by {
        assert forall|a: Value| !(a is Missing) && !(a is List) implies {
            &&& function(w.env, f, #[trigger] values.update(0, a), inner) == Ok::<Value, Stop>(
                of_time(q, part)(a),
            )
            &&& !(of_time(q, part)(a) is List)
        } by {
            reveal(function);
        }
    }
    lemma_reads_each(w, f, xs, at, values, of_time(q, part));
}

/// A name that may be any is read so.
proof fn lemma_any_name(why: crate::form::Unknown, c: means::Choice<Text>)
    requires
        form::name_option(made::open_json(why, formal::Json::Str("any"@))) == Some(c),
    ensures
        c == means::Choice::Open(means::Open::<Text> { id: why.name(), candidates: None }),
{
    letters!["any" "open" "id" "reason" "example"];
    let of = made::open_json(why, formal::Json::Str("any"@))->Object_0;
    lemma_absent(of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    lemma_there(of, 2);
}

/// Two readings that agree on what there is to read.
proof fn lemma_alike_reads(v: Value, a: spec_fn(Value) -> Value, b: spec_fn(Value) -> Value)
    requires
        forall|x: Value| !(x is Missing) && !(x is List) ==> #[trigger] a(x) == b(x),
    ensures
        each_read(v, a) == each_read(v, b),
{
    if let Value::List(items) = one(v) {
        let read = |f: spec_fn(Value) -> Value|
            |item: Value|
                if one(item) is Missing || one(item) is List {
                    Value::Missing
                } else {
                    f(one(item))
                };
        lemma_one_is_one(v);
        assert(items.map_values(read(a)) =~= items.map_values(read(b)));
    }
}

/// What is one is not a list of one.
pub(super) proof fn lemma_one_is_one(v: Value)
    ensures
        one(one(v)) == one(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_is_one(items[0]);
        }
    }
}

/// All four of the others make every dash a `-`.
proof fn lemma_dashes_read(v: Value)
    ensures
        each_read(v, swapped_one(4)) == with_one_dash(v),
{
    let read = dash_read();
    assert forall|x: Value| !(x is Missing) && !(x is List) implies #[trigger] swapped_one(4)(x)
        == read(x) by {
        lemma_swap_all(group_text(as_text(x)));
    }
    lemma_alike_reads(v, swapped_one(4), read);
}

} // verus!
