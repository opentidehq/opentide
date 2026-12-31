//! The functions of texts that are made here and not by a row of the profile:
//! `strings.concat`, `strings.coalesce`, `strings.split` and `cast.as_string`.
//!
//! What is proved: each term is worth what `meaning::functions` says of the values of
//! the arguments, whatever they are; of `cast.as_string`, where the value is one that
//! its page speaks of (`speaks_of`).
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    all_texts, call, function, group_text, some_list, some_missing,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fits, joined, split};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Kind as To;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::functions::{
    argument, as_string, coalesce, concat, split_text, text_of, text_or,
};
use crate::called::plain_call;
#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_one_again,
    lemma_option, made_call,
};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, each, plainly, put_in, says_term};
use crate::profile::Given;
#[cfg(verus_keep_ghost)]
use crate::told::either::lemma_first_there;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, worth};
use crate::words::Kind;

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The terms of some arguments.
pub(super) open spec fn terms_of(given: Seq<Given>) -> Seq<Term> {
    given.map_values(|g: Given| g.term)
}

/// A value as a text, `missing` where it has none.
pub(super) open spec fn written(v: Value) -> Value {
    as_kind(v, To::Str, None)
}

/// Whether the arguments that are said to be literals are texts.
pub(super) open spec fn as_flagged(literal: Seq<bool>, values: Seq<Value>) -> bool {
    &&& literal.len() == values.len()
    &&& forall|i: int| 0 <= i < values.len() && #[trigger] literal[i] ==> values[i] is Str
}

/// What each of some values is as a text.
pub(super) open spec fn all_written(values: Seq<Value>) -> Seq<Value> {
    values.map_values(|v: Value| written(v))
}

/// Whether each value is a text or `missing`.
spec fn texts(values: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < values.len() ==> (#[trigger] values[i]) is Str || values[i] is Missing
}

/// Whether a value is one that the page of `cast.as_string` speaks of: "an INT, BYTES,
/// or BOOL value", or a text, nothing or several. It names no number with a fraction, and
/// a number past 64 bits is one that the engine does not have.
pub(super) open spec fn speaks_of(values: Seq<Value>) -> bool {
    match argument(values, 0) {
        Value::Int(n) => fits(n),
        Value::Bool(_) | Value::Str(_) | Value::Missing | Value::List(_) => true,
        _ => false,
    }
}

/// The text of a value is that of what it is as a text.
proof fn lemma_written(v: Value)
    ensures
        written(v) == match as_text(v) {
            Some(s) => Value::Str(s),
            None => Value::Missing,
        },
        text_of(one(v)) == match written(v) {
            Value::Str(s) => s,
            _ => Seq::empty(),
        },
{
    lemma_one_again(v);
}

/// `concat` with `""` for a missing text puts texts in a row.
#[verifier::spinoff_prover]
proof fn lemma_joins(e: Env, values: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        texts(values),
        values.len() > 0,
    ensures
        call(
            e,
            means::Function::Concat { missing: means::Choice::Set(Seq::<char>::empty()) },
            values,
            false,
            inner,
        ) == Ok::<Value, Stop>(Value::Str(run(values))),
{
    letters!["spread"];
    reveal(call);
    reveal(function);
    let own = values.map_values(|v: Value| one(v));
    let args = own.map_values(
        |v: Value|
            if v is Missing {
                Value::Str(Seq::<char>::empty())
            } else {
                v
            },
    );
    assert forall|i: int| 0 <= i < args.len() implies #[trigger] args[i] == Value::Str(
        run_of(values[i]),
    ) by {
        assert(own[i] == values[i]);
    }
    lemma_all_have_text(args, values.map_values(|v: Value| run_of(v)));
    assert(!some_missing(args));
    assert(!some_list(args, 0));
}

/// The text of a text, and nothing for one that is missing.
spec fn run_of(v: Value) -> Text {
    match v {
        Value::Str(s) => s,
        _ => Seq::empty(),
    }
}

/// Some of them in a row.
spec fn run(values: Seq<Value>) -> Text {
    joined(values.map_values(|v: Value| run_of(v)), Seq::empty())
}

/// Values that are texts all have a text.
proof fn lemma_all_have_text(args: Seq<Value>, of: Seq<Text>)
    requires
        args.len() == of.len(),
        forall|i: int| 0 <= i < args.len() ==> #[trigger] args[i] == Value::Str(of[i]),
    ensures
        all_texts(args) == Some(of),
    decreases args.len(),
{
    if args.len() > 0 {
        lemma_all_have_text(args.drop_last(), of.drop_last());
        assert(args.last() == args[args.len() - 1]);
        assert(of.drop_last().push(of.last()) =~= of);
    } else {
        assert(of =~= Seq::empty());
    }
}

/// The first text that is not empty; `missing` where there is none.
spec fn first_text(values: Seq<Value>) -> Value
    decreases values.len(),
{
    if values.len() == 0 {
        Value::Missing
    } else if run_of(values[0]).len() > 0 {
        values[0]
    } else {
        first_text(values.skip(1))
    }
}

/// `coalesce` that passes over `""` gives it.
proof fn lemma_first_kept(values: Seq<Value>, keep: spec_fn(Value) -> bool)
    requires
        texts(values),
        forall|v: Value| #[trigger]
            keep(v) == (!(v is Missing) && !(v == Value::Str(Seq::empty()))),
    ensures
        first_text(values) == if values.filter(keep).len() == 0 {
            Value::Missing
        } else {
            values.filter(keep)[0]
        },
    decreases values.len(),
{
    broadcast use vstd::seq_lib::group_filter_ensures;

    reveal(Seq::filter);
    if values.len() > 0 {
        let v = values[0];
        let rest = values.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]) is Str
            || rest[i] is Missing by {
            assert(rest[i] == values[i + 1]);
        }
        lemma_first_kept(rest, keep);
        assert(values =~= seq![v] + rest);
        Seq::filter_distributes_over_add(seq![v], rest, keep);
        assert(seq![v].drop_last() =~= Seq::<Value>::empty());
        reveal_with_fuel(Seq::filter, 2);
        assert(seq![v].filter(keep) =~= if keep(v) {
            seq![v]
        } else {
            Seq::<Value>::empty()
        });
        if v is Str && run_of(v).len() == 0 {
            assert(run_of(v) =~= Seq::<char>::empty());
        }
    }
}

/// `coalesce` of the meaning is that of the texts, and `""` for none.
proof fn lemma_coalesced(values: Seq<Value>)
    ensures
        coalesce(values) == match first_text(all_written(values)) {
            Value::Missing => Value::Str(Seq::empty()),
            v => v,
        },
        texts(all_written(values)),
    decreases values.len(),
{
    assert forall|i: int| 0 <= i < values.len() implies (#[trigger] all_written(values)[i]) is Str
        || all_written(values)[i] is Missing by {
        lemma_written(values[i]);
    }
    if values.len() > 0 {
        lemma_written(values[0]);
        lemma_coalesced(values.skip(1));
        assert(all_written(values).skip(1) =~= all_written(values.skip(1)));
        assert(all_written(values)[0] == written(values[0]));
    }
}

/// `concat` of the meaning is that of the texts.
proof fn lemma_in_a_row(values: Seq<Value>)
    ensures
        concat(values) == Value::Str(run(all_written(values))),
        texts(all_written(values)),
{
    assert forall|i: int| 0 <= i < values.len() implies (#[trigger] all_written(values)[i]) is Str
        || all_written(values)[i] is Missing by {
        lemma_written(values[i]);
    }
    assert(values.map_values(|v: Value| text_of(one(v))) =~= all_written(values).map_values(
        |v: Value| run_of(v),
    )) by {
        assert forall|i: int| 0 <= i < values.len() implies text_of(one(#[trigger] values[i]))
            == run_of(all_written(values)[i]) by {
            lemma_written(values[i]);
        }
    }
}

/// A call with `missing` is `concat` with it.
#[verifier::spinoff_prover]
proof fn lemma_made_concat(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("concat"@, each(args)),
        put_in(first.formal(), "missing"@, formal::Json::Str(Seq::empty()), r.formal()),
    ensures
        made_call(
            r,
            means::Function::Concat { missing: means::Choice::Set(Seq::<char>::empty()) },
            args,
        ),
{
    letters!["missing" "call" "args" "lists" "field" "const" "concat" "open" "lower" "upper" "length" "substring" "truncate"];
    lemma_calls("concat"@, each(args));
    lemma_option(
        first.formal(),
        "concat"@,
        each(args),
        "missing"@,
        formal::Json::Str(Seq::empty()),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Concat {
        missing: means::Choice::Set(Seq::<char>::empty()),
    }) && crate::made::terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "concat"@, each(args), x);
        reveal(form::function_form);
        reveal(form::concat_form);
    }
}

/// A call with `empty` is `coalesce` that passes over `""`.
#[verifier::spinoff_prover]
proof fn lemma_made_coalesce(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("coalesce"@, each(args)),
        put_in(first.formal(), "empty"@, formal::Json::Bool(true), r.formal()),
    ensures
        made_call(r, means::Function::Coalesce { empty: means::Choice::Set(true) }, args),
{
    letters!["empty" "call" "args" "lists" "field" "const" "coalesce"];
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest"];
    lemma_calls("coalesce"@, each(args));
    lemma_option(
        first.formal(),
        "coalesce"@,
        each(args),
        "empty"@,
        formal::Json::Bool(true),
        r.formal(),
    );
    assert(form::word_of::<bool>(formal::Json::Bool(true)) == Some(true)) by {
        reveal_with_fuel(opentide_semantics::json::value_of, 2);
        assert(opentide_semantics::words::Word::word(true) == opentide_semantics::json::value_of(
            formal::Json::Bool(true),
        ));
    }
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Coalesce {
        empty: means::Choice::Set(true),
    }) && crate::made::terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "coalesce"@, each(args), x);
        reveal(form::function_form);
        reveal(form::coalesce_form);
    }
}

/// `split` of a text.
#[verifier::spinoff_prover]
proof fn lemma_splits(e: Env, v: Value, by: Text, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        one(v) is Str,
        by.len() > 0,
    ensures
        call(e, means::Function::Split, seq![v, Value::Str(by)], false, inner) == Ok::<Value, Stop>(
            Value::List(split(one(v)->Str_0, by).map_values(|part: Text| Value::Str(part))),
        ),
{
    reveal(call);
    reveal(function);
    let own = seq![v, Value::Str(by)].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v), Value::Str(by)]);
    assert(!some_missing(own));
    assert(!some_list(own, 0));
    assert(split(one(v)->Str_0, by).map_values(|part: Text| Value::Str(part)) =~= split(
        one(v)->Str_0,
        by,
    ).map_values(|s: Text| Value::Str(s)));
}

} // verus!

/// Each argument as a text: what is no string literal is made one, as its type is not sure
/// to be one.
#[verus_spec(r =>
    requires
        literal@.len() == given@.len(),
    ensures
        forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, terms_of(given@), at, values)
            && as_flagged(literal@, values) ==> all_worth(w, r@, at, all_written(values)),
        r@.len() == given@.len(),
)]
fn as_texts(given: &[Given], literal: &[bool]) -> Vec<Term> {
    let mut out: Vec<Term> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= given@.len(),
            literal@.len() == given@.len(),
            out@.len() == i,
            forall|w: World, at: Scope, values: Seq<Value>, k: int|
                #![trigger all_worth(w, terms_of(given@), at, values), out@[k]]
                all_worth(w, terms_of(given@), at, values) && as_flagged(literal@, values) && 0 <= k < i
                    ==> worth(w, out@[k], at, written(values[k])),
        decreases given@.len() - i,
    ))]
    while i < given.len() {
        proof_decl! { let ghost had = out@; }
        let term = given[i].term.again();
        proof_decl! { let ghost of = term; }
        let made = if literal[i] {
            term
        } else {
            as_a(term, Kind::Str, None)
        };
        proof_decl! { let ghost one_made = made; }
        out.push(made);
        proof! {
            assert forall|w: World, at: Scope, values: Seq<Value>, k: int|
                #![trigger all_worth(w, terms_of(given@), at, values), out@[k]]
                all_worth(w, terms_of(given@), at, values) && as_flagged(literal@, values) && 0 <= k < i + 1
                    implies worth(w, out@[k], at, written(values[k])) by {
                if k < i {
                    assert(out@[k] == had[k]);
                } else {
                    assert(terms_of(given@)[k] == given@[k].term);
                    assert(worth(w, given@[k].term, at, values[k]));
                    lemma_same_worth(w, given@[k].term, of, at, values[k]);
                    if literal@[k] {
                        lemma_written(values[k]);
                    }
                    assert(worth(w, one_made, at, written(values[k])));
                }
            }
        }
        i += 1;
    }
    out
}

verus! {

/// The same draft is worth the same.
pub(super) proof fn lemma_same_worth(w: World, a: Term, b: Term, at: Scope, v: Value)
    requires
        a.formal() == b.formal(),
        worth(w, a, at, v),
    ensures
        worth(w, b, at, v),
{
}

} // verus!

/// `strings.concat`: the texts of the arguments in a row, nothing for one without.
#[verus_spec(r =>
    requires
        given@.len() > 0,
        literal@.len() == given@.len(),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, terms_of(given@), at, values)
            && as_flagged(literal@, values) ==> worth(w, r, at, concat(values)),
)]
pub(super) fn in_a_row(given: &[Given], literal: &[bool]) -> Term {
    let args = as_texts(given, literal);
    proof_decl! { let ghost of = args@; }
    let first = Term::call("concat", args);
    proof_decl! { let ghost before = first; }
    let r = first.with("missing", "");
    proof! {
        letters!["" "missing" "row" "call" "args"];
        assert(""@ =~= Seq::<char>::empty());
        lemma_made_concat(before, r, of);
        assert forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, terms_of(given@), at, values)
            && as_flagged(literal@, values) implies worth(w, r, at, concat(values)) by {
            let own = all_written(values);
            lemma_in_a_row(values);
            let f = means::Function::Concat { missing: means::Choice::Set(Seq::<char>::empty()) };
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                call(w.env, f, own, false, inner) == Ok::<Value, Stop>(Value::Str(run(own))) by {
                lemma_joins(w.env, own, inner);
            }
            assert(comes_out(w.env, f, own, Value::Str(run(own))));
            lemma_call_worth(w, r, f, of, at, own, Value::Str(run(own)));
        }
    }
    r
}

/// The first of two values that is there.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value, u: Value|
            #![trigger worth(w, of, at, v), worth(w, other, at, u)]
            worth(w, of, at, v) && worth(w, other, at, u) ==> worth(w, r, at, if v is Missing { u } else { v }),
)]
pub(super) fn or_else(of: Term, other: Term) -> Term {
    proof_decl! { let ghost (a, b) = (of, other); }
    let args = vec![of, other];
    proof! { assert(args@ =~= seq![a, b]); }
    let r = Term::call("coalesce", args);
    proof! {
        assert forall|w: World, at: Scope, v: Value, u: Value|
            #![trigger worth(w, a, at, v), worth(w, b, at, u)]
            worth(w, a, at, v) && worth(w, b, at, u) implies worth(w, r, at, if v is Missing { u } else { v }) by {
            lemma_first_there(w, r, a, b, at, v, u);
        }
    }
    r
}

/// `strings.coalesce`: the first text that is not empty, or `""`.
#[verus_spec(r =>
    requires
        given@.len() > 0,
        literal@.len() == given@.len(),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, terms_of(given@), at, values)
            && as_flagged(literal@, values) ==> worth(w, r, at, coalesce(values)),
)]
pub(super) fn first_written(given: &[Given], literal: &[bool]) -> Term {
    let args = as_texts(given, literal);
    proof_decl! { let ghost of = args@; }
    let first = Term::call("coalesce", args);
    proof_decl! { let ghost before = first; }
    let some = first.with("empty", true);
    let none = Term::text("");
    proof_decl! { let ghost (found, nothing) = (some, none); }
    let r = or_else(some, none);
    proof! {
        letters!["" "empty"];
        assert(""@ =~= Seq::<char>::empty());
        lemma_made_coalesce(before, found, of);
        assert forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, terms_of(given@), at, values)
            && as_flagged(literal@, values) implies worth(w, r, at, coalesce(values)) by {
            let own = all_written(values);
            lemma_coalesced(values);
            let f = means::Function::Coalesce { empty: means::Choice::Set(true) };
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                call(w.env, f, own, false, inner) == Ok::<Value, Stop>(first_text(own)) by {
                reveal(call);
                let keep = |v: Value|
                    !(v is Missing) && !(opentide_semantics::env::taken(w.env, means::Choice::Set(true)) && v
                        == Value::Str(Seq::empty()));
                lemma_first_kept(own, keep);
            }
            assert(comes_out(w.env, f, own, first_text(own)));
            lemma_call_worth(w, found, f, of, at, own, first_text(own));
            lemma_text_worth(w, nothing, at, Seq::empty());
            assert(worth(w, nothing, at, Value::Str(Seq::empty())));
        }
    }
    r
}

/// A value as a text, and `""` where it has none.
#[verus_spec(r =>
    ensures
        plainly(of.formal()) ==> plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && (literal ==> v is Str)
            ==> worth(w, r, at, Value::Str(text_of(one(v)))),
)]
pub(super) fn text_at(of: &Term, literal: bool) -> Term {
    let again = of.again();
    proof_decl! { let ghost value = again; }
    if literal {
        proof! {
            assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && v is Str
                implies worth(w, value, at, Value::Str(text_of(one(v)))) by {
                lemma_same_worth(w, *of, value, at, v);
                lemma_written(v);
            }
        }
        return again;
    }
    let made = as_a(again, Kind::Str, None);
    let none = Term::text("");
    proof_decl! { let ghost (text, nothing) = (made, none); }
    let r = or_else(made, none);
    proof! {
        letters![""];
        assert(""@ =~= Seq::<char>::empty());
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v)
            implies worth(w, r, at, Value::Str(text_of(one(v)))) by {
            lemma_same_worth(w, *of, value, at, v);
            lemma_written(v);
            assert(worth(w, text, at, written(v)));
            lemma_text_worth(w, nothing, at, Seq::empty());
            assert(worth(w, nothing, at, Value::Str(Seq::empty())));
        }
    }
    r
}

/// `cast.as_string`: the text of a value, or the default.
#[verus_spec(r =>
    requires
        1 <= given@.len() <= 2,
        literal@.len() == given@.len(),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, terms_of(given@), at, values)
            && as_flagged(literal@, values) && speaks_of(values) ==> worth(w, r, at, as_string(values)),
)]
pub(super) fn text_or_default(given: &[Given], literal: &[bool]) -> Term {
    let of = given[0].term.again();
    proof_decl! { let ghost value = of; }
    let made = as_a(of, Kind::Str, None);
    let default = if given.len() > 1 {
        text_at(&given[1].term, literal[1])
    } else {
        Term::text("")
    };
    proof_decl! { let ghost (text, other) = (made, default); }
    let r = or_else(made, default);
    proof! {
        letters![""];
        assert(""@ =~= Seq::<char>::empty());
        assert forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, terms_of(given@), at, values)
            && as_flagged(literal@, values) && speaks_of(values) implies worth(w, r, at, as_string(values)) by {
            let v = values[0];
            assert(terms_of(given@)[0] == given@[0].term);
            assert(worth(w, given@[0].term, at, v));
            lemma_same_worth(w, given@[0].term, value, at, v);
            lemma_written(v);
            assert(worth(w, text, at, written(v)));
            let u = Value::Str(text_or(values, 1, Seq::empty()));
            if values.len() > 1 {
                assert(terms_of(given@)[1] == given@[1].term);
                assert(worth(w, given@[1].term, at, values[1]));
                lemma_one_again(values[1]);
            } else {
                lemma_text_worth(w, other, at, Seq::empty());
            }
            assert(worth(w, other, at, u));
            assert(as_string(values) == if written(v) is Missing { u } else { written(v) });
        }
    }
    r
}

/// `strings.split` by a text that is not empty.
#[verus_spec(r =>
    requires
        given@.len() > 0,
        literal@.len() == given@.len(),
        by@.len() > 0,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, terms_of(given@), at, values)
            && as_flagged(literal@, values) && text_or(values, 1, seq![',']) == by@ ==> worth(w, r, at, split_text(values)),
)]
pub(super) fn cut_at(given: &[Given], literal: &[bool], by: &str) -> Term {
    let of = text_at(&given[0].term, literal[0]);
    let delimiter = Term::text(by);
    proof_decl! { let ghost (value, cut) = (of, delimiter); }
    let args = vec![of, delimiter];
    proof! {
        assert(args@ =~= seq![value, cut]);
        letters!["split"];
    }
    let r = plain_call("split", args);
    proof! {
        assert forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, terms_of(given@), at, values)
            && as_flagged(literal@, values) && text_or(values, 1, seq![',']) == by@ implies worth(w, r, at, split_text(values)) by {
            assert(terms_of(given@)[0] == given@[0].term);
            assert(worth(w, given@[0].term, at, values[0]));
            let v = Value::Str(text_of(one(values[0])));
            lemma_one_again(values[0]);
            assert(worth(w, value, at, v));
            lemma_text_worth(w, cut, at, by@);
            let own = seq![v, Value::Str(by@)];
            let args = seq![value, cut];
            assert forall|i: int| 0 <= i < args.len() implies worth(w, #[trigger] args[i], at, own[i]) by {}
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                call(w.env, means::Function::Split, own, false, inner) == Ok::<Value, Stop>(split_text(values)) by {
                lemma_splits(w.env, v, by@, inner);
            }
            assert(comes_out(w.env, means::Function::Split, own, split_text(values)));
            lemma_call_worth(w, r, means::Function::Split, args, at, own, split_text(values));
        }
    }
    r
}
