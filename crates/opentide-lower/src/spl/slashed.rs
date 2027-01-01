//! A value that a column holds as a pattern of its own: each backslash in it twice, and a `*`
//! as it is.
//!
//! What is proved ([`slashed`]): of a value that is no list, the term is its text with each
//! backslash twice, which is the pattern that reads a text as written (`compared::glob`). Of a
//! list the module takes each value, and nothing is said.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{self, call, function as gives_of, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{self as formal, as_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{inner_of, lemma_call, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::compared::{backslashed, lemma_one_text, scalar};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Term, text};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_absent, lemma_read_term, lemma_there, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_each, lemma_text_worth, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Case;

/// The names of keys and words, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// `replace` as it is read without options.
spec fn swaps() -> means::Function {
    means::Function::Replace {
        dialect: None,
        case: means::Choice::Set(Case::Exact),
        first: means::Choice::Set(false),
    }
}

/// The call as it is written.
spec fn written_call(args: formal::Json) -> formal::Json {
    formal::Json::Object(
        seq![
            ("call"@, formal::Json::Str("replace"@)),
            ("args"@, args),
            ("lists"@, formal::Json::Str("each"@)),
        ],
    )
}

#[verifier::spinoff_prover]
proof fn lemma_read_so(args: formal::Json, x: means::Term)
    requires
        says_term(written_call(args), x),
    ensures
        x matches means::Term::Call(f, xs, true) && f == swaps() && terms_say(args, xs),
{
    letters!["field" "const" "call" "choose" "bool" "scalar" "run" "param" "element" "row" "box" "open"
        "args" "lists" "each" "dialect" "flags" "case" "first"
        "lower" "upper" "length" "substring" "concat" "trim" "replace"];
    let j = written_call(args);
    let of = j->Object_0;
    let deep = lemma_read_term(j, x);
    lemma_absent(of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    lemma_there(of, 2);
    reveal(form::term_form);
    reveal(says_term);
    reveal(form::function_form);
    reveal(form::replace_form);
    let r = form::readers(deep);
    assert(form::function_form(r, j) == form::replace_form(r, j));
}

/// One backslash for two: what is there after every backslash of a text is twice there.
proof fn lemma_twice(of: Text)
    ensures
        function::swapped(of, seq!['\\'], seq!['\\', '\\'], Case::Exact, false) == backslashed(of),
    decreases of.len(),
{
    let (what, new) = (seq!['\\'], seq!['\\', '\\']);
    if of.len() == 0 {
        assert(backslashed(of) =~= of);
    } else {
        let rest = of.skip(1);
        lemma_twice(rest);
        assert(of.take(1) =~= seq![of[0]]);
        if of[0] == '\\' {
            assert(of.take(1) =~= what);
            assert(function::alike(of, what, Case::Exact, 1) == Some(1nat));
        } else {
            assert(of.take(1)[0] != what[0]);
            lemma_never(of, what, 2);
            assert(function::alike(of, what, Case::Exact, 1) is None);
        }
    }
}

/// No longer part of a text is one character.
proof fn lemma_never(of: Text, what: Text, n: nat)
    requires
        what.len() == 1,
        n >= 2,
    ensures
        function::alike(of, what, Case::Exact, n) is None,
    decreases of.len() + 1 - n,
{
    if n <= of.len() {
        assert(of.take(n as int).len() == n);
        lemma_never(of, what, n + 1);
    }
}

/// What the function gives of one value.
#[verifier::spinoff_prover]
proof fn lemma_swaps(e: Env, args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        args.len() == 3,
        scalar(args[0]) || args[0] is Missing,
        args[1] == Value::Str(seq!['\\']),
        args[2] == Value::Str(seq!['\\', '\\']),
    ensures
        call(e, swaps(), args, true, inner) == Ok::<Value, Stop>(slashed_of(args[0])),
{
    let ones = args.map_values(|v: Value| one(v));
    assert(ones =~= args);
    reveal(call);
    if args[0] is Missing {
        assert(some_missing(args));
    } else {
        lemma_one_text(args[0]);
        assert(!some_missing(args));
        assert(!some_list(args, 0));
        reveal(gives_of);
        lemma_twice(as_text(args[0])->0);
    }
}

/// The pattern of a value: its text with each backslash twice.
pub(super) open spec fn slashed_of(x: Value) -> Value {
    if x is Missing {
        Value::Missing
    } else {
        Value::Str(backslashed(as_text(x)->0))
    }
}

/// The call is worth it.
#[verifier::spinoff_prover]
proof fn lemma_call_worth(w: World, at: Scope, xs: Seq<means::Term>, args: Seq<Value>)
    requires
        xs.len() == 3 && args.len() == 3,
        forall|i: int| 0 <= i < 3 ==> gives(w, #[trigger] xs[i], at, args[i]),
        scalar(args[0]) || args[0] is Missing,
        args[1] == Value::Str(seq!['\\']),
        args[2] == Value::Str(seq!['\\', '\\']),
    ensures
        gives(w, means::Term::Call(swaps(), xs, true), at, slashed_of(args[0])),
{
    reveal(gives);
    let x = means::Term::Call(swaps(), xs, true);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == slashed_of(args[0])) by {
        lemma_call(w, swaps(), xs, true, here);
        let g = nth_term(w, xs, here);
        lemma_each(xs.len(), g);
        assert forall|i: int| 0 <= i < xs.len() implies #[trigger] g(i) == Ok::<Value, Stop>(
            args[i],
        ) by {
            assert(gives(w, xs[i], at, args[i]));
            assert(alike(here.part(i as nat), at));
        }
        if let Ok(of) = each(xs.len(), g) {
            assert forall|i: int| 0 <= i < args.len() implies of[i] == args[i] by {
                assert(g(i) == Ok::<Value, Stop>(of[i]));
            }
            assert(of =~= args);
        }
        lemma_swaps(w.env, args, inner_of(w, swaps(), here.part(xs.len())));
    }
}

} // verus!

/// The pattern that reads a value as written, but for a `*`.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, x: Value| #[trigger] worth(w, of, at, x) && (scalar(x) || x is Missing)
            ==> worth(w, r, at, slashed_of(x)),
)]
pub(super) fn slashed(of: Term) -> Term {
    proof_decl! { let ghost read = of; }
    let (once, twice) = (Term::text("\\"), Term::text("\\\\"));
    proof_decl! { let ghost (a, b) = (once, twice); }
    let args = vec![of, once, twice];
    proof_decl! { let ghost given = args@; }
    let options = vec![("lists", text("each"))];
    proof_decl! { let ghost more = options@; }
    let r = Term::call_with("replace", args, options);
    proof! {
        let all = crate::made::each(given);
        assert(crate::made::written(more) =~= seq![("lists"@, formal::Json::Str("each"@))]);
        assert(r.formal() == written_call(all)) by {
            assert(r.formal()->Object_0 =~= written_call(all)->Object_0);
        }
        letters!["\\" "\\\\"];
        assert("\\"@ =~= seq!['\\']);
        assert("\\\\"@ =~= seq!['\\', '\\']);
        assert forall|w: World, at: Scope, x: Value| #[trigger] worth(w, read, at, x) && (scalar(x) || x is Missing)
            implies worth(w, r, at, slashed_of(x)) by {
            let values = seq![x, Value::Str(seq!['\\']), Value::Str(seq!['\\', '\\'])];
            lemma_text_worth(w, a, at, "\\"@);
            lemma_text_worth(w, b, at, "\\\\"@);
            assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies gives(w, y, at, slashed_of(x)) by {
                lemma_read_so(all, y);
                let xs = y->Call_1;
                assert(given[0] == read && given[1] == a && given[2] == b);
                assert forall|i: int| 0 <= i < 3 implies gives(w, #[trigger] xs[i], at, values[i]) by {
                    assert(all->List_0[i] == given[i].formal());
                }
                lemma_call_worth(w, at, xs, values);
            }
        }
    }
    r
}
