//! What the terms that [`super`] builds are worth.
#![cfg_attr(not(verus_keep_ghost), allow(unused_imports))]
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, lemma_arguments_give, lemma_called, lemma_calls, lemma_option};
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{each, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_call_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::digest::hash;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::all_texts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{first_case, pred, term as evaluated};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{inner_of, lemma_choose};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, ascii_upper, joined};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{unicode_lower, unicode_upper};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Algorithm, Case as Cased};

#[cfg(verus_keep_ghost)]
use crate::made::{Reads, open_json};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_option;
#[cfg(verus_keep_ghost)]
use crate::told::tells;
#[cfg(verus_keep_ghost)]
use crate::words::Case;

#[cfg(verus_keep_ghost)]
use super::super::meaning::texts::cased_of;
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::{text_or_empty, texts_of};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, open_name, other};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::{run, strings};

/// Says the letters of some words.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- What the functions of the module give
/// What the module's `lower` gives for a text.
spec fn lowered(c: Cased, s: Text) -> Text {
    match c {
        Cased::Exact => s,
        Cased::Ascii => s.map_values(|c: char| ascii_lower(c)),
        Cased::Simple => unicode_lower(s, false),
        Cased::Full => unicode_lower(s, true),
    }
}

/// The same of `upper`.
spec fn uppered(c: Cased, s: Text) -> Text {
    match c {
        Cased::Exact => s,
        Cased::Ascii => s.map_values(|c: char| ascii_upper(c)),
        Cased::Simple => unicode_upper(s, false),
        Cased::Full => unicode_upper(s, true),
    }
}

/// The function of `lower` or of `upper`.
spec fn casing(up: bool, c: means::Choice<Cased>) -> means::Function {
    if up {
        means::Function::Upper { case: c }
    } else {
        means::Function::Lower { case: c }
    }
}

/// What it gives for one string, or none.
spec fn mapped(c: Cased, up: bool, v: Value) -> Value {
    match as_text(v) {
        Some(s) => Value::Str(
            if up {
                uppered(c, s)
            } else {
                lowered(c, s)
            },
        ),
        None => Value::Missing,
    }
}

/// `lower` and `upper` of one string.
proof fn lemma_cased(
    e: Env,
    up: bool,
    c: means::Choice<Cased>,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        one_string(v),
    ensures
        call(e, casing(up, c), seq![v], false, inner) == Ok::<Value, Stop>(
            mapped(opentide_semantics::env::taken(e, c), up, v),
        ),
{
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![v]);
    if v is Missing {
        assert(opentide_semantics::function::some_missing(own)) by {
            assert(own[0] is Missing);
        }
        lemma_cased_of_nothing(e, up, c, v, inner);
    } else {
        assert(!opentide_semantics::function::some_missing(own));
        assert(!opentide_semantics::function::some_list(own, 0));
        lemma_cased_call(e, up, c, v, inner);
        if up {
            lemma_upper(e, c, own, inner);
        } else {
            lemma_lower(e, c, own, inner);
        }
    }
}

/// Of a missing value there is none.
proof fn lemma_cased_of_nothing(
    e: Env,
    up: bool,
    c: means::Choice<Cased>,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        v is Missing,
    ensures
        call(e, casing(up, c), seq![v], false, inner) == Ok::<Value, Stop>(Value::Missing),
{
    hide(function);
    reveal(call);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own[0] is Missing);
}

/// A call of one string is what the function gives.
proof fn lemma_cased_call(
    e: Env,
    up: bool,
    c: means::Choice<Cased>,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        one_string(v),
        !(v is Missing),
    ensures
        call(e, casing(up, c), seq![v], false, inner) == function(e, casing(up, c), seq![v], inner),
{
    hide(function);
    reveal(call);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![v]);
    assert(!opentide_semantics::function::some_missing(own));
    assert(!opentide_semantics::function::some_list(own, 0));
}

proof fn lemma_lower(
    e: Env,
    c: means::Choice<Cased>,
    of: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        of.len() == 1,
    ensures
        function(e, means::Function::Lower { case: c }, of, inner) == Ok::<Value, Stop>(
            Value::Str(
                lowered(
                    opentide_semantics::env::taken(e, c),
                    opentide_semantics::function::group_text(as_text(of[0])),
                ),
            ),
        ),
{
    reveal(function);
}

proof fn lemma_upper(
    e: Env,
    c: means::Choice<Cased>,
    of: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        of.len() == 1,
    ensures
        function(e, means::Function::Upper { case: c }, of, inner) == Ok::<Value, Stop>(
            Value::Str(
                uppered(
                    opentide_semantics::env::taken(e, c),
                    opentide_semantics::function::group_text(as_text(of[0])),
                ),
            ),
        ),
{
    reveal(function);
}

/// The module's mapping in the case that is taken is the meaning's.
proof fn lemma_cased_meant(q: Asked, up: bool, v: Value)
    ensures
        mapped(
            if other(q, "unicode_case"@) {
                Cased::Ascii
            } else {
                Cased::Simple
            },
            up,
            v,
        ) == cased_of(q, up, v),
{
    if let Some(s) = as_text(v) {
        if other(q, "unicode_case"@) {
            assert(s.map_values(|c: char| ascii_lower(c)) =~= super::super::meaning::texts::cased(
                q,
                false,
                s,
            ));
            assert(s.map_values(|c: char| ascii_upper(c)) =~= super::super::meaning::texts::cased(
                q,
                true,
                s,
            ));
        }
    }
}

/// A call of `lower` or `upper` with the case open is worth the text in that case.
pub(super) proof fn lemma_cased_worth(
    first: formal::Json,
    r: Term,
    why: crate::form::Unknown,
    up: bool,
    args: Seq<Term>,
    w: World,
    at: Scope,
    v: Value,
    q: Asked,
)
    requires
        first == crate::made::call_json(
            if up {
                "upper"@
            } else {
                "lower"@
            },
            each(args),
        ),
        why.name() == open_name("unicode_case"@),
        crate::made::put_in(
            first,
            "case"@,
            open_json(why, formal::Json::List(seq![Case::Simple.formal(), Case::Ascii.formal()])),
            r.formal(),
        ),
        args.len() == 1,
        worth(w, args[0], at, v),
        one_string(v),
        q.env == w.env,
    ensures
        worth(w, r, at, cased_of(q, up, v)),
{
    letters!["case" "ascii" "simple" "call" "args" "upper" "lower"];
    let name = if up {
        "upper"@
    } else {
        "lower"@
    };
    let open = open_json(
        why,
        formal::Json::List(seq![Case::Simple.formal(), Case::Ascii.formal()]),
    );
    lemma_calls(name, each(args));
    lemma_option(first, name, each(args), "case"@, open, r.formal());
    Case::Simple.lemma_reads();
    Case::Ascii.lemma_reads();
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        cased_of(q, up, v),
    ) by {
        let deep = lemma_called(r.formal(), name, each(args), x);
        reveal(form::function_form);
        reveal(form::lower_form);
        reveal(form::upper_form);
        let f = x->Call_0;
        let c = if up {
            f->Upper_case
        } else {
            f->Lower_case
        };
        lemma_open_option(why, Case::Simple, Case::Ascii, c);
        let values = seq![v];
        lemma_arguments_give(w, args, x->Call_1, at, values);
        assert(f == casing(up, c));
        lemma_cased_meant(q, up, v);
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(cased_of(q, up, v)) by {
            lemma_cased(w.env, up, c, v, inner);
        }
        lemma_call_gives(w, f, x->Call_1, false, at, values, cased_of(q, up, v));
    }
}

/// Texts joined by nothing: the first, then the rest.
proof fn lemma_joined_front(first: Text, rest: Seq<Text>)
    ensures
        joined(seq![first] + rest, Seq::empty()) == first + joined(rest, Seq::empty()),
    decreases rest.len(),
{
    let all = seq![first] + rest;
    if rest.len() == 0 {
        assert(all =~= seq![first]);
        assert(first + Seq::<char>::empty() =~= first);
    } else if rest.len() == 1 {
        reveal_with_fuel(joined, 3);
        assert(all.drop_last() =~= seq![first]);
        assert(joined(all, Seq::empty()) =~= first + rest[0]);
    } else {
        assert(all.drop_last() =~= seq![first] + rest.drop_last());
        assert(all.last() == rest.last());
        lemma_joined_front(first, rest.drop_last());
        assert(joined(all, Seq::empty()) =~= first + joined(rest, Seq::empty()));
    }
}

/// A missing value adds nothing, and there is no text only where all are missing.
pub(super) proof fn lemma_concat_of(values: Seq<Value>)
    requires
        strings(values),
    ensures
        joined(texts_of(values), Seq::empty()) == run(values),
        texts_of(values).len() == 0 <==> forall|i: int|
            0 <= i < values.len() ==> (#[trigger] values[i]) is Missing,
    decreases values.len(),
{
    if values.len() == 0 {
        assert(values.map_values(|v: Value| text_or_empty(v)) =~= Seq::<Text>::empty());
    } else {
        let rest = values.skip(1);
        assert(strings(rest)) by {
            assert forall|i: int| 0 <= i < rest.len() implies one_string(#[trigger] rest[i]) by {
                assert(rest[i] == values[i + 1]);
            }
        }
        lemma_concat_of(rest);
        assert(one_string(values[0]));
        assert(as_text(values[0]) is None <==> values[0] is Missing);
        assert(values.map_values(|v: Value| text_or_empty(v)) =~= seq![text_or_empty(values[0])]
            + rest.map_values(|v: Value| text_or_empty(v)));
        lemma_joined_front(text_or_empty(values[0]), rest.map_values(|v: Value| text_or_empty(v)));
        match as_text(values[0]) {
            Some(s) => {
                lemma_joined_front(s, texts_of(rest));
            },
            None => {
                assert(Seq::<Text>::empty() + texts_of(rest) =~= texts_of(rest));
                assert(Seq::<char>::empty() + run(rest) =~= run(rest));
                if texts_of(rest).len() == 0 {
                    assert forall|i: int| 0 <= i < values.len() implies (
                    #[trigger] values[i]) is Missing by {
                        if i > 0 {
                            assert(values[i] == rest[i - 1]);
                        }
                    }
                }
            },
        }
        if forall|i: int| 0 <= i < values.len() ==> (#[trigger] values[i]) is Missing {
            assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]) is Missing by {
                assert(rest[i] == values[i + 1]);
            }
        }
    }
}

/// Values with a text for a missing one all have a text.
proof fn lemma_all_texts(values: Seq<Value>, given: Seq<Value>)
    requires
        strings(values),
        given.len() == values.len(),
        forall|i: int|
            0 <= i < values.len() ==> #[trigger] given[i] == if values[i] is Missing {
                Value::Str(Seq::empty())
            } else {
                values[i]
            },
    ensures
        all_texts(given) == Some(values.map_values(|v: Value| text_or_empty(v))),
    decreases values.len(),
{
    let texts = values.map_values(|v: Value| text_or_empty(v));
    if values.len() == 0 {
        assert(texts =~= Seq::<Text>::empty());
    } else {
        let before = values.drop_last();
        assert(strings(before)) by {
            assert forall|i: int| 0 <= i < before.len() implies one_string(
                #[trigger] before[i],
            ) by {
                assert(before[i] == values[i]);
            }
        }
        assert forall|i: int| 0 <= i < before.len() implies #[trigger] given.drop_last()[i]
            == if before[i] is Missing {
            Value::Str(Seq::empty())
        } else {
            before[i]
        } by {
            assert(given.drop_last()[i] == given[i]);
        }
        lemma_all_texts(before, given.drop_last());
        let n = values.len() - 1;
        assert(one_string(values[n]));
        assert(given.last() == given[n]);
        assert(as_text(given.last()) == Some(text_or_empty(values[n])));
        assert(before.map_values(|v: Value| text_or_empty(v)).push(text_or_empty(values[n]))
            =~= texts);
    }
}

/// `concat` with nothing for a missing value.
proof fn lemma_joins(e: Env, values: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        values.len() > 0,
        strings(values),
    ensures
        call(
            e,
            means::Function::Concat { missing: means::Choice::Set(Seq::empty()) },
            values,
            false,
            inner,
        ) == Ok::<Value, Stop>(Value::Str(run(values))),
{
    let f = means::Function::Concat { missing: means::Choice::Set(Seq::<char>::empty()) };
    reveal(call);
    reveal(function);
    reveal_strlit("spread");
    let own = values.map_values(|v: Value| one(v));
    assert(own =~= values) by {
        assert forall|i: int| 0 <= i < values.len() implies #[trigger] own[i] == values[i] by {
            assert(one_string(values[i]));
        }
    }
    assert(opentide_semantics::env::taken(e, means::Choice::Set(Seq::<char>::empty())) =~= Seq::<
        char,
    >::empty());
    let given = own.map_values(
        |v: Value|
            if v is Missing {
                Value::Str(Seq::empty())
            } else {
                v
            },
    );
    assert forall|i: int| 0 <= i < values.len() implies #[trigger] given[i]
        == if values[i] is Missing {
        Value::Str(Seq::empty())
    } else {
        values[i]
    } by {
        assert(own[i] == values[i]);
    }
    lemma_all_texts(values, given);
    assert(!opentide_semantics::function::some_missing(given)) by {
        assert forall|i: int| 0 <= i < given.len() implies !((#[trigger] given[i]) is Missing) by {}
    }
    assert(!opentide_semantics::function::some_list(given, 0)) by {
        assert forall|i: int| 0 <= i < given.len() implies !((#[trigger] given[i]) is List) by {
            assert(one_string(values[i]));
        }
    }
}

/// A `concat` of terms with `""` for a missing one is worth their texts in a row.
pub(super) proof fn lemma_joined_worth(
    first: formal::Json,
    r: Term,
    args: Seq<Term>,
    w: World,
    at: Scope,
    values: Seq<Value>,
)
    requires
        first == crate::made::call_json("concat"@, each(args)),
        crate::made::put_in(first, "missing"@, formal::Json::Str(Seq::empty()), r.formal()),
        args.len() > 0,
        all_worth(w, args, at, values),
        strings(values),
    ensures
        worth(w, r, at, Value::Str(run(values))),
{
    letters!["missing" "call" "args" "concat" "open" "lower" "upper" "length" "substring" "truncate"];
    lemma_calls("concat"@, each(args));
    lemma_option(
        first,
        "concat"@,
        each(args),
        "missing"@,
        formal::Json::Str(Seq::empty()),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        Value::Str(run(values)),
    ) by {
        let deep = lemma_called(r.formal(), "concat"@, each(args), x);
        reveal(form::function_form);
        reveal(form::concat_form);
        let f = x->Call_0;
        assert(f == means::Function::Concat { missing: means::Choice::Set(Seq::<char>::empty()) });
        lemma_arguments_give(w, args, x->Call_1, at, values);
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(Value::Str(run(values))) by {
            lemma_joins(w.env, values, inner);
        }
        lemma_call_gives(w, f, x->Call_1, false, at, values, Value::Str(run(values)));
    }
}

/// The word of a digest is read as its algorithm.
proof fn lemma_algorithm(name: Seq<char>, of: Algorithm)
    requires
        name == "md5"@ && of == Algorithm::Md5 || name == "sha1"@ && of == Algorithm::Sha1 || name
            == "sha256"@ && of == Algorithm::Sha256,
    ensures
        form::word_of::<Algorithm>(formal::Json::Str(name)) == Some(of),
{
    letters!["md5" "sha1" "sha256" "sha512"];
    assert("sha256"@[3] != "sha512"@[3]);
    let j = formal::Json::Str(name);
    reveal_with_fuel(opentide_semantics::json::value_of, 2);
    assert(opentide_semantics::words::Word::word(of) == opentide_semantics::json::value_of(j));
}

/// `hash` of one string.
proof fn lemma_hashed(e: Env, of: Algorithm, s: Text, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, means::Function::Hash { algorithm: of }, seq![Value::Str(s)], false, inner) == Ok::<
            Value,
            Stop,
        >(Value::Str(hash(of, s))),
{
    reveal(call);
    reveal(function);
    let own = seq![Value::Str(s)].map_values(|v: Value| one(v));
    assert(own =~= seq![Value::Str(s)]);
    assert(!opentide_semantics::function::some_missing(own));
    assert(!opentide_semantics::function::some_list(own, 0));
}

/// A `hash` of a term is worth the digest of its text.
pub(super) proof fn lemma_hash_worth(
    first: formal::Json,
    r: Term,
    args: Seq<Term>,
    name: Seq<char>,
    of: Algorithm,
    w: World,
    at: Scope,
    s: Text,
)
    requires
        first == crate::made::call_json("hash"@, each(args)),
        crate::made::put_in(first, "algorithm"@, formal::Json::Str(name), r.formal()),
        name == "md5"@ && of == Algorithm::Md5 || name == "sha1"@ && of == Algorithm::Sha1 || name
            == "sha256"@ && of == Algorithm::Sha256,
        args.len() == 1,
        worth(w, args[0], at, Value::Str(s)),
    ensures
        worth(w, r, at, Value::Str(hash(of, s))),
{
    letters!["algorithm" "call" "args" "hash"];
    lemma_algorithm(name, of);
    lemma_calls("hash"@, each(args));
    lemma_option(first, "hash"@, each(args), "algorithm"@, formal::Json::Str(name), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        Value::Str(hash(of, s)),
    ) by {
        let deep = lemma_called(r.formal(), "hash"@, each(args), x);
        reveal(form::function_form);
        reveal(form::hash_form);
        let f = x->Call_0;
        assert(f == means::Function::Hash { algorithm: of });
        let values = seq![Value::Str(s)];
        lemma_arguments_give(w, args, x->Call_1, at, values);
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(Value::Str(hash(of, s))) by {
            lemma_hashed(w.env, of, s, inner);
        }
        lemma_call_gives(w, f, x->Call_1, false, at, values, Value::Str(hash(of, s)));
    }
}

/// What a `choose` of one case without another gives.
pub(super) proof fn lemma_only_where(
    w: World,
    ps: Seq<(means::Predicate, means::Term)>,
    at: Scope,
    so: bool,
    v: Value,
)
    requires
        ps.len() == 1,
        tells(w, ps[0].0, at, so),
        gives(w, ps[0].1, at, v),
    ensures
        gives(
            w,
            means::Term::Choose(ps, None),
            at,
            if so {
                v
            } else {
                Value::Missing
            },
        ),
{
    reveal(tells);
    reveal(gives);
    let x = means::Term::Choose(ps, None);
    let u = if so {
        v
    } else {
        Value::Missing
    };
    assert forall|here: Scope| #[trigger] alike(here, at) implies (evaluated(w, x, here) matches Ok(
        got,
    ) && got == u) by {
        lemma_choose(w, ps, None, here);
        assert(alike(here.part(0), at));
        reveal_with_fuel(first_case, 3);
    }
}

/// What a `choose` of one case and another gives.
pub(super) proof fn lemma_either(
    w: World,
    ps: Seq<(means::Predicate, means::Term)>,
    other: means::Term,
    at: Scope,
    so: bool,
    v: Value,
    u: Value,
)
    requires
        ps.len() == 1,
        tells(w, ps[0].0, at, so),
        so ==> gives(w, ps[0].1, at, v),
        !so ==> gives(w, other, at, u),
    ensures
        gives(
            w,
            means::Term::Choose(ps, Some(Box::new(other))),
            at,
            if so {
                v
            } else {
                u
            },
        ),
{
    reveal(tells);
    reveal(gives);
    let otherwise = Some(Box::new(other));
    let x = means::Term::Choose(ps, otherwise);
    let out = if so {
        v
    } else {
        u
    };
    assert forall|here: Scope| #[trigger] alike(here, at) implies (evaluated(w, x, here) matches Ok(
        got,
    ) && got == out) by {
        lemma_choose(w, ps, otherwise, here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        reveal_with_fuel(first_case, 3);
    }
}

} // verus!
