//! The functions of texts, lowered and proved (see [`super::meaning::texts`]).
//!
//! What is proved: a function that reads fields is worth what `meaning` says of
//! its arguments, and what `other`, the box of the call, is worth where
//! `meaning` says nothing. The others are proved over terms that have values.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
use opentide_cql::reading::{Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::digest::hash;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{all_texts, call, function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, first_case, pred, term as evaluated};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_choose;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, ascii_upper, joined};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{unicode_lower, unicode_upper};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Algorithm, Case as Cased};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::all_worth;
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_arguments_give, lemma_called, lemma_calls, lemma_option};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads, each, open_json, says, says_term};
use crate::placed::{present, put, term};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_option;
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_call_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_any_tells, tells, there, true_when, worth};
use crate::words::Case;

use super::given::{Named, listed, named, places};
#[cfg(verus_keep_ghost)]
use super::given::{lemma_argument, lemma_items};
#[cfg(verus_keep_ghost)]
use super::meaning::texts::{cased_of, digest_of, hash_given, lower_given};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{
    concat_given, concat_of, first_of, get_field_given, text_or_empty, texts_of,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, args_of, argument, field, open_name, other};
#[cfg(verus_keep_ghost)]
use super::seen::{lemma_field_seen, lemma_seen, one_string};
use super::{Columns, Lowerer};

/// Says the letters of some words.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether each of some values is one string.
pub open spec fn strings(values: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < values.len() ==> one_string(#[trigger] values[i])
}

/// The fields of some names.
pub open spec fn fields_of(q: Asked, names: Seq<String>) -> Seq<Value> {
    names.map_values(|n: String| field(q, n@))
}

/// The texts of some values one after another, nothing for one that is missing.
pub open spec fn run(values: Seq<Value>) -> Text {
    joined(values.map_values(|v: Value| text_or_empty(v)), Seq::empty())
}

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
            assert(s.map_values(|c: char| ascii_lower(c)) =~= super::meaning::texts::cased(
                q,
                false,
                s,
            ));
            assert(s.map_values(|c: char| ascii_upper(c)) =~= super::meaning::texts::cased(
                q,
                true,
                s,
            ));
        }
    }
}

/// A call of `lower` or `upper` with the case open is worth the text in that case.
proof fn lemma_cased_worth(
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
proof fn lemma_concat_of(values: Seq<Value>)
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
proof fn lemma_joined_worth(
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
proof fn lemma_hash_worth(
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
proof fn lemma_only_where(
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
proof fn lemma_either(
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
        gives(w, ps[0].1, at, v),
        gives(w, other, at, u),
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

/// The first term's value where the test is true, else the other's.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, b: bool, x: Value, y: Value|
            #![trigger true_when(w, test, s, b), worth(w, then, s, x), worth(w, otherwise, s, y)]
            true_when(w, test, s, b) && worth(w, then, s, x) && worth(w, otherwise, s, y) ==> worth(w, r, s, if b { x } else { y }),
)]
pub(super) fn chosen_if(test: Predicate, then: Term, otherwise: Term) -> Term {
    proof_decl! { let ghost (when, so, no) = (test, then, otherwise); }
    let cases = vec![(test, then)];
    proof_decl! { let ghost written = cases@; }
    let r = Term::choose(cases, Some(otherwise));
    proof! {
        assert forall|w: World, s: Scope, b: bool, x: Value, y: Value|
            #![trigger true_when(w, when, s, b), worth(w, so, s, x), worth(w, no, s, y)]
            true_when(w, when, s, b) && worth(w, so, s, x) && worth(w, no, s, y) implies worth(w, r, s, if b { x } else { y }) by {
            assert forall|of: means::Term| #[trigger] says_term(r.formal(), of) implies gives(w, of, s, if b { x } else { y }) by {
                let ps = of->Choose_0;
                let last = of->Choose_1->0;
                assert(written[0] == (when, so));
                assert(says(written[0].0.formal(), ps[0].0));
                assert(says_term(written[0].1.formal(), ps[0].1));
                assert(says_term(no.formal(), *last));
                lemma_either(w, ps, *last, s, b, x, y);
            }
        }
    }
    r
}

/// The `coalesce` of some terms: the first value that is there and, where
/// `skip`, is not empty.
#[verus_spec(r =>
    requires
        terms@.len() > 0,
    ensures
        forall|w: World, s: Scope, values: Seq<Value>| #[trigger] all_worth(w, terms@, s, values) && strings(values) ==>
            worth(w, r, s, first_of(values, skip)) && one_string(first_of(values, skip)),
)]
pub(super) fn coalesced(terms: Vec<Term>, skip: bool) -> Term {
    proof_decl! { let ghost given = terms@; }
    let first = Term::call("coalesce", terms);
    proof_decl! { let ghost before = first.formal(); }
    let r = if skip {
        first.with("empty", true)
    } else {
        first
    };
    proof! {
        assert forall|w: World, s: Scope, values: Seq<Value>| #[trigger] all_worth(w, given, s, values) && strings(values) implies
            worth(w, r, s, first_of(values, skip)) && one_string(first_of(values, skip)) by {
            lemma_first_string(values, skip);
            lemma_coalesce_worth(before, r, given, skip, w, s, values);
        }
    }
    r
}

verus! {

/// The first of strings is one.
proof fn lemma_first_string(values: Seq<Value>, skip: bool)
    requires
        strings(values),
    ensures
        one_string(first_of(values, skip)),
    decreases values.len(),
{
    if values.len() > 0 {
        assert(one_string(values[0]));
        assert(strings(values.skip(1))) by {
            assert forall|i: int| 0 <= i < values.skip(1).len() implies one_string(
                #[trigger] values.skip(1)[i],
            ) by {
                assert(values.skip(1)[i] == values[i + 1]);
            }
        }
        lemma_first_string(values.skip(1), skip);
    }
}

/// Each unit of time has a name and some length, the last of one nanosecond.
proof fn lemma_unit(i: int)
    requires
        0 <= i < 7,
    ensures
        opentide_semantics::text::units().len() == 7,
        opentide_semantics::text::units()[i].0.len() > 0,
        opentide_semantics::text::units()[i].1 > 0,
        i == 6 ==> opentide_semantics::text::units()[i].1 == 1,
{
    letters!["d" "h" "m" "s" "ms" "us" "ns"];
}

/// A unit's step writes its count and name, then the units after it.
#[verifier::spinoff_prover]
proof fn lemma_unit_step(n: int, i: nat)
    requires
        i < 7,
    ensures
        ({
            let (name, size) = opentide_semantics::text::units()[i as int];
            opentide_semantics::text::in_units(n, i).len() >= opentide_semantics::text::in_units(
                n % size,
                i + 1,
            ).len() && (n / size != 0 ==> opentide_semantics::text::in_units(n, i).len() > 0)
        }),
{
    hide(opentide_semantics::text::units);
    hide(opentide_semantics::text::int_text);
    lemma_unit(i as int);
}

/// What is under a unit is left to the units after it.
proof fn lemma_under_unit(n: int, size: int)
    by (nonlinear_arith)
    requires
        n > 0,
        size > 0,
        n / size == 0,
    ensures
        n % size == n,
{
}

/// Units of time down to one nanosecond write something for a time that is not 0.
#[verifier::spinoff_prover]
proof fn lemma_units_write(n: int, i: nat)
    requires
        n > 0,
        i < 7,
    ensures
        opentide_semantics::text::in_units(n, i).len() > 0,
    decreases 7 - i,
{
    hide(opentide_semantics::text::units);
    hide(opentide_semantics::text::in_units);
    lemma_unit(i as int);
    lemma_unit_step(n, i);
    let size = opentide_semantics::text::units()[i as int].1;
    if n / size == 0 {
        lemma_under_unit(n, size);
        if i == 6 {
            assert(size == 1 && n / 1 == n);
        } else {
            lemma_units_write(n, i + 1);
        }
    }
}

/// Only an empty string writes no text.
proof fn lemma_only_the_empty(v: Value)
    requires
        one_string(v),
        as_text(v) == Some(Seq::<char>::empty()),
    ensures
        v == Value::Str(Seq::empty()),
{
    letters!["true" "false" "-" "0s" "0" "::" ":" "."];
    match v {
        Value::Bool(b) => {},
        Value::Int(n) => {
            lemma_digits(
                if n < 0 {
                    (-n) as nat
                } else {
                    n as nat
                },
            );
        },
        Value::Real(bits) => {
            lemma_real_written(bits);
        },
        Value::Str(s) => {},
        Value::Time(n) => {},
        Value::Duration(n) => {
            if n != 0 {
                lemma_units_write(
                    if n < 0 {
                        -n
                    } else {
                        n as int
                    },
                    0,
                );
            }
        },
        Value::Ip(six, n) => {
            lemma_address_written(six, n);
        },
        _ => {},
    }
}

/// A number has a digit.
proof fn lemma_digits(n: nat)
    ensures
        opentide_semantics::text::decimal(n).len() > 0,
{
    reveal_with_fuel(opentide_semantics::text::decimal, 2);
}

/// A real is written with something.
proof fn lemma_real_written(bits: u64)
    ensures
        opentide_semantics::json::real_text(bits).len() > 0,
{
    letters!["0"];
}

/// An address is written with something.
proof fn lemma_address_written(six: bool, n: nat)
    ensures
        opentide_semantics::address::ip_text(six, n).len() > 0,
{
    reveal_with_fuel(opentide_semantics::text::joined, 2);
}

/// A call of `coalesce` is worth the first value that counts.
proof fn lemma_coalesce_worth(
    first: formal::Json,
    r: Term,
    args: Seq<Term>,
    skip: bool,
    w: World,
    at: Scope,
    values: Seq<Value>,
)
    requires
        first == crate::made::call_json("coalesce"@, each(args)),
        skip ==> crate::made::put_in(first, "empty"@, formal::Json::Bool(true), r.formal()),
        !skip ==> r.formal() == first,
        args.len() > 0,
        all_worth(w, args, at, values),
        strings(values),
    ensures
        worth(w, r, at, first_of(values, skip)),
{
    letters!["empty" "call" "args" "coalesce"];
    lemma_calls("coalesce"@, each(args));
    if skip {
        lemma_option(
            first,
            "coalesce"@,
            each(args),
            "empty"@,
            formal::Json::Bool(true),
            r.formal(),
        );
    }
    assert(form::word_of::<bool>(formal::Json::Bool(true)) == Some(true)) by {
        reveal_with_fuel(opentide_semantics::json::value_of, 2);
        assert(opentide_semantics::words::Word::word(true) == opentide_semantics::json::value_of(
            formal::Json::Bool(true),
        ));
    }
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        first_of(values, skip),
    ) by {
        let deep = lemma_called(r.formal(), "coalesce"@, each(args), x);
        reveal(form::function_form);
        reveal(form::coalesce_form);
        let f = x->Call_0;
        assert(f == means::Function::Coalesce { empty: means::Choice::Set(skip) });
        lemma_arguments_give(w, args, x->Call_1, at, values);
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(first_of(values, skip)) by {
            lemma_coalesced(w.env, skip, values, inner);
        }
        lemma_call_gives(w, f, x->Call_1, false, at, values, first_of(values, skip));
    }
}

/// The module's `coalesce` gives the first value that counts.
proof fn lemma_coalesced(
    e: Env,
    skip: bool,
    values: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        strings(values),
    ensures
        call(e, means::Function::Coalesce { empty: means::Choice::Set(skip) }, values, false, inner)
            == Ok::<Value, Stop>(first_of(values, skip)),
{
    reveal(call);
    let keep = |v: Value|
        !(v is Missing) && !(opentide_semantics::env::taken(e, means::Choice::Set(skip)) && v
            == Value::Str(Seq::empty()));
    lemma_first_kept(values, skip, keep);
}

/// The first value of those kept is the first that counts.
proof fn lemma_first_kept(values: Seq<Value>, skip: bool, keep: spec_fn(Value) -> bool)
    requires
        strings(values),
        forall|v: Value| #[trigger]
            keep(v) == (!(v is Missing) && !(skip && v == Value::Str(Seq::empty()))),
    ensures
        first_of(values, skip) == if values.filter(keep).len() == 0 {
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
        assert(strings(rest)) by {
            assert forall|i: int| 0 <= i < rest.len() implies one_string(#[trigger] rest[i]) by {
                assert(rest[i] == values[i + 1]);
            }
        }
        lemma_first_kept(rest, skip, keep);
        assert(values =~= seq![v] + rest);
        Seq::filter_distributes_over_add(seq![v], rest, keep);
        assert(seq![v].drop_last() =~= Seq::<Value>::empty());
        reveal_with_fuel(Seq::filter, 2);
        assert(seq![v].filter(keep) =~= if keep(v) {
            seq![v]
        } else {
            Seq::<Value>::empty()
        });
        assert(one_string(v));
        if as_text(v) == Some(Seq::<char>::empty()) {
            lemma_only_the_empty(v);
        }
        assert(as_text(Value::Str(Seq::empty())) == Some(Seq::<char>::empty()));
        assert(there(v) == !(v is Missing));
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// The columns of some names, each read where `places` has it.
    #[verus_spec(r =>
        ensures
            r@.len() == names@.len(),
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                all_worth(w, r@, s, fields_of(q, names@)) && strings(fields_of(q, names@)),
    )]
    fn reads(
        &self,
        names: &[String],
        places: &[ByteSpan],
        cols: &Columns,
        at: ByteSpan,
    ) -> Vec<Term> {
        let mut terms: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                terms@.len() == i,
                forall|q: Asked, w: World, s: Scope, j: int| #![trigger self.place(*cols).sees(q, w, s), terms@[j]]
                    self.place(*cols).sees(q, w, s) && 0 <= j < i ==> worth(w, terms@[j], s, field(q, names@[j]@)),
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            proof_decl! { let ghost before = terms@; }
            let place = if i < places.len() { places[i] } else { at };
            let read = self.read(&names[i], cols, place).0;
            terms.push(read);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, j: int| #![trigger self.place(*cols).sees(q, w, s), terms@[j]]
                    self.place(*cols).sees(q, w, s) && 0 <= j < i + 1 implies worth(w, terms@[j], s, field(q, names@[j]@)) by {
                    if j < i {
                        assert(terms@[j] == before[j]);
                    }
                }
            }
            i += 1;
        }
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                all_worth(w, terms@, s, fields_of(q, names@)) && strings(fields_of(q, names@)) by {
                assert forall|j: int| 0 <= j < terms@.len() implies worth(w, #[trigger] terms@[j], s, fields_of(q, names@)[j]) by {}
                assert forall|j: int| 0 <= j < names@.len() implies one_string(#[trigger] fields_of(q, names@)[j]) by {
                    lemma_field_seen(self.place(*cols), q, w, s, names@[j]@);
                }
            }
        }
        terms
    }

    /// What was built from the defaults of parameters holds while the vendor does
    /// not say `*` for them; else the call is its box.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, built, s, v)]
                self.place(*cols).sees(q, w, s) && !(hedged && other(q, "parameter_default"@)) && worth(w, built, s, v) ==> worth(w, r, s, v),
            forall|q: Asked, w: World, s: Scope, u: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, u)]
                self.place(*cols).sees(q, w, s) && hedged && other(q, "parameter_default"@) && worth(w, boxed, s, u) ==> worth(w, r, s, u),
    )]
    fn hedged(&self, built: Term, hedged: bool, boxed: Term, cols: &Columns, at: ByteSpan) -> Term {
        if hedged {
            self.either_term("parameter_default", built, boxed, cols, at)
        } else {
            built
        }
    }

    /// A text in upper case or in lower case, with the mapping left open.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger q.env, worth(w, read, s, v), cased_of(q, up, v)]
                q.env == w.env && worth(w, read, s, v) && one_string(v) ==> worth(w, r, s, cased_of(q, up, v)),
    )]
    fn cased_term(&self, read: Term, up: bool) -> Term {
        let why = self.unknown("unicode_case");
        let case = Choice::open(&why, Case::Simple, Case::Ascii);
        let args = vec![read];
        proof_decl! { let ghost given = args@; }
        let first = Term::call(if up { "upper" } else { "lower" }, args);
        proof_decl! { let ghost before = first.formal(); }
        let r = first.with("case", case);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger q.env, worth(w, read, s, v), cased_of(q, up, v)]
                q.env == w.env && worth(w, read, s, v) && one_string(v) implies worth(w, r, s, cased_of(q, up, v)) by {
                lemma_cased_worth(before, r, why, up, given, w, s, v, q);
            }
        }
        r
    }

    /// `lower()` and `upper()` of a field.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match lower_given(q, up, args_of(*call)) { Some(v) => v, None => v0 }),
            forall|q: Asked| #[trigger] lower_given(q, up, args_of(*call)) matches Some(v) ==> v is Str || v is Missing,
    )]
    pub(super) fn lower(&self, call: &Call, up: bool, cols: &Columns, boxed: Term) -> Term {
        proof! {
            lemma_argument(call.args@, "locale"@);
            lemma_argument(call.args@, "type"@);
        }
        if call.get("locale").is_some() || call.get("type").is_some() {
            return boxed;
        }
        let (name, hedged) = match named(call, "field") {
            Named::Nothing => return boxed,
            Named::Field(name) => (name, false),
            Named::Default(name) => (name, true),
        };
        let written = match call.get("field") {
            Some(field) => field.at,
            None => call.at,
        };
        let read = self.read(&name, cols, written).0;
        proof_decl! { let ghost tested = read; }
        let made = self.cased_term(read, up);
        let made = term(&self.s, made, call.at);
        proof_decl! { let ghost (built, other_box) = (made, boxed); }
        let r = self.hedged(made, hedged, boxed, cols, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, other_box, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, other_box, s, v0) implies worth(w, r, s,
                    match lower_given(q, up, args_of(*call)) { Some(v) => v, None => v0 }) by {
                if !(hedged && other(q, "parameter_default"@)) {
                    lemma_seen(self.place(*cols), q, w, s);
                    lemma_field_seen(self.place(*cols), q, w, s, name@);
                    let v = cased_of(q, up, field(q, name@));
                    assert(worth(w, tested, s, field(q, name@)));
                    assert(worth(w, built, s, v));
                }
            }
        }
        r
    }

    /// `getField()`: the column that a quoted text names, and whether it holds a
    /// number.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r.0, s,
                    match get_field_given(q, args_of(*call)) { Some(v) => v, None => v0 }),
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                (get_field_given(q, args_of(*call)) matches Some(v) ==> one_string(v)),
    )]
    pub(super) fn get_field(&self, call: &Call, cols: &Columns, boxed: Term) -> (Term, bool) {
        proof! { lemma_argument(call.args@, "source"@); }
        let written = match call.get("source") {
            Some(source) => match &source.is {
                Given::Expr(expr) => match &expr.is {
                    Kind::Text(name) => Some(name),
                    _ => None,
                },
                _ => None,
            },
            None => None,
        };
        let Some(name) = written else {
            return (boxed, false);
        };
        let r = self.read(name, cols, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                (get_field_given(q, args_of(*call)) matches Some(v) ==> one_string(v)) by {
                lemma_field_seen(self.place(*cols), q, w, s, name@);
            }
        }
        r
    }

    /// The fields one after another, nothing for one that is missing.
    #[verus_spec(r =>
        requires
            names@.len() > 0,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                worth(w, r, s, Value::Str(run(fields_of(q, names@)))),
    )]
    fn in_a_row(
        &self,
        names: &[String],
        places: &[ByteSpan],
        cols: &Columns,
        at: ByteSpan,
    ) -> Term {
        let terms = self.reads(names, places, cols, at);
        proof_decl! { let ghost given = terms@; }
        let first = Term::call("concat", terms);
        proof_decl! { let ghost before = first.formal(); }
        let r = first.with("missing", "");
        proof! {
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                worth(w, r, s, Value::Str(run(fields_of(q, names@)))) by {
                lemma_joined_worth(before, r, given, w, s, fields_of(q, names@));
            }
        }
        r
    }

    /// `crypto:md5()`, `crypto:sha1()` and `crypto:sha256()` of fields.
    #[verus_spec(r =>
        requires
            call.name@ == "crypto:md5"@ || call.name@ == "crypto:sha1"@ || call.name@ == "crypto:sha256"@,
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match hash_given(q, call.name@, args_of(*call)) { Some(v) => v, None => v0 }),
            forall|q: Asked| #[trigger] hash_given(q, call.name@, args_of(*call)) matches Some(v) ==> v is Str,
    )]
    pub(super) fn digest(&self, call: &Call, cols: &Columns, boxed: Term) -> Term {
        proof! { letters!["crypto:md5" "crypto:sha1" "crypto:sha256"]; }
        let algorithm = if call.name.as_str() == "crypto:md5" {
            "md5"
        } else if call.name.as_str() == "crypto:sha1" {
            "sha1"
        } else {
            "sha256"
        };
        proof_decl! {
            let ghost of = if call.name@ == "crypto:md5"@ {
                Algorithm::Md5
            } else if call.name@ == "crypto:sha1"@ {
                Algorithm::Sha1
            } else {
                Algorithm::Sha256
            };
        }
        let Some((names, hedged)) = listed(call, "field") else {
            return boxed;
        };
        let row = self.in_a_row(&names, &places(call, "field"), cols, call.at);
        let args = vec![row];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("hash", args);
        proof_decl! { let ghost before = first.formal(); }
        let made = first.with("algorithm", algorithm);
        proof_decl! { let ghost hashed = made; }
        let made = term(&self.s, made, call.at);
        proof_decl! { let ghost (built, other_box) = (made, boxed); }
        let r = self.hedged(made, hedged, boxed, cols, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, other_box, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, other_box, s, v0) implies worth(w, r, s,
                    match hash_given(q, call.name@, args_of(*call)) { Some(v) => v, None => v0 }) by {
                if !(hedged && other(q, "parameter_default"@)) {
                    let text = run(fields_of(q, names@));
                    let v = Value::Str(hash(of, text));
                    lemma_hash_worth(before, hashed, given, algorithm@, of, w, s, text);
                    assert(worth(w, built, s, v));
                    assert(names@.map_values(|n: String| field(q, n@)) == fields_of(q, names@));
                    assert(hash_given(q, call.name@, args_of(*call)) == Some(v));
                }
            }
        }
        r
    }

    /// `concat()`: the fields one after another, and no value where all are
    /// missing.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match concat_given(q, args_of(*call)) { Some(v) => v, None => v0 }),
            forall|q: Asked| #[trigger] concat_given(q, args_of(*call)) matches Some(v) ==> v is Str || v is Missing,
    )]
    pub(super) fn concatenated(&self, call: &Call, cols: &Columns, boxed: Term) -> Term {
        let Some((names, hedged)) = listed(call, "field") else {
            return boxed;
        };
        let made = self.where_one_is(&names, &places(call, "field"), cols, call.at);
        proof_decl! { let ghost (built, other_box) = (made, boxed); }
        let r = self.hedged(made, hedged, boxed, cols, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, other_box, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, other_box, s, v0) implies worth(w, r, s,
                    match concat_given(q, args_of(*call)) { Some(v) => v, None => v0 }) by {
                if !(hedged && other(q, "parameter_default"@)) {
                    let v = concat_of(fields_of(q, names@));
                    assert(worth(w, built, s, v));
                    assert(names@.map_values(|n: String| field(q, n@)) == fields_of(q, names@));
                    assert(concat_given(q, args_of(*call)) == Some(v));
                }
            }
        }
        r
    }

    /// The fields in a row where one of them is there.
    #[verus_spec(r =>
        requires
            names@.len() > 0,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                worth(w, r, s, concat_of(fields_of(q, names@))),
    )]
    fn where_one_is(
        &self,
        names: &[String],
        places: &[ByteSpan],
        cols: &Columns,
        at: ByteSpan,
    ) -> Term {
        let terms = self.reads(names, places, cols, at);
        proof_decl! { let ghost given = terms@; }
        let mut there_are: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= terms@.len(),
                terms@ == given,
                there_are@.len() == i,
                forall|w: World, s: Scope, v: Value, j: int| #![trigger worth(w, given[j], s, v), there_are@[j]]
                    0 <= j < i && worth(w, given[j], s, v) ==> true_when(w, there_are@[j], s, there(v)),
            decreases terms@.len() - i,
        ))]
        while i < terms.len() {
            proof_decl! { let ghost before = there_are@; }
            let again = terms[i].again();
            proof_decl! { let ghost copied = again; }
            let one_is = present(&self.s, again, at);
            there_are.push(one_is);
            proof! {
                assert forall|w: World, s: Scope, v: Value, j: int| #![trigger worth(w, given[j], s, v), there_are@[j]]
                    0 <= j < i + 1 && worth(w, given[j], s, v) implies true_when(w, there_are@[j], s, there(v)) by {
                    if j < i {
                        assert(there_are@[j] == before[j]);
                    } else {
                        assert(copied.formal() == given[j].formal());
                        assert(worth(w, copied, s, v));
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost each_one = there_are@; }
        let any = Predicate::some_of(there_are);
        proof_decl! { let ghost any_one = any; }
        let some = put(&self.s, any, at);
        let row = self.in_a_row(names, places, cols, at);
        proof_decl! { let ghost placed = row; }
        let row = term(&self.s, row, at);
        proof_decl! { let ghost (when, all) = (some, row); }
        let cases = vec![(some, row)];
        proof_decl! { let ghost written = cases@; }
        let made = Term::choose(cases, None);
        let r = term(&self.s, made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                worth(w, r, s, concat_of(fields_of(q, names@))) by {
                let values = fields_of(q, names@);
                lemma_concat_of(values);
                let hold = Seq::new(values.len(), |j: int| there(values[j]));
                let so = exists|j: int| 0 <= j < hold.len() && hold[j];
                assert(so == !(texts_of(values).len() == 0)) by {
                    assert forall|j: int| 0 <= j < values.len() implies #[trigger] there(values[j]) == !(values[j] is Missing) by {
                        assert(one_string(values[j]));
                    }
                    if so {
                        let j = choose|j: int| 0 <= j < hold.len() && hold[j];
                        assert(!(values[j] is Missing));
                    }
                    if texts_of(values).len() != 0 {
                        let j = choose|j: int| 0 <= j < values.len() && !((#[trigger] values[j]) is Missing);
                        assert(hold[j]);
                    }
                }
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, concat_of(values)) by {
                    assert(says_term(made.formal(), x));
                    let ps = x->Choose_0;
                    assert(written[0] == (when, all));
                    assert(says(written[0].0.formal(), ps[0].0));
                    assert(says_term(written[0].1.formal(), ps[0].1));
                    assert(says(any_one.formal(), ps[0].0));
                    let parts = ps[0].0->Any_0;
                    assert forall|j: int| 0 <= j < parts.len() implies tells(w, #[trigger] parts[j], s, hold[j]) by {
                        assert(worth(w, given[j], s, values[j]));
                        assert(true_when(w, each_one[j], s, there(values[j])));
                        assert(says(each_one[j].formal(), parts[j]));
                    }
                    lemma_any_tells(w, parts, s, hold);
                    assert(worth(w, placed, s, Value::Str(run(values))));
                    assert(worth(w, all, s, Value::Str(run(values))));
                    lemma_only_where(w, ps, s, so, Value::Str(run(values)));
                }
            }
        }
        r
    }
}
