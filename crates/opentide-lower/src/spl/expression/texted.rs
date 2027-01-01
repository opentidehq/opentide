//! Functions of the module that make a text of a text, or its length: the letters in one
//! case, the ends cut off, a digest. With a list they are of each of its values.
//!
//! What is proved: the term is worth what the function of [`per_each`] says of the text of
//! each value.
#[cfg(verus_keep_ghost)]
use super::sides::of_a_list;
#[cfg(verus_keep_ghost)]
use crate::called::{
    comes_out, lemma_arguments_give, lemma_call_worth, lemma_called, lemma_calls, lemma_option,
    made_call, per_text,
};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, each, plainly, put_in, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::texts::cut_ends;
use crate::spl::table::whole;
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_call_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
use crate::words::{Case, TextUnit};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::digest::hash;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, each as each_fate};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    between, call, function, group_text, length, origin_given, present, reads_lists, some_list,
    some_missing, trimmed_end, trimmed_start,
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
use opentide_semantics::number::{int_value, whole as whole_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{unicode_lower, unicode_upper};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{
    Algorithm, Case as Cased, Fraction, Kind, OnFail, TextSide, TextUnit as Unit, Word as _,
};
use vstd::prelude::*;

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The names of all functions.
#[cfg(verus_keep_ghost)]
macro_rules! names {
    () => { letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode" "hex_decode" "hash" "call" "args" "lists" "missing"] };
}

verus! {

/// The text of a value that has one.
pub(in crate::spl) open spec fn text_at(x: Value) -> Text {
    group_text(as_text(x))
}

/// Whether a value is one that has a text.
pub(super) open spec fn has_text(v: Value) -> bool {
    !(v is Missing) && !(v is List)
}

/// What a function of one text gives of a value: of each value of a list, or nothing for
/// one.
pub(in crate::spl) open spec fn per_each(
    lists: bool,
    v: Value,
    f: spec_fn(Text) -> Value,
) -> Value {
    match v {
        Value::List(items) => if lists {
            Value::List(items.map_values(|x: Value| f(text_at(x))))
        } else {
            Value::Missing
        },
        _ => per_text(v, f),
    }
}

/// Whether a value is as those of Splunk: a list has several values, and each has a text.
pub(in crate::spl) open spec fn in_order(v: Value) -> bool {
    v matches Value::List(items) ==> items.len() > 1 && forall|i: int|
        0 <= i < items.len() ==> of_a_list(#[trigger] items[i])
}

/// Whether a draft is read as this function alone.
pub(super) open spec fn reads_as(j: formal::Json, f: means::Function) -> bool {
    forall|deep: nat|
        (#[trigger] form::function_form(form::readers(deep), j)) is Some ==> form::function_form(
            form::readers(deep),
            j,
        ) == Some(f)
}

/// Whether a function of the module has this value for any one text, and one value for each
/// of a list.
spec fn of_texts(f: means::Function, g: spec_fn(Text) -> Value, lists: bool) -> bool {
    &&& !reads_lists(f)
    &&& !(f is Bin) && !(f is Concat)
    &&& forall|e: Env, args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>|
        args.len() == 1 && has_text(args[0]) ==> #[trigger] function(e, f, args, inner) == Ok::<
            Value,
            Stop,
        >(g(text_at(args[0])))
    &&& lists ==> forall|s: Text| !(#[trigger] g(s) is Missing) && !(g(s) is List)
}

/// A call with its options, as the terms it can be read as.
pub(super) proof fn lemma_read(
    j: formal::Json,
    name: Seq<char>,
    args: formal::Json,
    lists: bool,
    f: means::Function,
)
    requires
        j is Object,
        get(j, "call"@) == Some(formal::Json::Str(name)),
        get(j, "args"@) == Some(args),
        get(j, "field"@) is None,
        get(j, "const"@) is None,
        get(j, "lists"@) == if lists {
            Some(formal::Json::Str("each"@))
        } else {
            None
        },
        reads_as(j, f),
    ensures
        forall|x: means::Term| #[trigger]
            says_term(j, x) ==> (x matches means::Term::Call(g, xs, to) && g == f && to == lists
                && terms_say(args, xs)),
{
    assert forall|x: means::Term| #[trigger] says_term(j, x) implies (x matches means::Term::Call(
        g,
        xs,
        to,
    ) && g == f && to == lists && terms_say(args, xs)) by {
        let deep = crate::made::lemma_read_term(j, x);
        reveal(form::term_form);
        reveal(says_term);
    }
}

/// What such a function gives of a value.
#[verifier::spinoff_prover]
proof fn lemma_called_of(
    e: Env,
    f: means::Function,
    g: spec_fn(Text) -> Value,
    lists: bool,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        of_texts(f, g, lists),
        in_order(v),
    ensures
        call(e, f, seq![v], lists, inner) == Ok::<Value, Stop>(per_each(lists, v, g)),
{
    reveal(call);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v)]);
    assert(one(v) == v);
    assert(own[0] == v);
    match v {
        Value::List(items) => {
            if lists {
                let h = |i: int|
                    if one(items[i]) is Missing || one(items[i]) is List {
                        Ok(Value::Missing)
                    } else {
                        function(e, f, own.update(0, one(items[i])), inner)
                    };
                let out = items.map_values(|x: Value| g(text_at(x)));
                assert forall|i: int| 0 <= i < items.len() implies #[trigger] h(i) == Ok::<
                    Value,
                    Stop,
                >(out[i]) by {
                    assert(of_a_list(items[i]));
                    assert(one(items[i]) == items[i]);
                    let args = own.update(0, items[i]);
                    assert(args.len() == 1 && args[0] == items[i]);
                    assert(function(e, f, args, inner) == Ok::<Value, Stop>(g(text_at(args[0]))));
                }
                crate::told::lemma_each(items.len(), h);
                if let Ok(found) = each_fate(items.len(), h) {
                    assert forall|i: int| 0 <= i < found.len() implies found[i] == out[i] by {
                        assert(h(i) == Ok::<Value, Stop>(found[i]));
                    }
                    assert(found =~= out);
                }
                lemma_flat(out);
            }
        },
        Value::Missing => {
            assert(some_missing(own));
        },
        _ => {
            assert(!some_missing(own));
            assert(!some_list(own, 0));
            crate::called::lemma_has_text(v);
        },
    }
}

/// Values one after the other are the values.
proof fn lemma_flat(of: Seq<Value>)
    requires
        forall|i: int| 0 <= i < of.len() ==> !(#[trigger] of[i] is Missing) && !(of[i] is List),
    ensures
        present(of.map_values(|v: Value| listed(v)).flatten()) == of,
    decreases of.len(),
{
    let parts = of.map_values(|v: Value| listed(v));
    if of.len() > 0 {
        lemma_flat(of.drop_last());
        let less = of.drop_last().map_values(|v: Value| listed(v));
        assert(parts.drop_last() =~= less);
        parts.lemma_flatten_and_flatten_alt_are_equivalent();
        less.lemma_flatten_and_flatten_alt_are_equivalent();
        assert(parts.last() == seq![of.last()]);
        let flat = parts.flatten();
        assert(flat == less.flatten() + seq![of.last()]);
        reveal(Seq::filter);
        assert(flat.drop_last() =~= less.flatten());
        assert(flat.last() == of.last());
        assert(present(flat) =~= of);
    } else {
        assert(parts =~= Seq::empty());
        assert(parts.flatten() =~= Seq::empty());
        reveal(Seq::filter);
    }
}

/// So the call is worth it.
#[verifier::spinoff_prover]
proof fn lemma_worth_of(
    r: Term,
    name: Seq<char>,
    arg: Term,
    lists: bool,
    f: means::Function,
    g: spec_fn(Text) -> Value,
)
    requires
        r.formal() is Object,
        get(r.formal(), "call"@) == Some(formal::Json::Str(name)),
        get(r.formal(), "args"@) == Some(each(seq![arg])),
        get(r.formal(), "field"@) is None,
        get(r.formal(), "const"@) is None,
        get(r.formal(), "lists"@) == if lists {
            Some(formal::Json::Str("each"@))
        } else {
            None
        },
        reads_as(r.formal(), f),
        of_texts(f, g, lists),
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, arg, at, v) && in_order(v) ==> worth(w, r, at, per_each(lists, v, g)),
{
    lemma_read(r.formal(), name, each(seq![arg]), lists, f);
    assert forall|w: World, at: Scope, v: Value| #[trigger]
        worth(w, arg, at, v) && in_order(v) implies worth(w, r, at, per_each(lists, v, g)) by {
        let u = per_each(lists, v, g);
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
            w,
            x,
            at,
            u,
        ) by {
            lemma_arguments_give(w, seq![arg], x->Call_1, at, seq![v]);
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                call(w.env, f, seq![v], lists, inner) == Ok::<Value, Stop>(u) by {
                lemma_called_of(w.env, f, g, lists, v, inner);
            }
            lemma_call_gives(w, f, x->Call_1, lists, at, seq![v], u);
        }
    }
}

/// The letters of a text in one case, each by its simple mapping.
pub(super) open spec fn in_case_of(upper: bool) -> spec_fn(Text) -> Value {
    |s: Text|
        Value::Str(
            if upper {
                unicode_upper(s, false)
            } else {
                unicode_lower(s, false)
            },
        )
}

/// `upper` and `lower` of each value are read as that.
#[verifier::spinoff_prover]
proof fn lemma_case(j: formal::Json, upper: bool)
    requires
        get(j, "call"@) == Some(
            formal::Json::Str(
                if upper {
                    "upper"@
                } else {
                    "lower"@
                },
            ),
        ),
        get(j, "case"@) == Some(Case::Simple.formal()),
    ensures
        ({
            let case = means::Choice::Set(Cased::Simple);
            let f = if upper {
                means::Function::Upper { case }
            } else {
                means::Function::Lower { case }
            };
            reads_as(j, f) && of_texts(f, in_case_of(upper), true)
        }),
{
    letters!["upper" "lower" "simple"];
    Case::Simple.lemma_reads();
    reveal(form::function_form);
    reveal(form::lower_form);
    reveal(form::upper_form);
    reveal(function);
}

/// `length` in characters.
#[verifier::spinoff_prover]
proof fn lemma_length(j: formal::Json)
    requires
        get(j, "call"@) == Some(formal::Json::Str("length"@)),
        get(j, "unit"@) == Some(TextUnit::Char.formal()),
    ensures
        ({
            let f = means::Function::Length { unit: means::Choice::Set(Unit::Char) };
            reads_as(j, f) && of_texts(f, |s: Text| int_value(length(s, Unit::Char) as int), false)
        }),
{
    letters!["upper" "lower" "length" "char"];
    TextUnit::Char.lemma_reads();
    reveal(form::function_form);
    reveal(form::length_form);
    reveal(function);
}

/// The name of a digest.
pub(super) open spec fn is_digest(name: Seq<char>, of: Algorithm) -> bool {
    match of {
        Algorithm::Md5 => name == "md5"@,
        Algorithm::Sha1 => name == "sha1"@,
        Algorithm::Sha256 => name == "sha256"@,
        Algorithm::Sha512 => name == "sha512"@,
    }
}

/// It is read as its algorithm.
#[verifier::spinoff_prover]
proof fn lemma_algorithm(name: Seq<char>, of: Algorithm)
    requires
        is_digest(name, of),
    ensures
        form::word_of::<Algorithm>(formal::Json::Str(name)) == Some(of),
{
    letters!["md5" "sha1" "sha256" "sha512"];
    assert("sha256"@[3] != "sha512"@[3]);
    let j = formal::Json::Str(name);
    reveal_with_fuel(opentide_semantics::json::value_of, 2);
    assert(of.word() == opentide_semantics::json::value_of(j));
    lemma_word(of, j);
}

/// `hash` by it.
#[verifier::spinoff_prover]
proof fn lemma_hash(j: formal::Json, name: Seq<char>, of: Algorithm)
    requires
        get(j, "call"@) == Some(formal::Json::Str("hash"@)),
        get(j, "algorithm"@) == Some(formal::Json::Str(name)),
        is_digest(name, of),
    ensures
        reads_as(j, means::Function::Hash { algorithm: of }),
        of_texts(means::Function::Hash { algorithm: of }, |s: Text| Value::Str(hash(of, s)), false),
{
    names!();
    lemma_algorithm(name, of);
    reveal(form::function_form);
    reveal(form::hash_form);
    reveal(function);
}

/// A text without the characters of `chars` at its start, its end or both; opaque, for it
/// unfolds text by text.
#[verifier::opaque]
pub(in crate::spl) open spec fn cut_at(start: bool, end: bool, chars: Text) -> spec_fn(
    Text,
) -> Value {
    |s: Text| Value::Str(cut_ends(start, end, chars, s))
}

/// The end that is trimmed.
spec fn side_of(start: bool, end: bool) -> TextSide {
    if start && end {
        TextSide::Both
    } else if start {
        TextSide::Start
    } else {
        TextSide::End
    }
}

/// Its word.
spec fn side_word(side: TextSide) -> Text {
    match side {
        TextSide::Both => "both"@,
        TextSide::Start => "start"@,
        TextSide::End => "end"@,
    }
}

/// It is read as that.
proof fn lemma_side_word(side: TextSide)
    ensures
        form::word_of::<TextSide>(formal::Json::Str(side_word(side))) == Some(side),
{
    letters!["both" "start" "end"];
    let j = formal::Json::Str(side_word(side));
    assert forall|u: TextSide| #[trigger] u.word() == side.word() implies u == side by {
        assert("both"@.len() == 4 && "start"@.len() == 5 && "end"@.len() == 3);
    }
    lemma_word(side, j);
}

/// Two sets of the same characters trim the same.
pub(super) proof fn lemma_start_alike(s: Text, a: spec_fn(char) -> bool, b: spec_fn(char) -> bool)
    requires
        forall|c: char| #[trigger] a(c) == b(c),
    ensures
        trimmed_start(s, a) == trimmed_start(s, b),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(a(s[0]) == b(s[0]));
        lemma_start_alike(s.skip(1), a, b);
    }
}

/// The same at the end.
pub(super) proof fn lemma_end_alike(s: Text, a: spec_fn(char) -> bool, b: spec_fn(char) -> bool)
    requires
        forall|c: char| #[trigger] a(c) == b(c),
    ensures
        trimmed_end(s, a) == trimmed_end(s, b),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(a(s.last()) == b(s.last()));
        lemma_end_alike(s.drop_last(), a, b);
    }
}

/// `trim` with its side and characters, as the module says it.
spec fn trim_call(start: bool, end: bool, chars: Text) -> means::Function {
    means::Function::Trim { chars: Some(chars), side: means::Choice::Set(side_of(start, end)) }
}

/// It is read as that.
#[verifier::spinoff_prover]
proof fn lemma_trim(j: formal::Json, start: bool, end: bool, chars: Text)
    requires
        get(j, "call"@) == Some(formal::Json::Str("trim"@)),
        get(j, "chars"@) == Some(formal::Json::Str(chars)),
        get(j, "side"@) == Some(formal::Json::Str(side_word(side_of(start, end)))),
    ensures
        reads_as(j, trim_call(start, end, chars)),
{
    hide(side_word);
    hide(side_of);
    letters!["lower" "upper" "length" "substring" "concat" "trim"];
    lemma_side_word(side_of(start, end));
    reveal(form::function_form);
    reveal(form::trim_form);
}

/// The characters that `trim` takes, as the module says it.
spec fn named(chars: Option<Text>) -> spec_fn(char) -> bool {
    |c: char|
        match chars {
            Some(chars) => chars.contains(c),
            None => opentide_semantics::unicode::unicode_space(c),
        }
}

/// What it gives.
#[verifier::spinoff_prover]
proof fn lemma_trim_function(
    e: Env,
    side: TextSide,
    chars: Option<Text>,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        args.len() == 1,
    ensures
        function(e, means::Function::Trim { chars, side: means::Choice::Set(side) }, args, inner)
            == Ok::<Value, Stop>(
            Value::Str(
                match side {
                    TextSide::Both => trimmed_end(
                        trimmed_start(text_at(args[0]), named(chars)),
                        named(chars),
                    ),
                    TextSide::Start => trimmed_start(text_at(args[0]), named(chars)),
                    TextSide::End => trimmed_end(text_at(args[0]), named(chars)),
                },
            ),
        ),
{
    reveal(function);
}

/// So it cuts the ends.
#[verifier::spinoff_prover]
proof fn lemma_trims(start: bool, end: bool, chars: Text)
    requires
        start || end,
    ensures
        of_texts(trim_call(start, end, chars), cut_at(start, end, chars), true),
{
    reveal(cut_at);
    let g = cut_at(start, end, chars);
    assert forall|e: Env, args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>|
        args.len() == 1 && has_text(args[0]) implies #[trigger] function(
        e,
        trim_call(start, end, chars),
        args,
        inner,
    ) == Ok::<Value, Stop>(g(text_at(args[0]))) by {
        lemma_trim_function(e, side_of(start, end), Some(chars), args, inner);
        let own = |c: char| chars.contains(c);
        let of = named(Some(chars));
        let s = text_at(args[0]);
        lemma_start_alike(s, of, own);
        lemma_end_alike(s, of, own);
        lemma_end_alike(trimmed_start(s, of), of, own);
    }
}

/// `cast` to a text.
#[verifier::spinoff_prover]
proof fn lemma_text(j: formal::Json)
    requires
        get(j, "call"@) == Some(formal::Json::Str("cast"@)),
        get(j, "to"@) == Some(Kind::Str.formal()),
        get(j, "on_fail"@) is None,
        get(j, "unit"@) is None,
        get(j, "fraction"@) is None,
    ensures
        reads_as(j, as_text_call()),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast"];
    Kind::Str.lemma_reads();
    reveal(form::function_form);
    reveal(form::cast_form);
}

/// `cast` to a text, as the module says it.
spec fn as_text_call() -> means::Function {
    means::Function::Cast {
        to: Kind::Str,
        on_fail: means::Choice::Set(OnFail::Missing),
        unit: None,
        fraction: means::Choice::Set(Fraction::Cut),
    }
}

/// It gives the text of a value that has one.
#[verifier::spinoff_prover]
proof fn lemma_text_given(e: Env, args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        args.len() == 1,
        has_text(args[0]),
    ensures
        function(e, as_text_call(), args, inner) == Ok::<Value, Stop>(Value::Str(text_at(args[0]))),
{
    reveal(function);
}

/// The text between two places, counted in characters.
pub(super) proof fn lemma_between(s: Text, a: int, b: int)
    requires
        0 <= a <= s.len(),
        a <= b,
    ensures
        between(s, Unit::Char, a, b) == s.subrange(
            a,
            if b < s.len() {
                b
            } else {
                s.len() as int
            },
        ),
    decreases s.len(),
{
    lemma_chars(s);
    if s.len() > 0 {
        let t = s.drop_last();
        lemma_chars(t);
        let n = s.len() as int;
        if a < n {
            lemma_between(t, a, b);
            if b >= n {
                assert(t.subrange(a, n - 1).push(s.last()) =~= s.subrange(a, n));
            } else {
                assert(t.subrange(a, b) =~= s.subrange(a, b));
            }
        } else {
            lemma_between_after(t, a, b);
            assert(s.subrange(n, n) =~= Seq::<char>::empty());
        }
    } else {
        assert(s =~= s.subrange(0, 0));
    }
}

/// Nothing lies after a text.
proof fn lemma_between_after(s: Text, a: int, b: int)
    requires
        a >= s.len(),
    ensures
        between(s, Unit::Char, a, b) == Seq::<char>::empty(),
    decreases s.len(),
{
    lemma_chars(s);
    if s.len() > 0 {
        lemma_chars(s.drop_last());
        lemma_between_after(s.drop_last(), a, b);
    } else {
        assert(s =~= Seq::<char>::empty());
    }
}

/// The characters of a text are counted one by one.
pub(super) proof fn lemma_chars(s: Text)
    ensures
        length(s, Unit::Char) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_chars(s.drop_last());
    }
}

/// What `substring` gives of a value from a place, for so many characters or to its end.
pub(super) open spec fn piece_of(v: Value, from: int, many: Option<i64>) -> Value {
    per_text(
        v,
        |s: Text|
            Value::Str(
                between(
                    s,
                    Unit::Char,
                    from,
                    match many {
                        Some(n) => from + n,
                        None => length(s, Unit::Char) as int,
                    },
                ),
            ),
    )
}

/// The arguments of `substring`.
spec fn pieces(v: Value, from: int, many: Option<i64>) -> Seq<Value> {
    match many {
        Some(n) => seq![v, Value::Int(from), Value::Int(n as int)],
        None => seq![v, Value::Int(from)],
    }
}

/// A whole number is one.
proof fn lemma_whole(n: int)
    requires
        fits(n),
    ensures
        whole_of(Value::Int(n)) == Some(n),
{
    reveal_with_fuel(one, 2);
}

/// What the function gives of one value.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_piece_function(
    e: Env,
    v: Value,
    from: int,
    many: Option<i64>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        fits(from),
        has_text(v),
    ensures
        function(e, substring_call(), pieces(v, from, many), inner) == Ok::<Value, Stop>(
            piece_of(v, from, many),
        ),
{
    hide(one);
    hide(whole_of);
    hide(between);
    hide(length);
    assert(as_text(v) is Some) by {
        reveal(one);
        crate::called::lemma_has_text(v);
    }
    lemma_whole(from);
    if let Some(n) = many {
        lemma_whole(n as int);
        assert(pieces(v, from, many).len() == 3);
    } else {
        assert(pieces(v, from, many).len() == 2);
    }
    reveal(function);
}

/// `substring` in characters.
spec fn substring_call() -> means::Function {
    means::Function::Substring { unit: means::Choice::Set(Unit::Char) }
}

/// What the call gives.
#[verifier::spinoff_prover]
proof fn lemma_piece_out(e: Env, v: Value, from: int, many: Option<i64>)
    requires
        fits(from),
        in_order(v),
    ensures
        comes_out(e, substring_call(), pieces(v, from, many), piece_of(v, from, many)),
{
    hide(between);
    hide(length);
    let given = pieces(v, from, many);
    let own = given.map_values(|v: Value| one(v));
    assert(one(v) == v);
    assert(own =~= given);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, substring_call(), given, false, inner) == Ok::<Value, Stop>(
            piece_of(v, from, many),
        ) by {
        reveal(call);
        assert(own[0] == v);
        assert(forall|i: int| 0 < i < own.len() ==> #[trigger] own[i] is Int);
        if !(v is Missing) && !(v is List) {
            assert(!some_missing(own) && !some_list(own, 0));
            crate::called::lemma_has_text(v);
            lemma_piece_function(e, v, from, many, inner);
        }
    }
}

/// It gives nothing of nothing, nor of a list.
#[verifier::spinoff_prover]
proof fn lemma_no_piece(e: Env, v: Value, from: Value, many: Option<i64>)
    requires
        in_order(v),
        !has_text(v),
        from is Int || from is Missing,
    ensures
        comes_out(
            e,
            substring_call(),
            match many {
                Some(n) => seq![v, from, Value::Int(n as int)],
                None => seq![v, from],
            },
            Value::Missing,
        ),
{
    let given = match many {
        Some(n) => seq![v, from, Value::Int(n as int)],
        None => seq![v, from],
    };
    let own = given.map_values(|v: Value| one(v));
    assert(one(v) == v);
    assert(own =~= given);
    assert(own[0] == v);
    reveal(call);
}

/// `substring` with its unit.
#[verifier::spinoff_prover]
proof fn lemma_piece_made(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("substring"@, each(args)),
        put_in(first.formal(), "unit"@, TextUnit::Char.formal(), r.formal()),
    ensures
        made_call(r, substring_call(), args),
        plainly(r.formal()),
{
    letters!["unit" "field" "const" "call" "args" "lists" "row" "lower" "upper" "length" "substring"];
    lemma_calls("substring"@, each(args));
    lemma_option(
        first.formal(),
        "substring"@,
        each(args),
        "unit"@,
        TextUnit::Char.formal(),
        r.formal(),
    );
    TextUnit::Char.lemma_reads();
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == substring_call() && terms_say(
        each(args),
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "substring"@, each(args), x);
        reveal(form::function_form);
        reveal(form::substring_form);
    }
}

} // verus!

/// A text with its letters in one case; of each value of a list.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && in_order(v)
            ==> worth(w, r, at, per_each(true, v, in_case_of(upper))),
)]
pub(super) fn in_letters(of: Term, upper: bool) -> Term {
    let args = vec![of];
    proof! { assert(args@ =~= seq![of]); }
    let first = Term::call(if upper { "upper" } else { "lower" }, args);
    proof_decl! { let ghost called = first; }
    let cased = first.with("case", Case::Simple);
    proof_decl! { let ghost before = cased; }
    let r = cased.with("lists", "each");
    proof! {
        letters!["call" "args" "lists" "field" "const" "case" "row" "each"];
        let name = if upper { "upper"@ } else { "lower"@ };
        lemma_calls(name, each(seq![of]));
        lemma_case(r.formal(), upper);
        let case = means::Choice::Set(Cased::Simple);
        let f = if upper { means::Function::Upper { case } } else { means::Function::Lower { case } };
        lemma_worth_of(r, name, of, true, f, in_case_of(upper));
    }
    r
}

/// How many characters a text has.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && in_order(v)
            ==> worth(w, r, at, per_each(false, v, |s: Text| int_value(length(s, Unit::Char) as int))),
)]
pub(super) fn length_of(of: Term) -> Term {
    let args = vec![of];
    proof! { assert(args@ =~= seq![of]); }
    let first = Term::call("length", args);
    proof_decl! { let ghost called = first; }
    let r = first.with("unit", TextUnit::Char);
    proof! {
        letters!["call" "args" "lists" "field" "const" "unit" "row"];
        lemma_calls("length"@, each(seq![of]));
        lemma_length(r.formal());
        let f = means::Function::Length { unit: means::Choice::Set(Unit::Char) };
        lemma_worth_of(r, "length"@, of, false, f, |s: Text| int_value(length(s, Unit::Char) as int));
    }
    r
}

/// The digest of a text.
#[verus_spec(r =>
    requires
        name@ == "md5"@ || name@ == "sha1"@ || name@ == "sha256"@ || name@ == "sha512"@,
    ensures
        plainly(r.formal()),
        forall|algorithm: Algorithm, w: World, at: Scope, v: Value| #![trigger is_digest(name@, algorithm), worth(w, of, at, v)]
            is_digest(name@, algorithm) && worth(w, of, at, v) && in_order(v)
            ==> worth(w, r, at, per_each(false, v, |s: Text| Value::Str(hash(algorithm, s)))),
)]
pub(super) fn digest_of(of: Term, name: &str) -> Term {
    let args = vec![of];
    proof! { assert(args@ =~= seq![of]); }
    let first = Term::call("hash", args);
    proof_decl! { let ghost called = first; }
    let r = first.with("algorithm", name);
    proof! {
        letters!["call" "args" "lists" "field" "const" "algorithm" "row"];
        lemma_calls("hash"@, each(seq![of]));
        assert forall|algorithm: Algorithm, w: World, at: Scope, v: Value| #![trigger is_digest(name@, algorithm), worth(w, of, at, v)]
            is_digest(name@, algorithm) && worth(w, of, at, v) && in_order(v)
            implies worth(w, r, at, per_each(false, v, |s: Text| Value::Str(hash(algorithm, s)))) by {
            lemma_hash(r.formal(), name@, algorithm);
            lemma_worth_of(r, "hash"@, of, false, means::Function::Hash { algorithm }, |s: Text| Value::Str(hash(algorithm, s)));
        }
    }
    r
}

/// A text without some characters at its ends; of each value of a list.
#[verus_spec(r =>
    requires
        start || end,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && in_order(v)
            ==> worth(w, r, at, per_each(true, v, cut_at(start, end, chars@))),
)]
pub(in crate::spl) fn without(of: Term, chars: &str, start: bool, end: bool) -> Term {
    if chars.is_empty() {
        // A module names no empty set of characters: nothing is cut.
        let r = as_texts(of);
        proof! {
            assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && in_order(v)
                implies worth(w, r, at, per_each(true, v, cut_at(start, end, chars@))) by {
                reveal(cut_at);
                if let Value::List(items) = v {
                    assert(items.map_values(|x: Value| cut_at(start, end, chars@)(text_at(x)))
                        =~= items.map_values(|x: Value| (|s: Text| Value::Str(s))(text_at(x))));
                }
            }
        }
        return r;
    }
    let args = vec![of];
    proof! { assert(args@ =~= seq![of]); }
    let first = Term::call("trim", args);
    proof_decl! { let ghost called = first; }
    let named = first.with("chars", chars);
    proof_decl! { let ghost before = named; }
    let sided = named.with(
        "side",
        if start && end {
            "both"
        } else if start {
            "start"
        } else {
            "end"
        },
    );
    proof_decl! { let ghost third = sided; }
    let r = sided.with("lists", "each");
    proof! {
        letters!["call" "args" "lists" "field" "const" "chars" "side" "row" "each"];
        lemma_calls("trim"@, each(seq![of]));
        lemma_trim(r.formal(), start, end, chars@);
        lemma_trims(start, end, chars@);
        lemma_worth_of(r, "trim"@, of, true, trim_call(start, end, chars@), cut_at(start, end, chars@));
    }
    r
}

/// The text of a value; of each value of a list.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && in_order(v)
            ==> worth(w, r, at, per_each(true, v, |s: Text| Value::Str(s))),
)]
pub(in crate::spl) fn as_texts(of: Term) -> Term {
    let args = vec![of];
    proof! { assert(args@ =~= seq![of]); }
    let first = Term::call("cast", args);
    proof_decl! { let ghost called = first; }
    let typed = first.with("to", crate::words::Kind::Str);
    proof_decl! { let ghost before = typed; }
    let r = typed.with("lists", "each");
    proof! {
        letters!["call" "args" "lists" "field" "const" "to" "on_fail" "unit" "fraction" "row" "each"];
        lemma_calls("cast"@, each(seq![of]));
        lemma_text(r.formal());
        assert forall|e: Env, args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>|
            args.len() == 1 && has_text(args[0]) implies #[trigger] function(e, as_text_call(), args, inner)
            == Ok::<Value, Stop>((|s: Text| Value::Str(s))(text_at(args[0]))) by {
            lemma_text_given(e, args, inner);
        }
        lemma_worth_of(r, "cast"@, of, true, as_text_call(), |s: Text| Value::Str(s));
    }
    r
}

/// Some characters of a text from a place, or all from there.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value, p: int| #![trigger worth(w, of, at, v), worth(w, from, at, Value::Int(p))]
            worth(w, of, at, v) && in_order(v) && worth(w, from, at, Value::Int(p)) && fits(p)
                ==> worth(w, r, at, piece_of(v, p, many)),
        forall|w: World, at: Scope, v: Value, q: Value| #![trigger worth(w, of, at, v), worth(w, from, at, q)]
            worth(w, of, at, v) && in_order(v) && !has_text(v) && worth(w, from, at, q) && (q is Int || q is Missing)
                ==> worth(w, r, at, Value::Missing),
)]
pub(super) fn piece(of: Term, from: Term, many: Option<i64>) -> Term {
    let args = match many {
        Some(many) => vec![of, from, whole(many)],
        None => vec![of, from],
    };
    proof_decl! { let ghost given = args@; }
    let first = Term::call("substring", args);
    proof_decl! { let ghost before = first; }
    let r = first.with("unit", TextUnit::Char);
    proof! {
        lemma_piece_made(before, r, given);
        assert forall|w: World, at: Scope, v: Value, p: int| #![trigger worth(w, of, at, v), worth(w, from, at, Value::Int(p))]
            worth(w, of, at, v) && in_order(v) && worth(w, from, at, Value::Int(p)) && fits(p)
            implies worth(w, r, at, piece_of(v, p, many)) by {
            lemma_piece_out(w.env, v, p, many);
            lemma_call_worth(w, r, substring_call(), given, at, pieces(v, p, many), piece_of(v, p, many));
        }
        assert forall|w: World, at: Scope, v: Value, q: Value| #![trigger worth(w, of, at, v), worth(w, from, at, q)]
            worth(w, of, at, v) && in_order(v) && !has_text(v) && worth(w, from, at, q) && (q is Int || q is Missing)
            implies worth(w, r, at, Value::Missing) by {
            lemma_no_piece(w.env, v, q, many);
            let values = match many {
                Some(n) => seq![v, q, Value::Int(n as int)],
                None => seq![v, q],
            };
            lemma_call_worth(w, r, substring_call(), given, at, values, Value::Missing);
        }
    }
    r
}
