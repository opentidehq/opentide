//! The functions that count and cut the characters of a text: `text:length()`,
//! `text:substring()` and `text:trim()`.
//!
//! LogScale counts extended grapheme clusters, and a module code points. The two agree on a
//! text of ASCII characters without a `\r\n` ([`by_character`]), so a module asks first
//! whether the text is one, and leaves any other to the vendor.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    between, call, function, group_text, length, some_list, some_missing, trimmed_end,
    trimmed_start, unit_len,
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
use opentide_semantics::number::{fraction, int_value, whole};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{contains, fits, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_space;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, keys, numbers, one, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{TextSide, TextUnit as Unit};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{
    comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::Reads;
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, put_in, says_term, terms_say};
use crate::placed::{both, not, present, term};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, there, true_when, worth};
use crate::words::{Case, TextUnit};

use super::super::Lowerer;
#[cfg(verus_keep_ghost)]
use super::super::compared::{meant, text_is};
#[cfg(verus_keep_ghost)]
use super::super::meaning::texts::{
    by_character, cluster_length, one_to_a_cluster, substring_of, trimmed,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{counted, ordered};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
use super::super::texts::chosen_if;
#[cfg(verus_keep_ghost)]
use super::made::{lemma_length_worth, lemma_one_string};
use opentide_cql::reading::Sign;

/// The names of all functions.
#[cfg(verus_keep_ghost)]
#[allow(unused_macros, reason = "the erased proofs are its only users")]
macro_rules! names {
    () => {
        letters![
            "lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join"
            "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil"
            "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part"
            "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size"
            "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and"
            "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of"
        ]
    };
}

verus! {

// ---- Counting
/// A text has as many bytes as characters where each is an ASCII one, and more where not.
proof fn lemma_bytes(s: Text)
    ensures
        length(s, Unit::Char) == s.len(),
        length(s, Unit::Byte) >= s.len(),
        length(s, Unit::Byte) == s.len() <==> forall|i: int|
            0 <= i < s.len() ==> (#[trigger] s[i] as u32) < 0x80,
    decreases s.len(),
{
    if s.len() > 0 {
        let rest = s.drop_last();
        lemma_bytes(rest);
        assert(s.last() == s[s.len() - 1]);
        if length(s, Unit::Byte) == s.len() {
            assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i] as u32) < 0x80 by {
                if i < rest.len() {
                    assert(rest[i] == s[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i] as u32) < 0x80 {
            assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i] as u32)
                < 0x80 by {
                assert(rest[i] == s[i]);
            }
        }
    }
}

/// What lies between two characters.
pub(in crate::cql) proof fn lemma_between(s: Text, start: int, stop: int)
    requires
        0 <= start <= stop,
    ensures
        between(s, Unit::Char, start, stop) == if start <= s.len() {
            s.subrange(
                start,
                if stop <= s.len() {
                    stop
                } else {
                    s.len() as int
                },
            )
        } else {
            Seq::empty()
        },
    decreases s.len(),
{
    lemma_bytes(s);
    if s.len() > 0 {
        let rest = s.drop_last();
        lemma_bytes(rest);
        lemma_between(rest, start, stop);
        let n = s.len() as int;
        if start < n {
            if n <= stop {
                assert(rest.subrange(start, n - 1).push(s.last()) =~= s.subrange(start, n));
            } else {
                assert(rest.subrange(start, stop) =~= s.subrange(start, stop));
            }
        } else if start == n {
            assert(s.subrange(n, n) =~= Seq::empty());
        }
    } else if start == 0 {
        assert(s.subrange(0, 0) =~= s);
    } else {
        assert(s =~= Seq::empty());
    }
}

/// Where a text has the two characters of a line break, it has one after the other.
proof fn lemma_break(s: Text)
    ensures
        contains(s, seq!['\r', '\n']) <==> exists|i: int|
            0 <= i && i + 1 < s.len() && #[trigger] s[i] == '\r' && s[i + 1] == '\n',
{
    let x = seq!['\r', '\n'];
    if contains(s, x) {
        let at = choose|at: int| 0 <= at <= s.len() && starts(#[trigger] s.skip(at), x);
        let part = s.skip(at).take(2);
        assert(part[0] == x[0] && part[1] == x[1]);
        assert(s[at] == '\r' && s[at + 1] == '\n');
    }
    if exists|i: int| 0 <= i && i + 1 < s.len() && #[trigger] s[i] == '\r' && s[i + 1] == '\n' {
        let i = choose|i: int|
            0 <= i && i + 1 < s.len() && #[trigger] s[i] == '\r' && s[i + 1] == '\n';
        assert(s.skip(i).take(2) =~= x);
        assert(starts(s.skip(i), x));
    }
}

/// A power of two is above nothing.
proof fn lemma_two_to(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to((n - 1) as nat);
    }
}

/// Two whole numbers are in order as numbers.
proof fn lemma_in_order(sign: Sign, a: int, b: int)
    requires
        sign is Le || sign is Ge,
    ensures
        ordered(sign, Value::Int(a), Value::Int(b)) == Value::Bool(
            if sign is Le {
                a <= b
            } else {
                a >= b
            },
        ),
{
    reveal(counted);
    let unit = two_to(1074) as int;
    lemma_two_to(1074);
    assert(a < b ==> a * unit < b * unit) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(a > b ==> a * unit > b * unit) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(keys(key(Value::Int(a)), key(Value::Int(b))) == numbers(a, b));
}

/// The length of a value's text in a unit, nothing for a missing one.
spec fn long(v: Value, unit: Unit) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        int_value(length(as_text(v)->0, unit) as int)
    }
}

/// The two tests tell the texts that are counted by character.
proof fn lemma_counted_alike(v: Value)
    requires
        one_string(v),
    ensures
        as_text(v) is Some <==> !(v is Missing),
        (ordered(Sign::Le, long(v, Unit::Byte), long(v, Unit::Char)) == Value::Bool(true)
            && !text_is(v, means::Op::Contains, seq!['\r', '\n'])) == (as_text(v) matches Some(s)
            && by_character(s)),
{
    reveal(counted);
    if let Some(s) = as_text(v) {
        lemma_bytes(s);
        lemma_break(s);
        let (n, b) = (s.len() as int, length(s, Unit::Byte) as int);
        if fits(n) && fits(b) {
            lemma_in_order(Sign::Le, b, n);
        }
        if by_character(s) {
            assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i] as u32) < 0x80 by {}
        }
        if b == n && !contains(s, seq!['\r', '\n']) {
            assert(one_to_a_cluster(s));
        }
    }
}

// ---- What the calls give
/// What the function `substring` gives for a string that is there and two whole numbers.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_substring_there(
    e: Env,
    v: Value,
    start: int,
    count: int,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        one_string(v),
        !(v is Missing),
        fits(start),
        fits(count),
    ensures
        call(
            e,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            seq![v, Value::Int(start), Value::Int(count)],
            false,
            inner,
        ) == Ok::<Value, Stop>(cut(v, start, count)),
{
    let args = seq![v, Value::Int(start), Value::Int(count)];
    reveal(call);
    let own = args.map_values(|v: Value| one(v));
    assert(own =~= args);
    assert(!some_missing(own));
    assert(!some_list(own, 0));
    reveal(function);
    assert(taken(e, means::Choice::Set(Unit::Char)) == Unit::Char);
    assert(group_text(as_text(args[0])) == as_text(v)->0);
    assert(whole(args[1]) == Some(start)) by {
        assert(fraction(Value::Int(start)) == (start, 1int));
    }
    assert(whole(args[2]) == Some(count)) by {
        assert(fraction(Value::Int(count)) == (count, 1int));
    }
}

/// `substring` of a string between two whole numbers.
pub(in crate::cql) proof fn lemma_substring_out(e: Env, v: Value, start: int, count: int)
    requires
        one_string(v),
        fits(start),
        fits(count),
    ensures
        comes_out(
            e,
            means::Function::Substring { unit: means::Choice::Set(Unit::Char) },
            seq![v, Value::Int(start), Value::Int(count)],
            cut(v, start, count),
        ),
{
    let f = means::Function::Substring { unit: means::Choice::Set(Unit::Char) };
    let args = seq![v, Value::Int(start), Value::Int(count)];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, args, false, inner) == Ok::<Value, Stop>(cut(v, start, count)) by {
        if v is Missing {
            reveal(call);
            let own = args.map_values(|v: Value| one(v));
            assert(own =~= args);
            assert(own[0] is Missing);
            assert(some_missing(own));
        } else {
            lemma_substring_there(e, v, start, count, inner);
        }
    }
}

/// The part of a value's text from one character on, so many of them.
pub(in crate::cql) open spec fn cut(v: Value, start: int, count: int) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        Value::Str(between(as_text(v)->0, Unit::Char, start, start + count))
    }
}

/// A `substring` call with its unit is that function of its arguments.
pub(in crate::cql) proof fn lemma_substring_node(first: formal::Json, r: Term, args: Seq<Term>)
    requires
        first == call_json("substring"@, each(args)),
        put_in(first, "unit"@, TextUnit::Char.formal(), r.formal()),
    ensures
        made_call(r, means::Function::Substring { unit: means::Choice::Set(Unit::Char) }, args),
{
    letters!["unit" "call" "args" "lists" "field" "const" "row" "substring"];
    TextUnit::Char.lemma_reads();
    lemma_calls("substring"@, each(args));
    lemma_option(first, "substring"@, each(args), "unit"@, TextUnit::Char.formal(), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Substring {
        unit: means::Choice::Set(Unit::Char),
    }) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "substring"@, each(args), x);
        names!();
        reveal(form::function_form);
        reveal(form::substring_form);
    }
}

/// The text without the white space at a side.
pub(in crate::cql) open spec fn bare(v: Value, side: TextSide) -> Value {
    let space = |c: char| unicode_space(c);
    match as_text(v) {
        None => Value::Missing,
        Some(s) => Value::Str(
            match side {
                TextSide::Both => trimmed_end(trimmed_start(s, space), space),
                TextSide::Start => trimmed_start(s, space),
                TextSide::End => trimmed_end(s, space),
            },
        ),
    }
}

/// `trim` of a string.
pub(in crate::cql) proof fn lemma_trim_out(e: Env, side: TextSide, v: Value)
    requires
        one_string(v),
    ensures
        comes_out(
            e,
            means::Function::Trim { chars: None, side: means::Choice::Set(side) },
            seq![v],
            bare(v, side),
        ),
{
    let f = means::Function::Trim { chars: None, side: means::Choice::Set(side) };
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, seq![v], false, inner) == Ok::<Value, Stop>(bare(v, side)) by {
        lemma_one_string(e, f, v, inner);
        if !(v is Missing) {
            reveal(function);
            assert(taken(e, means::Choice::Set(side)) == side);
            assert(group_text(as_text(seq![v][0])) == as_text(v)->0);
            let chars: Option<Text> = None;
            let of = |c: char|
                match chars {
                    Some(chars) => chars.contains(c),
                    None => unicode_space(c),
                };
            let space = |c: char| unicode_space(c);
            let s = as_text(v)->0;
            lemma_same_start(s, of, space);
            lemma_same_end(s, of, space);
            lemma_same_end(trimmed_start(s, space), of, space);
        }
    }
}

/// Two tests that agree take off the same characters.
pub(in crate::cql) proof fn lemma_same_start(
    s: Text,
    f: spec_fn(char) -> bool,
    g: spec_fn(char) -> bool,
)
    requires
        forall|c: char| #[trigger] f(c) == g(c),
    ensures
        trimmed_start(s, f) == trimmed_start(s, g),
    decreases s.len(),
{
    if s.len() > 0 && f(s[0]) {
        lemma_same_start(s.skip(1), f, g);
    }
}

/// And at the end.
pub(in crate::cql) proof fn lemma_same_end(
    s: Text,
    f: spec_fn(char) -> bool,
    g: spec_fn(char) -> bool,
)
    requires
        forall|c: char| #[trigger] f(c) == g(c),
    ensures
        trimmed_end(s, f) == trimmed_end(s, g),
    decreases s.len(),
{
    if s.len() > 0 && f(s.last()) {
        lemma_same_end(s.drop_last(), f, g);
    }
}

/// A `trim` call with its side is that function of its arguments.
pub(in crate::cql) proof fn lemma_trim_node(
    first: formal::Json,
    r: Term,
    args: Seq<Term>,
    side: TextSide,
    word: Text,
)
    requires
        first == call_json("trim"@, each(args)),
        put_in(first, "side"@, formal::Json::Str(word), r.formal()),
        side_word(side) == word,
    ensures
        made_call(r, means::Function::Trim { chars: None, side: means::Choice::Set(side) }, args),
{
    letters!["side" "chars" "call" "args" "lists" "field" "const" "row" "trim" "both" "start" "end"];
    lemma_calls("trim"@, each(args));
    lemma_option(first, "trim"@, each(args), "side"@, formal::Json::Str(word), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Trim {
        chars: None,
        side: means::Choice::Set(side),
    }) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "trim"@, each(args), x);
        names!();
        reveal(form::function_form);
        reveal(form::trim_form);
        lemma_word(side, formal::Json::Str(word));
    }
}

/// The word of a side.
pub(in crate::cql) open spec fn side_word(side: TextSide) -> Text {
    match side {
        TextSide::Both => "both"@,
        TextSide::Start => "start"@,
        TextSide::End => "end"@,
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// The length of a value's text.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) ==> worth(w, r, s, long(v, unit)),
    )]
    fn length_of(&self, read: &Term, unit: TextUnit, at: ByteSpan) -> Term {
        let copy = read.again();
        proof_decl! { let ghost same = copy; }
        let args = vec![copy];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("length", args);
        proof_decl! { let ghost before = first.formal(); }
        let made = first.with("unit", unit);
        proof_decl! { let ghost counted = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert(given =~= seq![same]);
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) implies worth(w, r, s, long(v, unit)) by {
                assert(worth(w, same, s, v));
                lemma_length_worth(before, counted, same, unit, w, s, v);
            }
        }
        r
    }

    /// Whether a value has a text whose clusters may not be its characters.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) ==> true_when(w, r, s,
                    as_text(v) matches Some(t) && !by_character(t)),
    )]
    fn in_clusters(&self, read: &Term, at: ByteSpan) -> Predicate {
        let bytes = self.length_of(read, TextUnit::Byte, at);
        let characters = self.length_of(read, TextUnit::Char, at);
        proof_decl! { let ghost (b, c) = (bytes, characters); }
        let ascii = self.order(bytes, Sign::Le, characters);
        proof_decl! { let ghost first = ascii; }
        let ascii = crate::placed::put(&self.s, ascii, at);
        proof_decl! { let ghost second = ascii; }
        let copy = read.again();
        proof_decl! { let ghost same = copy; }
        let op = Op::Contains(Choice::of(Case::Exact));
        let broken = self.against_text(copy, op, "\r\n", false, at);
        proof_decl! { let ghost third = broken; }
        let whole = not(&self.s, broken, at);
        let plain = both(&self.s, ascii, whole, at);
        let other = not(&self.s, plain, at);
        let copy = read.again();
        proof_decl! { let ghost again = copy; }
        let here = present(&self.s, copy, at);
        let r = both(&self.s, here, other, at);
        proof! {
            reveal_strlit("\r\n");
            assert("\r\n"@ =~= seq!['\r', '\n']);
            assert(meant(op) == means::Op::Contains);
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) implies true_when(w, r, s,
                    as_text(v) matches Some(t) && !by_character(t)) by {
                assert(worth(w, same, s, v) && worth(w, again, s, v));
                assert(worth(w, b, s, long(v, Unit::Byte)) && worth(w, c, s, long(v, Unit::Char)));
                lemma_counted_alike(v);
                let fewer = ordered(Sign::Le, long(v, Unit::Byte), long(v, Unit::Char)) == Value::Bool(true);
                let line = text_is(v, means::Op::Contains, seq!['\r', '\n']);
                assert(true_when(w, first, s, fewer));
                assert(true_when(w, second, s, fewer));
                assert(true_when(w, third, s, line));
                assert(true_when(w, here, s, there(v)));
                assert(true_when(w, r, s, there(v) && !(fewer && !line)));
            }
        }
        r
    }

    /// `text:length()` of a value.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, value, s, v), worth(w, boxed, s, v0)]
                worth(w, value, s, v) && one_string(v) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match cluster_length(v) { Some(x) => x, None => v0 }),
    )]
    pub(in crate::cql) fn count_characters(&self, value: Term, boxed: Term, at: ByteSpan) -> Term {
        let other = self.in_clusters(&value, at);
        let count = self.length_of(&value, TextUnit::Char, at);
        proof_decl! { let ghost (when, so, no) = (other, boxed, count); }
        let r = chosen_if(other, boxed, count);
        proof! {
            assert forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, value, s, v), worth(w, so, s, v0)]
                worth(w, value, s, v) && one_string(v) && worth(w, so, s, v0) implies worth(w, r, s,
                    match cluster_length(v) { Some(x) => x, None => v0 }) by {
                lemma_counted_alike(v);
                let is = as_text(v) matches Some(t) && !by_character(t);
                assert(true_when(w, when, s, is));
                assert(worth(w, no, s, long(v, Unit::Char)));
                if let Some(t) = as_text(v) {
                    lemma_bytes(t);
                }
            }
        }
        r
    }

    /// `text:trim()` of a value at a side.
    #[verus_spec(r =>
        with Ghost(side): Ghost<TextSide>
        requires
            side_word(side) == word@,
        ensures
            forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, value, s, v), worth(w, boxed, s, v0)]
                worth(w, value, s, v) && one_string(v) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match trimmed(word@, v) { Some(x) => x, None => v0 }),
    )]
    fn trim_side(&self, value: Term, word: &str, boxed: Term, at: ByteSpan) -> Term {
        let copy = value.again();
        proof_decl! { let ghost (read, same) = (value, copy); }
        let op = Op::Contains(Choice::of(Case::Exact));
        let odd = self.against_text(copy, op, "\u{180e}", false, at);
        let args = vec![value];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("trim", args);
        proof_decl! { let ghost before = first.formal(); }
        let made = first.with("side", word);
        proof_decl! { let ghost cut = made; }
        let made = term(&self.s, made, at);
        proof_decl! { let ghost (when, so, no) = (odd, boxed, made); }
        let r = chosen_if(odd, boxed, made);
        proof! {
            letters!["\u{180e}" "both" "start" "end"];
            assert("\u{180e}"@ =~= seq!['\u{180e}']);
            assert(meant(op) == means::Op::Contains);
            assert(given =~= seq![read]);
            lemma_trim_node(before, cut, given, side, word@);
            assert forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, read, s, v), worth(w, so, s, v0)]
                worth(w, read, s, v) && one_string(v) && worth(w, so, s, v0) implies worth(w, r, s,
                    match trimmed(word@, v) { Some(x) => x, None => v0 }) by {
                assert(worth(w, same, s, v));
                assert(true_when(w, when, s, text_is(v, means::Op::Contains, seq!['\u{180e}'])));
                lemma_trim_out(w.env, side, v);
                assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, seq![v][i]) by {}
                lemma_call_worth(w, cut, means::Function::Trim { chars: None, side: means::Choice::Set(side) }, given, s, seq![v], bare(v, side));
                assert(worth(w, no, s, bare(v, side)));
            }
        }
        r
    }

    /// `text:trim()` of a value, where the side is one of the page's three words.
    #[expect(clippy::let_and_return, reason = "a ghost argument needs the `let`")]
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, value, s, v), worth(w, boxed, s, v0)]
                worth(w, value, s, v) && one_string(v) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match trimmed(mode@, v) { Some(x) => x, None => v0 }),
    )]
    pub(in crate::cql) fn trim_characters(
        &self,
        value: Term,
        mode: &str,
        boxed: Term,
        at: ByteSpan,
    ) -> Term {
        if mode == "both" {
            proof_with! { Ghost(TextSide::Both) }
            let r = self.trim_side(value, "both", boxed, at);
            r
        } else if mode == "start" {
            proof_with! { Ghost(TextSide::Start) }
            let r = self.trim_side(value, "start", boxed, at);
            r
        } else if mode == "end" {
            proof_with! { Ghost(TextSide::End) }
            let r = self.trim_side(value, "end", boxed, at);
            r
        } else {
            // The value of an event without the field is none, whatever the side is.
            proof_decl! { let ghost read = value; }
            let here = present(&self.s, value, at);
            let none = Term::constant(Constant::Missing);
            proof_decl! { let ghost no = none; }
            proof_decl! { let ghost (when, so) = (here, boxed); }
            let r = chosen_if(here, boxed, none);
            proof! {
                assert forall|w: World, s: Scope, v: Value, v0: Value|
                    #![trigger worth(w, read, s, v), worth(w, so, s, v0)]
                    worth(w, read, s, v) && one_string(v) && worth(w, so, s, v0) implies worth(w, r, s,
                        match trimmed(mode@, v) { Some(x) => x, None => v0 }) by {
                    lemma_constant_worth(w, Constant::Missing, no, s);
                    lemma_counted_alike(v);
                    assert(true_when(w, when, s, there(v)));
                }
            }
            r
        }
    }

    /// The characters of a value from one place on, where it is that long.
    #[verus_spec(r =>
        requires
            0 <= start,
            0 <= count,
            start + count <= i64::MAX,
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, value, s, v)]
                worth(w, value, s, v) && one_string(v) ==> worth(w, r, s,
                    if ordered(Sign::Ge, long(v, Unit::Char), Value::Int(needed as int)) == Value::Bool(true) {
                        cut(v, start as int, count as int)
                    } else {
                        Value::Missing
                    }),
    )]
    fn part_of_text(&self, value: Term, start: i64, count: i64, needed: i64, at: ByteSpan) -> Term {
        let size = self.length_of(&value, TextUnit::Char, at);
        let bound = Term::constant(Constant::Int(needed));
        proof_decl! { let ghost (n, k, read) = (size, bound, value); }
        let enough = self.order(size, Sign::Ge, bound);
        let from = Term::constant(Constant::Int(start));
        let many = Term::constant(Constant::Int(count));
        proof_decl! { let ghost (a, b) = (from, many); }
        let from = term(&self.s, from, at);
        let many = term(&self.s, many, at);
        proof_decl! { let ghost (x, y) = (from, many); }
        let args = vec![value, from, many];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("substring", args);
        proof_decl! { let ghost before = first.formal(); }
        let made = first.with("unit", TextUnit::Char);
        proof_decl! { let ghost part = made; }
        let made = term(&self.s, made, at);
        let none = Term::constant(Constant::Missing);
        proof_decl! { let ghost (when, so, no) = (enough, made, none); }
        let r = chosen_if(enough, made, none);
        proof! {
            assert(given =~= seq![read, x, y]);
            lemma_substring_node(before, part, given);
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, read, s, v)]
                worth(w, read, s, v) && one_string(v) implies worth(w, r, s,
                    if ordered(Sign::Ge, long(v, Unit::Char), Value::Int(needed as int)) == Value::Bool(true) {
                        cut(v, start as int, count as int)
                    } else {
                        Value::Missing
                    }) by {
                lemma_constant_worth(w, Constant::Int(needed), k, s);
                lemma_constant_worth(w, Constant::Int(start), a, s);
                lemma_constant_worth(w, Constant::Int(count), b, s);
                lemma_constant_worth(w, Constant::Missing, no, s);
                assert(worth(w, n, s, long(v, Unit::Char)));
                let values = seq![v, Value::Int(start as int), Value::Int(count as int)];
                lemma_substring_out(w.env, v, start as int, count as int);
                assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, values[i]) by {
                    assert(worth(w, x, s, values[1]) && worth(w, y, s, values[2]));
                }
                lemma_call_worth(w, part, means::Function::Substring { unit: means::Choice::Set(Unit::Char) }, given, s, values, cut(v, start as int, count as int));
                assert(worth(w, so, s, cut(v, start as int, count as int)));
            }
        }
        r
    }

    /// `text:substring()` of a value between two places.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, value, s, v), worth(w, boxed, s, v0)]
                worth(w, value, s, v) && one_string(v) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match substring_of(v, begin as int, match end { Some(e) => Some(e as int), None => None }) {
                        Some(x) => x,
                        None => v0,
                    }),
    )]
    pub(in crate::cql) fn cut_characters(
        &self,
        value: Term,
        begin: i64,
        end: Option<i64>,
        boxed: Term,
        at: ByteSpan,
    ) -> Term {
        let backwards = match end {
            Some(e) => begin > e,
            None => false,
        };
        if backwards {
            return boxed;
        }
        let other = self.in_clusters(&value, at);
        proof_decl! { let ghost read = value; }
        let never = match end {
            Some(e) => begin < 0 || e <= 0,
            None => begin < 0,
        };
        let part = if never {
            Term::constant(Constant::Missing)
        } else {
            match end {
                Some(e) => self.part_of_text(value, begin, e - begin, e, at),
                None => self.part_of_text(value, begin, i64::MAX - begin, begin, at),
            }
        };
        proof_decl! { let ghost (when, so, no) = (other, boxed, part); }
        let r = chosen_if(other, boxed, part);
        proof! {
            let stop = match end { Some(e) => Some(e as int), None => None };
            assert forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, read, s, v), worth(w, so, s, v0)]
                worth(w, read, s, v) && one_string(v) && worth(w, so, s, v0) implies worth(w, r, s,
                    match substring_of(v, begin as int, stop) { Some(x) => x, None => v0 }) by {
                lemma_counted_alike(v);
                let is = as_text(v) matches Some(t) && !by_character(t);
                assert(true_when(w, when, s, is));
                if never {
                    lemma_constant_worth(w, Constant::Missing, no, s);
                } else if let Some(t) = as_text(v) {
                    lemma_bytes(t);
                    if by_character(t) {
                        let needed = match end { Some(e) => e as int, None => begin as int };
                        let last = match end { Some(e) => e as int, None => i64::MAX as int };
                        lemma_in_order(Sign::Ge, t.len() as int, needed);
                        lemma_between(t, begin as int, last);
                    }
                }
            }
        }
        r
    }
}
