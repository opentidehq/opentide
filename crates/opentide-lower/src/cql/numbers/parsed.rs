//! `parseInt()`: the number that the digits of a text write in a base.
//!
//! What is proved: the term is worth what `meaning`'s `parse_int_of` says of the value, and
//! the call's box where that says nothing.
use crate::form::Argument;
#[cfg(verus_keep_ghost)]
use crate::told::answer;
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, some_list, some_missing, trimmed_start};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{self, is_finite};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    decimal, digit, digits_value, fits, int_text, is_exponent, is_number, leading, read_number,
    read_real, starts, unsigned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, TextSide, Word as _};
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::made_call;
#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, put_in, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::placed::each_when;
use crate::placed::{any, both, term};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_any_value;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_worth, true_when, worth};
use crate::words::{As, Case, Kind};

use super::super::Lowerer;
#[cfg(verus_keep_ghost)]
use super::super::compared::{lemma_text_compare, meant, text_is};
#[cfg(verus_keep_ghost)]
use super::super::meaning::numbers::{all_digits, digit_in, parse_int_of, said_int, unprefixed};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, open_name};
#[cfg(verus_keep_ghost)]
use super::super::seen::{one_string, vendors};
use super::super::texts::chosen_if;
#[cfg(verus_keep_ghost)]
use super::digit_texts::{
    among, is_digit, lemma_read_digits, lemma_without_noughts, of_digits, shortest,
};

verus! {

/// A text without some characters at its start; nothing for what is no text.
pub(super) open spec fn stripped(v: Value, chars: Text) -> Value {
    match v {
        Value::Str(s) => Value::Str(trimmed_start(s, among(chars))),
        _ => Value::Missing,
    }
}

/// All is trimmed where each character is.
proof fn lemma_all_trimmed(s: Text, f: spec_fn(char) -> bool)
    ensures
        trimmed_start(s, f).len() == 0 <==> (forall|i: int|
            0 <= i < s.len() ==> f(#[trigger] s[i])),
    decreases s.len(),
{
    if s.len() > 0 && f(s[0]) {
        let later = s.skip(1);
        lemma_all_trimmed(later, f);
        if forall|i: int| 0 <= i < later.len() ==> f(#[trigger] later[i]) {
            assert forall|i: int| 0 <= i < s.len() implies f(#[trigger] s[i]) by {
                if i > 0 {
                    assert(later[i - 1] == s[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < s.len() ==> f(#[trigger] s[i]) {
            assert forall|i: int| 0 <= i < later.len() implies f(#[trigger] later[i]) by {
                assert(later[i] == s[i + 1]);
            }
        }
    }
}

/// Characters of "0123456789" are the digits.
proof fn lemma_digit_text(t: Text)
    ensures
        trimmed_start(t, among("0123456789"@)).len() == 0 <==> of_digits(t),
        t.len() > 0 ==> (all_digits(t, 10) <==> of_digits(t)),
        t.len() == 0 ==> !all_digits(t, 10),
{
    reveal_strlit("0123456789");
    let chars = "0123456789"@;
    let f = among(chars);
    assert(chars =~= seq!['0', '1', '2', '3', '4', '5', '6', '7', '8', '9']);
    assert forall|c: char| #[trigger] f(c) <==> is_digit(c) by {
        if is_digit(c) {
            let i = c as int - '0' as int;
            assert(chars[i] == c);
        }
    }
    assert forall|c: char| is_digit(c) <==> (#[trigger] digit_in(c, 10)) is Some by {}
    lemma_all_trimmed(t, f);
    if of_digits(t) {
        assert forall|i: int| 0 <= i < t.len() implies f(#[trigger] t[i]) by {
            assert(is_digit(t[i]));
        }
        assert forall|i: int| 0 <= i < t.len() implies digit_in(#[trigger] t[i], 10) is Some by {
            assert(is_digit(t[i]));
        }
    }
    if trimmed_start(t, f).len() == 0 || (t.len() > 0 && all_digits(t, 10)) {
        assert forall|i: int| 0 <= i < t.len() implies is_digit(#[trigger] t[i]) by {}
    }
}

/// A value read as a whole number that 64 bits hold is cast to that number.
proof fn lemma_cast_whole(v: Value, d: int)
    requires
        v is Str,
        number::number(v) == Some(Value::Int(d)),
        fits(d),
    ensures
        number::cast(v, Kind::Int, None, Fraction::Cut) == Value::Int(d),
{
}

/// The number that digits are cast to writes the same digits, but for the noughts
/// at the start, exactly where 64 bits hold what they write.
proof fn lemma_written_again(t: Text)
    requires
        all_digits(t, 10),
    ensures
        ({
            let n = number::cast(Value::Str(t), Kind::Int, None, Fraction::Cut);
            let m = number::cast(n, Kind::Str, None, Fraction::Cut);
            &&& m is Str || m is Missing
            &&& text_is(stripped(m, "0"@), means::Op::Eq, trimmed_start(t, among("0"@))) <==> fits(
                digits_value(t) as int,
            )
        }),
{
    lemma_digit_text(t);
    lemma_read_digits(t);
    lemma_without_noughts(t);
    let v = Value::Str(t);
    let n = number::cast(v, Kind::Int, None, Fraction::Cut);
    let m = number::cast(n, Kind::Str, None, Fraction::Cut);
    let d = digits_value(t);
    let zeros = among("0"@);
    if fits(d as int) {
        lemma_cast_whole(v, d as int);
        assert(m == Value::Str(decimal(d)));
        lemma_decimal(d);
        assert forall|i: int| 0 <= i < decimal(d).len() implies is_digit(
            #[trigger] decimal(d)[i],
        ) by {}
        lemma_without_noughts(decimal(d));
    } else {
        assert(n is Missing || (n matches Value::Int(k) && fits(k)));
        if let Value::Int(k) = n {
            assert(m == Value::Str(int_text(k)));
            let back = trimmed_start(int_text(k), zeros);
            if k < 0 {
                reveal_strlit("0");
                assert(int_text(k)[0] == '-');
                assert(!zeros('-')) by {
                    assert("0"@ =~= seq!['0']);
                }
                assert(back == int_text(k));
                if back == shortest(d) {
                    lemma_decimal(d);
                    assert(shortest(d)[0] == '-');
                }
            } else {
                lemma_decimal(k as nat);
                assert(int_text(k) == decimal(k as nat));
                assert forall|i: int| 0 <= i < decimal(k as nat).len() implies is_digit(
                    #[trigger] decimal(k as nat)[i],
                ) by {}
                lemma_without_noughts(decimal(k as nat));
                if back == shortest(d) {
                    lemma_decimal(d);
                    assert(shortest(k as nat) == shortest(d));
                    if k > 0 && d > 0 {
                        assert(digits_value(decimal(k as nat)) == digits_value(decimal(d)));
                    } else if k > 0 {
                        assert(shortest(d).len() == 0);
                    } else if d > 0 {
                        assert(shortest(k as nat).len() == 0);
                    }
                    assert(false);
                }
            }
        }
    }
}

// ---- Calls
/// `trim` at the start, of some characters, is a call of that function.
proof fn lemma_made_trim(
    first: formal::Json,
    sided: formal::Json,
    r: Term,
    args: Seq<Term>,
    chars: Text,
)
    requires
        first == call_json("trim"@, each(args)),
        put_in(first, "side"@, formal::Json::Str("start"@), sided),
        put_in(sided, "chars"@, formal::Json::Str(chars), r.formal()),
        chars.len() > 0,
    ensures
        made_call(
            r,
            means::Function::Trim { chars: Some(chars), side: means::Choice::Set(TextSide::Start) },
            args,
        ),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "side" "chars" "both" "start" "end" "call" "args" "lists" "field" "const" "open"];
    lemma_calls("trim"@, each(args));
    let word = formal::Json::Str("start"@);
    lemma_option(first, "trim"@, each(args), "side"@, word, sided);
    lemma_option(sided, "trim"@, each(args), "chars"@, formal::Json::Str(chars), r.formal());
    assert forall|u: TextSide| #[trigger] u.word() == TextSide::Start.word() implies u
        == TextSide::Start by {
        assert("both"@.len() == 4 && "start"@.len() == 5 && "end"@.len() == 3);
    }
    opentide_semantics::alike::lemma_word(TextSide::Start, word);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Trim {
        chars: Some(chars),
        side: means::Choice::Set(TextSide::Start),
    }) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "trim"@, each(args), x);
        reveal(form::function_form);
        reveal(form::trim_form);
    }
}

/// What the function gives for a text.
proof fn lemma_trim_function(
    e: Env,
    s: Text,
    chars: Text,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        function(
            e,
            means::Function::Trim { chars: Some(chars), side: means::Choice::Set(TextSide::Start) },
            seq![Value::Str(s)],
            inner,
        ) == Ok::<Value, Stop>(stripped(Value::Str(s), chars)),
{
    hide(trimmed_start);
    assert forall|g: spec_fn(char) -> bool|
        (forall|c: char| #[trigger] g(c) == chars.contains(c)) implies #[trigger] trimmed_start(
        s,
        g,
    ) == trimmed_start(s, among(chars)) by {
        lemma_alike_start(s, g, among(chars));
    }
    reveal(function);
    assert(as_text(seq![Value::Str(s)][0]) == Some(s));
}

/// And gives a text without them, nothing for nothing.
#[verifier::spinoff_prover]
proof fn lemma_trim_out(e: Env, v: Value, chars: Text, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        v is Str || v is Missing,
    ensures
        call(
            e,
            means::Function::Trim { chars: Some(chars), side: means::Choice::Set(TextSide::Start) },
            seq![v],
            false,
            inner,
        ) == Ok::<Value, Stop>(stripped(v, chars)),
{
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![v]);
    reveal(call);
    assert(some_missing(own) <==> v is Missing) by {
        assert(own[0] == v);
    }
    assert(!some_list(own, 0));
    if let Value::Str(s) = v {
        lemma_trim_function(e, s, chars, inner);
    }
}

proof fn lemma_alike_start(s: Text, f: spec_fn(char) -> bool, g: spec_fn(char) -> bool)
    requires
        forall|c: char| #[trigger] f(c) == g(c),
    ensures
        trimmed_start(s, f) == trimmed_start(s, g),
{
    assert(f =~= g);
}

// ---- Base 10
/// What `parseInt()` of base 10 gives for a value: `other` where it is the vendor's.
pub(in crate::cql) open spec fn of_ten(e: Env, v: Value, other: Value) -> Value {
    match as_text(v) {
        None => Value::Missing,
        Some(t) => if starts(t, "-"@) {
            said_int(e, t, 10, false)
        } else if starts(t, "0x"@) || starts(t, "0X"@) || starts(t, "16#"@) {
            other
        } else if !all_digits(t, 10) {
            Value::Missing
        } else {
            match read_number(t) {
                Some(n) => n,
                None => Value::Missing,
            }
        },
    }
}

/// That is what `meaning` says.
pub(in crate::cql) proof fn lemma_of_ten(q: Asked, v: Value, other: Value)
    ensures
        of_ten(q.env, v, other) == (match parse_int_of(q, v, 10, false) {
            Some(x) => x,
            None => other,
        }),
{
    if let Some(t) = as_text(v) {
        letters!["-" "0x" "0X" "16#"];
        assert(starts(t, "-"@) <==> (t.len() > 0 && t[0] == '-')) by {
            assert("-"@ =~= seq!['-']);
            if t.len() > 0 {
                assert(t.take(1) =~= seq![t[0]]);
                assert(seq![t[0]][0] == t[0]);
            }
        }
        assert(starts(t, "0x"@) <==> (t.len() >= 2 && t[0] == '0' && t[1] == 'x')) by {
            assert("0x"@ =~= seq!['0', 'x']);
            if t.len() >= 2 {
                assert(t.take(2) =~= seq![t[0], t[1]]);
                assert(seq![t[0], t[1]][0] == t[0] && seq![t[0], t[1]][1] == t[1]);
            }
        }
        assert(starts(t, "0X"@) <==> (t.len() >= 2 && t[0] == '0' && t[1] == 'X')) by {
            assert("0X"@ =~= seq!['0', 'X']);
            if t.len() >= 2 {
                assert(t.take(2) =~= seq![t[0], t[1]]);
                assert(seq![t[0], t[1]][0] == t[0] && seq![t[0], t[1]][1] == t[1]);
            }
        }
        assert(starts(t, "16#"@) <==> (t.len() >= 3 && t[0] == '1' && t[1] == '6' && t[2] == '#'))
            by {
            assert("16#"@ =~= seq!['1', '6', '#']);
            if t.len() >= 3 {
                assert(t.take(3) =~= seq![t[0], t[1], t[2]]);
                let of = seq![t[0], t[1], t[2]];
                assert(of[0] == t[0] && of[1] == t[1] && of[2] == t[2]);
            }
        }
        let prefixed = starts(t, "0x"@) || starts(t, "0X"@) || starts(t, "16#"@);
        if prefixed {
            assert(unprefixed(t).len() < t.len());
        } else {
            assert(unprefixed(t) == t);
        }
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// A text without some characters at its start.
    #[verus_spec(r =>
        requires
            chars@.len() > 0,
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) ==> worth(w, r, s, stripped(v, chars@)),
    )]
    pub(super) fn without_first(&self, text: &Term, chars: &str, at: ByteSpan) -> Term {
        let copy = text.again();
        proof_decl! { let ghost same = copy; }
        let args = vec![copy];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("trim", args);
        proof_decl! { let ghost before = first.formal(); }
        let sided = first.with("side", "start");
        proof_decl! { let ghost between = sided.formal(); }
        let made = sided.with("chars", chars);
        proof_decl! { let ghost cut = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert(given =~= seq![same]);
            lemma_made_trim(before, between, cut, given, chars@);
            let f = means::Function::Trim { chars: Some(chars@), side: means::Choice::Set(TextSide::Start) };
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) implies worth(w, r, s, stripped(v, chars@)) by {
                let values = seq![v];
                assert(worth(w, same, s, v));
                assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, values[i]) by {}
                assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, f, values, false, inner) == Ok::<Value, Stop>(stripped(v, chars@)) by {
                    lemma_trim_out(w.env, v, chars@, inner);
                }
                assert(comes_out(w.env, f, values, stripped(v, chars@)));
                lemma_call_worth(w, cut, f, given, s, values, stripped(v, chars@));
            }
        }
        r
    }

    /// Whether a text is digits and nothing else, one at least.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) ==> true_when(w, r, s, v matches Value::Str(t) && all_digits(t, 10)),
    )]
    pub(super) fn only_digits(&self, text: &Term, at: ByteSpan) -> Predicate {
        proof! { reveal_strlit("0123456789"); }
        let rest = self.without_first(text, "0123456789", at);
        proof_decl! { let ghost left = rest; }
        let op = Op::Eq(None);
        let none = self.against_text(rest, op, "", false, at);
        let copy = text.again();
        proof_decl! { let ghost same = copy; }
        let op = Op::Eq(None);
        let some = self.against_text(copy, op, "", true, at);
        proof_decl! { let ghost (x, y) = (none, some); }
        let r = both(&self.s, none, some, at);
        proof! {
            letters!["0123456789" ""];
            assert(""@ =~= Seq::<char>::empty());
            assert(meant(op) == means::Op::Eq);
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) implies true_when(w, r, s, v matches Value::Str(t) && all_digits(t, 10)) by {
                let u = stripped(v, "0123456789"@);
                assert(worth(w, left, s, u));
                assert(worth(w, same, s, v));
                assert(true_when(w, x, s, text_is(u, means::Op::Eq, ""@)));
                assert(true_when(w, y, s, !text_is(v, means::Op::Eq, ""@)));
                assert(true_when(w, r, s, text_is(u, means::Op::Eq, ""@) && !text_is(v, means::Op::Eq, ""@)));
                if let Value::Str(t) = v {
                    lemma_digit_text(t);
                    let cut = trimmed_start(t, among("0123456789"@));
                    assert(cut.len() == 0 ==> cut =~= ""@);
                    assert(t.len() == 0 ==> t =~= ""@);
                }
            }
        }
        r
    }

    /// Whether digits write a number that 64 bits hold: the number they are cast to
    /// writes the same digits, but for the noughts at the start.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, t: Text| #![trigger worth(w, *text, s, Value::Str(t))]
                worth(w, *text, s, Value::Str(t)) && all_digits(t, 10) ==> true_when(w, r, s, fits(digits_value(t) as int)),
    )]
    fn in_64_bits(&self, text: &Term, at: ByteSpan) -> Predicate {
        proof! { reveal_strlit("0"); }
        let copy = text.again();
        proof_decl! { let ghost same = copy; }
        let number = as_a(copy, Kind::Int, None);
        proof_decl! { let ghost read = number; }
        let written = as_a(number, Kind::Str, None);
        proof_decl! { let ghost spelled = written; }
        let back = self.without_first(&written, "0", at);
        let digits = self.without_first(text, "0", at);
        proof_decl! { let ghost (left, right) = (back, digits); }
        let op = Op::Eq(None);
        let r = self.one_test(back, op, digits, As::Str, false);
        proof! {
            reveal_strlit("0");
            assert forall|w: World, s: Scope, t: Text| #![trigger worth(w, *text, s, Value::Str(t))]
                worth(w, *text, s, Value::Str(t)) && all_digits(t, 10) implies true_when(w, r, s, fits(digits_value(t) as int)) by {
                let v = Value::Str(t);
                let n = number::cast(v, Kind::Int, None, Fraction::Cut);
                let m = number::cast(n, Kind::Str, None, Fraction::Cut);
                assert(worth(w, same, s, v));
                assert(worth(w, read, s, n));
                assert(worth(w, spelled, s, m));
                lemma_written_again(t);
                assert(m is Str || m is Missing);
                let a = stripped(m, "0"@);
                let b = Value::Str(trimmed_start(t, among("0"@)));
                assert(worth(w, left, s, a));
                assert(worth(w, right, s, b));
                lemma_text_compare(w.env, w.module.tokenizers, op, a, trimmed_start(t, among("0"@)));
            }
        }
        r
    }

    /// Whether a text begins with some words.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && one_string(v) ==> true_when(w, r, s, text_is(v, means::Op::Prefix, with@)),
    )]
    pub(super) fn begins(&self, text: &Term, with: &str, at: ByteSpan) -> Predicate {
        let copy = text.again();
        proof_decl! { let ghost same = copy; }
        let op = Op::Prefix(Choice::of(Case::Exact));
        let r = self.against_text(copy, op, with, false, at);
        proof! {
            assert(meant(op) == means::Op::Prefix);
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && one_string(v) implies true_when(w, r, s, text_is(v, means::Op::Prefix, with@)) by {
                assert(worth(w, same, s, v));
            }
        }
        r
    }

    /// Whether a text has a prefix of hexadecimal digits.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) ==> true_when(w, r, s,
                    v matches Value::Str(t) && (starts(t, "0x"@) || starts(t, "0X"@) || starts(t, "16#"@))),
    )]
    pub(super) fn prefixed(&self, text: &Term, at: ByteSpan) -> Predicate {
        let first = self.begins(text, "0x", at);
        let second = self.begins(text, "0X", at);
        let third = self.begins(text, "16#", at);
        proof_decl! { let ghost (a, b, c) = (first, second, third); }
        let of = vec![first, second, third];
        proof_decl! { let ghost given = of@; }
        let r = any(&self.s, of, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *text, s, v)]
                worth(w, *text, s, v) && (v is Str || v is Missing) implies true_when(w, r, s,
                    v matches Value::Str(t) && (starts(t, "0x"@) || starts(t, "0X"@) || starts(t, "16#"@))) by {
                let hold = seq![
                    text_is(v, means::Op::Prefix, "0x"@),
                    text_is(v, means::Op::Prefix, "0X"@),
                    text_is(v, means::Op::Prefix, "16#"@),
                ];
                assert(true_when(w, a, s, hold[0]));
                assert(true_when(w, b, s, hold[1]));
                assert(true_when(w, c, s, hold[2]));
                assert(each_when(w, given, s, hold));
                let some = exists|i: int| 0 <= i < hold.len() && hold[i];
                assert(some <==> (hold[0] || hold[1] || hold[2])) by {
                    if hold[0] || hold[1] || hold[2] {
                        let i: int = if hold[0] { 0 } else if hold[1] { 1 } else { 2 };
                        assert(0 <= i < hold.len() && hold[i]);
                    }
                }
                assert(true_when(w, r, s, some));
            }
        }
        r
    }

    /// The number that digits of base 10 write.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, t: Text| #![trigger worth(w, *text, s, Value::Str(t))]
                worth(w, *text, s, Value::Str(t)) && all_digits(t, 10) ==> worth(w, r, s,
                    match read_number(t) { Some(n) => n, None => Value::Missing }),
    )]
    fn whole_or_real(&self, text: &Term, at: ByteSpan) -> Term {
        let fits_one = self.in_64_bits(text, at);
        let first = text.again();
        let second = text.again();
        proof_decl! { let ghost (same, also) = (first, second); }
        let whole = as_a(first, Kind::Int, None);
        let other = as_a(second, Kind::Real, None);
        proof_decl! { let ghost (when, so, no) = (fits_one, whole, other); }
        let r = chosen_if(fits_one, whole, other);
        proof! {
            assert forall|w: World, s: Scope, t: Text| #![trigger worth(w, *text, s, Value::Str(t))]
                worth(w, *text, s, Value::Str(t)) && all_digits(t, 10) implies worth(w, r, s,
                    match read_number(t) { Some(n) => n, None => Value::Missing }) by {
                let v = Value::Str(t);
                lemma_digit_text(t);
                lemma_read_digits(t);
                let x = number::cast(v, Kind::Int, None, Fraction::Cut);
                let y = number::cast(v, Kind::Real, None, Fraction::Cut);
                assert(worth(w, same, s, v));
                assert(worth(w, also, s, v));
                assert(worth(w, so, s, x));
                assert(worth(w, no, s, y));
                assert(true_when(w, when, s, fits(digits_value(t) as int)));
                assert(number::number(v) == read_number(t));
                let d = digits_value(t) as int;
                if fits(d) {
                    assert(x == Value::Int(d));
                } else if is_finite(read_real(t)) {
                    assert(y == Value::Real(read_real(t)));
                } else {
                    assert(y == Value::Missing);
                }
            }
        }
        r
    }

    /// What `parseInt()` has where no page says, asked for the text, the base and the
    /// order of the bytes.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, t: Text| #![trigger worth(w, *text, s, Value::Str(t))]
                worth(w, *text, s, Value::Str(t)) && vendors(w.env) && admits(w.module, w.env) ==> worth(
                    w,
                    r,
                    s,
                    said_int(w.env, t, radix as int, little),
                ) && one_string(said_int(w.env, t, radix as int, little)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(in crate::cql) fn asked_int(
        &self,
        text: &Term,
        radix: u8,
        little: bool,
        at: ByteSpan,
    ) -> Term {
        let copy = text.again();
        let base = Term::constant(Constant::Int(i64::from(radix)));
        proof_decl! { let ghost bare_base = base; }
        let base = term(&self.s, base, at);
        let order = Term::constant(Constant::Bool(little));
        proof_decl! { let ghost bare_order = order; }
        let order = term(&self.s, order, at);
        proof_decl! { let ghost (text_term, base_term, order_term) = (copy, base, order); }
        let args = vec![
            Argument::Named("text".to_owned(), copy),
            Argument::Named("radix".to_owned(), base),
            Argument::Named("little".to_owned(), order),
        ];
        proof_decl! { let ghost given = args@; }
        let r = self.asked_box("parseInt()", args, at);
        proof! {
            assert forall|w: World, s: Scope, t: Text| #![trigger worth(w, *text, s, Value::Str(t))]
                worth(w, *text, s, Value::Str(t)) && vendors(w.env) && admits(w.module, w.env) implies worth(
                w,
                r,
                s,
                said_int(w.env, t, radix as int, little),
            ) && one_string(said_int(w.env, t, radix as int, little)) by {
                let values = seq![Value::Str(t), Value::Int(radix as int), Value::Bool(little)];
                assert(worth(w, text_term, s, values[0]));
                lemma_constant_worth(w, Constant::Int(radix as i64), bare_base, s);
                lemma_constant_worth(w, Constant::Bool(little), bare_order, s);
                assert(worth(w, base_term, s, values[1]));
                assert(worth(w, order_term, s, values[2]));
                assert forall|i: int| #![trigger given[i]] 0 <= i < given.len() implies (given[i] matches Argument::Named(_, x) && worth(w, x, s, values[i])) by {}
                assert(worth(w, r, s, one(answer(w.env, "parseInt()"@, values))));
            }
        }
        r
    }

    /// `parseInt()` of base 10 of a term; `boxed` where it is the vendor's.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, *read, s, v), worth(w, boxed, s, v0)]
                worth(w, *read, s, v) && one_string(v) && worth(w, boxed, s, v0) && vendors(w.env) && admits(w.module, w.env)
                    ==> worth(w, r, s, of_ten(w.env, v, v0)),
    )]
    pub(in crate::cql) fn parsed_ten(&self, read: &Term, boxed: Term, at: ByteSpan) -> Term {
        let copy = read.again();
        proof_decl! { let ghost same = copy; }
        let text = as_a(copy, Kind::Str, None);
        proof_decl! { let ghost spelled = text; }
        let sign = self.begins(&text, "-", at);
        let prefix = self.prefixed(&text, at);
        let digits = self.only_digits(&text, at);
        let number = self.whole_or_real(&text, at);
        let nothing = Term::constant(Constant::Missing);
        proof_decl! { let ghost bare_nothing = nothing; }
        let nothing = term(&self.s, nothing, at);
        let unsaid = self.asked_int(&text, 10, false, at);
        proof_decl! { let ghost (a, b, c, n, z, u, other) = (sign, prefix, digits, number, nothing, unsaid, boxed); }
        let counted = chosen_if(digits, number, nothing);
        proof_decl! { let ghost inner = counted; }
        let kept = chosen_if(prefix, boxed, counted);
        proof_decl! { let ghost middle = kept; }
        let r = chosen_if(sign, unsaid, kept);
        proof! {
            reveal_strlit("-");
            assert forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, *read, s, v), worth(w, other, s, v0)]
                worth(w, *read, s, v) && one_string(v) && worth(w, other, s, v0) && vendors(w.env) && admits(w.module, w.env)
                    implies worth(w, r, s, of_ten(w.env, v, v0)) by {
                let t = number::cast(v, Kind::Str, None, Fraction::Cut);
                assert(worth(w, same, s, v));
                assert(worth(w, spelled, s, t));
                assert(t is Str || t is Missing);
                assert(one_string(t));
                let x = match t { Value::Str(of) => said_int(w.env, of, 10, false), _ => Value::Missing };
                if let Value::Str(of) = t {
                    assert(worth(w, u, s, x));
                }
                assert(worth(w, z, s, Value::Missing)) by {
                    lemma_constant_worth(w, Constant::Missing, bare_nothing, s);
                }
                assert(true_when(w, a, s, text_is(t, means::Op::Prefix, "-"@)));
                assert(true_when(w, b, s, t matches Value::Str(of) && (starts(of, "0x"@) || starts(of, "0X"@) || starts(of, "16#"@))));
                assert(true_when(w, c, s, t matches Value::Str(of) && all_digits(of, 10)));
                if let Value::Str(of) = t {
                    let read_as = match read_number(of) { Some(m) => m, None => Value::Missing };
                    let counts = if all_digits(of, 10) { read_as } else { Value::Missing };
                    if all_digits(of, 10) {
                        assert(worth(w, n, s, read_as));
                        assert(worth(w, inner, s, counts));
                    } else {
                        assert(worth(w, inner, s, counts));
                    }
                } else {
                    assert(worth(w, inner, s, Value::Missing));
                }
            }
        }
        r
    }
}
