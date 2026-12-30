//! `urlDecode()`, `base64Decode()` and `parseHexString()`: the module's decoding of a value, and the
//! box that stands where a text is there and does not decode.
#![cfg_attr(not(verus_keep_ghost), allow(unused_imports))]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::coded::{Coding, decoded};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, group_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Charset, OnFail, OnUrlFail, Plus};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{
    comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call,
};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, put_in, says_term, terms_say};
use crate::placed::{both, not, present, term};
#[cfg(verus_keep_ghost)]
use crate::told::{there, true_when, worth};

use super::super::Lowerer;
#[cfg(verus_keep_ghost)]
use super::super::meaning::texts::{charset_of, spaced};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
use super::super::texts::chosen_if;
#[cfg(verus_keep_ghost)]
use super::made::lemma_one_string;

/// Says the letters of some words.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// What the module's decoding gives for a value: no value where there is no text, and where it
/// does not decode.
pub open spec fn decoded_as(
    coding: Coding,
    charset: Option<Charset>,
    plus: bool,
    v: Value,
) -> Value {
    match as_text(v) {
        None => Value::Missing,
        Some(s) => match decoded(
            coding,
            charset,
            if plus {
                spaced(s)
            } else {
                s
            },
        ) {
            Some(t) => Value::Str(t),
            None => Value::Missing,
        },
    }
}

/// The space for a plus, as the module writes it.
proof fn lemma_spaced(s: Text)
    ensures
        s.map_values(
            |c: char|
                if c == '+' {
                    ' '
                } else {
                    c
                },
        ) == spaced(s),
{
    assert(s.map_values(
        |c: char|
            if c == '+' {
                ' '
            } else {
                c
            },
    ) =~= spaced(s));
}

/// The words of the options are read as they are.
proof fn lemma_plus_space()
    ensures
        form::option::<Plus>(formal::Json::Str("space"@)) == Some(means::Choice::Set(Plus::Space)),
{
    reveal_strlit("space");
    reveal_strlit("keep");
    lemma_word(Plus::Space, formal::Json::Str("space"@));
}

/// `url_decode` with its plus read as a space, of one string.
pub proof fn lemma_url_out(e: Env, v: Value)
    requires
        one_string(v),
    ensures
        comes_out(
            e,
            means::Function::UrlDecode {
                plus: means::Choice::Set(Plus::Space),
                on_fail: means::Choice::Set(OnUrlFail::Missing),
                charset: None,
            },
            seq![v],
            decoded_as(Coding::Url, None, true, v),
        ),
{
    let f = means::Function::UrlDecode {
        plus: means::Choice::Set(Plus::Space),
        on_fail: means::Choice::Set(OnUrlFail::Missing),
        charset: None,
    };
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, seq![v], false, inner) == Ok::<Value, Stop>(
            decoded_as(Coding::Url, None, true, v),
        ) by {
        lemma_one_string(e, f, v, inner);
        if !(v is Missing) {
            reveal(function);
            let s = as_text(v)->0;
            assert(group_text(as_text(seq![v][0])) == s);
            assert(taken(e, means::Choice::Set(Plus::Space)) == Plus::Space);
            assert(taken(e, means::Choice::Set(OnUrlFail::Missing)) == OnUrlFail::Missing);
            lemma_spaced(s);
        }
    }
}

/// A `url_decode` call with its plus read as a space is that function of its arguments.
pub proof fn lemma_url_node(first: formal::Json, r: Term, args: Seq<Term>)
    requires
        first == call_json("url_decode"@, each(args)),
        put_in(first, "plus"@, formal::Json::Str("space"@), r.formal()),
    ensures
        made_call(
            r,
            means::Function::UrlDecode {
                plus: means::Choice::Set(Plus::Space),
                on_fail: means::Choice::Set(OnUrlFail::Missing),
                charset: None,
            },
            args,
        ),
{
    letters!["plus" "call" "args" "lists" "field" "const" "row" "url_decode" "on_fail" "charset" "space"];
    lemma_plus_space();
    lemma_calls("url_decode"@, each(args));
    lemma_option(
        first,
        "url_decode"@,
        each(args),
        "plus"@,
        formal::Json::Str("space"@),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::UrlDecode {
        plus: means::Choice::Set(Plus::Space),
        on_fail: means::Choice::Set(OnUrlFail::Missing),
        charset: None,
    }) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "url_decode"@, each(args), x);
        reveal(form::function_form);
        reveal(form::url_decode_form);
    }
}

/// A `url_decode` of one term is worth the decoding of its value.
pub proof fn lemma_url_worth(first: formal::Json, r: Term, arg: Term, w: World, at: Scope, v: Value)
    requires
        first == call_json("url_decode"@, each(seq![arg])),
        put_in(first, "plus"@, formal::Json::Str("space"@), r.formal()),
        worth(w, arg, at, v),
        one_string(v),
    ensures
        worth(w, r, at, decoded_as(Coding::Url, None, true, v)),
{
    lemma_url_node(first, r, seq![arg]);
    lemma_url_out(w.env, v);
    assert forall|i: int| 0 <= i < seq![arg].len() implies worth(
        w,
        #[trigger] seq![arg][i],
        at,
        seq![v][i],
    ) by {}
    lemma_call_worth(
        w,
        r,
        means::Function::UrlDecode {
            plus: means::Choice::Set(Plus::Space),
            on_fail: means::Choice::Set(OnUrlFail::Missing),
            charset: None,
        },
        seq![arg],
        at,
        seq![v],
        decoded_as(Coding::Url, None, true, v),
    );
}

/// The words of a charset are read as they are, for the names a page has.
proof fn lemma_charset_named(name: Text, charset: Charset)
    requires
        charset_of(name) == Some(charset),
    ensures
        form::a_charset(formal::Json::Str(name)) == Some(charset),
{
    letters!["UTF-8" "ISO-8859-1" "UTF-16BE" "UTF-16LE"];
    reveal(form::a_charset);
}

/// `base64_decode` or `hex_decode` of one string in a charset.
pub proof fn lemma_coded_out(e: Env, coding: Coding, f: means::Function, charset: Charset, v: Value)
    requires
        one_string(v),
        coding is Base64 && f == (means::Function::Base64Decode {
            on_fail: means::Choice::Set(OnFail::Missing),
            charset: Some(charset),
        }) || coding is Hex && f == (means::Function::HexDecode {
            on_fail: means::Choice::Set(OnFail::Missing),
            charset: Some(charset),
        }),
    ensures
        comes_out(e, f, seq![v], decoded_as(coding, Some(charset), false, v)),
{
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, seq![v], false, inner) == Ok::<Value, Stop>(
            decoded_as(coding, Some(charset), false, v),
        ) by {
        lemma_one_string(e, f, v, inner);
        if !(v is Missing) {
            reveal(function);
            let s = as_text(v)->0;
            assert(group_text(as_text(seq![v][0])) == s);
            assert(taken(e, means::Choice::Set(OnFail::Missing)) == OnFail::Missing);
        }
    }
}

/// The one function that decodes in this coding.
pub open spec fn decoder(coding: Coding, charset: Charset) -> means::Function {
    if coding is Base64 {
        means::Function::Base64Decode {
            on_fail: means::Choice::Set(OnFail::Missing),
            charset: Some(charset),
        }
    } else {
        means::Function::HexDecode {
            on_fail: means::Choice::Set(OnFail::Missing),
            charset: Some(charset),
        }
    }
}

/// The name of the call that decodes in this coding.
pub open spec fn decoder_name(coding: Coding) -> Seq<char> {
    if coding is Base64 {
        "base64_decode"@
    } else {
        "hex_decode"@
    }
}

/// A decoding call with its charset is that function of its arguments.
pub proof fn lemma_coded_node(
    first: formal::Json,
    r: Term,
    args: Seq<Term>,
    coding: Coding,
    name: Text,
    charset: Charset,
)
    requires
        coding is Base64 || coding is Hex,
        first == call_json(decoder_name(coding), each(args)),
        put_in(first, "charset"@, formal::Json::Str(name), r.formal()),
        charset_of(name) == Some(charset),
    ensures
        made_call(r, decoder(coding, charset), args),
{
    letters!["charset" "call" "args" "lists" "field" "const" "row" "base64_decode" "hex_decode" "on_fail"];
    lemma_charset_named(name, charset);
    lemma_calls(decoder_name(coding), each(args));
    lemma_option(
        first,
        decoder_name(coding),
        each(args),
        "charset"@,
        formal::Json::Str(name),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == decoder(coding, charset) && terms_say(
        each(args),
        xs,
    )) by {
        let deep = lemma_called(r.formal(), decoder_name(coding), each(args), x);
        reveal(form::function_form);
        reveal(form::base64_decode_form);
        reveal(form::hex_decode_form);
    }
}

/// A decoding call of one term is worth the decoding of its value.
pub proof fn lemma_coded_worth(
    first: formal::Json,
    r: Term,
    arg: Term,
    coding: Coding,
    name: Text,
    charset: Charset,
    w: World,
    at: Scope,
    v: Value,
)
    requires
        coding is Base64 || coding is Hex,
        first == call_json(decoder_name(coding), each(seq![arg])),
        put_in(first, "charset"@, formal::Json::Str(name), r.formal()),
        charset_of(name) == Some(charset),
        worth(w, arg, at, v),
        one_string(v),
    ensures
        worth(w, r, at, decoded_as(coding, Some(charset), false, v)),
{
    lemma_coded_node(first, r, seq![arg], coding, name, charset);
    lemma_coded_out(w.env, coding, decoder(coding, charset), charset, v);
    assert forall|i: int| 0 <= i < seq![arg].len() implies worth(
        w,
        #[trigger] seq![arg][i],
        at,
        seq![v][i],
    ) by {}
    lemma_call_worth(
        w,
        r,
        decoder(coding, charset),
        seq![arg],
        at,
        seq![v],
        decoded_as(coding, Some(charset), false, v),
    );
}

/// A value that is there and decodes to none is the one thing that makes the vendor's answer.
pub proof fn lemma_failed_is_none(
    v: Value,
    d: Value,
    coding: Coding,
    charset: Option<Charset>,
    plus: bool,
)
    requires
        one_string(v),
        d == decoded_as(coding, charset, plus, v),
    ensures
        (there(v) && !there(d)) == (as_text(v) matches Some(s) && decoded(
            coding,
            charset,
            if plus {
                spaced(s)
            } else {
                s
            },
        ) is None),
{
    if let Some(s) = as_text(v) {
        assert(there(v));
        if let Some(t) = decoded(
            coding,
            charset,
            if plus {
                spaced(s)
            } else {
                s
            },
        ) {
            assert(d == Value::Str(t));
            assert(there(d));
        } else {
            assert(d == Value::Missing);
        }
    } else {
        assert(v is Missing);
        assert(d == Value::Missing);
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// The decoded value, or the vendor's answer where the text was there and did not decode.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, x: Value, d: Value, v0: Value|
                #![trigger worth(w, read, s, x), worth(w, decoded, s, d), worth(w, *boxed, s, v0)]
                worth(w, read, s, x) && worth(w, decoded, s, d) && worth(w, *boxed, s, v0) ==> worth(w, r, s,
                    if there(x) && !there(d) { v0 } else { d }),
    )]
    pub(super) fn unless_failed(
        &self,
        read: Term,
        decoded: Term,
        boxed: &Term,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost (tested, decoded_term) = (read, decoded); }
        let again = decoded.again();
        proof_decl! { let ghost copied = again; }
        let here = present(&self.s, read, at);
        let gone = present(&self.s, again, at);
        let nothing = not(&self.s, gone, at);
        proof_decl! { let ghost (here_is, nothing_is) = (here, nothing); }
        let failed = both(&self.s, here, nothing, at);
        let missed = boxed.again();
        proof_decl! { let ghost (when, so, no) = (failed, missed, decoded); }
        let chosen = chosen_if(failed, missed, decoded);
        let r = term(&self.s, chosen, at);
        proof! {
            assert forall|w: World, s: Scope, x: Value, d: Value, v0: Value|
                #![trigger worth(w, tested, s, x), worth(w, decoded_term, s, d), worth(w, *boxed, s, v0)]
                worth(w, tested, s, x) && worth(w, decoded_term, s, d) && worth(w, *boxed, s, v0) implies worth(w, r, s,
                    if there(x) && !there(d) { v0 } else { d }) by {
                assert(copied.formal() == decoded_term.formal());
                assert(worth(w, copied, s, d));
                assert(worth(w, so, s, v0));
                assert(so.formal() == boxed.formal());
                assert(true_when(w, here_is, s, there(x)));
                assert(true_when(w, nothing_is, s, !there(d)));
                assert(true_when(w, when, s, there(x) && !there(d)));
                assert(worth(w, no, s, d));
            }
        }
        r
    }
}
