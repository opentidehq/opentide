//! What a call of a digest, a decoding or a date in a format gives
//! (specs/mir.md, "Functions").
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::coded::{Coding, decoded};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text as formal_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::function_opens;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as Means};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Algorithm, Charset};
use opentide_semantics::words::{OnFail, OnUrlFail, Plus};

use crate::as_text::as_text;
#[cfg(verus_keep_ghost)]
use crate::called::is_function;
use crate::called::{failed, zone_clock};
use crate::dated::{format_time, parse_time};
use crate::decoded::{base64_decoded, hex_decoded, url_decoded};
use crate::digest::hash;
use crate::given::{Ended, Given};
#[cfg(verus_keep_ghost)]
use crate::given::{are_open, given_by, is_fate, lemma_open_both};
use crate::module::Function;
use crate::option::word;
use crate::read::characters;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{chosen, function_of, option_of};
#[cfg(verus_keep_ghost)]
use crate::wording::read_of;

verus! {

/// The text that `url_decode` reads, a `+` in it being a space.
pub open spec fn spaced(text: Text) -> Text {
    text.map_values(
        |c: char|
            if c == '+' {
                ' '
            } else {
                c
            },
    )
}

/// A digest.
broadcast proof fn lemma_hash(
    e: Env,
    algorithm: Algorithm,
    args: Seq<Means>,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    ensures
        #[trigger] formal::function(e, means::Function::Hash { algorithm }, args, inner) == Ok::<
            Means,
            Stop,
        >(
            Means::Str(
                opentide_semantics::digest::hash(
                    algorithm,
                    formal::group_text(formal_text(args[0])),
                ),
            ),
        ),
{
    reveal(formal::function);
}

/// `base64_decode`.
broadcast proof fn lemma_base64(
    e: Env,
    on_fail: means::Choice<OnFail>,
    charset: Option<Charset>,
    args: Seq<Means>,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    ensures
        #[trigger] formal::function(
            e,
            means::Function::Base64Decode { on_fail, charset },
            args,
            inner,
        ) == match decoded(Coding::Base64, charset, formal::group_text(formal_text(args[0]))) {
            Some(s) => Ok(Means::Str(s)),
            None => formal::failed(taken(e, on_fail)),
        },
{
    reveal(formal::function);
}

/// `hex_decode`.
broadcast proof fn lemma_hex(
    e: Env,
    on_fail: means::Choice<OnFail>,
    charset: Option<Charset>,
    args: Seq<Means>,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    ensures
        #[trigger] formal::function(e, means::Function::HexDecode { on_fail, charset }, args, inner)
            == match decoded(Coding::Hex, charset, formal::group_text(formal_text(args[0]))) {
            Some(s) => Ok(Means::Str(s)),
            None => formal::failed(taken(e, on_fail)),
        },
{
    reveal(formal::function);
}

/// `url_decode`.
broadcast proof fn lemma_url(
    e: Env,
    plus: means::Choice<Plus>,
    on_fail: means::Choice<OnUrlFail>,
    charset: Option<Charset>,
    args: Seq<Means>,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    ensures
        #[trigger] formal::function(
            e,
            means::Function::UrlDecode { plus, on_fail, charset },
            args,
            inner,
        ) == ({
            let text = formal::group_text(formal_text(args[0]));
            let read = if taken(e, plus) is Space {
                spaced(text)
            } else {
                text
            };
            match (decoded(Coding::Url, charset, read), taken(e, on_fail)) {
                (Some(s), _) => Ok(Means::Str(s)),
                (None, OnUrlFail::Keep) => Ok(Means::Str(text)),
                (None, OnUrlFail::Missing) => Ok(Means::Missing),
                (None, OnUrlFail::Error) => Err(Stop::Run),
            }
        }),
{
    reveal(formal::function);
    let text = formal::group_text(formal_text(args[0]));
    assert(spaced(text) =~= text.map_values(
        |c: char|
            if c == '+' {
                ' '
            } else {
                c
            },
    ));
}

/// `format_time`.
broadcast proof fn lemma_format_time(
    e: Env,
    format: Text,
    zone: means::Choice<Text>,
    args: Seq<Means>,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    ensures
        #[trigger] formal::function(e, means::Function::FormatTime { format, zone }, args, inner)
            == Ok::<Means, Stop>(
            match args[0] {
                Means::Time(at) => Means::Str(
                    opentide_semantics::dated::format_time(format, taken(e, zone), at),
                ),
                _ => Means::Missing,
            },
        ),
{
    reveal(formal::function);
}

/// `parse_time`.
broadcast proof fn lemma_parse_time(
    e: Env,
    format: Text,
    zone: means::Choice<Text>,
    on_fail: means::Choice<OnFail>,
    args: Seq<Means>,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    ensures
        #[trigger] formal::function(
            e,
            means::Function::ParseTime { format, zone, on_fail },
            args,
            inner,
        ) == match opentide_semantics::dated::parse_time(
            format,
            taken(e, zone),
            formal::group_text(formal_text(args[0])),
        ) {
            Some(at) if fits(at) => Ok(Means::Time(at)),
            _ => formal::failed(taken(e, on_fail)),
        },
{
    reveal(formal::function);
}

} // verus!
/// The text a function reads of a value, empty when it has none.
#[verus_spec(r =>
    ensures
        r@ == read_of(*v),
)]
fn text_of(v: &Value) -> String {
    match as_text(v) {
        Some(text) => text,
        None => {
            let none = String::new();
            proof! { assert(none@ =~= read_of(*v)); }
            none
        }
    }
}

/// A text with a space for each `+`.
#[verus_spec(r =>
    ensures
        r@ == spaced(s@),
)]
fn with_spaces(s: &str) -> String {
    let letters = characters(s);
    let mut out = String::with_capacity(s.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= letters@.len(),
            letters@ == s@,
            out@ == spaced(s@).take(i as int),
        decreases letters@.len() - i,
    ))]
    while i < letters.len() {
        out.push(if letters[i] == '+' { ' ' } else { letters[i] });
        i += 1;
        proof! { assert(out@ =~= spaced(s@).take(i as int)); }
    }
    proof! { assert(out@ =~= spaced(s@)); }
    out
}

/// What a text that was decoded gives, or one that cannot be.
#[verus_spec(r =>
    ensures
        r == match made {
            Some(s) => Ok::<Value, Ended>(Value::Str(s)),
            None => match how {
                OnFail::Missing => Ok::<Value, Ended>(Value::Missing),
                OnFail::Error => Err::<Value, Ended>(Ended::Run),
            },
        },
)]
fn made_or(made: Option<String>, how: OnFail) -> Result<Value, Ended> {
    match made {
        Some(s) => Ok(Value::Str(s)),
        None => failed(how),
    }
}

/// Digests and decodings.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        are_open(*g, function_opens(function_of(*f))),
        f is Hash || f is Base64Decode || f is HexDecode || f is UrlDecode,
        args@.len() > 0,
    ensures
        is_function(*g, *f, values_of(*args), None, r),
)]
pub(crate) fn decoding(g: &Given<'_>, f: &Function, args: &Vec<Value>) -> Result<Value, Ended> {
    let text = text_of(&args[0]);
    proof! {
        broadcast use {lemma_hash, lemma_base64, lemma_hex, lemma_url, lemma_open_both};
        assert(values_of(*args).len() == args@.len());
        assert(values_of(*args)[0] == value_of(args@[0]));
    }
    match f {
        Function::Hash { algorithm } => Ok(Value::Str(hash(*algorithm, text.as_str()))),
        Function::Base64Decode { on_fail, charset } => {
            let how = word(g, on_fail)?;
            made_or(base64_decoded(*charset, text.as_str()), how)
        }
        Function::HexDecode { on_fail, charset } => {
            let how = word(g, on_fail)?;
            made_or(hex_decoded(*charset, text.as_str()), how)
        }
        Function::UrlDecode {
            plus,
            on_fail,
            charset,
        } => {
            let how = word(g, on_fail)?;
            let made = match word(g, plus)? {
                Plus::Space => url_decoded(*charset, with_spaces(text.as_str()).as_str()),
                Plus::Keep => url_decoded(*charset, text.as_str()),
            };
            match (made, how) {
                (Some(s), _) => Ok(Value::Str(s)),
                (None, OnUrlFail::Keep) => Ok(Value::Str(text)),
                (None, OnUrlFail::Missing) => Ok(Value::Missing),
                (None, OnUrlFail::Error) => Err(Ended::Run),
            }
        }
        _ => Ok(Value::Missing),
    }
}

/// Dates in a format.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        are_open(*g, function_opens(function_of(*f))),
        f is FormatTime || f is ParseTime,
        args@.len() > 0,
    ensures
        is_function(*g, *f, values_of(*args), None, r),
)]
pub(crate) fn formatted(g: &Given<'_>, f: &Function, args: &Vec<Value>) -> Result<Value, Ended> {
    let v = &args[0];
    proof! {
        broadcast use {lemma_format_time, lemma_parse_time, lemma_open_both};
        assert(values_of(*args).len() == args@.len());
        assert(values_of(*args)[0] == value_of(args@[0]));
    }
    match f {
        Function::FormatTime { format, zone } => {
            let clock = zone_clock(g, zone)?;
            Ok(match v {
                Value::Time(at) => Value::Str(format_time(format.as_str(), &clock, *at)),
                _ => Value::Missing,
            })
        }
        Function::ParseTime {
            format,
            zone,
            on_fail,
        } => {
            let clock = zone_clock(g, zone)?;
            let how = word(g, on_fail)?;
            match parse_time(format.as_str(), &clock, text_of(v).as_str()) {
                Some(at) => Ok(Value::Time(at)),
                None => failed(how),
            }
        }
        _ => Ok(Value::Missing),
    }
}
