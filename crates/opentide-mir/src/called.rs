//! What a call gives for its arguments' values (specs/mir.md, "Functions").
//! `list_map` and `list_filter`, which compute a term or a predicate for each
//! element, are computed with the terms.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Stop, each, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{extends, is_base};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_space;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value as Means, one as formal_one};
use opentide_semantics::words::{Case, Dialect, Kind, NoMatch, OnFail, TextSide};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{DateCount, DatePart, DateUnit};

use crate::arithmetic::{Operation, arithmetic, divide, int};
use crate::as_text::as_text;
use crate::bounds::Unsettled;
use crate::budget::{self, Budget};
use crate::captures::{
    Sought, capture_all, capture_all_named, capture_named, capture_one, replace_matches,
};
use crate::cast::cast;
use crate::converted::{decoding, formatted};
use crate::dates::{date_diff, date_part};
use crate::given::{Ended, Environment, Given, Lacks, alone};
#[cfg(verus_keep_ghost)]
use crate::given::{are_open, given_by, is_fate, lemma_open_both};
use crate::keyed::{again, all_again, one};
use crate::lists::{first_like, list_distinct, list_sort, present, slice};
#[cfg(verus_keep_ghost)]
use crate::members::elements_of;
use crate::members::{
    coalesce, elements, entries, get, list_concat, list_zip, most, ones, some_list, to_json,
    type_name,
};
use crate::module::{CaptureGroup, Choice, Function};
use crate::option::{amount, limit, limit_if, name, word};
use crate::parsed::parse;
use crate::printed::{Layout, format_number};
use crate::read::{Why, read_text};
#[cfg(verus_keep_ghost)]
use crate::real;
use crate::real::{Real, real_call};
use crate::remains::{bin, modulo};
use crate::sized::{Bits, absolute, bits, ceil, floor, power, round, whole};
use crate::sums::list_sum;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{chosen, function_of, option_of};
use crate::well::arity;
#[cfg(verus_keep_ghost)]
use crate::wording::read_of;
use crate::wording::{
    change_case, join_texts, position_in_text, replace_text, reverse, split_text, string,
    substring, text_in, text_length, trim, truncate,
};
#[cfg(verus_keep_ghost)]
use crate::zone::is_clock;
use crate::zone::{Clocks, clock_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::RealFunction;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{function_opens, open_in};

verus! {

/// What a function's own term gives, to the definition: for `bin`, where its
/// bins start.
pub open spec fn is_inner(
    g: Given,
    f: Function,
    origin: Option<Result<Value, Ended>>,
    inner: spec_fn(int, Means) -> Fate<Means>,
) -> bool {
    f matches Function::Bin { origin: Some(_), .. } ==> origin matches Some(start) && forall|
        v: Means,
    |
        is_fate(g, start, #[trigger] inner(0, v))
}

/// Whether this is what a function gives, in every environment that gives
/// these answers.
pub open spec fn is_function(
    g: Given,
    f: Function,
    args: Seq<Means>,
    origin: Option<Result<Value, Ended>>,
    r: Result<Value, Ended>,
) -> bool {
    forall|e: Env, inner: spec_fn(int, Means) -> Fate<Means>|
        extends(e, given_by(g)) && is_inner(g, f, origin, inner) ==> is_fate(
            g,
            r,
            #[trigger] formal::function(e, function_of(f), args, inner),
        )
}

/// Whether a function is `replace` with these options.
pub open(crate) spec fn is_replace(
    f: Function,
    dialect: Choice<Dialect>,
    flags: String,
    case: Choice<Case>,
    first: Choice<bool>,
) -> bool {
    f == Function::Replace { dialect: Some((dialect, flags)), case, first }
}

/// What is behind a reference.
pub open spec fn option_ref(of: Option<&Result<Value, Ended>>) -> Option<Result<Value, Ended>> {
    match of {
        Some(of) => Some(*of),
        None => None,
    }
}

/// The same for a whole call.
pub open spec fn is_call(
    g: Given,
    f: Function,
    args: Seq<Means>,
    each_element: bool,
    origin: Option<Result<Value, Ended>>,
    r: Result<Value, Ended>,
) -> bool {
    forall|e: Env, inner: spec_fn(int, Means) -> Fate<Means>|
        extends(e, given_by(g)) && is_inner(g, f, origin, inner) ==> is_fate(
            g,
            r,
            #[trigger] formal::call(e, function_of(f), args, each_element, inner),
        )
}

} // verus!
/// A root, a logarithm or an angle.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => value_of(r) == number::real_call(real::function_of(f), value_of(*x), value_of(*y)),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
fn real(f: Real, x: &Value, y: &Value, budget: &Budget) -> Result<Value, Ended> {
    match real_call(f, x, y, budget) {
        Ok(v) => Ok(v),
        Err(Unsettled) => Err(Ended::Lacks(Lacks::Budget)),
    }
}

/// What a conversion that failed gives.
#[verus_spec(r =>
    ensures
        match how {
            OnFail::Missing => r == Ok::<Value, Ended>(Value::Missing),
            OnFail::Error => r == Err::<Value, Ended>(Ended::Run),
        },
)]
pub(crate) fn failed(how: OnFail) -> Result<Value, Ended> {
    match how {
        OnFail::Missing => Ok(Value::Missing),
        OnFail::Error => Err(Ended::Run),
    }
}

/// Whether a function takes so many arguments.
#[verus_spec(r =>
    ensures
        r == fits_arity(*f, many as nat),
)]
pub(crate) fn takes(f: &Function, many: usize) -> bool {
    let (least, most) = arity(f);
    least <= many
        && match most {
            Some(most) => many <= most,
            None => true,
        }
}

verus! {

/// Whether [`of_wording`] computes a function.
spec fn is_wording(f: Function) -> bool {
    ||| f is Lower
    ||| f is Upper
    ||| f is Length
    ||| f is Substring
    ||| f is Truncate
    ||| f is Trim
    ||| f is Replace
}

/// Whether [`of_made`] does.
spec fn is_made(f: Function) -> bool {
    ||| f is Cast
    ||| f is Bin
    ||| f is DateDiff
    ||| f is DatePart
}

/// Whether [`of_text`] does.
spec fn is_text(f: Function) -> bool {
    ||| f is Concat
    ||| f is Capture
    ||| f is Split
    ||| f is Join
    ||| f is Reverse
    ||| f is IndexOf
    ||| f is UrlDecode
    ||| f is Base64Decode
    ||| f is HexDecode
    ||| f is Hash
    ||| f is ParseJson
    ||| f is ToJson
}

/// Whether [`of_number`] does.
spec fn is_number(f: Function) -> bool {
    ||| f is Add
    ||| f is Subtract
    ||| f is Multiply
    ||| f is Divide
    ||| f is Modulo
    ||| f is Abs
    ||| f is Floor
    ||| f is Ceil
    ||| f is Sqrt
    ||| f is Log
    ||| f is Pow
    ||| f is Exp
    ||| f is Sin
    ||| f is Cos
    ||| f is Tan
    ||| f is Asin
    ||| f is Acos
    ||| f is Atan
    ||| f is Atan2
    ||| f is Round
    ||| f is BitAnd
    ||| f is BitOr
    ||| f is BitXor
    ||| f is FormatNumber
}

/// Whether it is computed with the terms, for what it holds.
pub open spec fn holds_terms(f: Function) -> bool {
    f is ListMap || f is ListFilter
}

/// Whether so many arguments are as many as a function takes.
pub open spec fn fits_arity(f: Function, many: nat) -> bool {
    let (least, most) = opentide_semantics::formed::arity(function_of(f));
    least <= many && (most matches Some(most) ==> many <= most)
}

/// Whether it writes numbers in a base there is, where it writes any.
pub open spec fn has_base(f: Function) -> bool {
    f matches Function::FormatNumber { base, .. } ==> is_base(base as nat)
}

} // verus!
verus! {

/// What a function takes for its characters, when it names them.
pub open spec fn chars_of(chars: Option<&String>) -> Option<opentide_semantics::value::Text> {
    match chars {
        Some(chars) => Some(chars@),
        None => None,
    }
}

} // verus!
/// A text without the characters at its ends.
#[verus_spec(r =>
    requires
        are_open(*g, open_in(chosen(*side))),
    ensures
        forall|e: Env, args: Seq<Means>, inner: spec_fn(int, Means) -> Fate<Means>|
            extends(e, given_by(*g)) && args.len() > 0 && args[0] == value_of(*v) ==> is_fate(
                *g,
                r,
                #[trigger] formal::function(
                    e,
                    means::Function::Trim { chars: chars_of(chars), side: chosen(*side) },
                    args,
                    inner,
                ),
            ),
)]
fn trimmed(
    g: &Given<'_>,
    v: &Value,
    chars: Option<&String>,
    side: &Choice<TextSide>,
) -> Result<Value, Ended> {
    let named = match chars {
        Some(chars) => Some(chars.as_str()),
        None => None,
    };
    let made = trim(v, named, word(g, side)?);
    proof! {
        reveal(formal::function);
        let asked = chars_of(chars);
        let want = |c: char|
            match asked {
                Some(chars) => chars.contains(c),
                None => unicode_space(c),
            };
        let have = |c: char|
            match named {
                Some(chars) => chars@.contains(c),
                None => unicode_space(c),
            };
        assert(want =~= have);
    }
    Ok(made)
}

/// Where the bins start: the term's value, or else 0 or the epoch.
#[verus_spec(r =>
    ensures
        match (named, origin) {
            (true, Some(Ok(at))) => r matches Ok(r) && value_of(r) == value_of(*at),
            (true, Some(Err(why))) => r matches Err(r) && forall|of: Given, f: Fate<Means>|
                #[trigger] is_fate(of, Err(*why), f) ==> is_fate(of, Err(r), f),
            (true, None) => r is Err,
            (false, _) => r matches Ok(r) && value_of(r) == match formal_one(value_of(*v)) {
                Means::Time(_) => Means::Time(0),
                Means::Duration(_) => Means::Duration(0),
                _ => Means::Int(0),
            },
        },
)]
fn start_of_bins(
    v: &Value,
    named: bool,
    origin: Option<&Result<Value, Ended>>,
) -> Result<Value, Ended> {
    match (named, origin) {
        (true, Some(Ok(at))) => Ok(again(at)),
        (true, Some(Err(why))) => Err(why.again()),
        (true, None) => Err(Ended::Lacks(Lacks::Module)),
        (false, _) => Ok(match one(v) {
            Value::Time(_) => Value::Time(0),
            Value::Duration(_) => Value::Duration(0),
            _ => Value::Int(0),
        }),
    }
}

/// The name of the value's type, as a value.
#[verus_spec(r =>
    ensures
        value_of(r) == Means::Str(formal::type_name(value_of(*v))),
)]
fn named(v: &Value) -> Value {
    let name = type_name(v);
    Value::Str(name.to_owned())
}

/// `replace` with a regular expression.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        are_open(*g, open_in(chosen(*dialect))),
        are_open(*g, open_in(chosen(*case))),
        are_open(*g, open_in(chosen(*first))),
        args@.len() == 3,
    ensures
        forall|f: Function| #[trigger] is_replace(f, *dialect, *flags, *case, *first)
            ==> is_function(*g, f, values_of(*args), None, r),
)]
fn replaced(
    g: &Given<'_>,
    args: &Vec<Value>,
    dialect: &Choice<Dialect>,
    flags: &String,
    case: &Choice<Case>,
    first: &Choice<bool>,
    budget: &Budget,
) -> Result<Value, Ended> {
    proof! {
        reveal(formal::function);
        assert(values_of(*args).len() == args@.len());
        assert(values_of(*args)[0] == value_of(args@[0]));
        assert(values_of(*args)[1] == value_of(args@[1]));
        assert(values_of(*args)[2] == value_of(args@[2]));
    }
    let pattern = string(&text_in(&args[1]));
    let sought = Sought {
        dialect: word(g, dialect)?,
        pattern: pattern.as_str(),
        flags: flags.as_str(),
        case: word(g, case)?,
    };
    replace_matches(&args[0], sought, &args[2], word(g, first)?, budget)
}

/// `capture`.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        are_open(*g, function_opens(function_of(*f))),
        f is Capture,
    ensures
        forall|args: Seq<Means>| args.len() > 0 && args[0] == value_of(*v)
            ==> #[trigger] is_function(*g, *f, args, None, r),
)]
fn captured(g: &Given<'_>, f: &Function, v: &Value, budget: &Budget) -> Result<Value, Ended> {
    let Function::Capture {
        pattern,
        dialect,
        case,
        flags,
        group,
        no_match,
        all,
        max,
    } = f
    else {
        return Ok(Value::Missing);
    };
    proof! {
        reveal(formal::function);
        broadcast use lemma_open_both;
    }
    let sought = Sought {
        dialect: word(g, dialect)?,
        pattern: pattern.as_str(),
        flags: flags.as_str(),
        case: word(g, case)?,
    };
    let empty = matches!(word(g, no_match)?, NoMatch::Empty);
    let whole = CaptureGroup::Number(0);
    let group = match group {
        Some(CaptureGroup::Named) => {
            return if word(g, all)? {
                capture_all_named(v, sought, empty, limit_if(g, max)?, budget)
            } else {
                capture_named(v, sought, empty, budget)
            };
        }
        Some(group) => group,
        None => &whole,
    };
    if word(g, all)? {
        capture_all(v, sought, group, empty, limit_if(g, max)?, budget)
    } else {
        capture_one(v, sought, group, empty, budget)
    }
}

/// The functions of how a text is written, which take options.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        are_open(*g, function_opens(function_of(*f))),
        is_wording(*f),
        f matches Function::Replace { dialect, .. } ==> dialect is None,
        fits_arity(*f, args@.len()),
        args@.len() > 0,
    ensures
        is_function(*g, *f, values_of(*args), None, r),
)]
fn of_wording(g: &Given<'_>, f: &Function, args: &Vec<Value>) -> Result<Value, Ended> {
    let v = &args[0];
    proof! {
        reveal(formal::function);
        reveal_strlit("");
        assert(""@ =~= Seq::empty());
        assert(values_of(*args).len() == args@.len());
        assert(values_of(*args)[0] == value_of(args@[0]));
        assert(args@.len() > 1 ==> values_of(*args)[1] == value_of(args@[1]));
        assert(args@.len() > 2 ==> values_of(*args)[2] == value_of(args@[2]));
        broadcast use lemma_open_both;
    }
    match f {
        Function::Lower { case } => Ok(change_case(v, word(g, case)?, false)),
        Function::Upper { case } => Ok(change_case(v, word(g, case)?, true)),
        Function::Length { unit } => Ok(text_length(v, word(g, unit)?)),
        Function::Substring { unit } => {
            let count = if args.len() < 3 { None } else { Some(&args[2]) };
            Ok(substring(v, word(g, unit)?, &args[1], count))
        }
        Function::Truncate { max, unit, past } => {
            Ok(truncate(v, limit(g, max)?, word(g, unit)?, word(g, past)?))
        }
        Function::Trim { chars, side } => trimmed(g, v, chars.as_ref(), side),
        Function::Replace {
            dialect: None,
            case,
            first,
        } => Ok(replace_text(
            v,
            &args[1],
            &args[2],
            word(g, case)?,
            word(g, first)?,
        )),
        _ => Ok(Value::Missing),
    }
}

/// The functions of texts.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        are_open(*g, function_opens(function_of(*f))),
        is_text(*f),
        fits_arity(*f, args@.len()),
        args@.len() > 0,
    ensures
        is_function(*g, *f, values_of(*args), None, r),
)]
fn of_text(
    g: &Given<'_>,
    f: &Function,
    args: &Vec<Value>,
    budget: &Budget,
) -> Result<Value, Ended> {
    let v = &args[0];
    proof! {
        reveal(formal::function);
        reveal_strlit("");
        assert(""@ =~= Seq::empty());
        assert(values_of(*args).len() == args@.len());
        assert(values_of(*args)[0] == value_of(args@[0]));
        assert(args@.len() > 1 ==> values_of(*args)[1] == value_of(args@[1]));
        assert(args@.len() > 2 ==> values_of(*args)[2] == value_of(args@[2]));
    }
    match f {
        Function::Concat { .. } => Ok(join_texts(args, "")),
        Function::Capture { .. } => captured(g, f, v, budget),
        Function::Split => Ok(split_text(v, &args[1])),
        Function::Join => Ok(match as_text(&args[1]) {
            Some(by) => join_texts(&elements(v), by.as_str()),
            None => Value::Missing,
        }),
        Function::Reverse => Ok(reverse(v)),
        Function::IndexOf => Ok(index_of(v, &args[1])),
        Function::Hash { .. }
        | Function::Base64Decode { .. }
        | Function::HexDecode { .. }
        | Function::UrlDecode { .. } => decoding(g, f, args),
        Function::ParseJson { on_fail } => match as_json(v)? {
            Some(v) => Ok(v),
            None => failed(word(g, on_fail)?),
        },
        Function::ToJson => Ok(Value::Str(to_json(v))),
        _ => Ok(Value::Missing),
    }
}

/// "From 0; `missing` when the value is not there."
#[verus_spec(r =>
    ensures
        value_of(r) == match value_of(*v) {
            Means::Str(s) => match opentide_semantics::json::as_text(value_of(*what)) {
                Some(what) => match opentide_semantics::text::find(s, what, 0) {
                    Some(at) => opentide_semantics::number::int_value(at as int),
                    None => Means::Missing,
                },
                None => Means::Missing,
            },
            _ => formal::position_of(
                opentide_semantics::value::listed(value_of(*v)),
                value_of(*what),
                0,
            ),
        },
)]
fn index_of(v: &Value, what: &Value) -> Value {
    if let Value::Str(s) = v {
        return if as_text(what).is_some() {
            position_in_text(s.as_str(), what)
        } else {
            Value::Missing
        };
    }
    match first_like(&elements(v), what) {
        Some(at) => int(i64::try_from(at).ok()),
        None => Value::Missing,
    }
}

/// The value a text writes as JSON; `None` when it writes none that
/// `parse_json` gives. One that nests too deep is not read.
#[verus_spec(r =>
    ensures
        match r {
            Ok(Some(r)) => opentide_semantics::grammar::read_json(read_of(*v)) matches Some(j)
                && opentide_semantics::json::parses(j) && value_of(r)
                == opentide_semantics::json::value_of(j),
            Ok(None) => opentide_semantics::grammar::read_json(read_of(*v)) matches Some(j)
                ==> !opentide_semantics::json::parses(j),
            Err(why) => why == Ended::Lacks(Lacks::Depth),
        },
)]
fn as_json(v: &Value) -> Result<Option<Value>, Ended> {
    let read = match as_text(v) {
        Some(text) => read_text(text.as_str()),
        None => read_text(""),
    };
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::empty());
    }
    match read {
        Ok(j) => Ok(parse(&j)),
        Err(wrong) if matches!(wrong.why, Why::TooDeep) => Err(Ended::Lacks(Lacks::Depth)),
        Err(_) => Ok(None),
    }
}

verus! {

/// The functions whose value often no fraction writes.
pub open(crate) spec fn is_real(f: Function) -> bool {
    f is Pow || f is Sqrt || f is Log || f is Exp || f is Sin || f is Cos || f is Tan || f is Asin
        || f is Acos || f is Atan || f is Atan2
}

/// What each of them gives.
spec fn real_given(f: means::Function, args: Seq<Means>) -> Means {
    match f {
        means::Function::Pow => number::power(args[0], args[1]),
        means::Function::Sqrt => number::real_call(RealFunction::Sqrt, args[0], args[0]),
        means::Function::Log { base: None } => number::real_call(
            RealFunction::Ln,
            args[0],
            args[0],
        ),
        means::Function::Log { base: Some(base) } => number::real_call(
            RealFunction::Log,
            args[0],
            base,
        ),
        means::Function::Exp => number::real_call(RealFunction::Exp, args[0], args[0]),
        means::Function::Sin => number::real_call(RealFunction::Sin, args[0], args[0]),
        means::Function::Cos => number::real_call(RealFunction::Cos, args[0], args[0]),
        means::Function::Tan => number::real_call(RealFunction::Tan, args[0], args[0]),
        means::Function::Asin => number::real_call(RealFunction::Asin, args[0], args[0]),
        means::Function::Acos => number::real_call(RealFunction::Acos, args[0], args[0]),
        means::Function::Atan => number::real_call(RealFunction::Atan, args[0], args[0]),
        _ => number::real_call(RealFunction::Atan2, args[0], args[1]),
    }
}

/// It is what the definition gives.
broadcast proof fn lemma_real_given(
    e: Env,
    f: means::Function,
    args: Seq<Means>,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    requires
        f is Pow || f is Sqrt || f is Log || f is Exp || f is Sin || f is Cos || f is Tan
            || f is Asin || f is Acos || f is Atan || f is Atan2,
    ensures
        #[trigger] formal::function(e, f, args, inner) == Ok::<Means, Stop>(real_given(f, args)),
{
    reveal(formal::function);
}

} // verus!
/// Roots, logarithms, powers and angles.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_real(*f),
        fits_arity(*f, args@.len()),
        args@.len() > 0,
    ensures
        is_function(*g, *f, values_of(*args), None, r),
)]
fn of_real(
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proof reads it")
    )]
    g: &Given<'_>,
    f: &Function,
    args: &Vec<Value>,
    budget: &Budget,
) -> Result<Value, Ended> {
    let v = &args[0];
    proof! {
        broadcast use lemma_real_given;
        assert(values_of(*args).len() == args@.len());
        assert(values_of(*args)[0] == value_of(args@[0]));
        assert(args@.len() > 1 ==> values_of(*args)[1] == value_of(args@[1]));
    }
    match f {
        Function::Pow => match power(v, &args[1]) {
            Some(v) => Ok(v),
            None => real(Real::Pow, v, &args[1], budget),
        },
        Function::Sqrt => real(Real::Sqrt, v, v, budget),
        Function::Log { base: None } => real(Real::Ln, v, v, budget),
        Function::Log { base: Some(base) } => real(Real::Log, v, base, budget),
        Function::Exp => real(Real::Exp, v, v, budget),
        Function::Sin => real(Real::Sin, v, v, budget),
        Function::Cos => real(Real::Cos, v, v, budget),
        Function::Tan => real(Real::Tan, v, v, budget),
        Function::Asin => real(Real::Asin, v, v, budget),
        Function::Acos => real(Real::Acos, v, v, budget),
        Function::Atan => real(Real::Atan, v, v, budget),
        Function::Atan2 => real(Real::Atan2, v, &args[1], budget),
        // `is_real` has no other.
        _ => Err(Ended::Lacks(Lacks::Module)),
    }
}

/// The functions of numbers.
#[verus_verify(spinoff_prover, rlimit(60))]
#[verus_spec(r =>
    requires
        are_open(*g, function_opens(function_of(*f))),
        is_number(*f),
        fits_arity(*f, args@.len()),
        args@.len() > 0,
        has_base(*f),
    ensures
        is_function(*g, *f, values_of(*args), None, r),
)]
fn of_number(
    g: &Given<'_>,
    f: &Function,
    args: &Vec<Value>,
    budget: &Budget,
) -> Result<Value, Ended> {
    let v = &args[0];
    proof! {
        reveal(formal::function);
        assert(values_of(*args).len() == args@.len());
        assert(values_of(*args)[0] == value_of(args@[0]));
        assert(args@.len() > 1 ==> values_of(*args)[1] == value_of(args@[1]));
    }
    match f {
        Function::Add => Ok(arithmetic(Operation::Add, v, &args[1])),
        Function::Subtract => Ok(arithmetic(Operation::Subtract, v, &args[1])),
        Function::Multiply => Ok(arithmetic(Operation::Multiply, v, &args[1])),
        Function::Divide { result } => Ok(divide(v, &args[1], word(g, result)?)),
        Function::Modulo { result } => Ok(modulo(v, &args[1], word(g, result)?)),
        Function::Abs => Ok(absolute(v)),
        Function::Floor => Ok(floor(v)),
        Function::Ceil => Ok(ceil(v)),
        Function::Round { half, digits } => Ok(round(v, word(g, half)?, *digits)),
        Function::BitAnd => Ok(bits(Bits::And, v, &args[1])),
        Function::BitOr => Ok(bits(Bits::Or, v, &args[1])),
        Function::BitXor => Ok(bits(Bits::Xor, v, &args[1])),
        Function::FormatNumber {
            base,
            width,
            decimals,
            case,
            separator,
            negative,
        } => {
            // No other base is read.
            if *base < 2 || *base > 16 {
                return Err(Ended::Lacks(Lacks::Module));
            }
            let separator = match separator {
                Some(by) => Some(by.as_str()),
                None => None,
            };
            #[expect(clippy::cast_possible_truncation, reason = "it is at most 16")]
            let how = Layout {
                base: *base as u32,
                width: *width,
                decimals: *decimals,
                upper: *case,
                separator,
                negative: *negative,
            };
            Ok(format_number(v, &how))
        }
        _ => of_real(g, f, args, budget),
    }
}

/// The clocks of a zone.
#[verus_spec(r =>
    requires
        are_open(*g, open_in(option_of(*zone))),
    ensures
        match r {
            Err(Ended::Lacks(what)) => crate::given::lacking(*g, what),
            Err(_) => false,
            Ok(clock) => (exists|zone: Text| is_clock(zone, clock)) && forall|e: Env| #[trigger]
                extends(e, given_by(*g)) ==> is_clock(taken(e, option_of(*zone)), clock),
        },
)]
pub(crate) fn zone_clock(g: &Given<'_>, zone: &Choice<String>) -> Result<Clocks, Ended> {
    let zone = name(g, zone)?;
    match clock_of(zone.as_str()) {
        Some(clock) => Ok(clock),
        None => Err(Ended::Lacks(Lacks::Zone(zone))),
    }
}

verus! {

/// `bin`, from where its bins start.
broadcast proof fn lemma_bin(
    e: Env,
    width: means::Choice<Means>,
    origin: Option<Box<means::Term>>,
    args: Seq<Means>,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    ensures
        #[trigger] formal::function(e, means::Function::Bin { width, origin }, args, inner)
            == match if origin is Some {
            inner(0, args[0])
        } else {
            Ok(
                match formal_one(args[0]) {
                    Means::Time(_) => Means::Time(0),
                    Means::Duration(_) => Means::Duration(0),
                    _ => Means::Int(0),
                },
            )
        } {
            Ok(origin) => Ok::<Means, Stop>(
                opentide_semantics::number::bin(args[0], taken(e, width), origin),
            ),
            Err(stop) => Err(stop),
        },
{
    reveal(formal::function);
}

/// `date_diff`.
broadcast proof fn lemma_date_diff(
    e: Env,
    unit: DateUnit,
    count: DateCount,
    zone: means::Choice<Text>,
    args: Seq<Means>,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    ensures
        #[trigger] formal::function(e, means::Function::DateDiff { unit, count, zone }, args, inner)
            == Ok::<Means, Stop>(
            match (args[0], args[1]) {
                (Means::Time(a), Means::Time(b)) => Means::Int(
                    formal::date_diff(a, b, unit, count, taken(e, zone)),
                ),
                _ => Means::Missing,
            },
        ),
{
    reveal(formal::function);
}

/// `date_part`.
broadcast proof fn lemma_date_part(
    e: Env,
    part: DatePart,
    zone: means::Choice<Text>,
    args: Seq<Means>,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    ensures
        #[trigger] formal::function(e, means::Function::DatePart { part, zone }, args, inner)
            == Ok::<Means, Stop>(
            match args[0] {
                Means::Time(at) => Means::Int(formal::date_part(at, part, taken(e, zone))),
                _ => Means::Missing,
            },
        ),
{
    reveal(formal::function);
}

} // verus!
/// Where a bin starts.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        are_open(*g, function_opens(function_of(*f))),
        f is Bin,
        fits_arity(*f, args@.len()),
        args@.len() > 0,
        *f matches Function::Bin { origin: Some(_), .. } ==> origin is Some,
        has_base(*f),
    ensures
        is_function(*g, *f, values_of(*args), option_ref(origin), r),
)]
fn binned(
    g: &Given<'_>,
    f: &Function,
    args: &Vec<Value>,
    origin: Option<&Result<Value, Ended>>,
) -> Result<Value, Ended> {
    let v = &args[0];
    proof! {
        broadcast use {lemma_bin};
        assert(values_of(*args).len() == args@.len());
        assert(values_of(*args)[0] == value_of(args@[0]));
        assert(args@.len() > 1 ==> values_of(*args)[1] == value_of(args@[1]));
        assert(args@.len() > 2 ==> values_of(*args)[2] == value_of(args@[2]));
    }
    match f {
        Function::Bin {
            width,
            origin: from,
        } => {
            let start = start_of_bins(v, from.is_some(), origin)?;
            Ok(bin(v, &amount(g, width)?, &start))
        }
        _ => Ok(Value::Missing),
    }
}

/// The parts of dates, and what lies between two.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        are_open(*g, function_opens(function_of(*f))),
        f is DateDiff || f is DatePart,
        fits_arity(*f, args@.len()),
        args@.len() > 0,
    ensures
        is_function(*g, *f, values_of(*args), None, r),
)]
fn dated(g: &Given<'_>, f: &Function, args: &Vec<Value>) -> Result<Value, Ended> {
    let v = &args[0];
    proof! {
        broadcast use {lemma_date_diff, lemma_date_part};
        assert(values_of(*args).len() == args@.len());
        assert(values_of(*args)[0] == value_of(args@[0]));
        assert(args@.len() > 1 ==> values_of(*args)[1] == value_of(args@[1]));
        assert(args@.len() > 2 ==> values_of(*args)[2] == value_of(args@[2]));
    }
    match f {
        Function::DateDiff { unit, count, zone } => {
            let clock = zone_clock(g, zone)?;
            Ok(match (v, &args[1]) {
                (Value::Time(from), Value::Time(to)) => {
                    Value::Int(date_diff(*from, *to, *unit, *count, &clock))
                }
                _ => Value::Missing,
            })
        }
        Function::DatePart { part, zone } => {
            let clock = zone_clock(g, zone)?;
            Ok(match v {
                Value::Time(at) => Value::Int(date_part(*at, *part, &clock)),
                _ => Value::Missing,
            })
        }
        _ => Ok(Value::Missing),
    }
}

/// Conversions, bins and dates.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        are_open(*g, function_opens(function_of(*f))),
        is_made(*f),
        fits_arity(*f, args@.len()),
        args@.len() > 0,
        *f matches Function::Bin { origin: Some(_), .. } ==> origin is Some,
        has_base(*f),
    ensures
        is_function(*g, *f, values_of(*args), option_ref(origin), r),
)]
fn of_made(
    g: &Given<'_>,
    f: &Function,
    args: &Vec<Value>,
    origin: Option<&Result<Value, Ended>>,
) -> Result<Value, Ended> {
    let v = &args[0];
    proof! {
        reveal(formal::function);
        assert(values_of(*args).len() == args@.len());
        assert(values_of(*args)[0] == value_of(args@[0]));
        assert(args@.len() > 1 ==> values_of(*args)[1] == value_of(args@[1]));
        assert(args@.len() > 2 ==> values_of(*args)[2] == value_of(args@[2]));
        broadcast use lemma_open_both;
    }
    match f {
        Function::Cast {
            to,
            on_fail,
            unit,
            fraction,
        } => match cast(v, *to, *unit, word(g, fraction)?) {
            Value::Missing => failed(word(g, on_fail)?),
            made => Ok(made),
        },
        Function::Bin { .. } => binned(g, f, args, origin),
        Function::DateDiff { .. } | Function::DatePart { .. } => dated(g, f, args),
        _ => Ok(Value::Missing),
    }
}

/// The other functions.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        are_open(*g, function_opens(function_of(*f))),
        !is_text(*f),
        !is_wording(*f),
        !is_made(*f),
        !is_number(*f),
        !holds_terms(*f),
        fits_arity(*f, args@.len()),
        args@.len() > 0,
    ensures
        is_function(*g, *f, values_of(*args), None, r),
)]
fn of_other(g: &Given<'_>, f: &Function, args: &Vec<Value>) -> Result<Value, Ended> {
    let v = &args[0];
    proof! {
        reveal(formal::function);
        assert(values_of(*args).len() == args@.len());
        assert(values_of(*args)[0] == value_of(args@[0]));
        assert(args@.len() > 1 ==> values_of(*args)[1] == value_of(args@[1]));
        assert(args@.len() > 2 ==> values_of(*args)[2] == value_of(args@[2]));
    }
    match f {
        Function::FormatTime { .. } | Function::ParseTime { .. } => formatted(g, f, args),
        Function::Get => Ok(get(v, &args[1])),
        Function::Size => Ok(int(i64::try_from(elements(v).len()).ok())),
        Function::ListDistinct => Ok(Value::List(list_distinct(&elements(v)))),
        Function::ListSort => Ok(Value::List(list_sort(&elements(v)))),
        Function::ListSum => Ok(list_sum(&elements(v))),
        Function::ListZip => Ok(Value::List(list_zip(args))),
        Function::Slice => {
            let Some(start) = whole(&args[1]) else {
                return Ok(Value::Missing);
            };
            if args.len() < 3 {
                return Ok(Value::List(slice(&elements(v), start, None)));
            }
            Ok(match whole(&args[2]) {
                Some(count) => Value::List(slice(&elements(v), start, Some(count))),
                None => Value::Missing,
            })
        }
        Function::TypeOf => Ok(named(v)),
        Function::Entries => Ok(entries(v)),
        _ => Ok(Value::Missing),
    }
}

/// What a function gives, whichever it is; `list_map` and `list_filter` are
/// computed with the terms.
#[verus_spec(r =>
    requires
        are_open(*g, function_opens(function_of(*f))),
        !holds_terms(*f),
        fits_arity(*f, args@.len()),
        args@.len() > 0,
        *f matches Function::Bin { origin: Some(_), .. } ==> origin is Some,
        has_base(*f),
    ensures
        is_function(*g, *f, values_of(*args), option_ref(origin), r),
)]
fn function(
    g: &Given<'_>,
    f: &Function,
    args: &Vec<Value>,
    origin: Option<&Result<Value, Ended>>,
    budget: &Budget,
) -> Result<Value, Ended> {
    match f {
        Function::Replace {
            dialect: Some((dialect, flags)),
            case,
            first,
        } => {
            proof! {
                assert(is_replace(*f, *dialect, *flags, *case, *first));
                broadcast use lemma_open_both;
            }
            let r = replaced(g, args, dialect, flags, case, first, budget);
            proof! { assert(is_function(*g, *f, values_of(*args), None, r)); }
            r
        }
        Function::Lower { .. }
        | Function::Upper { .. }
        | Function::Length { .. }
        | Function::Substring { .. }
        | Function::Truncate { .. }
        | Function::Trim { .. }
        | Function::Replace { .. } => of_wording(g, f, args),
        Function::Cast { .. }
        | Function::Bin { .. }
        | Function::DateDiff { .. }
        | Function::DatePart { .. } => of_made(g, f, args, origin),
        Function::Concat { .. }
        | Function::Capture { .. }
        | Function::Split
        | Function::Join
        | Function::Reverse
        | Function::IndexOf
        | Function::UrlDecode { .. }
        | Function::Base64Decode { .. }
        | Function::HexDecode { .. }
        | Function::Hash { .. }
        | Function::ParseJson { .. }
        | Function::ToJson => of_text(g, f, args, budget),
        Function::Add
        | Function::Subtract
        | Function::Multiply
        | Function::Divide { .. }
        | Function::Modulo { .. }
        | Function::Abs
        | Function::Floor
        | Function::Ceil
        | Function::Sqrt
        | Function::Log { .. }
        | Function::Pow
        | Function::Exp
        | Function::Sin
        | Function::Cos
        | Function::Tan
        | Function::Asin
        | Function::Acos
        | Function::Atan
        | Function::Atan2
        | Function::Round { .. }
        | Function::BitAnd
        | Function::BitOr
        | Function::BitXor
        | Function::FormatNumber { .. } => of_number(g, f, args, budget),
        _ => of_other(g, f, args),
    }
}

verus! {

/// What one element of the first argument gives.
pub open spec fn element(
    e: Env,
    f: means::Function,
    args: Seq<Means>,
    inner: spec_fn(int, Means) -> Fate<Means>,
) -> spec_fn(int) -> Fate<Means> {
    let items = args[0]->List_0;
    |i: int|
        if formal_one(items[i]) is Missing || formal_one(items[i]) is List {
            Ok(Means::Missing)
        } else {
            formal::function(e, f, args.update(0, formal_one(items[i])), inner)
        }
}

/// What the elements give together.
pub open spec fn by_element(
    e: Env,
    f: means::Function,
    args: Seq<Means>,
    inner: spec_fn(int, Means) -> Fate<Means>,
) -> Fate<Means> {
    match each(args[0]->List_0.len(), element(e, f, args, inner)) {
        Err(stop) => Err(stop),
        Ok(found) => Ok(Means::List(formal::present(elements_of(found)))),
    }
}

/// What is left to compute of a call.
pub(crate) enum Ready {
    /// Nothing: this is its value.
    Done(Value),
    /// The function's own value for these arguments.
    Whole(Vec<Value>),
    /// The same for each element of the first of them.
    Each(Vec<Value>),
}

/// What a call gives when this is left to compute of it.
pub open(crate) spec fn left_of(
    left: Ready,
    e: Env,
    f: means::Function,
    inner: spec_fn(int, Means) -> Fate<Means>,
) -> Fate<Means> {
    match left {
        Ready::Done(v) => Ok(value_of(v)),
        Ready::Whole(args) => formal::function(e, f, values_of(args), inner),
        Ready::Each(args) => by_element(e, f, values_of(args), inner),
    }
}

/// Whether that is what is left, where the call has a value at all.
pub open(crate) spec fn is_ready(
    e: Env,
    f: means::Function,
    args: Seq<Means>,
    each_element: bool,
    inner: spec_fn(int, Means) -> Fate<Means>,
    left: Ready,
) -> bool {
    formal::origin_given(f, inner) is Some || formal::call(e, f, args, each_element, inner)
        == left_of(left, e, f, inner)
}

/// Where one of the first `k` fails the run, all of them fail it the same way.
pub proof fn lemma_each_stops<T>(n: nat, f: spec_fn(int) -> Fate<T>, k: nat)
    requires
        k <= n,
        each(k, f) is Err,
        !(each(k, f)->Err_0 is Row),
    ensures
        each(n, f) == each(k, f),
    decreases n,
{
    if k < n {
        lemma_each_stops((n - 1) as nat, f, k);
    }
}

} // verus!
/// Whether a function reads a list as a list.
#[verus_spec(r =>
    ensures
        r == formal::reads_lists(function_of(*f)),
)]
fn reads_lists(f: &Function) -> bool {
    matches!(
        f,
        Function::Coalesce { .. }
            | Function::Least
            | Function::Greatest
            | Function::List
            | Function::Size
            | Function::IndexOf
            | Function::Slice
            | Function::TypeOf
            | Function::ListDistinct
            | Function::ListSort
            | Function::ListSum
            | Function::ListConcat
            | Function::ListZip
            | Function::ListMap { .. }
            | Function::ListFilter { .. }
            | Function::Entries
            | Function::Get
            | Function::ToJson
            | Function::Join
            | Function::Cast { to: Kind::List, .. }
    )
}

/// The arguments, with the text that a missing one prints.
#[verus_spec(r =>
    ensures
        values_of(r) == printed(values_of(*args), prints@),
        r@.len() == args@.len(),
)]
fn printing(args: &Vec<Value>, prints: &String) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> value_of(#[trigger] out@[k]) == if value_of(args@[k]) is Missing {
                Means::Str(prints@)
            } else {
                value_of(args@[k])
            },
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        out.push(match &args[i] {
            Value::Missing => Value::Str(prints.clone()),
            v => again(v),
        });
        i += 1;
    }
    proof! {
        assert(values_of(out) =~= printed(values_of(*args), prints@));
    }
    out
}

/// Whether one of them is `missing`.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < values_of(*of).len() && (#[trigger] values_of(*of)[i]) is Missing,
)]
fn some_missing(of: &Vec<Value>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> !((#[trigger] values_of(*of)[k]) is Missing),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { assert(values_of(*of)[i as int] == value_of(of@[i as int])); }
        if let Value::Missing = &of[i] {
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// Whether a function has rules of its own for a missing argument.
spec fn is_choice(f: means::Function) -> bool {
    ||| f is Coalesce
    ||| f is Least
    ||| f is Greatest
    ||| f is List
    ||| f is ListConcat
}

/// The arguments as a function reads them.
spec fn args_read(f: means::Function, args: Seq<Means>) -> Seq<Means> {
    if formal::reads_lists(f) {
        args
    } else {
        args.map_values(|v: Means| formal_one(v))
    }
}

/// The arguments, with the text that a missing one prints.
spec fn printed(args: Seq<Means>, prints: Text) -> Seq<Means> {
    args.map_values(
        |v: Means|
            if v is Missing {
                Means::Str(prints)
            } else {
                v
            },
    )
}

/// The first value there is.
broadcast proof fn lemma_coalesce(
    e: Env,
    empty: means::Choice<bool>,
    args: Seq<Means>,
    each_element: bool,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    ensures
        #[trigger] formal::call(e, means::Function::Coalesce { empty }, args, each_element, inner)
            == ({
            let empty = taken(e, empty);
            let left = args.filter(
                |v: Means| !(v is Missing) && !(empty && v == Means::Str(Seq::empty())),
            );
            Ok::<Means, Stop>(
                if left.len() == 0 {
                    Means::Missing
                } else {
                    left[0]
                },
            )
        }),
{
    reveal(formal::call);
    assert(args.filter(
        |v: Means| !(v is Missing) && !(taken(e, empty) && v == Means::Str(Seq::empty())),
    ) == ({
        let empty = taken(e, empty);
        args.filter(|v: Means| !(v is Missing) && !(empty && v == Means::Str(Seq::empty())))
    })) by {
        let empty_of = taken(e, empty);
        assert((|v: Means| !(v is Missing) && !(taken(e, empty) && v == Means::Str(Seq::empty())))
            =~= (|v: Means| !(v is Missing) && !(empty_of && v == Means::Str(Seq::empty()))));
    }
}

/// The least or the greatest.
broadcast proof fn lemma_most(
    e: Env,
    f: means::Function,
    args: Seq<Means>,
    each_element: bool,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    requires
        f is Least || f is Greatest,
    ensures
        #[trigger] formal::call(e, f, args, each_element, inner) == ({
            let left = formal::present(args.map_values(|v: Means| formal_one(v)));
            Ok::<Means, Stop>(
                if formal::some_list(left, 0) {
                    Means::Missing
                } else {
                    formal::extreme(left, f is Greatest)
                },
            )
        }),
{
    reveal(formal::call);
    assert(formal::reads_lists(f));
}

/// The lists that are made of arguments.
broadcast proof fn lemma_listed(
    e: Env,
    f: means::Function,
    args: Seq<Means>,
    each_element: bool,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    requires
        f is List || f is ListConcat,
    ensures
        #[trigger] formal::call(e, f, args, each_element, inner) == Ok::<Means, Stop>(
            Means::List(
                formal::present(
                    if f is List {
                        args
                    } else {
                        elements_of(args)
                    },
                ),
            ),
        ),
{
    reveal(formal::call);
}

/// Every other function.
broadcast proof fn lemma_others(
    e: Env,
    f: means::Function,
    args: Seq<Means>,
    each_element: bool,
    inner: spec_fn(int, Means) -> Fate<Means>,
)
    requires
        !is_choice(f),
    ensures
        #[trigger] formal::call(e, f, args, each_element, inner) == ({
            let args = match f {
                means::Function::Concat { missing } if taken(e, missing) != "spread"@ => printed(
                    args_read(f, args),
                    taken(e, missing),
                ),
                _ => args_read(f, args),
            };
            if let Some(given) = formal::origin_given(f, inner) {
                given
            } else if formal::some_missing(args) {
                Ok(Means::Missing)
            } else if formal::reads_lists(f) || !formal::some_list(args, 0) {
                formal::function(e, f, args, inner)
            } else if each_element && args[0] is List && !formal::some_list(args, 1) {
                by_element(e, f, args, inner)
            } else {
                Ok(Means::Missing)
            }
        }),
{
    reveal(formal::call);
}

} // verus!
/// The value of a function that has rules of its own for a missing argument.
#[verus_spec(r =>
    requires
        are_open(*g, function_opens(function_of(*f))),
        is_choice(function_of(*f)),
    ensures
        match r {
            Err(why) => why matches Ended::Lacks(what) && crate::given::lacking(*g, what),
            Ok(v) => forall|e: Env, each_element: bool, inner: spec_fn(int, Means) -> Fate<Means>|
                extends(e, given_by(*g)) ==> #[trigger] formal::call(
                    e,
                    function_of(*f),
                    values_of(*args),
                    each_element,
                    inner,
                ) == Ok::<Means, Stop>(value_of(v)),
        },
)]
fn choice(g: &Given<'_>, f: &Function, args: &Vec<Value>) -> Result<Value, Ended> {
    proof! { broadcast use {lemma_coalesce, lemma_most, lemma_listed}; }
    match f {
        Function::Coalesce { empty } => Ok(coalesce(args, word(g, empty)?)),
        Function::Least => Ok(most(args, false)),
        Function::Greatest => Ok(most(args, true)),
        Function::List => Ok(Value::List(present(args))),
        _ => Ok(Value::List(list_concat(args))),
    }
}

/// What is left to compute of a call once its arguments are looked at.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        are_open(*g, function_opens(function_of(*f))),
    ensures
        match r {
            Err(why) => why matches Ended::Lacks(what) && crate::given::lacking(*g, what),
            Ok(left) => {
                &&& forall|e: Env, inner: spec_fn(int, Means) -> Fate<Means>|
                    extends(e, given_by(*g)) ==> #[trigger] is_ready(
                        e,
                        function_of(*f),
                        values_of(*args),
                        each_element,
                        inner,
                        left,
                    )
                &&& match left {
                    Ready::Done(_) => true,
                    Ready::Whole(made) => made@.len() == args@.len(),
                    Ready::Each(made) => {
                        &&& made@.len() == args@.len()
                        &&& made@.len() > 0
                        &&& made@[0] is List
                        &&& !formal::reads_lists(function_of(*f))
                    },
                }
            },
        },
)]
pub(crate) fn ready(
    g: &Given<'_>,
    f: &Function,
    args: &Vec<Value>,
    each_element: bool,
) -> Result<Ready, Ended> {
    if matches!(
        f,
        Function::Coalesce { .. }
            | Function::Least
            | Function::Greatest
            | Function::List
            | Function::ListConcat
    ) {
        return Ok(Ready::Done(choice(g, f, args)?));
    }
    proof! { broadcast use lemma_others; }
    let made = args_of(f, args);
    let made = match f {
        Function::Concat { missing } => {
            let prints = name(g, missing)?;
            if prints.as_str() == "spread" {
                made
            } else {
                printing(&made, &prints)
            }
        }
        _ => made,
    };
    if some_missing(&made) {
        return Ok(Ready::Done(Value::Missing));
    }
    if reads_lists(f) || !some_list(&made, 0) {
        return Ok(Ready::Whole(made));
    }
    proof! {
        assert(made@.len() > 0);
        assert(values_of(made)[0] == value_of(made@[0]));
    }
    if each_element && !some_list(&made, 1) {
        proof! {
            let i = choose|i: int| 0 <= i < values_of(made).len() && (#[trigger] values_of(made)[i]) is List;
            assert(i == 0);
        }
        return Ok(Ready::Each(made));
    }
    Ok(Ready::Done(Value::Missing))
}

/// The arguments as a function reads them.
#[verus_spec(r =>
    ensures
        values_of(r) == args_read(function_of(*f), values_of(*args)),
        r@.len() == args@.len(),
)]
fn args_of(f: &Function, args: &Vec<Value>) -> Vec<Value> {
    if reads_lists(f) {
        all_again(args)
    } else {
        ones(args)
    }
}

/// What a function gives for each element of its first argument.
#[expect(
    clippy::too_many_lines,
    reason = "one loop, and what each way out of it proves"
)]
#[verus_spec(r =>
    requires
        are_open(*g, function_opens(function_of(*f))),
        !holds_terms(*f),
        fits_arity(*f, args@.len()),
        args@.len() > 0,
        args@[0] is List,
        *f matches Function::Bin { origin: Some(_), .. } ==> origin is Some,
        has_base(*f),
    ensures
        forall|e: Env, inner: spec_fn(int, Means) -> Fate<Means>|
            extends(e, given_by(*g)) && is_inner(*g, *f, option_ref(origin), inner) ==> is_fate(
                *g,
                r,
                #[trigger] by_element(e, function_of(*f), values_of(*args), inner),
            ),
)]
fn on_elements(
    g: &Given<'_>,
    f: &Function,
    args: &Vec<Value>,
    origin: Option<&Result<Value, Ended>>,
    budget: &Budget,
) -> Result<Value, Ended> {
    let mut now = all_again(args);
    let items = match &args[0] {
        Value::List(all) => all_again(all),
        _ => Vec::new(),
    };
    proof_decl! {
        let ghost whole = values_of(*args);
        let ghost of = function_of(*f);
    }
    proof! {
        assert(whole[0] == value_of(args@[0]));
        assert(whole[0]->List_0 == values_of(items));
    }
    let mut found: Vec<Value> = Vec::new();
    let mut gone = false;
    let mut i = 0;
    proof! {
        assert(values_of(found) =~= Seq::empty());
        assert forall|k: int| 1 <= k < whole.len() implies value_of(#[trigger] now@[k]) == whole[k] by {
            assert(values_of(now)[k] == value_of(now@[k]));
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            are_open(*g, function_opens(function_of(*f))),
            !holds_terms(*f),
            fits_arity(*f, args@.len()),
            now@.len() > 0,
            now@.len() == whole.len(),
            now@.len() == args@.len(),
            whole == values_of(*args),
            of == function_of(*f),
            whole[0]->List_0 == values_of(items),
            forall|k: int| 1 <= k < whole.len() ==> value_of(#[trigger] now@[k]) == whole[k],
            *f matches Function::Bin { origin: Some(_), .. } ==> origin is Some,
            has_base(*f),
            i <= items@.len(),
            forall|e: Env, inner: spec_fn(int, Means) -> Fate<Means>|
                extends(e, given_by(*g)) && is_inner(*g, *f, option_ref(origin), inner) ==> {
                    let before = #[trigger] each(i as nat, element(e, of, whole, inner));
                    if gone {
                        before is Err && before->Err_0 is Row
                    } else {
                        before == Ok::<Seq<Means>, Stop>(values_of(found))
                    }
                },
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        let item = one(&items[i]);
        proof! { assert(values_of(items)[i as int] == value_of(items@[i as int])); }
        let made = match item {
            Value::Missing | Value::List(_) => Ok(Value::Missing),
            _ => {
                now[0] = again(item);
                proof! { assert(values_of(now) =~= whole.update(0, value_of(*item))); }
                function(g, f, &now, origin, budget)
            }
        };
        proof! {
            assert forall|e: Env, inner: spec_fn(int, Means) -> Fate<Means>|
                extends(e, given_by(*g)) && is_inner(*g, *f, option_ref(origin), inner) implies is_fate(
                    *g,
                    made,
                    #[trigger] element(e, of, whole, inner)(i as int),
                ) by {}
        }
        match made {
            Ok(v) => {
                proof_decl! { let ghost before = values_of(found); }
                found.push(v);
                proof! {
                    assert(values_of(found) =~= before.push(value_of(v)));
                    assert forall|e: Env, inner: spec_fn(int, Means) -> Fate<Means>|
                        extends(e, given_by(*g)) && is_inner(*g, *f, option_ref(origin), inner)
                        implies {
                            let after = #[trigger] each((i + 1) as nat, element(e, of, whole, inner));
                            if gone {
                                after is Err && after->Err_0 is Row
                            } else {
                                after == Ok::<Seq<Means>, Stop>(values_of(found))
                            }
                        } by {
                        assert(each(i as nat, element(e, of, whole, inner)) is Err <==> gone);
                        assert(is_fate(*g, made, element(e, of, whole, inner)(i as int)));
                    }
                }
            }
            // The element's row goes, and a later one may still fail the run.
            Err(Ended::Row) => {
                proof! {
                    assert forall|e: Env, inner: spec_fn(int, Means) -> Fate<Means>|
                        extends(e, given_by(*g)) && is_inner(*g, *f, option_ref(origin), inner)
                        implies {
                            let after = #[trigger] each((i + 1) as nat, element(e, of, whole, inner));
                            after is Err && after->Err_0 is Row
                        } by {
                        assert(each(i as nat, element(e, of, whole, inner)) is Err <==> gone);
                        assert(is_fate(*g, made, element(e, of, whole, inner)(i as int)));
                    }
                }
                gone = true;
            }
            Err(why) => {
                proof! {
                    assert forall|e: Env, inner: spec_fn(int, Means) -> Fate<Means>|
                        extends(e, given_by(*g)) && is_inner(*g, *f, option_ref(origin), inner)
                        implies is_fate(*g, Err(why), #[trigger] by_element(e, of, whole, inner)) by {
                        let at = element(e, of, whole, inner);
                        assert(each(i as nat, at) is Err <==> gone);
                        assert(is_fate(*g, made, at(i as int)));
                        if !(why is Lacks) {
                            assert(each((i + 1) as nat, at) is Err);
                            lemma_each_stops(items@.len(), at, (i + 1) as nat);
                        }
                    }
                }
                return Err(why);
            }
        }
        i += 1;
    }
    if gone {
        return Err(Ended::Row);
    }
    Ok(Value::List(list_concat(&found)))
}

/// The function of no argument: a text of no part.
#[verus_spec(r =>
    requires
        args@.len() == 0,
        fits_arity(*f, 0),
    ensures
        forall|o: Option<Result<Value, Ended>>| #[trigger] is_function(*_g, *f, values_of(*args), o, r),
)]
fn nothing(_g: &Given<'_>, f: &Function, args: &Vec<Value>) -> Result<Value, Ended> {
    proof! {
        reveal(formal::function);
        reveal_strlit("");
        assert(""@ =~= Seq::empty());
    }
    match f {
        Function::Concat { .. } => Ok(join_texts(args, "")),
        _ => Ok(Value::Missing),
    }
}

/// What a call gives. It needs as many arguments as the function takes, and for
/// a function with a base, one of 2, 8, 10 or 16.
#[verus_spec(r =>
    requires
        !holds_terms(*f),
        *f matches Function::Bin { origin: Some(_), .. } ==> origin is Some,
        has_base(*f),
        fits_arity(*f, args@.len()),
    ensures
        is_call(Given { env: g, module: None, came: None }, *f, values_of(*args), each_element, option_ref(origin), r),
)]
pub fn call(
    g: &Environment,
    f: &Function,
    args: &Vec<Value>,
    each_element: bool,
    origin: Option<&Result<Value, Ended>>,
) -> Result<Value, Ended> {
    let alone = alone(g);
    proof! { reveal(are_open); }
    call_within(&alone, f, args, each_element, origin, &budget::of(g))
}

/// The same, with the steps that are left.
#[verus_spec(r =>
    requires
        are_open(*g, function_opens(function_of(*f))),
        !holds_terms(*f),
        *f matches Function::Bin { origin: Some(_), .. } ==> origin is Some,
        has_base(*f),
        fits_arity(*f, args@.len()),
    ensures
        is_call(*g, *f, values_of(*args), each_element, option_ref(origin), r),
)]
pub(crate) fn call_within(
    g: &Given<'_>,
    f: &Function,
    args: &Vec<Value>,
    each_element: bool,
    origin: Option<&Result<Value, Ended>>,
    budget: &Budget,
) -> Result<Value, Ended> {
    if !takes(f, args.len()) {
        return Err(Ended::Lacks(Lacks::Module));
    }
    // "`origin` is read like an argument, also where the value is `missing`."
    if let (
        Function::Bin {
            origin: Some(_), ..
        },
        Some(start),
    ) = (f, origin)
    {
        let given = match start {
            Ok(at) if matches!(one(at), Value::Missing | Value::List(_)) => {
                Some(Ok(Value::Missing))
            }
            Ok(_) => None,
            Err(why) => Some(Err(why.again())),
        };
        if let Some(given) = given {
            proof! {
                broadcast use lemma_others;
                assert forall|e: Env, inner: spec_fn(int, Means) -> Fate<Means>|
                    extends(e, given_by(*g)) && is_inner(*g, *f, option_ref(origin), inner) implies is_fate(
                    *g,
                    given,
                    #[trigger] formal::call(e, function_of(*f), values_of(*args), each_element, inner),
                ) by {
                    assert(is_fate(*g, *start, inner(0, Means::Missing)));
                }
            }
            return given;
        }
    }
    let left = ready(g, f, args, each_element)?;
    proof! {
        assert forall|e: Env, inner: spec_fn(int, Means) -> Fate<Means>|
            extends(e, given_by(*g)) && is_inner(*g, *f, option_ref(origin), inner) implies #[trigger] formal::call(
            e,
            function_of(*f),
            values_of(*args),
            each_element,
            inner,
        ) == left_of(left, e, function_of(*f), inner) by {
            assert(is_ready(e, function_of(*f), values_of(*args), each_element, inner, left));
            if *f matches Function::Bin { origin: Some(_), .. } {
                assert(is_fate(*g, option_ref(origin)->0, inner(0, Means::Missing)));
            }
        }
    }
    match left {
        Ready::Done(v) => Ok(v),
        Ready::Whole(args) => {
            if args.is_empty() {
                let r = nothing(g, f, &args);
                proof! { assert(is_function(*g, *f, values_of(args), option_ref(origin), r)); }
                r
            } else {
                function(g, f, &args, origin, budget)
            }
        }
        Ready::Each(args) => on_elements(g, f, &args, origin, budget),
    }
}
