//! What is known of an expression before any event is read: what it gives, and what
//! its literals stand for.
//!
//! What is proved: each function gives what `meaning` calls by the same name, but for
//! what reads the catalogue, a unit's name or a text's bytes, which are trusted.
use opentide_mir::{Value as Read, read_number};
use opentide_s1ql::catalog::Catalog;
use opentide_s1ql::reading::{Function, Literal, Math, Over, Part, Says, What};
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
use super::meaning;
use crate::form::{Constant, Duration};
#[cfg(verus_keep_ghost)]
use crate::told::value_in;

/// What a value is known to be.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// A number.
    Number,
    /// A text.
    Text,
    /// `true` or `false`.
    Bool,
    /// A time.
    Time,
}

/// What an operand of arithmetic is known to be.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Side {
    /// Its kind, where a time is a number.
    pub kind: Option<Kind>,
    /// Whether it may be the text `NaN` for what is no number.
    pub nan: bool,
}

/// What a published field holds.
// unproved(library): it reads the catalogue, a table of the crate `opentide_s1ql`
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == meaning::catalogued(name@))]
pub fn catalogued(name: &str) -> Option<Kind> {
    match Catalog::cached().field(name)?.ty.as_str() {
        "number" => Some(Kind::Number),
        "string" => Some(Kind::Text),
        "boolean" => Some(Kind::Bool),
        "timestamp" if name == "timestamp" => Some(Kind::Time),
        _ => None,
    }
}

/// How long the buckets are that a unit of `timebucket` names: `1h`, `5 minutes`.
// unproved(vendor): the units are SentinelOne's
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        meaning::width_of(unit@) == match r { Some(of) => Some(of.0 as int), None => None },
)]
pub fn width(unit: &str) -> Option<Duration> {
    let unit = unit.trim();
    let digits = unit.len() - unit.trim_start_matches(|c: char| c.is_ascii_digit()).len();
    let (number, word) = unit.split_at(digits);
    let number: i64 = if number.is_empty() {
        1
    } else {
        number.parse().ok()?
    };
    let seconds: i64 = match word.trim() {
        "s" | "sec" | "secs" | "second" | "seconds" => 1,
        "m" | "min" | "mins" | "minute" | "minutes" => 60,
        "h" | "hr" | "hrs" | "hour" | "hours" => 3600,
        "d" | "day" | "days" => 86_400,
        _ => return None,
    };
    let length = number.checked_mul(seconds)?.checked_mul(1_000_000_000)?;
    (length > 0).then_some(Duration(length))
}

/// The kind of what is computed with: a time is a number there.
#[verus_spec(r => ensures r == meaning::plain(kind))]
pub const fn plain(kind: Option<Kind>) -> Option<Kind> {
    match kind {
        Some(Kind::Time) => Some(Kind::Number),
        other => other,
    }
}

/// What one of two values is known to be.
#[verus_spec(r => ensures r == meaning::either(a, b))]
fn either(a: Option<Kind>, b: Option<Kind>) -> Option<Kind> {
    match (plain(a), plain(b)) {
        (Some(Kind::Number), Some(Kind::Number)) => Some(Kind::Number),
        (Some(Kind::Text), Some(Kind::Text)) => Some(Kind::Text),
        (Some(Kind::Bool), Some(Kind::Bool)) => Some(Kind::Bool),
        _ => None,
    }
}

/// What a sum is known to be.
#[verus_spec(r => ensures r == meaning::summed(a, b))]
const fn summed(a: Option<Kind>, b: Option<Kind>) -> Option<Kind> {
    match (plain(a), plain(b)) {
        (Some(Kind::Text), _) | (_, Some(Kind::Text)) => Some(Kind::Text),
        (Some(Kind::Number), Some(Kind::Number)) => Some(Kind::Number),
        _ => None,
    }
}

/// What a hunt says of a column.
#[verus_spec(r => ensures r == meaning::held(what))]
pub const fn held(what: Option<What>) -> Option<Kind> {
    match what {
        Some(What::Number) => Some(Kind::Number),
        Some(What::Text) => Some(Kind::Text),
        Some(What::Bool) => Some(Kind::Bool),
        Some(What::Time) => Some(Kind::Time),
        None => None,
    }
}

/// The width of a `timebucket` of a time.
#[verus_spec(r =>
    ensures
        meaning::bucketed(args@, first) == match r { Some(of) => Some(of.0 as int), None => None },
)]
pub fn bucketed(args: &[Part], first: Option<Kind>) -> Option<Duration> {
    let unit = match args {
        [unit] => unit,
        [_, unit] if matches!(first, Some(Kind::Time)) => unit,
        _ => return None,
    };
    match &unit.says {
        Says::Literal(Literal::Text(unit)) => width(unit),
        _ => None,
    }
}

/// What a call is known to give.
#[verus_spec(r => ensures r == meaning::kind_of_call(f, args@, first, second))]
fn kind_of_call(
    f: Function,
    args: &[Part],
    first: Option<Kind>,
    second: Option<Kind>,
) -> Option<Kind> {
    match f {
        Function::Abs
        | Function::Ceiling
        | Function::Floor
        | Function::Sqrt
        | Function::Exp
        | Function::Ln
        | Function::Log
        | Function::Pow
        | Function::Len
        | Function::Number
        | Function::Start
        | Function::End
        | Function::Span
        | Function::Percent
        | Function::Size
        | Function::ListSum
        | Function::ListMean
        | Function::ListMin
        | Function::ListMax => Some(Kind::Number),
        Function::Lower
        | Function::Upper
        | Function::Trim
        | Function::TrimStart
        | Function::TrimEnd
        | Function::Substr
        | Function::Replace
        | Function::Join
        | Function::ToJson
        | Function::Text => Some(Kind::Text),
        Function::Bool
        | Function::IsEmpty
        | Function::IsBlank
        | Function::IsIp
        | Function::IsIpv4
        | Function::IsIpv6
        | Function::InSubnet
        | Function::IsRfc1918
        | Function::Has
        | Function::IsRfc4193 => Some(Kind::Bool),
        Function::Min | Function::Max => {
            if args.len() == 2 {
                either(first, second)
            } else {
                None
            }
        }
        Function::Bucket => {
            if bucketed(args, first).is_some() {
                Some(Kind::Time)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// What an expression is known to give, where it gives something.
#[verus_spec(r =>
    ensures
        r == meaning::kind_of(*of),
    decreases *of,
)]
pub fn kind_of(of: &Part) -> Option<Kind> {
    match &of.says {
        Says::All(_) | Says::Not(_) | Says::Compare(..) | Says::Pattern(_) => Some(Kind::Bool),
        Says::Any(parts) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    of.says == Says::Any(*parts),
                    i <= parts@.len(),
                    forall|k: int| 0 <= k < i ==> meaning::kind_of(#[trigger] parts[k]) == Some(Kind::Bool),
                decreases parts@.len() - i,
            ))]
            while i < parts.len() {
                if !matches!(kind_of(&parts[i]), Some(Kind::Bool)) {
                    proof! {
                        assert(meaning::kind_of(parts[i as int]) != Some(Kind::Bool));
                    }
                    return None;
                }
                i += 1;
            }
            Some(Kind::Bool)
        }
        Says::Minus(_) => Some(Kind::Number),
        Says::Math(a, Math::Plus, b) => summed(kind_of(a), kind_of(b)),
        Says::Math(..) => Some(Kind::Number),
        Says::Choose(_, a, b) => either(kind_of(a), kind_of(b)),
        Says::Call(f, _, args) => {
            let first = if args.is_empty() {
                None
            } else {
                kind_of(&args[0])
            };
            let second = if args.len() > 1 {
                kind_of(&args[1])
            } else {
                None
            };
            kind_of_call(*f, args.as_slice(), first, second)
        }
        Says::Field(name) => catalogued(name),
        Says::Column(_, is) => held(is.what),
        Says::Either(_, a, b) => either(kind_of(a), kind_of(b)),
        Says::Over(Over::Any | Over::All, ..) => Some(Kind::Bool),
        Says::Literal(Literal::Text(_)) => Some(Kind::Text),
        Says::Literal(Literal::Number(_)) => Some(Kind::Number),
        Says::Literal(Literal::Bool(_)) => Some(Kind::Bool),
        _ => None,
    }
}

/// Whether an expression may give the text `NaN` for what is no number.
#[verus_spec(r =>
    ensures
        r == meaning::maybe_nan(*of),
    decreases *of,
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub fn maybe_nan(of: &Part) -> bool {
    match &of.says {
        Says::Minus(_)
        | Says::Call(
            Function::Number
            | Function::ListSum
            | Function::ListMean
            | Function::ListMin
            | Function::ListMax,
            _,
            _,
        ) => true,
        Says::Math(..) => !matches!(kind_of(of), Some(Kind::Text)),
        Says::Choose(_, a, b) | Says::Either(_, a, b) => maybe_nan(a) || maybe_nan(b),
        // A command may have computed what a column has.
        Says::Column(_, is) => matches!(is.what, None | Some(What::Number)),
        Says::Any(parts) | Says::Call(Function::Min | Function::Max, _, parts) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    of.says == Says::Any(*parts) || (of.says matches Says::Call(f, _, all)
                        && all == *parts && (f is Min || f is Max)),
                    i <= parts@.len(),
                    forall|k: int| 0 <= k < i ==> !meaning::maybe_nan(#[trigger] parts[k]),
                decreases parts@.len() - i,
            ))]
            while i < parts.len() {
                if maybe_nan(&parts[i]) {
                    return true;
                }
                i += 1;
            }
            false
        }
        _ => false,
    }
}

/// What an operand of arithmetic is known to be.
#[verus_spec(r => ensures r == meaning::side(*of))]
pub fn side(of: &Part) -> Side {
    Side {
        kind: plain(kind_of(of)),
        nan: maybe_nan(of),
    }
}

/// Whether an expression is a condition by itself.
#[verus_spec(r => ensures r == meaning::is_condition(*of))]
pub const fn is_condition(of: &Part) -> bool {
    matches!(
        of.says,
        Says::All(_) | Says::Not(_) | Says::Compare(..) | Says::Pattern(_)
    )
}

/// Whether a double is a number, and no infinity.
#[verus_spec(r =>
    ensures
        r == opentide_semantics::number::is_finite(bits),
)]
fn finite(bits: u64) -> bool {
    let r = bits / 0x10_0000_0000_0000 % 2048 != 2047;
    proof! {
        assert(opentide_semantics::value::two_to(52) == 0x10_0000_0000_0000) by (compute);
    }
    r
}

/// The double of these bits.
// unproved(library): the standard library's own
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r.to_bits_spec() == bits,
)]
const fn double(bits: u64) -> f64 {
    f64::from_bits(bits)
}

/// The number that digits write; `None` for one that no double holds.
#[verus_spec(r =>
    ensures
        match (r, meaning::written_number(digits@)) {
            (Some(of), Some(v)) => value_in(of) == Some(v),
            (None, None) => true,
            _ => false,
        },
)]
pub fn number(digits: &str) -> Option<Constant> {
    match read_number(digits)? {
        Read::Int(n) => Some(Constant::Int(n)),
        Read::Real(bits) if finite(bits) => Some(Constant::Real(double(bits))),
        _ => None,
    }
}

/// What a literal stands for.
#[verus_spec(r =>
    ensures
        match (r, meaning::written(*of)) {
            (Some(of), Some(v)) => value_in(of) == Some(v),
            (None, None) => true,
            _ => false,
        },
)]
pub fn written(of: &Literal) -> Option<Constant> {
    match of {
        Literal::Text(text) => Some(Constant::Text(text.clone())),
        Literal::Number(digits) => number(digits),
        Literal::Bool(is) => Some(Constant::Bool(*is)),
        Literal::Null => Some(Constant::Missing),
    }
}

verus! {

/// A text has as many bytes as its characters take.
proof fn lemma_bytes(of: Seq<char>)
    ensures
        opentide_spec::utf8_len(of) == opentide_semantics::function::length(
            of,
            opentide_semantics::words::TextUnit::Byte,
        ),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_bytes(of.drop_last());
    }
}

} // verus!

/// Whether a pattern is longer than `matches` takes.
#[expect(
    clippy::needless_as_bytes,
    reason = "Verus specifies a slice's length, not a str's"
)]
#[verus_spec(r => ensures r == meaning::too_long(pattern@))]
pub fn too_long(pattern: &str) -> bool {
    let count = pattern.as_bytes().len();
    proof! {
        assert(pattern.spec_bytes() == vstd::utf8::encode_utf8(pattern@));
        opentide_spec::lemma_encode_utf8_len(pattern@);
        lemma_bytes(pattern@);
    }
    count > 1000
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_published_field_holds_what_the_catalogue_says() {
        assert_eq!(catalogued("tgt.file.size"), Some(Kind::Number));
        assert_eq!(catalogued("src.process.name"), Some(Kind::Text));
        assert_eq!(catalogued("timestamp"), Some(Kind::Time));
        assert_eq!(
            catalogued("event.login.loginIsSuccessful"),
            Some(Kind::Bool)
        );
        // Only the event's own time is one: no page says how the others are written.
        assert_eq!(catalogued("event.time"), None);
        assert_eq!(catalogued("tgt.file.creation.date"), None);
        assert_eq!(catalogued("no.such.field"), None);
    }

    #[test]
    fn a_unit_of_a_bucket_is_a_number_and_a_word() {
        let hours = |of: &str| width(of).map(|of| of.0);
        let second = hours("1s").unwrap();
        assert_eq!(second, 1_000_000_000);
        assert_eq!(hours("2 sec"), Some(2 * second));
        assert_eq!(hours("minute"), Some(60 * second));
        assert_eq!(hours("1h"), hours("60 minutes"));
        assert_eq!(hours("1h"), Some(3_600 * second));
        assert_eq!(hours("0h"), None);
        assert_eq!(hours("d"), hours("24h"));
        assert_eq!(hours("7 fortnights"), None);
        assert_eq!(hours("99999999999999999999s"), None);
        assert_ne!(hours("1m"), hours("1h"));
    }

    #[test]
    fn a_double_is_its_bits() {
        assert_eq!(double(1.5_f64.to_bits()).to_bits(), 1.5_f64.to_bits());
        assert_eq!(double(1 << 63).to_bits(), (-0.0_f64).to_bits());
        assert!(finite(1.5_f64.to_bits()) && !finite(f64::INFINITY.to_bits()));
        assert!(!finite(f64::NAN.to_bits()));
    }

    #[test]
    fn a_pattern_is_as_long_as_its_bytes() {
        assert!(!too_long(&"a".repeat(1000)));
        assert!(too_long(&"a".repeat(1001)));
        assert!(too_long(&"é".repeat(501)));
    }
}
