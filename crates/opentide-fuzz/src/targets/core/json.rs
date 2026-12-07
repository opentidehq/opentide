//! `Json`: what it reads, what it writes, and that a number reads back exactly.
//!
//! Four runs, by the next byte: the input as JSON text; a value drawn from
//! the bytes; a number drawn from the bytes (an `i64`, a `u64`, an `f64`, a
//! run of digits); the input as TOML (`TomlTable`).

use arbitrary::{Result, Unstructured};
use opentide_core::json::{Json, Object, TomlTable};

use crate::input::text;

/// The deepest value the generator draws.
const DEPTH: usize = 5;

pub fn run(u: &mut Unstructured<'_>) -> Result<()> {
    match facet_for(u.arbitrary::<u8>()?) {
        Facet::Parsed => {
            parsed(text(u));
        }
        Facet::Value => {
            let value = value(u, 0)?;
            holds(&value);
        }
        Facet::Numbers => numbers(u)?,
        Facet::Toml => {
            toml_text(text(u));
        }
    }
    Ok(())
}

/// The four runs, by the next byte.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Facet {
    Parsed,
    Value,
    Numbers,
    Toml,
}

/// The run a first byte picks: its remainder by four.
fn facet_for(byte: u8) -> Facet {
    match byte % 4 {
        0 => Facet::Parsed,
        1 => Facet::Value,
        2 => Facet::Numbers,
        _ => Facet::Toml,
    }
}

/// A value from the bytes: every variant, floats that JSON cannot write
/// included, strings of any characters.
fn value(u: &mut Unstructured<'_>, depth: usize) -> Result<Json> {
    let kinds = if depth >= DEPTH { 6 } else { 8 };
    Ok(match u.int_in_range(0..=kinds - 1)? {
        0 => Json::Null,
        1 => Json::Bool(u.arbitrary()?),
        2 => Json::from(u.arbitrary::<i64>()?),
        3 => Json::from(u.arbitrary::<u64>()?),
        4 => Json::from(u.arbitrary::<f64>()?),
        5 => Json::Str(u.arbitrary()?),
        6 => {
            let mut items = Vec::new();
            for _ in 0..u.int_in_range(0..=4)? {
                items.push(value(u, depth + 1)?);
            }
            Json::Array(items)
        }
        _ => {
            let mut object = Object::new();
            for _ in 0..u.int_in_range(0..=4)? {
                // A key drawn twice replaces: the object keeps one of each.
                object.put(u.arbitrary()?, value(u, depth + 1)?);
            }
            Json::Object(object)
        }
    })
}

/// `json` as the text it is written as and read back: a float JSON has no
/// number for (NaN, an infinity) is `null`.
fn as_written(json: &Json) -> Json {
    match json {
        Json::Float(float) if !float.is_finite() => Json::Null,
        Json::Array(items) => Json::Array(items.iter().map(as_written).collect()),
        Json::Object(object) => Json::Object(
            object
                .iter()
                .map(|(key, member)| (key.clone(), as_written(member)))
                .collect(),
        ),
        other => other.clone(),
    }
}

/// A whole number is in its narrowest variant everywhere in `json`: one
/// number, one value.
fn narrowest(json: &Json) {
    match json {
        Json::UInt(number) => assert!(
            *number > i64::MAX as u64,
            "UInt({number}) fits an i64: {json:?}"
        ),
        Json::Array(items) => items.iter().for_each(narrowest),
        Json::Object(object) => object.iter().for_each(|(_, member)| narrowest(member)),
        _ => {}
    }
}

/// What holds of every value: written and read again it is itself (floats
/// JSON cannot write aside), pretty or compact, and a typed read of the
/// value is the typed read of its text.
fn holds(json: &Json) -> String {
    narrowest(json);
    let expected = as_written(json);
    let compact = json.to_compact();
    let back = Json::parse(&compact)
        .unwrap_or_else(|error| panic!("what it wrote does not read: {error}\n{compact}"));
    assert_eq!(back, expected, "compact: {compact}");
    narrowest(&back);
    for indent in [0, 1, 2, 4, 8] {
        let pretty = json.to_pretty(indent);
        let again = Json::parse(&pretty)
            .unwrap_or_else(|error| panic!("pretty ({indent}) does not read: {error}\n{pretty}"));
        assert_eq!(again, expected, "pretty ({indent}): {pretty}");
    }
    match json {
        Json::Str(own) => assert_eq!(json.to_text(), *own),
        other => assert_eq!(other.to_text(), compact),
    }
    // `T::deserialize(&json)` is `serde_json::from_str::<T>(text)`.
    let typed: Json = back
        .deserialize_as()
        .unwrap_or_else(|error| panic!("a typed read as Json: {error}"));
    assert_eq!(typed, back, "a typed read as Json");
    let from_text: serde_json::Value = serde_json::from_str(&compact)
        .unwrap_or_else(|error| panic!("serde_json cannot read what it wrote: {error}"));
    let from_value: serde_json::Value = back
        .deserialize_as()
        .unwrap_or_else(|error| panic!("a typed read as a Value: {error}"));
    assert_eq!(from_value, from_text, "a typed read as a Value: {compact}");
    assert_eq!(Json::from(&from_text), back, "from a Value: {compact}");
    compact
}

/// Text that is JSON is a value that holds, and the two readers agree on
/// whether it is JSON and on what it says.
fn parsed(text: &str) -> bool {
    let ours = Json::parse(text);
    let theirs = serde_json::from_str::<serde_json::Value>(text);
    assert_eq!(
        ours.is_ok(),
        theirs.is_ok(),
        "Json::parse and serde_json disagree on {text:?}: {:?} and {:?}",
        ours.as_ref().err(),
        theirs.as_ref().err()
    );
    let (Ok(json), Ok(value)) = (ours, theirs) else {
        return false;
    };
    assert_eq!(Json::from(&value), json, "from a Value: {text:?}");
    holds(&json);
    true
}

/// A number from the bytes is written as Rust writes it and read back as it
/// was: an `i64` and a `u64` exactly, a finite `f64` to the bit.
fn numbers(u: &mut Unstructured<'_>) -> Result<()> {
    let signed = u.arbitrary::<i64>()?;
    let json = Json::from(signed);
    assert_eq!(json.to_compact(), signed.to_string());
    let back = Json::parse(&json.to_compact()).expect("an integer reads");
    assert_eq!(back, json);
    assert_eq!(back.as_i64(), Some(signed));
    assert_eq!(back.as_u64(), u64::try_from(signed).ok());

    let unsigned = u.arbitrary::<u64>()?;
    let json = Json::from(unsigned);
    assert_eq!(json.to_compact(), unsigned.to_string());
    let back = Json::parse(&json.to_compact()).expect("an integer reads");
    assert_eq!(back, json);
    assert_eq!(back.as_u64(), Some(unsigned));
    assert_eq!(back.as_i64(), i64::try_from(unsigned).ok());
    narrowest(&back);

    let float = f64::from_bits(u.arbitrary::<u64>()?);
    let json = Json::from(float);
    let written = json.to_compact();
    if float.is_finite() {
        match Json::parse(&written) {
            Ok(Json::Float(read)) => assert_eq!(
                read.to_bits(),
                float.to_bits(),
                "{float:?} written {written} reads {read:?}"
            ),
            // A whole number written without a point reads as an integer.
            Ok(Json::Int(read)) => assert_eq!(read as f64, float, "{written}"),
            Ok(Json::UInt(read)) => assert_eq!(read as f64, float, "{written}"),
            other => panic!("{float:?} written {written} reads {other:?}"),
        }
    } else {
        assert_eq!(written, "null", "{float:?}");
    }

    // A run of digits, with a sign and a fraction: an integer is exact in the
    // range it fits and a float beyond it.
    let negative = u.arbitrary::<bool>()?;
    let digits = digit_run(u)?;
    let written = format!("{}{digits}", if negative { "-" } else { "" });
    match (
        serde_json::from_str::<serde_json::Value>(&written),
        Json::parse(&written),
    ) {
        (Ok(_), Ok(json)) => {
            let trimmed = digits.trim_start_matches('0');
            if fits_in_64_bits(negative, trimmed) {
                let magnitude = trimmed.parse::<u128>().unwrap_or(0);
                check_integer(&json, &written, negative, magnitude);
            }
            holds(&json);
        }
        (Err(_), Err(_)) => {}
        (theirs, ours) => panic!("{written}: serde_json {theirs:?}, Json::parse {ours:?}"),
    }
    Ok(())
}

/// One to 24 decimal digits.
fn digit_run(u: &mut Unstructured<'_>) -> Result<String> {
    Ok((0..u.int_in_range(1..=24)?)
        .map(|_| char::from(b'0' + u.int_in_range(0..=9).unwrap_or(0)))
        .collect())
}

/// Whether the digits (leading zeros trimmed), with the sign, are a whole
/// number a 64-bit integer holds: an `i64` when negative, a `u64` otherwise.
fn fits_in_64_bits(negative: bool, trimmed: &str) -> bool {
    trimmed.len() <= 20 && {
        let magnitude = trimmed.parse::<u128>().unwrap_or(0);
        if negative {
            magnitude <= i64::MIN.unsigned_abs().into()
        } else {
            magnitude <= u128::from(u64::MAX)
        }
    }
}

/// What a read of a whole number that fits holds: the integer, exactly (a
/// negative zero is a float: JSON keeps its sign).
fn check_integer(json: &Json, written: &str, negative: bool, magnitude: u128) {
    match json {
        Json::Int(read) => assert_eq!(i128::from(*read), signed_of(negative, magnitude)),
        Json::UInt(read) => assert_eq!(u128::from(*read), magnitude),
        Json::Float(read) if negative && magnitude == 0 => assert_eq!(*read, 0.0),
        other => panic!("{written} fits a 64-bit integer, and reads as {other:?}"),
    }
}

fn signed_of(negative: bool, magnitude: u128) -> i128 {
    let magnitude = i128::try_from(magnitude).unwrap_or(i128::MAX);
    if negative { -magnitude } else { magnitude }
}

/// TOML text read into a value: it holds as any value does.
fn toml_text(text: &str) -> bool {
    if let Ok(table) = toml::from_str::<TomlTable>(text) {
        holds(&Json::Object(table.0));
        return true;
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Bytes a seed draws from.
    fn bytes_of(seed: u32) -> Vec<u8> {
        let mut state = seed.wrapping_mul(2_654_435_761).wrapping_add(12345);
        (0..400)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 17;
                state ^= state << 5;
                state.to_le_bytes()[1]
            })
            .collect()
    }

    fn depth_of(json: &Json) -> usize {
        match json {
            Json::Array(items) => 1 + items.iter().map(depth_of).max().unwrap_or(0),
            Json::Object(object) => 1 + object.iter().map(|(_, m)| depth_of(m)).max().unwrap_or(0),
            _ => 0,
        }
    }

    #[test]
    fn a_drawn_value_stops_nesting_at_the_depth_limit() {
        let mut deepest = 0;
        for seed in 0..600 {
            let bytes = bytes_of(seed);
            let drawn = value(&mut Unstructured::new(&bytes), 0).expect("a value");
            deepest = deepest.max(depth_of(&drawn));
            // At the limit a value is a scalar.
            let bytes = bytes_of(seed + 1000);
            let at_limit = value(&mut Unstructured::new(&bytes), DEPTH).expect("a value");
            assert_eq!(depth_of(&at_limit), 0, "{at_limit:?}");
        }
        assert_eq!(deepest, DEPTH, "the draw reaches the limit");
    }

    #[test]
    fn a_number_that_does_not_fit_is_not_held_to_an_integer() {
        // Every seed draws a run of digits; the long ones are past `u64`.
        for seed in 0..800 {
            let bytes = bytes_of(seed);
            assert!(numbers(&mut Unstructured::new(&bytes)).is_ok());
        }
        // Twenty digits past `u64::MAX` and twenty that fit, by hand: the
        // bytes of the three numbers, the sign, the length and the digits.
        for digits in ["99999999999999999999", "18446744073709551615"] {
            let mut bytes = vec![0_u8; 24];
            bytes.push(0);
            bytes.push(19);
            bytes.extend(digits.bytes().map(|d| d - b'0'));
            assert!(numbers(&mut Unstructured::new(&bytes)).is_ok(), "{digits}");
        }
    }

    #[test]
    fn a_whole_number_is_narrowest_in_an_array_and_an_object_too() {
        let held = |json: Json| std::panic::catch_unwind(move || narrowest(&json)).is_ok();
        assert!(held(Json::UInt(u64::MAX)));
        assert!(held(Json::Int(-1)));
        assert!(!held(Json::UInt(5)));
        assert!(!held(Json::Array(vec![Json::Null, Json::UInt(5)])));
        assert!(held(Json::Array(vec![Json::Null, Json::UInt(u64::MAX)])));
        let mut object = Object::new();
        object.put("k".to_owned(), Json::Array(vec![Json::UInt(1)]));
        assert!(!held(Json::Object(object)));
    }

    #[test]
    fn the_run_reads_its_input_in_each_of_its_four_ways() {
        for first in 0_u8..4 {
            let mut bytes = vec![first];
            bytes.extend_from_slice(b"{\"a\": [1, 2.5, \"x\"]}");
            bytes.extend_from_slice(&bytes_of(u32::from(first)));
            let mut u = Unstructured::new(&bytes);
            assert!(run(&mut u).is_ok());
            assert!(u.len() < bytes.len() - 1, "{first} read nothing");
        }
    }

    #[test]
    fn a_first_byte_picks_a_run_by_its_remainder_by_four() {
        let order = [Facet::Parsed, Facet::Value, Facet::Numbers, Facet::Toml];
        let picked: Vec<Facet> = (0..=11).map(facet_for).collect();
        assert_eq!(picked[..4], order);
        assert_eq!(picked[4..8], order);
        assert_eq!(facet_for(255), Facet::Toml);
    }

    /// Every run's checks hold on a spread of inputs.
    #[test]
    fn the_checks_hold_over_a_spread_of_inputs() {
        for seed in 0..1500 {
            for first in 0_u8..4 {
                let mut bytes = vec![first];
                bytes.extend(bytes_of(seed));
                assert!(run(&mut Unstructured::new(&bytes)).is_ok());
            }
        }
    }

    #[test]
    fn a_drawn_value_is_every_variant_json_has_and_arrays_of_values() {
        let mut kinds = std::collections::BTreeSet::new();
        for seed in 0..800 {
            let bytes = bytes_of(seed);
            let drawn = value(&mut Unstructured::new(&bytes), 0).expect("a value");
            let mut stack = vec![drawn];
            while let Some(next) = stack.pop() {
                kinds.insert(match &next {
                    Json::Null => "null",
                    Json::Bool(_) => "bool",
                    Json::Int(_) => "int",
                    Json::UInt(_) => "uint",
                    Json::Float(_) => "float",
                    Json::Str(_) => "str",
                    Json::Array(items) => {
                        stack.extend(items.iter().cloned());
                        "array"
                    }
                    Json::Object(object) => {
                        stack.extend(object.iter().map(|(_, m)| m.clone()));
                        "object"
                    }
                });
            }
        }
        assert_eq!(
            kinds.into_iter().collect::<Vec<_>>(),
            [
                "array", "bool", "float", "int", "null", "object", "str", "uint"
            ]
        );
    }

    #[test]
    fn a_first_byte_of_two_reads_a_number_and_a_larger_one_by_its_remainder() {
        // The remainder by four, not a quotient or a sum: 6 and 10 are 2.
        assert_eq!(facet_for(6), Facet::Numbers);
        assert_eq!(facet_for(10), Facet::Numbers);
        assert_eq!(facet_for(7), Facet::Toml);
        assert_eq!(facet_for(5), Facet::Value);
        assert_eq!(facet_for(9), Facet::Value);
        assert_eq!(facet_for(8), Facet::Parsed);
    }

    #[test]
    fn a_value_that_holds_is_written_and_a_text_is_read_as_json_or_not() {
        assert_eq!(holds(&Json::Int(1)), "1");
        assert_eq!(
            holds(&Json::Array(vec![Json::Null, Json::Bool(true)])),
            "[null,true]"
        );
        assert!(parsed("[1, {\"a\": null}]"));
        assert!(parsed("  7 "));
        assert!(!parsed("[1,"));
        assert!(!parsed(""));
    }

    #[test]
    fn a_whole_number_fits_a_64_bit_integer_by_its_sign_and_size() {
        for (negative, digits, fits) in [
            (false, "0", true),
            (false, "18446744073709551615", true),
            (false, "18446744073709551616", false),
            (true, "9223372036854775808", true),
            (true, "9223372036854775809", false),
            (false, "100000000000000000000", false),
            (false, "99999999999999999999", false),
            (true, "", true),
        ] {
            assert_eq!(
                fits_in_64_bits(negative, digits),
                fits,
                "{negative} {digits}"
            );
        }
    }

    #[test]
    fn a_digit_run_is_one_to_twenty_four_digits_of_every_value() {
        let mut seen = std::collections::BTreeSet::new();
        let mut lengths = std::collections::BTreeSet::new();
        for seed in 0..300 {
            let bytes = bytes_of(seed);
            let run = digit_run(&mut Unstructured::new(&bytes)).expect("digits");
            assert!((1..=24).contains(&run.len()) && run.bytes().all(|b| b.is_ascii_digit()));
            seen.extend(run.chars());
            lengths.insert(run.len());
        }
        assert_eq!(seen.len(), 10, "{seen:?}");
        assert!(lengths.len() > 15);
    }

    #[test]
    fn a_read_integer_is_held_to_its_value_and_a_negative_zero_to_a_float() {
        let held = |json: Json, negative, magnitude| {
            std::panic::catch_unwind(move || check_integer(&json, "n", negative, magnitude)).is_ok()
        };
        assert!(held(Json::Int(-5), true, 5));
        assert!(held(Json::UInt(u64::MAX), false, u128::from(u64::MAX)));
        assert!(held(Json::Float(0.0), true, 0));
        assert!(
            !held(Json::Float(0.0), false, 0),
            "a positive zero is an integer"
        );
        assert!(!held(Json::Float(1.5), true, 7));
        assert!(!held(Json::Float(0.5), true, 0));
        assert!(!held(Json::Int(5), true, 5), "a sign lost");
        assert!(!held(Json::Null, false, 1));
    }

    #[test]
    fn a_text_is_read_as_toml_or_not() {
        assert!(toml_text("a = 1\n[b]\nc = \"d\"\n"));
        assert!(toml_text(""));
        assert!(!toml_text("[["));
        assert!(!toml_text("a = "));
    }
}
