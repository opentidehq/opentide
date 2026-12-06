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
    match u.arbitrary::<u8>()? % 4 {
        0 => parsed(text(u)),
        1 => {
            let value = value(u, 0)?;
            holds(&value);
        }
        2 => numbers(u)?,
        _ => toml_text(text(u)),
    }
    Ok(())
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
fn holds(json: &Json) {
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
}

/// Text that is JSON is a value that holds, and the two readers agree on
/// whether it is JSON and on what it says.
fn parsed(text: &str) {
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
        return;
    };
    assert_eq!(Json::from(&value), json, "from a Value: {text:?}");
    holds(&json);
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
    let digits: String = (0..u.int_in_range(1..=24)?)
        .map(|_| char::from(b'0' + u.int_in_range(0..=9).unwrap_or(0)))
        .collect();
    let written = format!("{}{digits}", if negative { "-" } else { "" });
    match (
        serde_json::from_str::<serde_json::Value>(&written),
        Json::parse(&written),
    ) {
        (Ok(_), Ok(json)) => {
            let trimmed = digits.trim_start_matches('0');
            let fits = trimmed.len() <= 20 && {
                let magnitude = trimmed.parse::<u128>().unwrap_or(0);
                if negative {
                    magnitude <= i64::MIN.unsigned_abs().into()
                } else {
                    magnitude <= u128::from(u64::MAX)
                }
            };
            if fits {
                let magnitude = trimmed.parse::<u128>().unwrap_or(0);
                match json {
                    Json::Int(read) => assert_eq!(i128::from(read), signed_of(negative, magnitude)),
                    Json::UInt(read) => assert_eq!(u128::from(read), magnitude),
                    // `-0` is a float: JSON keeps its sign.
                    Json::Float(read) if negative && magnitude == 0 => assert_eq!(read, 0.0),
                    other => panic!("{written} fits a 64-bit integer, and reads as {other:?}"),
                }
            }
            holds(&json);
        }
        (Err(_), Err(_)) => {}
        (theirs, ours) => panic!("{written}: serde_json {theirs:?}, Json::parse {ours:?}"),
    }
    Ok(())
}

fn signed_of(negative: bool, magnitude: u128) -> i128 {
    let magnitude = i128::try_from(magnitude).unwrap_or(i128::MAX);
    if negative { -magnitude } else { magnitude }
}

/// TOML text read into a value: it holds as any value does.
fn toml_text(text: &str) {
    if let Ok(table) = toml::from_str::<TomlTable>(text) {
        holds(&Json::Object(table.0));
    }
}
