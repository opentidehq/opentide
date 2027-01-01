//! KQL's literals as constants.
//!
//! Verus: out of scope (rule 5): each reads a text of a few characters; tests
//! hold them to what Kusto gave

use opentide_kql::ast::{DynamicLiteral, JsonValue, Literal};
use opentide_kql::{SyntaxKind, SyntaxToken, string_token_value};
use opentide_mir::Kind as Is;
use opentide_parse::ast::AstNode as _;
use vstd::prelude::verus_verify;
#[cfg(verus_keep_ghost)]
use vstd::prelude::{View, verus_spec};

use super::types::Type;
use crate::form::{Constant, Duration, Json, boolean, int, list, object, text};

/// A run of strings, `"a" 'b'`, as one.
pub(super) fn strings(of: &Literal) -> String {
    of.syntax()
        .children_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .filter(|t| t.kind() == SyntaxKind::STRING)
        .map(|t| string_token_value(t.text()))
        .collect()
}

/// A literal, with its type. `None` for one whose form nobody could read.
pub(super) fn constant(of: &Literal) -> Option<(Constant, Type)> {
    let value = of.value()?;
    let written = value.text();
    Some(match value.kind() {
        SyntaxKind::STRING => (Constant::Text(strings(of)), Type::Str),
        SyntaxKind::NUMBER => number(written)?,
        SyntaxKind::TIMESPAN => (Constant::Duration(timespan(written)?), Type::Span),
        SyntaxKind::TYPED_LITERAL => typed(written)?,
        _ => match written.to_ascii_lowercase().as_str() {
            "true" => (Constant::Bool(true), Type::Bool),
            "false" => (Constant::Bool(false), Type::Bool),
            _ => (Constant::Missing, Type::Dyn),
        },
    })
}

fn number(written: &str) -> Option<(Constant, Type)> {
    let hex = written
        .strip_prefix("0x")
        .or_else(|| written.strip_prefix("0X"));
    if let Some(hex) = hex {
        return Some((
            Constant::Int(i64::from_str_radix(hex, 16).ok()?),
            Type::Long,
        ));
    }
    if let Ok(whole) = written.parse::<i64>() {
        return Some((Constant::Int(whole), Type::Long));
    }
    let real = written.parse::<f64>().ok().filter(|x| x.is_finite())?;
    Some((Constant::Real(real), Type::Real))
}

/// The number that a search of every column reads a text as, `None` where it is
/// none. Measured on Kusto's engine: `4625`, `+4625`, `04625` and `0x1211` find a
/// whole number, `0.5`, `.5` and `5e-1` one with a fraction. `4625.0` and `4625e0`
/// find a `real` and no whole number, which one test of the row can't tell apart,
/// so they are none.
// unproved(library): it parses a text with std's readers, which Verus does not specify.
// Trusted: it is none exactly where what `number_searched` names is none.
#[verus_verify(external_body)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is None <==> super::meaning::texts::number_searched(text@) is None,
))]
pub(super) fn searched(text: &str) -> Option<Constant> {
    let text = text.trim_matches(|c: char| c.is_ascii_whitespace());
    if text.starts_with("0x") || text.starts_with("0X") {
        return Some(number(text)?.0);
    }
    let digits = text.strip_prefix(['+', '-']).unwrap_or(text);
    if !digits.starts_with(|c: char| c.is_ascii_digit() || c == '.') {
        return None;
    }
    if let Ok(whole) = text.parse::<i64>() {
        return Some(Constant::Int(whole));
    }
    let real = text.parse::<f64>().ok()?;
    (real.is_finite() && real.fract() != 0.0).then_some(Constant::Real(real))
}

/// The number that a search of every column finds in a `real` one by a text,
/// `None` where it is none. Measured on Kusto's engine: a sign at either end or
/// brackets for a minus, `,` anywhere behind the first digit and before the
/// point, a point without digits on one side, an exponent, and by name `inf`
/// (small letters only), `infinity` and `nan`. So `5-` and `(5)` find -5.0, and
/// `1,5` finds 15.0.
// unproved(library): it parses a text with std's readers, which Verus does not specify.
// Trusted: claims nothing.
#[verus_verify(external_body)]
pub(super) fn searched_real(text: &str) -> Option<f64> {
    let name = text.strip_prefix(['+', '-']).unwrap_or(text);
    if name == "inf"
        || ["infinity", "nan"]
            .iter()
            .any(|n| name.eq_ignore_ascii_case(n))
    {
        return text.parse().ok();
    }
    let text = text.trim_matches(|c: char| c.is_ascii_whitespace());
    let (minus, rest) = if let Some(inner) = text.strip_prefix('(') {
        (true, inner.strip_suffix(')')?)
    } else if let Some(rest) = text.strip_prefix(['+', '-']) {
        (text.starts_with('-'), rest)
    } else if let Some(rest) = text.strip_suffix(['+', '-']) {
        (text.ends_with('-'), rest)
    } else {
        (false, text)
    };
    let whole = rest.find(['.', 'e', 'E']).unwrap_or(rest.len());
    let (whole, after) = rest.split_at(whole);
    if !rest.starts_with(|c: char| c.is_ascii_digit() || c == '.') || after.contains(',') {
        return None;
    }
    let read: f64 = format!("{}{after}", whole.replace(',', "")).parse().ok()?;
    Some(if minus { -read } else { read })
}

/// `datetime(2024-01-01)`, `long(null)`, `guid(…)`.
fn typed(written: &str) -> Option<(Constant, Type)> {
    let (name, rest) = written.split_once('(')?;
    let ty = Type::named(name.trim());
    let inner = rest.strip_suffix(')')?.trim();
    let inner = if inner.starts_with(['"', '\'', '@']) {
        string_token_value(inner)
    } else {
        inner.to_owned()
    };
    if inner.eq_ignore_ascii_case("null") || (inner.is_empty() && ty != Type::Str) {
        return Some((Constant::Missing, ty));
    }
    Some((
        match ty {
            Type::Str => Constant::Text(inner),
            Type::Int | Type::Long => {
                let minus = inner.strip_prefix('-');
                match number(minus.unwrap_or(&inner))?.0 {
                    Constant::Int(n) if minus.is_some() => Constant::Int(n.checked_neg()?),
                    Constant::Int(n) => Constant::Int(n),
                    _ => return None,
                }
            }
            Type::Real => Constant::Real(inner.parse::<f64>().ok().filter(|x| x.is_finite())?),
            Type::Bool => Constant::Bool(match inner.to_ascii_lowercase().as_str() {
                "true" | "1" => true,
                "false" | "0" => false,
                _ => return None,
            }),
            Type::Time => Constant::Time(datetime(&inner)?),
            Type::Span => Constant::Duration(timespan(&inner)?),
            Type::Guid => Constant::Text(inner.to_ascii_lowercase()),
            Type::Dyn | Type::Unknown => return None,
        },
        ty,
    ))
}

/// A length of time: `5m`, `1.5h`, `2` (days), `1.02:03:04.5`.
pub(super) fn timespan(written: &str) -> Option<Duration> {
    let (minus, written) = match written.trim().strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, written.trim()),
    };
    let nanos = if written.contains(':') {
        clock(written)?
    } else {
        let split = written
            .find(|c: char| !(c.is_ascii_digit() || c == '.'))
            .unwrap_or(written.len());
        let (amount, unit) = written.split_at(split);
        let unit: i64 = match unit.trim() {
            "" | "d" | "day" | "days" => 86_400_000_000_000,
            "h" | "hr" | "hrs" | "hour" | "hours" => 3_600_000_000_000,
            "m" | "min" | "minute" | "minutes" => 60_000_000_000,
            "s" | "sec" | "second" | "seconds" => 1_000_000_000,
            "ms" | "milli" | "millis" | "millisec" | "millisecond" | "milliseconds" => 1_000_000,
            "micro" | "micros" | "microsec" | "microsecond" | "microseconds" => 1_000,
            "nano" | "nanos" | "nanosec" | "nanosecond" | "nanoseconds" => 1,
            "tick" | "ticks" => 100,
            _ => return None,
        };
        let (whole, part) = amount.split_once('.').unwrap_or((amount, ""));
        let whole = if whole.is_empty() {
            0
        } else {
            whole.parse::<i64>().ok()?
        };
        whole
            .checked_mul(unit)?
            .checked_add(fraction(part, unit)?)?
    };
    // Kusto counts in ticks of 100 ns: what falls between two is not said.
    (nanos % 100 == 0).then_some(Duration(if minus { -nanos } else { nanos }))
}

/// The digits after a point, of a unit in nanoseconds.
fn fraction(digits: &str, unit: i64) -> Option<i64> {
    if digits.is_empty() {
        return Some(0);
    }
    if digits.len() > 12 {
        return None;
    }
    let scale = 10_i128.pow(u32::try_from(digits.len()).ok()?);
    let part = digits.parse::<i128>().ok()?.checked_mul(i128::from(unit))?;
    (part % scale == 0).then(|| i64::try_from(part / scale).ok())?
}

/// `1.02:03:04.5`, `02:03`: days, hours, minutes and seconds.
fn clock(written: &str) -> Option<i64> {
    let mut parts = written.split(':');
    let first = parts.next()?;
    let (days, hours) = first.split_once('.').unwrap_or(("0", first));
    let minutes = parts.next()?;
    let seconds = parts.next().unwrap_or("0");
    if parts.next().is_some() {
        return None;
    }
    let (seconds, part) = seconds.split_once('.').unwrap_or((seconds, ""));
    let whole = |of: &str| of.parse::<i64>().ok().filter(|n| *n >= 0);
    let total = whole(days)?
        .checked_mul(24)?
        .checked_add(whole(hours)?)?
        .checked_mul(60)?
        .checked_add(whole(minutes)?)?
        .checked_mul(60)?
        .checked_add(whole(seconds)?)?;
    total
        .checked_mul(1_000_000_000)?
        .checked_add(fraction(part, 1_000_000_000)?)
}

/// A time as ISO 8601 writes it, in nanoseconds since the epoch: `2024-01-02`,
/// `2024-01-02 03:04`, `2024-01-02T03:04:05.67Z`.
pub(super) fn datetime(written: &str) -> Option<i64> {
    let written = written.trim();
    let (date, time) = written.split_once(['T', 't', ' ']).unwrap_or((written, ""));
    let time = time.trim();
    let mut parts = date.split('-');
    let (year, month, day) = (parts.next()?, parts.next()?, parts.next()?);
    if parts.next().is_some() || year.len() != 4 {
        return None;
    }
    let time = time.strip_suffix(['Z', 'z']).unwrap_or(time);
    let (hour, rest) = time.split_once(':').unwrap_or((time, "0"));
    let (minute, second) = rest.split_once(':').unwrap_or((rest, "0"));
    let (second, part) = second.split_once('.').unwrap_or((second, ""));
    let hour = if hour.is_empty() { "0" } else { hour };
    if part.len() > 9 || !part.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let full = format!(
        "{year}-{month:0>2}-{day:0>2}T{hour:0>2}:{minute:0>2}:{second:0>2}{}{part}Z",
        if part.is_empty() { "" } else { "." }
    );
    opentide_mir::time(&full)
}

/// `dynamic(…)`: the JSON it holds. `None` when it holds a number that no
/// module writes.
pub(super) fn dynamic(of: &DynamicLiteral) -> Option<Json> {
    match of.json_value() {
        Some(value) => json(&value),
        None => Some(null()),
    }
}

fn null() -> Json {
    Json {
        at: 0,
        kind: Is::Null,
    }
}

fn json(of: &JsonValue) -> Option<Json> {
    Some(match of {
        JsonValue::JsonArray(all) => list(
            all.json_values()
                .map(|one| json(&one))
                .collect::<Option<Vec<_>>>()?,
        ),
        JsonValue::JsonObject(all) => {
            let mut members: Vec<(String, Json)> = Vec::new();
            for one in all.json_properties() {
                let name = string_token_value(one.key()?.text());
                let value = json(&one.value()?)?;
                match members.iter_mut().find(|(n, _)| *n == name) {
                    Some(member) => member.1 = value,
                    None => members.push((name, value)),
                }
            }
            object(
                members
                    .iter()
                    .map(|(name, value)| (name.as_str(), crate::form::copy(value)))
                    .collect(),
            )
        }
        JsonValue::DynamicLiteral(inner) => json(&inner.json_value()?)?,
        JsonValue::JsonScalar(one) => {
            let value: SyntaxToken = one.value()?;
            let minus = one.minus_token().is_some();
            match value.kind() {
                SyntaxKind::STRING => text(&string_token_value(value.text())),
                SyntaxKind::NUMBER => match number(value.text())?.0 {
                    Constant::Int(n) => int(if minus { n.checked_neg()? } else { n }),
                    Constant::Real(x) => Json {
                        at: 0,
                        kind: Is::Real((if minus { -x } else { x }).to_bits()),
                    },
                    _ => return None,
                },
                // `datetime(2024-01-01)`, `1d`: no value JSON has.
                SyntaxKind::TYPED_LITERAL | SyntaxKind::TIMESPAN => return None,
                _ => match value.text().to_ascii_lowercase().as_str() {
                    "true" => boolean(true),
                    "false" => boolean(false),
                    _ => null(),
                },
            }
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strings_read_as_kusto_reads_them() {
        for (written, value) in [
            (r#""a\tb""#, "a\tb"),
            (r#"@"C:\x""y""#, "C:\\x\"y"),
            (r"'it\'s'", "it's"),
            (r#""\u212Ax\x41""#, "\u{212a}xA"),
            (r#""\101\1012\501""#, "AA2A"),
            (r#""\ud83d\ude00""#, "\u{1f600}"),
            (r#"h"secret""#, "secret"),
            ("```a\nb```", "a\nb"),
            (r#""\\d+""#, "\\d+"),
        ] {
            assert_eq!(string_token_value(written), value, "{written}");
        }
    }

    #[test]
    fn a_search_reads_a_text_as_the_number_kusto_finds() {
        for (text, whole) in [
            ("4625", 4625),
            ("+4625", 4625),
            ("04625", 4625),
            ("0x1211", 0x1211),
        ] {
            assert!(
                matches!(searched(text), Some(Constant::Int(n)) if n == whole),
                "{text}"
            );
        }
        for (text, real) in [("0.5", 0.5), (".5", 0.5), ("5e-1", 0.5)] {
            assert!(
                matches!(searched(text), Some(Constant::Real(x)) if x.to_bits() == f64::to_bits(real)),
                "{text}"
            );
        }
        for text in ["4625.0", "4625e0", "abc", "", "-", "1e999"] {
            assert!(searched(text).is_none(), "{text}");
        }
    }

    #[test]
    fn a_search_reads_a_text_as_the_real_kusto_finds() {
        for (text, real) in [
            ("5", 5.0),
            ("+5", 5.0),
            (" 5\t", 5.0),
            ("005", 5.0),
            ("5.", 5.0),
            ("5,", 5.0),
            ("5+", 5.0),
            ("5-", -5.0),
            ("(5)", -5.0),
            ("(1.5)", -1.5),
            (".5", 0.5),
            ("-.5", -0.5),
            ("1,,5", 15.0),
            ("12,345.6", 12345.6),
            ("1,5.5", 15.5),
            ("1e5", 1e5),
            ("1E+5", 1e5),
            ("1.e5", 1e5),
            ("1,e5", 1e5),
            ("(1e5)", -1e5),
            ("1e5-", -1e5),
            ("1e-400", 0.0),
            ("1e400", f64::INFINITY),
            ("inf", f64::INFINITY),
            ("-inf", f64::NEG_INFINITY),
            ("INFINITY", f64::INFINITY),
        ] {
            assert_eq!(searched_real(text), Some(real), "{text}");
        }
        for text in ["nan", "-NaN", "+nan"] {
            assert!(searched_real(text).is_some_and(f64::is_nan), "{text}");
        }
        for text in [
            "", ".", "-", "+.", "()", "(.)", "--5", "- 5", "5 5", "( 5 )", "(-5)", "(5", "5)",
            ",5", "1.5,5", "1e5,0", "1e,5", "1e5.0", "1e", "e5", "1e5x", "5f", "0x1F", "1_000",
            "Inf", " inf", "(inf)", "infi", "∞", "\u{a0}5", "zq",
        ] {
            assert_eq!(searched_real(text), None, "{text}");
        }
    }

    #[test]
    fn timespans_read_as_kusto_reads_them() {
        for (written, text) in [
            ("5m", "5m"),
            ("1.5h", "1h30m"),
            ("2", "2d"),
            ("1.02:03:04", "1d2h3m4s"),
            ("00:30", "30m"),
            ("100ms", "100ms"),
            ("-1h", "-1h"),
        ] {
            let read = timespan(written).map(Duration::text);
            assert_eq!(read.as_deref(), Some(text), "{written}");
        }
        assert_eq!(timespan("5q"), None);
    }

    #[test]
    fn times_read_as_iso_8601() {
        let day = datetime("2024-01-02").unwrap();
        assert_eq!(datetime("2024-1-2"), Some(day));
        assert_eq!(
            datetime("2024-01-02 03:04"),
            Some(day + (3 * 60 + 4) * 60_000_000_000)
        );
        assert_eq!(datetime("2024-01-02T00:00:00.5Z"), Some(day + 500_000_000));
        assert_eq!(datetime("01/02/2024"), None);
        assert_eq!(datetime("2024-13-02"), None);
    }
}
