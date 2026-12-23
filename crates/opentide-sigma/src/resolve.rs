//! What a plain scalar is, as PyYAML's implicit resolvers read it (pySigma loads rules with
//! PyYAML's `safe_load`, so its types are the ones that matter, YAML 1.1's: `yes` and `off`
//! are booleans, `0o` octals are not, `1e5` is a string, `1:30` is a number).
//!
//! Verus: out of scope (rule 5): PyYAML's implicit resolvers, which the loader pySigma uses defines

use crate::syntax::SyntaxKind as K;

/// The kind of the plain scalar `text` in a value position: `NULL`, `BOOL`, `INT`, `FLOAT`,
/// `TIMESTAMP`, or `PLAIN` for a string.
pub(crate) fn resolve(text: &str) -> K {
    let b = text.as_bytes();
    match text {
        "~" | "null" | "Null" | "NULL" => return K::NULL,
        "yes" | "Yes" | "YES" | "no" | "No" | "NO" | "true" | "True" | "TRUE" | "false"
        | "False" | "FALSE" | "on" | "On" | "ON" | "off" | "Off" | "OFF" => return K::BOOL,
        _ => {}
    }
    let first = b.first().copied().unwrap_or(b' ');
    if !(first.is_ascii_digit() || matches!(first, b'-' | b'+' | b'.')) {
        return K::PLAIN;
    }
    if is_int(b) {
        K::INT
    } else if is_float(b) {
        K::FLOAT
    } else if is_timestamp(b) {
        K::TIMESTAMP
    } else {
        K::PLAIN
    }
}

/// The end of the run of bytes from `i` that `pred` holds for.
fn run(b: &[u8], i: usize, pred: impl Fn(u8) -> bool) -> usize {
    let mut j = i;
    while b.get(j).copied().is_some_and(&pred) {
        j += 1;
    }
    j
}

fn digit_or_underscore(c: u8) -> bool {
    c.is_ascii_digit() || c == b'_'
}

/// `(:[0-5]?[0-9])*` from `i`: its end, `None` when a colon starts no group. Both callers need
/// a group: a digit run that ends the scalar or a `.` is taken before they ask.
fn sexagesimal(b: &[u8], mut i: usize) -> Option<usize> {
    while b.get(i) == Some(&b':') {
        let d = b.get(i + 1).copied()?;
        let (next, ok) = match (d, b.get(i + 2).copied()) {
            (b'0'..=b'5', Some(e)) if e.is_ascii_digit() => (i + 3, true),
            (d, _) if d.is_ascii_digit() => (i + 2, true),
            _ => (i, false),
        };
        if !ok {
            return None;
        }
        i = next;
    }
    Some(i)
}

fn is_int(b: &[u8]) -> bool {
    let body = match b.first() {
        Some(b'-' | b'+') => b.get(1..).unwrap_or_default(),
        _ => b,
    };
    let all = |from: usize, pred: fn(u8) -> bool| {
        body.len() > from && run(body, from, pred) == body.len()
    };
    match body {
        [b'0', b'b', ..] => all(2, |c| matches!(c, b'0' | b'1' | b'_')),
        [b'0', b'x', ..] => all(2, |c| c.is_ascii_hexdigit() || c == b'_'),
        [b'0'] => true,
        [b'0', ..] => all(1, |c| matches!(c, b'0'..=b'7' | b'_')),
        [b'1'..=b'9', ..] => {
            let end = run(body, 1, digit_or_underscore);
            end == body.len() || sexagesimal(body, end) == Some(body.len())
        }
        _ => false,
    }
}

fn is_float(b: &[u8]) -> bool {
    let (signed, body) = match b.first() {
        Some(b'-' | b'+') => (true, b.get(1..).unwrap_or_default()),
        _ => (false, b),
    };
    if matches!(body, b".inf" | b".Inf" | b".INF") {
        return true;
    }
    if !signed && matches!(body, b".nan" | b".NaN" | b".NAN") {
        return true;
    }
    if body.first() == Some(&b'.') {
        // `\.[0-9][0-9_]*` with an exponent, and no sign.
        return !signed
            && body.get(1).is_some_and(u8::is_ascii_digit)
            && exponent(body, run(body, 2, digit_or_underscore));
    }
    if !body.first().is_some_and(u8::is_ascii_digit) {
        return false;
    }
    let end = run(body, 1, digit_or_underscore);
    if body.get(end) == Some(&b'.') {
        return exponent(body, run(body, end + 1, digit_or_underscore));
    }
    // Sexagesimal: `1:30.5`.
    sexagesimal(body, end).is_some_and(|e| {
        body.get(e) == Some(&b'.') && run(body, e + 1, digit_or_underscore) == body.len()
    })
}

/// Whether `[eE][-+][0-9]+` (or nothing) is all that remains of `b` from `i`.
fn exponent(b: &[u8], i: usize) -> bool {
    if i == b.len() {
        return true;
    }
    matches!(b.get(i), Some(b'e' | b'E'))
        && matches!(b.get(i + 1), Some(b'-' | b'+'))
        && b.len() > i + 2
        && run(b, i + 2, |c| c.is_ascii_digit()) == b.len()
}

fn is_timestamp(b: &[u8]) -> bool {
    let d = |i: usize| b.get(i).is_some_and(u8::is_ascii_digit);
    if !(d(0) && d(1) && d(2) && d(3) && b.get(4) == Some(&b'-')) {
        return false;
    }
    if b.len() == 10 {
        return d(5) && d(6) && b.get(7) == Some(&b'-') && d(8) && d(9);
    }
    is_datetime_tail(b)
}

/// The part of a datetime after its date, checked loosely enough for a resolver: the date
/// shape is `YYYY-M-D` then `T` or blanks then `h:mm:ss`.
fn is_datetime_tail(b: &[u8]) -> bool {
    let Some(sep) = b
        .iter()
        .position(|&c| matches!(c, b'T' | b't' | b' ' | b'\t'))
    else {
        return false;
    };
    let date = b.get(..sep).unwrap_or_default();
    let parts: Vec<&[u8]> = date.split(|&c| c == b'-').collect();
    let shape = parts.len() == 3
        && parts[0].len() == 4
        && (1..=2).contains(&parts[1].len())
        && (1..=2).contains(&parts[2].len())
        && parts.iter().all(|p| p.iter().all(u8::is_ascii_digit));
    let rest = b
        .get(run(b, sep, |c| matches!(c, b'T' | b't' | b' ' | b'\t'))..)
        .unwrap_or_default();
    let time_end = run(rest, 0, |c| c.is_ascii_digit() || c == b':');
    let time = rest.get(..time_end).unwrap_or_default();
    let fields: Vec<&[u8]> = time.split(|&c| c == b':').collect();
    let time_ok = fields.len() == 3
        && (1..=2).contains(&fields[0].len())
        && fields[1].len() == 2
        && fields[2].len() == 2;
    let mut tail = rest.get(time_end..).unwrap_or_default();
    if tail.first() == Some(&b'.') {
        tail = tail
            .get(run(tail, 1, |c| c.is_ascii_digit())..)
            .unwrap_or_default();
    }
    let tail = tail.trim_ascii_start();
    let zone_ok = match tail {
        [] | [b'Z'] => true,
        [b'-' | b'+', rest @ ..] => {
            let hh = run(rest, 0, |c| c.is_ascii_digit());
            (1..=2).contains(&hh)
                && (hh == rest.len()
                    || (rest.get(hh) == Some(&b':')
                        && rest.len() == hh + 3
                        && run(rest, hh + 1, |c| c.is_ascii_digit()) == rest.len()))
        }
        _ => false,
    };
    shape && time_ok && zone_ok
}

/// Whether `text` is a `<n><unit>` duration (`15m`, `1h`, `7d`, `30s`, `1w`, `1M`, `1y`): a
/// correlation `timespan`.
pub(crate) fn is_duration(text: &str) -> bool {
    let b = text.as_bytes();
    let n = run(b, 0, |c| c.is_ascii_digit());
    n > 0
        && n + 1 == b.len()
        && matches!(
            b.get(n),
            Some(b's' | b'm' | b'h' | b'd' | b'w' | b'M' | b'y')
        )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalars_resolve_as_pyyaml_does() {
        for (text, kind) in [
            ("4624", K::INT),
            ("-12", K::INT),
            ("0x1F", K::INT),
            ("0o7", K::PLAIN),
            ("007", K::INT),
            ("1_000", K::INT),
            ("1:30", K::INT),
            ("1.5", K::FLOAT),
            (".5", K::FLOAT),
            ("1.", K::FLOAT),
            ("1e5", K::PLAIN),
            ("1.0e+5", K::FLOAT),
            (".inf", K::FLOAT),
            ("-.inf", K::FLOAT),
            ("yes", K::BOOL),
            ("Off", K::BOOL),
            ("y", K::PLAIN),
            ("null", K::NULL),
            ("~", K::NULL),
            ("2023-01-31", K::TIMESTAMP),
            ("2023-1-3 10:00:01", K::TIMESTAMP),
            ("2001-12-14t21:59:43.10-05:00", K::TIMESTAMP),
            ("2023-01", K::PLAIN),
            ("abc", K::PLAIN),
            ("-", K::PLAIN),
            ("0", K::INT),
            ("10.0.0.1", K::PLAIN),
            // A group's first digit is read after its colon, and only 0 to 5 take two digits.
            ("6:30", K::INT),
            ("1:7", K::INT),
            ("1:75", K::PLAIN),
            ("1:30.5", K::FLOAT),
            ("1:30:", K::PLAIN),
            // A leading dot takes no sign.
            ("-.5", K::PLAIN),
            ("+.5", K::PLAIN),
            // An exponent needs a digit after its sign.
            ("1.0e+", K::PLAIN),
            ("1.0e+5", K::FLOAT),
            ("1.0e5", K::PLAIN),
            // A date's every digit and dash.
            ("2023-x1-31", K::PLAIN),
            ("2023-0x-31", K::PLAIN),
            ("2023-01x31", K::PLAIN),
            ("2023-01-x1", K::PLAIN),
            ("2023-01-3x", K::PLAIN),
            // A datetime's date has one or two digits a part, its time three fields.
            ("2023-001-01 10:00:00", K::PLAIN),
            ("2023-01-001 10:00:00", K::PLAIN),
            ("2023-01-0x 10:00:00", K::PLAIN),
            ("2023-01-01 10:00", K::PLAIN),
            ("2023-01-01 10:00:00:00", K::PLAIN),
            ("2023-01-01 100:00:00", K::PLAIN),
            ("2023-01-01 10:0:00", K::PLAIN),
            ("2023-01-01 10:00:0", K::PLAIN),
            ("2023-01-01 10:00:00", K::TIMESTAMP),
            ("2023-01-01T1:00:00Z", K::TIMESTAMP),
            ("2023-01-01 10:00:00 +5", K::TIMESTAMP),
            ("2023-01-01 10:00:00 +05:3", K::PLAIN),
        ] {
            assert_eq!(resolve(text), kind, "{text}");
        }
    }

    #[test]
    fn a_sexagesimal_group_reads_its_second_digit_after_the_first() {
        // `1:5` ends after its one-digit group; reading the group's second digit at `i * 2`
        // would take the `5` itself and step past the end.
        assert_eq!(resolve("1:5"), K::INT);
        // A 0-to-5 digit followed by a colon is a one-digit group too: `1:5:3` is two groups.
        assert_eq!(resolve("1:5:3"), K::INT);
        assert_eq!(resolve("12:5:3"), K::INT);
        assert_eq!(resolve("1:5x"), K::PLAIN);
        // A group starts with a digit.
        assert_eq!(resolve("1:x"), K::PLAIN);
        assert_eq!(resolve("1:x5"), K::PLAIN);
    }

    #[test]
    fn a_binary_integer_takes_zeros_ones_and_underscores_only() {
        assert_eq!(resolve("0b101"), K::INT);
        assert_eq!(resolve("-0b1_0"), K::INT);
        assert_eq!(resolve("0b12"), K::PLAIN);
        assert_eq!(resolve("0b"), K::PLAIN);
    }

    #[test]
    fn a_hexadecimal_takes_underscores_and_hex_digits_only() {
        assert_eq!(resolve("0x1_F"), K::INT);
        assert_eq!(resolve("0x_"), K::INT);
        assert_eq!(resolve("0xg"), K::PLAIN);
        assert_eq!(resolve("0x1g"), K::PLAIN);
    }

    #[test]
    fn an_exponent_is_read_after_its_sign() {
        // The exponent's digits start two bytes after the `e` (at 6 here, not at 4 * 2).
        assert_eq!(resolve("12.5e+1"), K::FLOAT);
        assert_eq!(resolve("123.5e-10"), K::FLOAT);
        assert_eq!(resolve("12.5e+x"), K::PLAIN);
    }

    #[test]
    fn a_date_needs_all_four_digits_of_its_year() {
        // Each of the year's first three bytes alone not a digit, with the rest of a date.
        for text in ["-001-01-01", "1x23-01-01", "12x3-01-01", "+201-01-01"] {
            assert_eq!(resolve(text), K::PLAIN, "{text}");
        }
        assert_eq!(resolve("1234-01-01"), K::TIMESTAMP);
    }

    #[test]
    fn a_not_a_number_takes_no_sign() {
        assert_eq!(resolve(".nan"), K::FLOAT);
        assert_eq!(resolve(".NaN"), K::FLOAT);
        assert_eq!(resolve("-.nan"), K::PLAIN);
        assert_eq!(resolve("+.NAN"), K::PLAIN);
    }

    #[test]
    fn durations_are_a_number_and_a_unit() {
        assert!(is_duration("15m"));
        assert!(is_duration("1M"));
        assert!(!is_duration("m"));
        assert!(!is_duration("15"));
        assert!(!is_duration("1.5h"));
        assert!(!is_duration("15 m"));
    }
}
