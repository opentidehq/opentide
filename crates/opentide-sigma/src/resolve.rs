//! What a plain scalar is, as PyYAML's implicit resolvers read it (pySigma loads rules with
//! PyYAML's `safe_load`, so its types are the ones that matter, YAML 1.1's: `yes` and `off`
//! are booleans, `0o` octals are not, `1e5` is a string, `1:30` is a number).
//!
//! Verus: out of scope (rule 5): PyYAML's implicit resolvers, which the loader pySigma uses defines

use crate::syntax::SyntaxKind as K;
use std::borrow::Cow;

/// The kind of the plain scalar `text` in a value position: `NULL`, `BOOL`, `INT`, `FLOAT`,
/// `TIMESTAMP`, or `PLAIN` for a string.
pub(crate) fn resolve(text: &str) -> K {
    let b = text.as_bytes();
    match text {
        "" | "~" | "null" | "Null" | "NULL" => return K::NULL,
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

/// What `!` makes of a scalar that loads as `text`, as [`resolve`] does of a plain one's source. A
/// text with a line break in it is a string: the ones a scalar's lines fold at are gone.
pub(crate) fn resolve_text(text: &str) -> K {
    if text.contains(['\n', '\r']) {
        K::PLAIN
    } else {
        resolve(text)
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

/// Whether the plain scalar `b` is a timestamp: a date alone has two-digit months and days.
fn is_timestamp(b: &[u8]) -> bool {
    timestamp(b).is_some_and(|stamp| !stamp.date_only || b.len() == 10)
}

/// A text in the shape of YAML 1.1's timestamp.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Timestamp {
    /// Whether it is a date without a time.
    date_only: bool,
    /// Whether the calendar and the clock have it: `2024-13-45` stops PyYAML's load.
    pub(crate) exists: bool,
}

/// `text` as PyYAML's timestamp constructor reads it: `YYYY-M-D`, then nothing or `T` or blanks,
/// `h:mm:ss`, a fraction and a zone.
pub(crate) fn timestamp(b: &[u8]) -> Option<Timestamp> {
    let mut at = 0;
    let year = number(b, &mut at, 4, 4)?;
    byte(b, &mut at, b"-")?;
    let month = number(b, &mut at, 1, 2)?;
    byte(b, &mut at, b"-")?;
    let day = number(b, &mut at, 1, 2)?;
    let date = year > 0 && (1..=days_in_month(year, month)).contains(&day);
    if at == b.len() {
        return Some(Timestamp {
            date_only: true,
            exists: date,
        });
    }
    if byte(b, &mut at, b"Tt").is_none() {
        let time = blanks(b, at)?;
        if time == at {
            return None;
        }
        at = time;
    }
    let hour = number(b, &mut at, 1, 2)?;
    byte(b, &mut at, b":")?;
    let minute = number(b, &mut at, 2, 2)?;
    byte(b, &mut at, b":")?;
    let second = number(b, &mut at, 2, 2)?;
    if byte(b, &mut at, b".").is_some() {
        at = run(b, at, |c| c.is_ascii_digit());
    }
    let mut zone = 0;
    if at < b.len() {
        at = blanks(b, at)?;
        if byte(b, &mut at, b"Z").is_none() {
            byte(b, &mut at, b"+-")?;
            zone = 60 * number(b, &mut at, 1, 2)?;
            if byte(b, &mut at, b":").is_some() {
                zone += number(b, &mut at, 2, 2)?;
            }
        }
    }
    (at == b.len()).then_some(Timestamp {
        date_only: false,
        // PyYAML refuses an offset of a day or more.
        exists: date && hour < 24 && minute < 60 && second < 60 && zone < 24 * 60,
    })
}

/// The number the digits at `at` write, `min` to `max` (at most four) of them; `at` moves past
/// them.
fn number(b: &[u8], at: &mut usize, min: usize, max: usize) -> Option<u32> {
    let end = run(b, *at, |c| c.is_ascii_digit());
    let digits = b.get(*at..end)?;
    if !(min..=max).contains(&digits.len()) {
        return None;
    }
    *at = end;
    Some(
        digits
            .iter()
            .fold(0, |n, &d| 10 * n + u32::from(d.wrapping_sub(b'0'))),
    )
}

/// Moves `at` past one byte of `any`.
fn byte(b: &[u8], at: &mut usize, any: &[u8]) -> Option<()> {
    any.contains(b.get(*at)?).then(|| *at += 1)
}

/// The end of the blanks at `from`. A plain scalar may continue on the next line, and YAML reads
/// that line break and the blanks around it as one space; `None` past two breaks, which it reads
/// as a line break. (A line break in the text a scalar loads as is one: [`resolve_text`].)
fn blanks(b: &[u8], from: usize) -> Option<usize> {
    let end = run(b, from, |c| matches!(c, b' ' | b'\t' | b'\r' | b'\n'));
    // `\r\n` is one break.
    let mut breaks = (from..end).filter(|&i| match b.get(i) {
        Some(b'\r') => b.get(i + 1) != Some(&b'\n'),
        c => c == Some(&b'\n'),
    });
    (breaks.next().is_none() || breaks.next().is_none()).then_some(end)
}

/// The days of a month of the Gregorian calendar; none for a month it does not have.
pub(crate) fn days_in_month(year: u32, month: u32) -> u32 {
    match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if year.is_multiple_of(400) || (year.is_multiple_of(4) && !year.is_multiple_of(100)) => {
            29
        }
        2 => 28,
        _ => 0,
    }
}

// ---------------------------------------------------------------------------------------------
// Numbers
// ---------------------------------------------------------------------------------------------

/// What pySigma makes of a number: PyYAML constructs it, then Sigma keeps what a float holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Number {
    /// A number a float holds.
    Finite,
    /// An infinity, not a number, or a number past the largest float.
    NotFinite,
    /// No number at all: PyYAML cannot construct it, and the load stops.
    Unreadable,
}

/// `text` without the `_` PyYAML drops from a number.
fn without_underscores(text: &str) -> Cow<'_, str> {
    if text.contains('_') {
        Cow::Owned(text.replace('_', ""))
    } else {
        Cow::Borrowed(text)
    }
}

/// `text` as PyYAML constructs an integer of it (`!!int`, or a plain scalar that resolves to
/// one).
pub(crate) fn int(text: &str) -> Number {
    // Digits outside ASCII, which PyYAML reads, are left unjudged.
    if !text.is_ascii() {
        return Number::Finite;
    }
    let text = without_underscores(text);
    let body = text.strip_prefix(['+', '-']).unwrap_or(&text);
    let size = if let Some(digits) = body.strip_prefix("0b") {
        Size::of(digits, 2)
    } else if let Some(digits) = body.strip_prefix("0x") {
        Size::of(digits, 16)
    } else if body.starts_with('0') {
        Size::of(body, 8)
    } else {
        // Sexagesimal (`1:30`), or one group: a decimal.
        body.split(':')
            .try_fold(Size::default(), |mut size, group| {
                let group = Size::of(group, 10)?;
                size.over |= group.over;
                size.push(60, group.limbs.get(..group.used).unwrap_or_default());
                Some(size)
            })
    };
    match size {
        None => Number::Unreadable,
        Some(size) if size.is_past_a_float() => Number::NotFinite,
        Some(_) => Number::Finite,
    }
}

/// `text` as PyYAML constructs a float of it (`!!float`, or a plain scalar that resolves to one).
pub(crate) fn float(text: &str) -> Number {
    if !text.is_ascii() {
        return Number::Finite;
    }
    let text = without_underscores(text);
    let body = text.strip_prefix(['+', '-']).unwrap_or(&text);
    if body.eq_ignore_ascii_case(".inf") || body.eq_ignore_ascii_case(".nan") {
        return Number::NotFinite;
    }
    // Sexagesimal (`1:30.5`), its last group the units; or one group, a decimal.
    // PyYAML's power of 60 is an integer and this one rounds, so the sum is kept 1,024 times
    // smaller, where it cannot overflow first, and one at the limit counts as finite.
    let mut unit = 1.0 / 1024.0;
    let mut value = 0.0;
    for group in body.rsplit(':') {
        // PyYAML reads the texts Rust does, and drops the blanks around them.
        let Ok(digits) = group.trim().parse::<f64>() else {
            return Number::Unreadable;
        };
        value = digits.mul_add(unit, value);
        unit *= 60.0;
    }
    if f64::abs(value) <= f64::MAX / 1024.0 * (1.0 + 1e-12) {
        Number::Finite
    } else {
        Number::NotFinite
    }
}

/// The size of an integer as its digits come, up to the 1,024 bits past which no float is.
#[derive(Default)]
struct Size {
    /// 32 bits a limb, the least significant first.
    limbs: [u64; 32],
    /// How many of the limbs the number has reached.
    used: usize,
    /// Whether it took more than the limbs hold.
    over: bool,
}

impl Size {
    /// Multiplies by `radix` and adds the number `more` is the limbs of.
    fn push(&mut self, radix: u64, more: &[u64]) {
        if self.over {
            return;
        }
        self.used = self.used.max(more.len());
        let mut carry = 0;
        let more = more.iter().chain(std::iter::repeat(&0));
        for (limb, more) in self.limbs.iter_mut().take(self.used).zip(more) {
            let n = *limb * radix + more + carry;
            *limb = n & 0xFFFF_FFFF;
            carry = n >> 32;
        }
        if carry > 0 {
            if let Some(limb) = self.limbs.get_mut(self.used) {
                *limb = carry;
                self.used += 1;
            } else {
                self.over = true;
            }
        }
    }

    /// The number PyYAML reads in `text`: blanks around it, a sign, the radix's prefix,
    /// digits. `None` when it is no such number.
    fn of(text: &str, radix: u32) -> Option<Size> {
        let text = text.trim();
        let text = text.strip_prefix(['+', '-']).unwrap_or(text);
        let prefix: &[&str] = match radix {
            2 => &["0b", "0B"],
            8 => &["0o", "0O"],
            16 => &["0x", "0X"],
            _ => &[],
        };
        let text = prefix
            .iter()
            .find_map(|p| text.strip_prefix(p))
            .unwrap_or(text);
        if text.is_empty() {
            return None;
        }
        let mut size = Size::default();
        for c in text.chars() {
            size.push(u64::from(radix), &[u64::from(c.to_digit(radix)?)]);
        }
        Some(size)
    }

    /// Whether the number rounds to infinity: 2^1024 - 2^970 and up, 54 ones and then anything.
    fn is_past_a_float(&self) -> bool {
        self.over || (self.limbs[31] == 0xFFFF_FFFF && self.limbs[30] >= 0xFFFF_FC00)
    }
}

// ---------------------------------------------------------------------------------------------
// Tags
// ---------------------------------------------------------------------------------------------

/// The prefix `!!` stands for.
const YAML: &str = "tag:yaml.org,2002:";

/// A tag as PyYAML's safe loader reads it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Tag {
    /// `!`: the value is typed as a plain scalar, quoted or not.
    NonSpecific,
    Null,
    Bool,
    Int,
    Float,
    Binary,
    Timestamp,
    Str,
    Seq,
    /// `!!omap` or `!!pairs`: a sequence, loaded as pairs.
    Pairs,
    Map,
    Set,
    /// `!!value` or `!!merge`: what `=` and `<<` are as keys. A value with one does not load.
    Key,
    /// A tag the safe loader has no constructor for: the load stops.
    Unknown,
}

/// The tag `text` writes: `!`, `!!name`, `!<uri>` or `!name`.
pub(crate) fn tag(text: &str) -> Tag {
    let verbatim = text.strip_prefix("!<").and_then(|t| t.strip_suffix('>'));
    if matches!(verbatim.unwrap_or(text), "!") {
        return Tag::NonSpecific;
    }
    let Some(name) = verbatim.map_or_else(|| text.strip_prefix("!!"), |t| t.strip_prefix(YAML))
    else {
        return Tag::Unknown;
    };
    match unescape(name).as_ref() {
        b"null" => Tag::Null,
        b"bool" => Tag::Bool,
        b"int" => Tag::Int,
        b"float" => Tag::Float,
        b"binary" => Tag::Binary,
        b"timestamp" => Tag::Timestamp,
        b"str" => Tag::Str,
        b"seq" => Tag::Seq,
        b"omap" | b"pairs" => Tag::Pairs,
        b"map" => Tag::Map,
        b"set" => Tag::Set,
        b"value" | b"merge" => Tag::Key,
        _ => Tag::Unknown,
    }
}

/// The bytes of a tag's name, its `%XX` escapes read.
fn unescape(name: &str) -> Cow<'_, [u8]> {
    let Some((head, tail)) = name.split_once('%') else {
        return Cow::Borrowed(name.as_bytes());
    };
    let mut out = head.as_bytes().to_vec();
    for piece in tail.split('%') {
        let byte = piece
            .get(..2)
            .and_then(|hex| u8::from_str_radix(hex, 16).ok());
        // An escape YAML refuses makes a name no tag has.
        out.push(byte.unwrap_or(b'%'));
        out.extend_from_slice(piece.as_bytes().get(2..).unwrap_or_default());
    }
    Cow::Owned(out)
}

/// Whether `!!bool` reads `text`.
pub(crate) fn is_bool(text: &str) -> bool {
    ["yes", "no", "true", "false", "on", "off"]
        .iter()
        .any(|word| text.eq_ignore_ascii_case(word))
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

    /// The smallest integer that rounds to infinity as a float (2^1024 - 2^970), and the one before.
    const PAST: &str = "179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792";
    const LAST: &str = "179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791";

    /// `PAST` in hexadecimal, then binary, octal and base 60 (its last group `last`).
    fn past_in(radix: u32, last: u32) -> String {
        match radix {
            2 => format!("0b{}{}", "1".repeat(54), "0".repeat(970)),
            8 => format!("01{}6{}", "7".repeat(17), "0".repeat(323)),
            16 => format!("0x{}c{}", "f".repeat(13), "0".repeat(242)),
            _ => format!(
                "4:18:38:34:17:45:33:6:31:29:23:46:56:48:46:21:50:41:54:47:6:44:4:6:0:33:25:37:32:47:32:53:52:42:19:20:55:36:41:4:25:44:42:4:2:41:13:53:3:33:40:41:57:13:5:19:52:10:26:17:55:26:44:39:24:42:24:7:8:28:25:56:52:27:0:30:51:16:49:36:57:3:34:23:8:31:38:58:13:46:56:14:1:34:34:2:1:48:39:33:31:28:59:36:13:23:2:52:30:7:9:26:36:13:35:42:34:14:46:57:22:18:50:57:57:50:27:20:34:56:33:58:47:26:2:50:8:31:40:34:41:8:49:50:42:51:57:31:56:46:46:47:1:42:36:9:28:20:29:59:17:29:6:6:3:17:7:36:43:30:59:42:43:{last}"
            ),
        }
    }

    #[test]
    fn an_integer_is_past_a_float_from_the_first_that_rounds_to_infinity() {
        for (text, read) in [
            (PAST.to_owned(), Number::NotFinite),
            (LAST.to_owned(), Number::Finite),
            (format!("-{PAST}"), Number::NotFinite),
            (format!("+{LAST}"), Number::Finite),
            (past_in(2, 0), Number::NotFinite),
            (past_in(2, 0).replacen("10", "00", 1), Number::Finite),
            (past_in(8, 0), Number::NotFinite),
            (past_in(8, 0).replacen('6', "5", 1), Number::Finite),
            (past_in(16, 0), Number::NotFinite),
            (past_in(16, 0).replacen('c', "b", 1), Number::Finite),
            (past_in(60, 12), Number::NotFinite),
            (past_in(60, 11), Number::Finite),
            // Every limb full, one bit more, and far more.
            (format!("0x{}", "F".repeat(256)), Number::NotFinite),
            (format!("0x1{}", "0".repeat(256)), Number::NotFinite),
            (format!("0x1{}", "0".repeat(5_000)), Number::NotFinite),
            (format!("9{}", ":0".repeat(500)), Number::NotFinite),
            // Zeros in front count for nothing, and underscores are dropped.
            (format!("0x{}1", "0".repeat(5_000)), Number::Finite),
            (format!("0{}7", "0".repeat(400)), Number::Finite),
            (PAST.replacen("17976", "17_976_", 1), Number::NotFinite),
            ("0".to_owned(), Number::Finite),
            ("0b1_0".to_owned(), Number::Finite),
            ("1:30".to_owned(), Number::Finite),
        ] {
            assert_eq!(int(&text), read, "{text:.80}");
        }
    }

    #[test]
    fn a_text_python_reads_no_integer_in_is_unreadable() {
        for text in [
            "0b_",
            "0x_",
            "-0b_",
            "0x__",
            "",
            "x",
            "2024-01-31",
            "1:",
            ":1",
            "1:x",
            "08",
            "0b2",
            "0xg",
            "1.5",
            "---5",
            "0o8",
            "+ + 5",
        ] {
            assert_eq!(int(text), Number::Unreadable, "{text}");
        }
        // `!!int` also takes blanks, a second sign and the radix's own prefix.
        for text in [
            "+-5", "--5", " 5", "5 ", "0o17", "0O17", "0b0B1", "0x0X1f", "0x0xF", "0b0b1", "1: 5",
            "\u{0665}",
        ] {
            assert_eq!(int(text), Number::Finite, "{text}");
        }
    }

    #[test]
    fn a_float_is_read_as_python_reads_it() {
        for text in ["5", "1.5", "1_0.5", "-1.5", "+1e5", "inf-", " 5 "] {
            let read = if text == "inf-" {
                Number::Unreadable
            } else {
                Number::Finite
            };
            assert_eq!(float(text), read, "{text}");
        }
        for text in [
            ".inf",
            "-.INF",
            "+.Inf",
            ".nan",
            ".NaN",
            "inf",
            "-Infinity",
            "nan",
            "1e999",
            "1.0e+3_09",
        ] {
            assert_eq!(float(text), Number::NotFinite, "{text}");
        }
        for text in ["", "x", "1:", "2024-01-31", "0x1F", "1.5.5", "._", "-"] {
            assert_eq!(float(text), Number::Unreadable, "{text}");
        }
        // The largest float, and the first decimal past it.
        assert_eq!(float("1.7976931348623157e+308"), Number::Finite);
        assert_eq!(float("1.7976931348623159e+308"), Number::NotFinite);
        // Each group of a sexagesimal is 60 times the next: 3e306 minutes, not 3e306 seconds.
        assert_eq!(float("3e306:0"), Number::NotFinite);
        assert_eq!(float("2e306:0"), Number::Finite);
        assert_eq!(float("5e304:0:0"), Number::NotFinite);
        assert_eq!(float("4e304:0:0"), Number::Finite);
        assert_eq!(float("0:3e306"), Number::Finite);
        // The largest float in base 60, whose sum rounds up, and a number clearly past it.
        assert_eq!(float(&past_in(60, 11)), Number::Finite);
        assert_eq!(
            float(&past_in(60, 12).replacen("4:", "5:", 1)),
            Number::NotFinite
        );
        assert_eq!(float("\u{0665}"), Number::Finite);
    }

    #[test]
    fn a_timestamp_exists_when_the_calendar_and_the_clock_have_it() {
        let exists = |text: &str| timestamp(text.as_bytes()).map(|stamp| stamp.exists);
        for text in [
            "2024-01-31",
            "2024-1-3",
            "0001-01-01",
            "9999-12-31",
            "2024-02-29",
            "2000-02-29",
            "2024-04-30",
            "2024-01-31T10:00:00",
            "2024-01-31t23:59:59Z",
            "2024-1-1 1:00:00",
            "2024-01-31 \t 10:00:00.",
            "2024-01-31\n  10:00:00.123456789  Z",
            "2024-01-31 10:00:00 +5",
            "2024-01-31 10:00:00-05:30",
            "2024-01-31 10:00:00+23:59",
            "2024-01-31 10:00:00\n +5",
        ] {
            assert_eq!(exists(text), Some(true), "{text}");
        }
        for text in [
            "0000-01-01",
            "2024-00-01",
            "2024-13-01",
            "2024-01-00",
            "2024-01-32",
            "2024-04-31",
            "2023-02-29",
            "1900-02-29",
            "2024-02-30",
            "2024-13-45T10:00:00",
            "2024-01-31T24:00:00",
            "2024-01-31T10:60:00",
            "2024-01-31T10:00:60",
            "2024-01-31T10:00:00+24",
            "2024-01-31T10:00:00-23:60",
        ] {
            assert_eq!(exists(text), Some(false), "{text}");
        }
        for text in [
            "",
            "24-01-31",
            "20240-01-31",
            "2024-001-1",
            "2024-1-",
            "2024-01-311",
            "2024/01/31",
            "2024-01-31 ",
            "2024-01-31T",
            "2024-01-31-10:00:00",
            "2024-01-31T 10:00:00",
            "2024-01-3110:00:00",
            "2024-01-31\n\n10:00:00",
            "2024-01-31T001:00:00",
            "2024-01-31T10:0:00",
            "2024-01-31T10:00",
            "2024-01-31T10:00:0",
            "2024-01-31T10:00:00,5",
            "2024-01-31T10:00:00z",
            "2024-01-31T10:00:00 UTC",
            "2024-01-31T10:00:00+",
            "2024-01-31T10:00:00+5:",
            "2024-01-31T10:00:00+05:3",
            "2024-01-31T10:00:00+005",
            "2024-01-31T10:00:00Z ",
        ] {
            assert_eq!(exists(text), None, "{text}");
        }
    }

    #[test]
    fn a_plain_date_is_two_digits_each_and_a_time_frees_them() {
        for text in [
            "2024-01-31",
            "2024-13-45",
            "2024-1-3 1:00:00",
            "2024-1-31T10:00:00Z",
        ] {
            assert_eq!(resolve(text), K::TIMESTAMP, "{text}");
        }
        for text in [
            "2024-1-31",
            "2024-01-3",
            "2024-1-3",
            "2024-01-31T 10:00:00",
            "2024-01-31T10:00:00z",
        ] {
            assert_eq!(resolve(text), K::PLAIN, "{text}");
        }
        assert_eq!(resolve(""), K::NULL);
    }

    #[test]
    fn a_tag_is_read_by_the_name_it_stands_for() {
        for (text, read) in [
            ("!", Tag::NonSpecific),
            ("!<!>", Tag::NonSpecific),
            ("!!null", Tag::Null),
            ("!!bool", Tag::Bool),
            ("!!int", Tag::Int),
            ("!<tag:yaml.org,2002:int>", Tag::Int),
            ("!!float", Tag::Float),
            ("!!%66loat", Tag::Float),
            ("!!fl%6Fa%74", Tag::Float),
            ("!!binary", Tag::Binary),
            ("!!timestamp", Tag::Timestamp),
            ("!!str", Tag::Str),
            ("!!seq", Tag::Seq),
            ("!!omap", Tag::Pairs),
            ("!!pairs", Tag::Pairs),
            ("!!map", Tag::Map),
            ("!!set", Tag::Set),
            ("!!value", Tag::Key),
            ("!!merge", Tag::Key),
            ("!foo", Tag::Unknown),
            ("!int", Tag::Unknown),
            ("!!foo", Tag::Unknown),
            ("!!Int", Tag::Unknown),
            ("!<int>", Tag::Unknown),
            ("!<!!int>", Tag::Unknown),
            ("!!int%", Tag::Unknown),
            ("!!int%zz", Tag::Unknown),
            ("!!%C3%A9", Tag::Unknown),
        ] {
            assert_eq!(tag(text), read, "{text}");
        }
    }

    #[test]
    fn a_boolean_is_one_of_six_words_in_any_case() {
        for text in ["yes", "No", "TRUE", "fAlse", "on", "OFF"] {
            assert!(is_bool(text), "{text}");
        }
        for text in ["", "y", "0", "yes "] {
            assert!(!is_bool(text), "{text}");
        }
    }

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
