//! Generators the connector targets share: a JSON value built from the keys
//! and strings a platform's listing really holds, so a rule reaches the
//! conversion's branches instead of failing at its first missing field.

use arbitrary::{Arbitrary, Unstructured};
use opentide_core::json::{Json, Object};

/// Strings a listing holds or a file name could be made of: the shapes that
/// have broken importers (separators, device names, line breaks, YAML words).
const STRINGS: &[&str] = &[
    "",
    "a",
    "Rule one",
    "rule one",
    "RULE ONE",
    "../../etc/passwd",
    "a/b\\c",
    "con",
    "CON.txt",
    "NUL",
    "com1",
    ".",
    "..",
    "...",
    " ",
    "é",
    "😀",
    "a\rb",
    "a\r\nb",
    "a\nb",
    "  padded  ",
    "\u{feff}",
    "\u{feff}name",
    "trailing ",
    "a\u{85}b",
    "a\u{2028}b",
    "tab\there",
    "nul\0byte",
    "key: value",
    "- item",
    "# comment",
    "'quoted'",
    "\"double\"",
    "|",
    ">",
    "true",
    "null",
    "~",
    "1e3",
    "0x1F",
    "1.0",
    "-0",
    "2026-01-02T03:04:05Z",
    "00000000-0000-0000-0000-000000000000",
    "123e4567-e89b-12d3-a456-426614174000",
    "{123E4567-E89B-12D3-A456-426614174000}",
    "urn:uuid:123e4567-e89b-12d3-a456-426614174000",
    "PT5H",
    "P1D",
    "5m",
    "1h",
    "scheduled",
    "Scheduled",
    "NRT",
    "query",
    "threshold",
    "eql",
    "esql",
    "kuery",
    "lucene",
    "SecurityEvent | where EventID == 4625",
    "from logs-* | limit 10",
    "process where process.name == \"cmd.exe\"",
    "CVE-2026-0001",
    "GHSA-xxxx-xxxx-xxxx",
    "T1059.001",
    "TA0002",
    "High",
    "critical",
    "x\u{feff}y",
    "x\u{fffe}y",
];

/// A string: a known shape (two in three) or whatever the bytes spell.
pub fn string(u: &mut Unstructured<'_>) -> arbitrary::Result<String> {
    if u.ratio(2, 3)? {
        Ok((*u.choose(STRINGS)?).to_owned())
    } else {
        let text = String::arbitrary(u)?;
        // Bounded, so a long run does not spend the input on one string.
        Ok(text.chars().take(64).collect())
    }
}

/// A JSON value at most `depth` levels deep. An object's keys come from
/// `keys` nine times in ten.
pub fn json(u: &mut Unstructured<'_>, depth: u8, keys: &[&str]) -> arbitrary::Result<Json> {
    let kind = if depth == 0 {
        u.int_in_range(0..=5)?
    } else {
        u.int_in_range(0..=8)?
    };
    Ok(match kind {
        0 => Json::Null,
        1 => Json::Bool(bool::arbitrary(u)?),
        2 => Json::Int(i64::arbitrary(u)?),
        3 => {
            let float = f64::arbitrary(u)?;
            if float.is_finite() {
                Json::Float(float)
            } else {
                Json::Int(0)
            }
        }
        4 | 5 => Json::Str(string(u)?),
        6 => {
            let mut items = Vec::new();
            while items.len() < 4 && u.arbitrary::<bool>()? {
                items.push(json(u, depth - 1, keys)?);
            }
            Json::Array(items)
        }
        _ => Json::Object(object(u, depth - 1, keys)?),
    })
}

/// An object of at most eight members.
pub fn object(u: &mut Unstructured<'_>, depth: u8, keys: &[&str]) -> arbitrary::Result<Object> {
    let mut object = Object::new();
    while object.len() < 8 && u.arbitrary::<bool>()? {
        let key = if !keys.is_empty() && u.ratio(9, 10)? {
            (*u.choose(keys)?).to_owned()
        } else {
            string(u)?
        };
        object.insert(key, json(u, depth, keys)?);
    }
    Ok(object)
}

/// Up to `max` values of `item`.
pub fn list<T>(
    u: &mut Unstructured<'_>,
    max: usize,
    mut item: impl FnMut(&mut Unstructured<'_>) -> arbitrary::Result<T>,
) -> arbitrary::Result<Vec<T>> {
    let mut items = Vec::new();
    while items.len() < max && u.arbitrary::<bool>()? {
        items.push(item(u)?);
    }
    Ok(items)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_value_is_bounded_and_the_input_may_run_out() {
        let bytes = [0xA5_u8; 4096];
        let mut u = Unstructured::new(&bytes);
        let value = json(&mut u, 3, &["name"]).expect("enough bytes");
        assert!(value.to_compact().len() < 100_000);
        let mut empty = Unstructured::new(&[]);
        // An empty input is the shortest value, not an error: `ratio` and
        // `int_in_range` answer from nothing.
        assert!(json(&mut empty, 2, &[]).is_ok());
    }
}
