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

/// Many inputs of pseudo-random bytes (splitmix64), the same on every run: the
/// tests of the targets draw from them.
#[cfg(test)]
pub fn seeded_inputs() -> impl Iterator<Item = Vec<u8>> {
    (0..4000_u64).map(|seed| {
        let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let mut bytes = Vec::with_capacity(512);
        while bytes.len() < 512 {
            state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            bytes.extend_from_slice(&(z ^ (z >> 31)).to_le_bytes());
        }
        bytes
    })
}

/// The inputs whose first `int_in_range(0..=max)` draw is `arm`: a test of one
/// arm of a `match` on that draw.
#[cfg(test)]
pub fn drawing_arm(max: u8, arm: u8) -> impl Iterator<Item = Vec<u8>> {
    seeded_inputs()
        .filter(move |bytes| Unstructured::new(bytes).int_in_range(0..=max).ok() == Some(arm))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn depth_of(value: &Json) -> usize {
        match value {
            Json::Array(items) => 1 + items.iter().map(depth_of).max().unwrap_or(0),
            Json::Object(members) => 1 + members.values().map(depth_of).max().unwrap_or(0),
            _ => 0,
        }
    }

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

    #[test]
    fn a_string_is_a_known_shape_or_bounded_text_and_both_come_up() {
        let (mut known, mut other, mut longest, mut empty) = (0, 0, 0_usize, 0);
        for bytes in seeded_inputs() {
            let text = string(&mut Unstructured::new(&bytes)).expect("enough bytes");
            if text.is_empty() {
                empty += 1;
            }
            if STRINGS.contains(&text.as_str()) {
                known += 1;
            } else {
                other += 1;
            }
            longest = longest.max(text.chars().count());
        }
        assert_ne!(
            string(&mut Unstructured::new(&[])).as_deref(),
            Ok("xyzzy"),
            "a string is not a constant"
        );
        // Two in three are a known shape, the rest are what the bytes spell.
        assert!(known > other, "known {known}, other {other}");
        assert!(other > 500, "other {other}");
        assert!(empty < 2000, "empty {empty}: the strings are not all empty");
        assert!(longest <= 64, "longest {longest}");
    }

    #[test]
    fn a_string_of_the_bytes_is_cut_at_sixty_four_characters() {
        // Some first byte answers `ratio(2, 3)` false: the text is the bytes'.
        let mut longest = 0;
        for first in 0..=u8::MAX {
            let mut bytes = vec![first];
            bytes.extend_from_slice("x".repeat(200).as_bytes());
            let text = string(&mut Unstructured::new(&bytes)).expect("enough bytes");
            longest = longest.max(text.chars().count());
            assert!(text.chars().count() <= 64, "{text:?}");
        }
        assert_eq!(longest, 64);
    }

    #[test]
    fn a_value_has_every_kind_and_is_no_deeper_than_asked() {
        let mut kinds = [0_u32; 7];
        let mut deepest = 0;
        let mut widest_array = 0;
        for bytes in seeded_inputs() {
            let value = json(&mut Unstructured::new(&bytes), 3, &["k"]).expect("bytes");
            assert!(depth_of(&value) <= 3, "{}", value.to_compact());
            deepest = deepest.max(depth_of(&value));
            let mut stack = vec![&value];
            while let Some(item) = stack.pop() {
                let kind = match item {
                    Json::Null => 0,
                    Json::Bool(_) => 1,
                    Json::Int(_) | Json::UInt(_) => 2,
                    Json::Float(_) => 3,
                    Json::Str(_) => 4,
                    Json::Array(items) => {
                        widest_array = widest_array.max(items.len());
                        stack.extend(items);
                        5
                    }
                    Json::Object(members) => {
                        stack.extend(members.values());
                        6
                    }
                };
                kinds[kind] += 1;
            }
        }
        assert!(kinds.iter().all(|n| *n > 100), "{kinds:?}");
        assert_eq!(deepest, 3);
        assert_eq!(widest_array, 4);
    }

    #[test]
    fn a_value_of_depth_zero_is_a_scalar() {
        for bytes in seeded_inputs().take(1000) {
            let value = json(&mut Unstructured::new(&bytes), 0, &["k"]).expect("bytes");
            assert_eq!(depth_of(&value), 0, "{}", value.to_compact());
        }
    }

    #[test]
    fn an_object_has_up_to_eight_members_named_from_the_keys_nine_times_in_ten() {
        let (mut most, mut listed, mut other) = (0, 0, 0);
        let keys: Vec<String> = (0..40).map(|n| format!("zz-key-{n}")).collect();
        let keys: Vec<&str> = keys.iter().map(String::as_str).collect();
        for bytes in seeded_inputs() {
            let made = object(&mut Unstructured::new(&bytes), 0, &keys).expect("bytes");
            assert!(made.len() <= 8);
            most = most.max(made.len());
            for key in made.keys() {
                if key.starts_with("zz-key-") {
                    listed += 1;
                } else {
                    other += 1;
                }
            }
        }
        assert_eq!(most, 8);
        assert!(listed > 0 && other > 0, "listed {listed}, other {other}");
        assert!(listed > other, "listed {listed}, other {other}");
    }

    #[test]
    fn an_object_with_no_keys_to_choose_from_is_named_by_strings() {
        let mut members = 0;
        for bytes in seeded_inputs().take(500) {
            let made = object(&mut Unstructured::new(&bytes), 0, &[]).expect("no keys is no error");
            members += made.len();
        }
        assert!(members > 100, "{members}");
    }

    #[test]
    fn a_list_has_up_to_max_items() {
        for max in [0_usize, 1, 3] {
            let mut longest = 0;
            let mut shortest = usize::MAX;
            for bytes in seeded_inputs().take(1000) {
                let mut n = 0;
                let items = list(&mut Unstructured::new(&bytes), max, |_| {
                    n += 1;
                    Ok(n)
                })
                .expect("bytes");
                assert_eq!(items, (1..=items.len()).collect::<Vec<_>>());
                longest = longest.max(items.len());
                shortest = shortest.min(items.len());
            }
            assert_eq!(longest, max, "max {max}");
            assert_eq!(shortest, 0, "max {max}");
        }
    }
}
