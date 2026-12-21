//! One field wrong: how a generated value stops being valid.
//!
//! [`inject`] picks one place in a tree and breaks it in one of the ways an
//! author does: a key removed, a value of the wrong type, `null`, an empty
//! string, a name no vocabulary holds, a number out of range, a key the
//! model does not know. What it did is returned, so a test can name it.
//! [`multibyte`] and [`extreme_count`] are two more: a short text that ends
//! in a character of more than one byte, and a duration whose count is at
//! the edge of what an integer holds.

use opentide_core::json::Json;

use super::{Draw, pools};
use crate::choose;

/// How a field was broken.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// The key is gone (a required field missing).
    Removed,
    /// The value has another JSON type.
    WrongType,
    /// The value is `null`.
    Null,
    /// A string is empty.
    Empty,
    /// A string is a name nothing accepts.
    BadName,
    /// A number is out of any range.
    Huge,
    /// A key nothing knows is added to an object.
    UnknownKey,
    /// A list item is repeated.
    Repeated,
    /// A short text (a duration, a status, a name) ends in a character of
    /// two, three or four bytes: code that takes a text's last byte for its
    /// last character fails on it (#1926). Made by [`multibyte`], not
    /// [`inject`]: its choices are drawn after every other, so that the
    /// inputs saved for the generators read as they did.
    Multibyte,
    /// A duration (`1d`, `30m`) keeps its unit and takes a count at the edge
    /// of an integer: `i64::MAX`, the first count past it, sixteen nines.
    /// Code that multiplies the count by its unit without a check overflows
    /// on it (#1928). Made by [`extreme_count`], after every other choice,
    /// for the same reason as [`Kind::Multibyte`].
    ExtremeCount,
    /// The rule keeps one Splunk block and its `lookback` takes a count at
    /// the edge of an integer in days or hours: the shape of #1928, which the
    /// dry run turns into minutes (`count * 1440`) and a wrapped product
    /// shows in the payload. Made by [`splunk_lookback_edge`], after every
    /// other choice, for the same reason as [`Kind::Multibyte`] (#4124).
    SplunkLookbackEdge,
}

/// The characters [`multibyte`] ends a text with: two, three and four bytes
/// long.
const MULTIBYTE: &[char] = &['\u{e9}', '\u{df}', '\u{20ac}', '\u{65e5}', '\u{1f600}'];

/// The longest text, in characters, that [`multibyte`] picks.
const SHORT: usize = 8;

/// A broken field.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fault {
    /// Where, a key or an item's index at each step.
    pub path: Vec<String>,
    /// How.
    pub kind: Kind,
}

fn collect(value: &Json, path: &mut Vec<String>, out: &mut Vec<Vec<String>>) {
    match value {
        Json::Object(map) => {
            for (key, inner) in map {
                path.push(key.clone());
                out.push(path.clone());
                collect(inner, path, out);
                path.pop();
            }
        }
        Json::Array(items) => {
            for (index, inner) in items.iter().enumerate() {
                path.push(index.to_string());
                out.push(path.clone());
                collect(inner, path, out);
                path.pop();
            }
        }
        _ => {}
    }
}

fn at<'v>(value: &'v mut Json, path: &[String]) -> Option<&'v mut Json> {
    let mut here = value;
    for step in path {
        here = match here {
            Json::Object(map) => map.get_mut(step.as_str())?,
            Json::Array(items) => items.get_mut(step.parse::<usize>().ok()?)?,
            _ => return None,
        };
    }
    Some(here)
}

/// The same value with another type.
fn other_type(draw: &mut Draw<'_, '_>, value: &Json) -> Json {
    match value {
        Json::Str(_) => choose!(*draw;
            1 => Json::Int(draw.range(-5, 50)),
            1 => Json::Bool(draw.flip()),
            else 1 => Json::Array(vec![Json::str("x")]),
        ),
        Json::Int(_) | Json::UInt(_) | Json::Float(_) => choose!(*draw;
            1 => Json::str("not a number"),
            1 => Json::Bool(true),
            else 1 => Json::Array(vec![]),
        ),
        Json::Bool(_) => choose!(*draw;
            1 => Json::str("maybe"),
            else 1 => Json::Int(2),
        ),
        Json::Array(_) => choose!(*draw;
            1 => Json::str("scalar"),
            1 => Json::object([("k", Json::Int(1))]),
            else 1 => Json::Int(0),
        ),
        Json::Object(_) => choose!(*draw;
            1 => Json::str("scalar"),
            1 => Json::Array(vec![Json::Int(1)]),
            else 1 => Json::Bool(false),
        ),
        Json::Null => Json::str("not null"),
    }
}

/// Breaks one field of `value`, chosen from `bytes` through `draw`. `None`
/// for a tree with nothing to break.
pub fn inject(draw: &mut Draw<'_, '_>, value: &mut Json) -> Option<Fault> {
    let mut paths = Vec::new();
    collect(value, &mut Vec::new(), &mut paths);
    if paths.is_empty() {
        return None;
    }
    let path = paths.get(draw.below(paths.len()))?.clone();
    let (last, parent_path) = path.split_last()?;
    let kind = choose!(*draw;
        1 => Kind::Removed,
        2 => Kind::WrongType,
        1 => Kind::Null,
        1 => Kind::Empty,
        1 => Kind::BadName,
        1 => Kind::Huge,
        1 => Kind::Repeated,
        else 1 => Kind::UnknownKey,
    );
    let target = at(value, &path)?.clone();
    let parent = if parent_path.is_empty() {
        &mut *value
    } else {
        at(value, parent_path)?
    };
    let applied = match kind {
        Kind::Removed => match parent {
            Json::Object(map) => map.shift_remove(last.as_str()).is_some(),
            Json::Array(items) => {
                let index = last.parse::<usize>().ok()?;
                items.remove(index);
                true
            }
            _ => false,
        },
        Kind::UnknownKey => {
            // An unknown key beside the field, or inside it when it is an object.
            let host = match (&target, parent) {
                (Json::Object(_), _) => at(value, &path)?,
                (_, parent) => parent,
            };
            match host {
                Json::Object(map) => {
                    map.insert("unknown_field".to_owned(), Json::Int(1));
                    true
                }
                _ => false,
            }
        }
        Kind::Repeated => match parent {
            Json::Array(items) => {
                items.push(target);
                true
            }
            _ => false,
        },
        other => {
            let replacement = match other {
                Kind::WrongType => other_type(draw, &target),
                Kind::Null => Json::Null,
                Kind::Empty => Json::str(""),
                Kind::BadName => Json::str("not-a-known-value"),
                _ => Json::Int(i64::MAX),
            };
            *at(value, &path)? = replacement;
            true
        }
    };
    applied.then_some(Fault { path, kind })
}

/// Ends one short text of `value` with a character of more than one byte
/// (#1926). The texts that start with a digit (`1h`, `30m`: the durations,
/// which are read unit by unit) are picked when the tree has any, and any
/// short text otherwise. `None` for a tree with no short text.
pub fn multibyte(draw: &mut Draw<'_, '_>, value: &mut Json) -> Option<Fault> {
    let mut paths = Vec::new();
    collect(value, &mut Vec::new(), &mut paths);
    let short: Vec<Vec<String>> = paths
        .into_iter()
        .filter(|path| {
            matches!(at(value, path), Some(Json::Str(text)) if text.chars().count() <= SHORT)
        })
        .collect();
    let durations: Vec<&Vec<String>> = short
        .iter()
        .filter(|path| {
            matches!(at(value, path), Some(Json::Str(text)) if text.starts_with(|c: char| c.is_ascii_digit()))
        })
        .collect();
    let path = if durations.is_empty() {
        short.get(draw.below(short.len().max(1)))?.clone()
    } else {
        (*durations.get(draw.below(durations.len()))?).clone()
    };
    let ending = draw.pick(MULTIBYTE);
    match at(value, &path)? {
        Json::Str(text) => text.push(ending),
        _ => return None,
    }
    Some(Fault {
        path,
        kind: Kind::Multibyte,
    })
}

/// The split of a duration (`1d`, `30m`, `90S`) into its digits and its
/// unit: `None` for a text that is not one or two ASCII letters after at
/// least one digit.
fn duration(text: &str) -> Option<(&str, &str)> {
    let digits = text.len() - text.trim_start_matches(|c: char| c.is_ascii_digit()).len();
    let (count, unit) = text.split_at(digits);
    (!count.is_empty()
        && (1..=2).contains(&unit.len())
        && unit.chars().all(|c| c.is_ascii_alphabetic()))
    .then_some((count, unit))
}

/// Gives one duration of `value` (`1d`, `30m`) a count at the edge of an
/// integer and keeps its unit (#1928). `None` for a tree with no duration.
pub fn extreme_count(draw: &mut Draw<'_, '_>, value: &mut Json) -> Option<Fault> {
    let mut paths = Vec::new();
    collect(value, &mut Vec::new(), &mut paths);
    let durations: Vec<Vec<String>> = paths
        .into_iter()
        .filter(|path| matches!(at(value, path), Some(Json::Str(text)) if duration(text).is_some()))
        .collect();
    let path = durations.get(draw.below(durations.len().max(1)))?.clone();
    let count = choose!(*draw;
        // i64::MAX: past it once multiplied by any unit longer than one.
        1 => "9223372036854775807",
        // The first count past i64::MAX, and past u64::MAX.
        1 => "9223372036854775808",
        1 => "18446744073709551616",
        // Sixteen nines: in i64, past it in minutes once a day long (#1928).
        1 => "9999999999999999",
        // Zero, and a count with leading zeros.
        1 => "0",
        else 1 => "0000000000000000000001",
    );
    let Json::Str(text) = at(value, &path)? else {
        return None;
    };
    let unit = duration(text)?.1.to_owned();
    *text = format!("{count}{unit}");
    Some(Fault {
        path,
        kind: Kind::ExtremeCount,
    })
}

/// The counts [`splunk_lookback_edge`] writes: `i64::MAX`, past it, past
/// `u64::MAX`, the least that overflows once a day long (6.4e15 days is
/// `i64::MAX` minutes), sixteen nines, and a count with leading zeros.
const EDGE_COUNTS: &[&str] = &[
    "9223372036854775807",
    "9223372036854775808",
    "18446744073709551616",
    "6400000000000000",
    "9999999999999999",
    "0000000000000000000001",
];

/// The units [`splunk_lookback_edge`] writes: the ones that multiply the count.
const EDGE_UNITS: &[&str] = &["d", "h"];

/// Where a Splunk block holds its lookback.
const LOOKBACK: [&str; 3] = ["scheduling", "timerange", "lookback"];

/// Replaces the `configurations` of a rule with one Splunk block, a block of
/// the pool that has a `lookback`, whose count is at the edge of an integer
/// (#1928, #4124): the one place a wrapped count can show, since the dry
/// run of a drawn configuration, with its own statuses, skew and offsets,
/// ends before the payload or refuses a negative lookback through another
/// check. The caller runs the rule in the template workspace and holds the
/// payload to the minutes the lookback names (`exact`). `None` for a tree
/// that is no rule.
pub fn splunk_lookback_edge(draw: &mut Draw<'_, '_>, value: &mut Json) -> Option<Fault> {
    let path: Vec<String> = LOOKBACK.iter().map(|key| (*key).to_owned()).collect();
    let with: Vec<&Json> = pools::blocks_of("splunk")
        .iter()
        .filter(|block| {
            LOOKBACK
                .iter()
                .try_fold(*block, |at, key| at.get(key))
                .is_some()
        })
        .collect();
    let mut block = (*with.get(draw.below(with.len()))?).clone();
    let count = draw.pick(EDGE_COUNTS);
    let unit = draw.pick(EDGE_UNITS);
    *at(&mut block, &path)? = Json::Str(format!("{count}{unit}"));
    let Json::Object(rule) = value else {
        return None;
    };
    rule.insert(
        "configurations".to_owned(),
        Json::object([("splunk", block)]),
    );
    Some(Fault {
        path: vec!["configurations".to_owned(), "splunk".to_owned()],
        kind: Kind::SplunkLookbackEdge,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use arbitrary::Unstructured;

    fn tree() -> Json {
        Json::object([
            ("a", Json::str("x")),
            ("b", Json::Array(vec![Json::Int(1), Json::Int(2)])),
            ("c", Json::object([("d", Json::Bool(true))])),
        ])
    }

    #[test]
    fn an_injected_fault_changes_the_tree() {
        let mut changed = 0;
        for seed in 0..=255u8 {
            let data = [seed, seed.wrapping_mul(31), seed.wrapping_add(7), 9, 4];
            let mut u = Unstructured::new(&data);
            let mut value = tree();
            let fault = inject(&mut Draw::new(&mut u), &mut value);
            if let Some(fault) = fault {
                assert_ne!(value, tree(), "{fault:?}");
                changed += 1;
            }
        }
        assert!(changed > 200, "{changed}");
    }

    /// #1926: a duration of the tree gets a character of more than one byte at its end, and a
    /// tree with no duration gets one at the end of another short text, never a long one.
    #[test]
    fn a_duration_ends_in_a_multi_byte_character() {
        let tree = || {
            Json::object([
                ("frequency", Json::str("1h")),
                ("status", Json::str("STAGING")),
                ("query", Json::str("a query that is longer than a duration")),
                ("n", Json::Int(3)),
            ])
        };
        let mut ends = std::collections::BTreeSet::new();
        for seed in 0..=255u8 {
            let data = [seed, seed.wrapping_mul(31), seed.wrapping_add(7), 9];
            let mut u = Unstructured::new(&data);
            let mut value = tree();
            let fault = multibyte(&mut Draw::new(&mut u), &mut value).expect("a short text");
            assert_eq!(fault.kind, Kind::Multibyte);
            assert_eq!(fault.path, ["frequency"], "{value:?}");
            let Some(Json::Str(text)) = value.get("frequency") else {
                panic!("{value:?}");
            };
            assert!(text.starts_with("1h"), "{text}");
            let last = text.chars().next_back().unwrap_or_default();
            assert!(last.len_utf8() > 1, "{text}");
            ends.insert(last.len_utf8());
        }
        assert_eq!(
            ends.len(),
            3,
            "every length of character is drawn: {ends:?}"
        );

        let mut other = Json::object([
            ("status", Json::str("STAGING")),
            ("query", Json::str("a query that is longer than a duration")),
        ]);
        let mut u = Unstructured::new(&[]);
        let fault = multibyte(&mut Draw::new(&mut u), &mut other).expect("a short text");
        assert_eq!(fault.path, ["status"]);
        assert_eq!(multibyte(&mut Draw::new(&mut u), &mut Json::Int(3)), None);
    }

    /// Every alternative of every `choose!` of this file is written, over a
    /// tree that holds a value of each type (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("fault.rs"),
            0x0aa4_a068_87c9_d4a5,
            |written| {
                let mut state = 0x1926_u64;
                for _ in 0..3_000 {
                    let data: Vec<u8> = (0..24)
                        .map(|_| {
                            state = state
                                .wrapping_mul(6_364_136_223_846_793_005)
                                .wrapping_add(1);
                            state.to_le_bytes()[5]
                        })
                        .collect();
                    let mut value = Json::object([
                        ("s", Json::str("x")),
                        ("n", Json::Int(1)),
                        ("b", Json::Bool(true)),
                        ("l", Json::Array(vec![Json::str("y")])),
                        ("o", Json::object([("d", Json::Int(2))])),
                    ]);
                    let fault = inject(&mut Draw::new(&mut Unstructured::new(&data)), &mut value);
                    written.add(&(fault, &value));
                    let mut durations = Json::object([
                        ("frequency", Json::str("1h")),
                        ("lookback", Json::str("1d")),
                    ]);
                    let fault = extreme_count(
                        &mut Draw::new(&mut Unstructured::new(&data)),
                        &mut durations,
                    );
                    written.add(&(fault, &durations));
                }
            },
        );
    }

    /// #4124: a rule keeps its one Splunk block, with a count at the edge of an integer.
    #[test]
    fn a_splunk_lookback_takes_a_count_at_the_edge_of_an_integer() {
        let mut counts = std::collections::BTreeSet::new();
        for seed in 0..=255u8 {
            let data = [seed, seed.wrapping_mul(31), seed.wrapping_add(7), 9, 4];
            let mut value = Json::object([
                ("name", Json::str("a rule")),
                (
                    "configurations",
                    Json::object([("sentinel", Json::object::<String>([]))]),
                ),
            ]);
            let fault =
                splunk_lookback_edge(&mut Draw::new(&mut Unstructured::new(&data)), &mut value)
                    .expect("the pool has a Splunk block with a lookback");
            assert_eq!(fault.kind, Kind::SplunkLookbackEdge);
            let configurations = value.get("configurations").expect("configurations");
            assert!(configurations.get("sentinel").is_none(), "{value:?}");
            let lookback = LOOKBACK
                .iter()
                .try_fold(configurations.get("splunk").expect("a block"), |at, key| {
                    at.get(key)
                })
                .and_then(Json::as_str)
                .expect("a lookback");
            let (count, unit) = duration(lookback).expect("a duration");
            assert!(EDGE_UNITS.contains(&unit), "{lookback}");
            counts.insert(count.to_owned());
        }
        assert_eq!(counts.len(), EDGE_COUNTS.len(), "{counts:?}");
        assert_eq!(
            splunk_lookback_edge(
                &mut Draw::new(&mut Unstructured::new(&[1, 2, 3])),
                &mut Json::Int(1)
            ),
            None
        );
    }

    #[test]
    fn an_extreme_count_keeps_the_unit_of_a_duration() {
        assert_eq!(duration("1d"), Some(("1", "d")));
        assert_eq!(duration("90ms"), Some(("90", "ms")));
        for not in ["d", "1", "1day", "1d!", "STAGING", "", "1é"] {
            assert_eq!(duration(not), None, "{not:?}");
        }
        let mut counts = std::collections::BTreeSet::new();
        let mut state = 0x1928_u64;
        for _ in 0..512 {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1);
            let data = state.to_le_bytes();
            let mut value = Json::object([
                ("status", Json::str("STAGING")),
                ("lookback", Json::str("1d")),
            ]);
            let fault = extreme_count(&mut Draw::new(&mut Unstructured::new(&data)), &mut value)
                .expect("a duration");
            assert_eq!(fault.path, ["lookback"]);
            assert_eq!(fault.kind, Kind::ExtremeCount);
            let Some(Json::Str(text)) = value.get("lookback") else {
                panic!("the lookback stays a text: {value:?}");
            };
            assert!(
                text.ends_with('d') && text.len() > 2 || text == "0d",
                "{text}"
            );
            assert_eq!(value.get("status"), Some(&Json::str("STAGING")));
            counts.insert(text.clone());
        }
        assert!(counts.contains("9999999999999999d"), "{counts:?}");
        let mut none = Json::object([("status", Json::str("STAGING"))]);
        let mut u = Unstructured::new(&[1, 2, 3]);
        assert_eq!(extreme_count(&mut Draw::new(&mut u), &mut none), None);
    }

    #[test]
    fn a_scalar_has_nothing_to_break() {
        let mut u = Unstructured::new(&[1, 2, 3]);
        assert_eq!(inject(&mut Draw::new(&mut u), &mut Json::Int(3)), None);
    }

    /// Every value `other_type` can return for `value`, over all first bytes and both coin flips.
    fn other_types(value: &Json) -> Vec<Json> {
        let mut seen: Vec<Json> = Vec::new();
        for pick in 0..=255u8 {
            for coin in 0..=1u8 {
                let data = [pick, coin];
                let mut u = Unstructured::new(&data);
                let other = other_type(&mut Draw::new(&mut u), value);
                if !seen.contains(&other) {
                    seen.push(other);
                }
            }
        }
        seen
    }

    fn other_type_at(value: &Json, pick: u8) -> Json {
        let data = [pick, 0];
        let mut u = Unstructured::new(&data);
        other_type(&mut Draw::new(&mut u), value)
    }

    #[test]
    fn a_string_becomes_a_number_a_bool_or_a_list() {
        let seen = other_types(&Json::str("s"));
        assert!(seen.contains(&Json::Int(-5)), "{seen:?}");
        assert!(seen.contains(&Json::Bool(false)), "{seen:?}");
        assert!(seen.contains(&Json::Bool(true)), "{seen:?}");
        assert!(
            seen.contains(&Json::Array(vec![Json::str("x")])),
            "{seen:?}"
        );
        assert!(
            seen.iter()
                .all(|v| matches!(v, Json::Int(-5..=50) | Json::Bool(_) | Json::Array(_))),
            "{seen:?}"
        );
        // The number is drawn from -5 to 50: the low end is negative.
        assert_eq!(other_type_at(&Json::str("s"), 0), Json::Int(-5));
        assert_eq!(other_type_at(&Json::str("s"), 1), Json::Bool(false));
        assert_eq!(
            other_type_at(&Json::str("s"), 2),
            Json::Array(vec![Json::str("x")])
        );
    }

    #[test]
    fn a_number_becomes_a_string_a_bool_or_an_empty_list() {
        for number in [Json::Int(1), Json::UInt(1), Json::Float(1.5)] {
            assert_eq!(other_type_at(&number, 0), Json::str("not a number"));
            assert_eq!(other_type_at(&number, 1), Json::Bool(true));
            assert_eq!(other_type_at(&number, 2), Json::Array(vec![]));
        }
    }

    #[test]
    fn a_bool_becomes_a_string_or_a_number() {
        assert_eq!(other_type_at(&Json::Bool(true), 0), Json::str("maybe"));
        assert_eq!(other_type_at(&Json::Bool(true), 1), Json::Int(2));
    }

    #[test]
    fn a_list_becomes_a_string_an_object_or_a_number() {
        let list = Json::Array(vec![]);
        assert_eq!(other_type_at(&list, 0), Json::str("scalar"));
        assert_eq!(other_type_at(&list, 1), Json::object([("k", Json::Int(1))]));
        assert_eq!(other_type_at(&list, 2), Json::Int(0));
    }

    #[test]
    fn an_object_becomes_a_string_a_list_or_a_bool() {
        let object = Json::object([("a", Json::Int(1))]);
        assert_eq!(other_type_at(&object, 0), Json::str("scalar"));
        assert_eq!(other_type_at(&object, 1), Json::Array(vec![Json::Int(1)]));
        assert_eq!(other_type_at(&object, 2), Json::Bool(false));
    }

    #[test]
    fn null_becomes_a_string() {
        assert_eq!(other_types(&Json::Null), vec![Json::str("not null")]);
    }

    /// Breaks `value` with the single byte `pick`: its one path is taken without a draw, so the
    /// byte chooses the kind (`pick % 9`).
    fn inject_with(pick: u8, mut value: Json) -> (Option<Fault>, Json) {
        let data = [pick];
        let mut u = Unstructured::new(&data);
        let fault = inject(&mut Draw::new(&mut u), &mut value);
        (fault, value)
    }

    fn fault(kind: Kind, path: &[&str]) -> Option<Fault> {
        Some(Fault {
            path: path.iter().map(|step| (*step).to_owned()).collect(),
            kind,
        })
    }

    #[test]
    fn each_draw_breaks_a_field_in_its_own_way() {
        let field = || Json::object([("a", Json::str("x"))]);
        let (found, value) = inject_with(0, field());
        assert_eq!(
            (found, value),
            (
                fault(Kind::Removed, &["a"]),
                Json::object(Vec::<(String, Json)>::new())
            )
        );
        for pick in [1, 2] {
            let (found, value) = inject_with(pick, field());
            assert_eq!(found, fault(Kind::WrongType, &["a"]));
            assert_eq!(value, Json::object([("a", Json::Int(-5))]));
        }
        let (found, value) = inject_with(3, field());
        assert_eq!(found, fault(Kind::Null, &["a"]));
        assert_eq!(value, Json::object([("a", Json::Null)]));
        let (found, value) = inject_with(4, field());
        assert_eq!(found, fault(Kind::Empty, &["a"]));
        assert_eq!(value, Json::object([("a", Json::str(""))]));
        let (found, value) = inject_with(5, field());
        assert_eq!(found, fault(Kind::BadName, &["a"]));
        assert_eq!(value, Json::object([("a", Json::str("not-a-known-value"))]));
        let (found, value) = inject_with(6, field());
        assert_eq!(found, fault(Kind::Huge, &["a"]));
        assert_eq!(value, Json::object([("a", Json::Int(i64::MAX))]));
        // A repeated item needs a list around the field: here there is none.
        assert_eq!(inject_with(7, field()), (None, field()));
        let (found, value) = inject_with(8, field());
        assert_eq!(found, fault(Kind::UnknownKey, &["a"]));
        assert_eq!(
            value,
            Json::object([("a", Json::str("x")), ("unknown_field", Json::Int(1))])
        );
    }

    #[test]
    fn a_list_item_is_removed_or_repeated() {
        let list = || Json::Array(vec![Json::str("x")]);
        let (found, value) = inject_with(0, list());
        assert_eq!(found, fault(Kind::Removed, &["0"]));
        assert_eq!(value, Json::Array(vec![]));
        let (found, value) = inject_with(7, list());
        assert_eq!(found, fault(Kind::Repeated, &["0"]));
        assert_eq!(value, Json::Array(vec![Json::str("x"), Json::str("x")]));
        // No object holds the key: a list cannot take an unknown key.
        assert_eq!(inject_with(8, list()), (None, list()));
    }

    #[test]
    fn an_unknown_key_goes_inside_an_object_field() {
        let tree = Json::object([("o", Json::object([("d", Json::Int(1))]))]);
        // Two places to break (`o`, `o.d`): the first byte picks `o`, the second the kind.
        let mut u = Unstructured::new(&[0, 8]);
        let mut value = tree;
        let found = inject(&mut Draw::new(&mut u), &mut value);
        assert_eq!(found, fault(Kind::UnknownKey, &["o"]));
        assert_eq!(
            value,
            Json::object([(
                "o",
                Json::object([("d", Json::Int(1)), ("unknown_field", Json::Int(1))])
            )])
        );
    }

    #[test]
    fn every_key_and_every_list_index_is_a_place_to_break() {
        let mut paths = Vec::new();
        collect(&tree(), &mut Vec::new(), &mut paths);
        let steps: Vec<Vec<&str>> = paths
            .iter()
            .map(|path| path.iter().map(String::as_str).collect())
            .collect();
        assert_eq!(
            steps,
            vec![
                vec!["a"],
                vec!["b"],
                vec!["b", "0"],
                vec!["b", "1"],
                vec!["c"],
                vec!["c", "d"]
            ]
        );
    }
}
