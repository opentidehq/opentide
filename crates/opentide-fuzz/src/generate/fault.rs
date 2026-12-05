//! One field wrong: how a generated value stops being valid.
//!
//! [`inject`] picks one place in a tree and breaks it in one of the ways an
//! author does: a key removed, a value of the wrong type, `null`, an empty
//! string, a name no vocabulary holds, a number out of range, a key the
//! model does not know. What it did is returned, so a test can name it.

use opentide_core::json::Json;

use super::Draw;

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
}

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
        Json::Str(_) => match draw.below(3) {
            0 => Json::Int(draw.range(-5, 50)),
            1 => Json::Bool(draw.flip()),
            _ => Json::Array(vec![Json::str("x")]),
        },
        Json::Int(_) | Json::UInt(_) | Json::Float(_) => match draw.below(3) {
            0 => Json::str("not a number"),
            1 => Json::Bool(true),
            _ => Json::Array(vec![]),
        },
        Json::Bool(_) => match draw.below(2) {
            0 => Json::str("maybe"),
            _ => Json::Int(2),
        },
        Json::Array(_) => match draw.below(3) {
            0 => Json::str("scalar"),
            1 => Json::object([("k", Json::Int(1))]),
            _ => Json::Int(0),
        },
        Json::Object(_) => match draw.below(3) {
            0 => Json::str("scalar"),
            1 => Json::Array(vec![Json::Int(1)]),
            _ => Json::Bool(false),
        },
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
    let kind = match draw.below(9) {
        0 => Kind::Removed,
        1 | 2 => Kind::WrongType,
        3 => Kind::Null,
        4 => Kind::Empty,
        5 => Kind::BadName,
        6 => Kind::Huge,
        7 => Kind::Repeated,
        _ => Kind::UnknownKey,
    };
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

    #[test]
    fn a_scalar_has_nothing_to_break() {
        let mut u = Unstructured::new(&[1, 2, 3]);
        assert_eq!(inject(&mut Draw::new(&mut u), &mut Json::Int(3)), None);
    }
}
