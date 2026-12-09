//! A vocabulary document (`<field>.vocab.toml`) from the model, and the
//! versions it names.

use opentide_core::json::Json;
use opentide_schema::vocab::Version;

use super::fault::{self, Fault};
use super::{Draw, render};
use crate::choose;

/// One key of a generated vocabulary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Key {
    /// The key's name.
    pub name: String,
    /// The version it was added in.
    pub added: Version,
    /// The version it was removed in, when it was.
    pub removed: Option<Version>,
}

/// A generated vocabulary document.
#[derive(Debug, Clone)]
pub struct Document {
    /// The file's name, `<field>.vocab.toml`.
    pub file_name: String,
    /// The TOML text.
    pub text: String,
    /// The keys the document holds, in order; what a valid document reads as.
    pub keys: Vec<Key>,
    /// The broken field; `None` for a valid document.
    pub fault: Option<Fault>,
}

/// A version, `major.minor`, small enough to meet its neighbours often.
pub fn version(draw: &mut Draw<'_, '_>) -> Version {
    let major = u32::try_from(draw.range(0, 4)).unwrap_or(0);
    let minor = u32::try_from(draw.range(0, 12)).unwrap_or(0);
    Version::new(major, minor)
}

/// Text that is, or nearly is, a version: what `parse_version` reads.
pub fn version_text(draw: &mut Draw<'_, '_>) -> String {
    choose!(*draw;
        1 => draw.range(0, 99).to_string(),
        1 => format!("{}.{}", draw.range(0, 9), draw.range(0, 9)),
        1 => format!("{}.{}", draw.range(0, 99_999_999_999), draw.range(0, 9)),
        1 => format!(" {}.{}", draw.range(0, 9), draw.range(0, 9)),
        1 => format!(
            "{}.{}.{}",
            draw.range(0, 9),
            draw.range(0, 9),
            draw.range(0, 9)
        ),
        1 => format!("{}.", draw.range(0, 9)),
        1 => format!("-{}.{}", draw.range(0, 9), draw.range(0, 9)),
        else 1 => format!(
            "{}.{}",
            draw.range(4_294_967_290, 4_294_967_300),
            draw.range(0, 9)
        ),
    )
}

/// A vocabulary document with up to six keys, valid or with one field wrong.
pub fn document(draw: &mut Draw<'_, '_>) -> Document {
    let field = draw.word().to_owned();
    let count = draw.below(7);
    let mut keys: Vec<Key> = Vec::new();
    for index in 0..count {
        let added = version(draw);
        let removed = if draw.chance(1, 3) {
            let later = Version::new(
                added.major,
                added
                    .minor
                    .saturating_add(1 + u32::try_from(draw.range(0, 5)).unwrap_or(0)),
            );
            Some(later)
        } else {
            None
        };
        keys.push(Key {
            name: format!("{}-{index}", draw.word()),
            added,
            removed,
        });
    }
    let entries = keys
        .iter()
        .map(|key| {
            let mut entry = Json::object([
                ("version", Json::Str(key.added.to_string())),
                ("name", Json::Str(key.name.clone())),
            ]);
            if let Json::Object(map) = &mut entry {
                if let Some(removed) = key.removed {
                    map.insert("removed".to_owned(), Json::Str(removed.to_string()));
                }
                map.insert("description".to_owned(), Json::Str(draw.text()));
            }
            entry
        })
        .collect();
    let mut tree = Json::object([
        ("name", Json::Str(draw.name())),
        ("field", Json::Str(field.clone())),
        ("description", Json::Str(draw.text())),
        ("key", Json::str("name")),
    ]);
    if let Json::Object(map) = &mut tree {
        map.insert("keys".to_owned(), Json::Array(entries));
    }
    let fault = if draw.chance(1, 5) {
        fault::inject(draw, &mut tree)
    } else {
        None
    };
    Document {
        file_name: format!("{field}.vocab.toml"),
        text: render::toml(&tree),
        keys,
        fault,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use arbitrary::Unstructured;

    fn version_text_for(first: u8) -> String {
        let mut data = vec![first];
        data.extend([9; 40]);
        let mut u = Unstructured::new(&data);
        version_text(&mut Draw::new(&mut u))
    }

    /// Every alternative of every `choose!` of this file is written
    /// (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("vocab.rs"),
            0xb1ce_e608_25a3_35e5,
            |written| {
                for first in 0..=255u8 {
                    written.add(&version_text_for(first));
                }
            },
        );
    }

    #[test]
    fn version_text_is_a_number_a_version_or_one_of_the_near_misses() {
        // Every fill byte is 9: a digit range reaches its top, a wide one
        // lands somewhere inside.
        let want = [
            "9",
            "9.9",
            "",
            " 9.9",
            "9.9.9",
            "9.",
            "-9.9",
            "4294967299.9",
        ];
        for (arm, want) in want.into_iter().enumerate() {
            let text = version_text_for(u8::try_from(arm).unwrap());
            if arm == 2 {
                let (major, minor) = text.split_once('.').expect("a dot");
                // Wider than the near-miss of the last arm, which sits just past `u32`.
                assert!(
                    major.parse::<u64>().expect("a number") > 4_294_967_300,
                    "{text}"
                );
                assert_eq!(minor, "9");
            } else {
                assert_eq!(text, want, "arm {arm}");
            }
        }
        let mut u = Unstructured::new(&[]);
        assert_eq!(version_text(&mut Draw::new(&mut u)), "0");
    }
}
