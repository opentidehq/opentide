//! The opentide marker a description carries (#4228, RFC 0041): a line
//! `opentide: <uuid>`, by which deploy finds, on a tenant, a rule it created
//! but whose vendor id it did not record.
//!
//! A line is a marker only when, trimmed, it is exactly the prefix and a
//! UUID in its 8-4-4-4-12 hexadecimal shape: a line that mentions the
//! marker among other words, or whose UUID is longer or cut, is not one.
//! Deploy writes the lowercase canonical UUID, and markers are compared
//! exactly: a UUID held in another case is not the rule's marker.

/// What a marker line starts with.
pub const DESCRIPTION_MARKER: &str = "opentide: ";

/// The marker line of the rule called *uuid*: `opentide: <uuid>`.
#[must_use]
pub fn description_line(uuid: &str) -> String {
    format!("{DESCRIPTION_MARKER}{uuid}")
}

/// The UUIDs of the marker lines *text* holds, as held, in order.
#[must_use]
pub fn description_uuids(text: &str) -> Vec<String> {
    text.lines()
        .filter_map(|line| line.trim().strip_prefix(DESCRIPTION_MARKER))
        .filter(|uuid| is_uuid(uuid))
        .map(str::to_owned)
        .collect()
}

/// The UUID of the marker on the last line of *text*, lower case, when that
/// line is one: trimmed (a `\r` included), the prefix and a whole UUID, the
/// prefix and the UUID compared ignoring case (Exabeam's rule, exabeam-1.0).
/// A text ending in a line break has its last line before it; a blank line
/// after it is the last line, and is no marker.
#[must_use]
pub fn last_line_uuid(text: &str) -> Option<String> {
    let line = text.lines().last()?.trim();
    let (prefix, uuid) = (
        line.get(..DESCRIPTION_MARKER.len())?,
        line.get(DESCRIPTION_MARKER.len()..)?,
    );
    (prefix.eq_ignore_ascii_case(DESCRIPTION_MARKER) && is_uuid(uuid))
        .then(|| uuid.to_ascii_lowercase())
}

/// Whether *text* holds the marker line of the rule called *uuid*.
#[must_use]
pub fn description_marks(text: &str, uuid: &str) -> bool {
    description_uuids(text).iter().any(|held| held == uuid)
}

/// One rule of a tenant's listing: its vendor id and the UUIDs its markers
/// carry, whatever the platform's marker is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Marked {
    /// The vendor's id of the rule.
    pub id: String,
    /// The UUIDs of its markers, as held.
    pub uuids: Vec<String>,
}

/// The ids of the listed rules a marker of the rule called *uuid* is on,
/// compared exactly, in listing order, each once.
#[must_use]
pub fn ids_marked<'a>(listing: &'a [Marked], uuid: &str) -> Vec<&'a str> {
    let mut ids: Vec<&str> = Vec::new();
    for rule in listing {
        if rule.uuids.iter().any(|held| *held == uuid) && !ids.contains(&rule.id.as_str()) {
            ids.push(&rule.id);
        }
    }
    ids
}

/// Whether *text* is a UUID: 32 hexadecimal digits in groups of 8, 4, 4, 4
/// and 12 joined by `-`.
#[must_use]
pub fn is_uuid(text: &str) -> bool {
    let groups: Vec<&str> = text.split('-').collect();
    groups.len() == 5
        && groups
            .iter()
            .zip([8, 4, 4, 4, 12])
            .all(|(group, len)| group.len() == len && group.bytes().all(|b| b.is_ascii_hexdigit()))
}

#[cfg(test)]
mod tests {
    use super::{
        Marked, description_line, description_marks, description_uuids, ids_marked, is_uuid,
        last_line_uuid,
    };

    const U: &str = "abcdef01-0000-4000-8003-00000000005a";

    #[test]
    fn the_line_is_the_prefix_and_the_uuid() {
        assert_eq!(description_line(U), format!("opentide: {U}"));
    }

    #[test]
    fn each_marker_line_is_read_trimmed_and_as_held() {
        let text = format!(
            "Finds X.\n\n  opentide: {}  \r\nopentide: {U}",
            U.to_uppercase()
        );
        assert_eq!(
            description_uuids(&text),
            vec![U.to_uppercase(), U.to_owned()]
        );
    }

    #[test]
    fn a_line_mentioning_the_marker_among_words_is_not_one() {
        assert!(description_uuids(&format!("see opentide: {U}")).is_empty());
        assert!(description_uuids(&format!("opentide: {U} (copy)")).is_empty());
        assert!(description_uuids(&format!("opentide:{U}")).is_empty());
    }

    #[test]
    fn a_longer_or_cut_uuid_is_not_a_marker() {
        assert!(description_uuids(&format!("opentide: {U}0")).is_empty());
        assert!(description_uuids(&format!("opentide: {}", &U[..35])).is_empty());
        assert!(!description_marks(&format!("opentide: {U}0"), U));
    }

    #[test]
    fn marks_compares_whole_uuids_exactly() {
        let text = format!("x\nopentide: {U}");
        assert!(description_marks(&text, U));
        assert!(!description_marks(&text, &U.to_uppercase()));
        assert!(!description_marks(
            &format!("x\nopentide: {}", U.to_uppercase()),
            U
        ));
        assert!(!description_marks(
            &text,
            "00000000-0000-4000-8003-000000000052"
        ));
        assert!(!description_marks("x", U));
    }

    #[test]
    fn the_last_line_marker_is_read_lower_cased_ignoring_case() {
        assert_eq!(
            last_line_uuid(&format!("Finds X.\n\nopentide: {U}")),
            Some(U.to_owned())
        );
        assert_eq!(
            last_line_uuid(&format!(
                "Finds X.\r\n  OpenTide: {}  \r\n",
                U.to_uppercase()
            )),
            Some(U.to_owned())
        );
        assert_eq!(
            last_line_uuid(&format!("opentide: {U}\n")),
            Some(U.to_owned())
        );
    }

    #[test]
    fn only_the_last_line_is_a_marker() {
        assert_eq!(last_line_uuid(&format!("opentide: {U}\nmore")), None);
        assert_eq!(last_line_uuid(&format!("opentide: {U}\n\n")), None);
        assert_eq!(last_line_uuid(&format!("opentide: {U}\n \n")), None);
        assert_eq!(last_line_uuid(""), None);
    }

    #[test]
    fn a_last_line_that_is_not_exactly_the_marker_is_none() {
        assert_eq!(last_line_uuid(&format!("opentide: {U}0")), None);
        assert_eq!(last_line_uuid(&format!("opentide: {}", &U[..35])), None);
        assert_eq!(last_line_uuid(&format!("see opentide: {U}")), None);
        assert_eq!(last_line_uuid(&format!("opentide:{U}")), None);
        assert_eq!(last_line_uuid(&format!("opentidex {U}")), None);
        assert_eq!(last_line_uuid("opentide: "), None);
        assert_eq!(last_line_uuid("opentide"), None);
        assert_eq!(last_line_uuid("é"), None);
        assert_eq!(last_line_uuid(&format!("opentidé{U}")), None);
        assert_eq!(last_line_uuid(&format!("opentide:é{U}")), None);
    }

    fn marked(id: &str, uuids: &[&str]) -> Marked {
        Marked {
            id: id.to_owned(),
            uuids: uuids.iter().map(|uuid| (*uuid).to_owned()).collect(),
        }
    }

    #[test]
    fn ids_marked_are_every_rule_holding_the_uuid_in_order_each_once() {
        let other = "00000000-0000-4000-8003-000000000052";
        let listing = [
            marked("7", &[other]),
            marked("3", &[other, U]),
            marked("9", &[]),
            marked("5", &[U]),
            marked("3", &[U]),
        ];
        assert_eq!(ids_marked(&listing, U), vec!["3", "5"]);
        assert!(ids_marked(&listing, &U.to_uppercase()).is_empty());
        assert_eq!(ids_marked(&listing, other), vec!["7", "3"]);
        assert!(ids_marked(&listing, "00000000-0000-4000-8003-000000000053").is_empty());
        assert!(ids_marked(&[], U).is_empty());
    }

    #[test]
    fn a_uuid_is_five_hex_groups_of_8_4_4_4_12() {
        assert!(is_uuid(U));
        assert!(is_uuid("ABCDEF01-2345-6789-abcd-ef0123456789"));
        assert!(!is_uuid("00000000-0000-4000-8003-00000000005g"));
        assert!(!is_uuid("00000000-0000-4000-8003"));
        assert!(!is_uuid("00000000-0000-4000-8003-000000000051-00"));
        assert!(!is_uuid("000000000-000-4000-8003-000000000051"));
        assert!(!is_uuid("00000000-00000-400-8003-000000000051"));
        assert!(!is_uuid(""));
    }
}
