//! Verus: pending #4262
//!
//! The opentide marker (#4228, RFC 0041) by which deploy finds, on a tenant,
//! a rule it created but whose vendor id it did not record, and the matcher
//! a tenant's listing is read with.
//!
//! Where the marker is a description line, it is the description's last
//! non-empty line, trimmed: exactly `opentide: <uuid>`, the UUID in its
//! 8-4-4-4-12 hexadecimal shape. A marker line anywhere else, a line that
//! mentions the marker among other words, or a longer or cut UUID is not
//! one. Deploy writes the rule's `metadata.uuid` as the rule holds it, and
//! markers are compared exactly, while the workspace's index folds UUID case:
//! a rule whose UUID changes case after its binding is lost is not found by
//! its marker.

/// What a marker line starts with.
pub const DESCRIPTION_MARKER: &str = "opentide: ";

/// The marker line of the rule called *uuid*: `opentide: <uuid>`.
#[must_use]
pub fn description_line(uuid: &str) -> String {
    format!("{DESCRIPTION_MARKER}{uuid}")
}

/// The UUID, as held, of the marker *text* ends with: its last non-empty
/// line, trimmed, when that line is exactly the prefix and a whole UUID.
#[must_use]
pub fn description_uuid(text: &str) -> Option<&str> {
    let line = text.lines().map(str::trim).rfind(|line| !line.is_empty())?;
    line.strip_prefix(DESCRIPTION_MARKER)
        .filter(|uuid| is_uuid(uuid))
}

/// Whether *text* ends with the marker line of the rule called *uuid*.
#[must_use]
pub fn description_marks(text: &str, uuid: &str) -> bool {
    description_uuid(text) == Some(uuid)
}

/// One rule of a tenant's listing: its vendor id and the UUIDs its markers
/// carry, as held, whatever the platform's marker is.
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
        Marked, description_line, description_marks, description_uuid, ids_marked, is_uuid,
    };

    const U: &str = "abcdef01-0000-4000-8003-00000000005a";

    #[test]
    fn the_line_is_the_prefix_and_the_uuid() {
        assert_eq!(description_line(U), format!("opentide: {U}"));
    }

    #[test]
    fn the_marker_is_the_last_non_empty_line_trimmed() {
        assert_eq!(
            description_uuid(&format!("Finds X.\n\nopentide: {U}")),
            Some(U)
        );
        assert_eq!(
            description_uuid(&format!("Finds X.\r\n  opentide: {U}  \r\n")),
            Some(U)
        );
        assert_eq!(
            description_uuid(&format!("opentide: {U}\n\n \n\t\n")),
            Some(U)
        );
        assert_eq!(description_uuid(&format!("opentide: {U}")), Some(U));
    }

    #[test]
    fn a_marker_line_before_the_last_non_empty_line_is_not_one() {
        assert_eq!(description_uuid(&format!("opentide: {U}\nmore")), None);
        assert_eq!(description_uuid(&format!("opentide: {U}\n\nmore\n")), None);
        assert_eq!(description_uuid(""), None);
        assert_eq!(description_uuid(" \n\n"), None);
    }

    #[test]
    fn a_last_line_that_is_not_exactly_the_marker_is_none() {
        assert_eq!(description_uuid(&format!("opentide: {U}0")), None);
        assert_eq!(
            description_uuid("opentide: abcdef01-0000-4000-8003-00000000005"),
            None
        );
        assert_eq!(description_uuid(&format!("see opentide: {U}")), None);
        assert_eq!(description_uuid(&format!("opentide: {U} (copy)")), None);
        assert_eq!(description_uuid(&format!("opentide:{U}")), None);
        assert_eq!(description_uuid(&format!("OpenTide: {U}")), None);
        assert_eq!(description_uuid("opentide: "), None);
        assert_eq!(description_uuid("opentide"), None);
        assert_eq!(description_uuid(&format!("opentide:é{U}")), None);
    }

    #[test]
    fn a_uuid_in_another_case_is_read_as_held() {
        let upper = U.to_uppercase();
        assert_eq!(
            description_uuid(&format!("opentide: {upper}")),
            Some(upper.as_str())
        );
    }

    #[test]
    fn marks_compares_the_last_line_s_uuid_exactly() {
        let text = format!("x\nopentide: {U}");
        assert!(description_marks(&text, U));
        assert!(!description_marks(&text, &U.to_uppercase()));
        assert!(!description_marks(
            &format!("x\nopentide: {}", U.to_uppercase()),
            U
        ));
        assert!(!description_marks(
            &text,
            "abcdef01-0000-4000-8003-00000000005b"
        ));
        assert!(!description_marks(&format!("opentide: {U}\nx"), U));
        assert!(!description_marks("x", U));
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
