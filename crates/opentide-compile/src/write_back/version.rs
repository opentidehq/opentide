//! The step a write-back takes an object's `metadata.version` by
//! ([rule-1.1](https://github.com/opentidehq/specifications): an edit of an
//! object): an integer by 1, a semantic version in its patch part.

/// `version` one step on, when it is a semantic version `MAJOR.MINOR.PATCH`
/// of plain numbers (no `v`, no pre-release, no build metadata): the patch
/// part plus one. `None` for any other text, which is left for a person.
pub fn next_semver(version: &str) -> Option<String> {
    let mut parts = version.split('.');
    let (major, minor, patch) = (parts.next()?, parts.next()?, parts.next()?);
    if parts.next().is_some() {
        return None;
    }
    let number = |text: &str| -> Option<u64> {
        let plain = !text.is_empty()
            && text.bytes().all(|b| b.is_ascii_digit())
            && (text == "0" || !text.starts_with('0'));
        plain.then(|| text.parse().ok()).flatten()
    };
    let (major, minor, patch) = (number(major)?, number(minor)?, number(patch)?);
    Some(format!("{major}.{minor}.{}", patch.checked_add(1)?))
}

/// An integer version one step on.
pub fn next_int(version: i64) -> Option<i64> {
    version.checked_add(1)
}

/// Whether `day` is a calendar date, `YYYY-MM-DD`: what `metadata.modified`
/// holds.
pub fn is_date(day: &str) -> bool {
    let bytes = day.as_bytes();
    if bytes.len() != 10 || bytes[4] != b'-' || bytes[7] != b'-' {
        return false;
    }
    day.parse::<jiff::civil::Date>().is_ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_semantic_version_rises_in_its_patch_part() {
        assert_eq!(next_semver("1.2.3").as_deref(), Some("1.2.4"));
        assert_eq!(next_semver("0.0.0").as_deref(), Some("0.0.1"));
        assert_eq!(next_semver("1.2.9").as_deref(), Some("1.2.10"));
        assert_eq!(next_semver("10.20.30").as_deref(), Some("10.20.31"));
    }

    #[test]
    fn a_version_that_is_not_plain_semver_is_left_alone() {
        for text in [
            "1",
            "1.2",
            "1.2.3.4",
            "v1.2.3",
            "1.2.3-rc1",
            "1.2.x",
            "",
            "1..3",
            "01.2.3",
            "1.2.+3",
        ] {
            assert_eq!(next_semver(text), None, "{text}");
        }
        assert_eq!(next_semver("1.2.18446744073709551615"), None);
    }

    #[test]
    fn an_integer_rises_by_one() {
        assert_eq!(next_int(1), Some(2));
        assert_eq!(next_int(0), Some(1));
        assert_eq!(next_int(i64::MAX), None);
    }

    #[test]
    fn a_day_is_a_calendar_date() {
        assert!(is_date("2026-12-13"));
        assert!(is_date("2024-02-29"));
        assert!(!is_date("2026-02-29"));
        assert!(!is_date("2026-13-01"));
        assert!(!is_date("2026-1-1"));
        assert!(!is_date("26-12-13"));
        assert!(!is_date("2026/12/13"));
        assert!(!is_date(""));
    }
}
