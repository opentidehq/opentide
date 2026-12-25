//! Time zones as the MIR spells them: a name of the IANA database, or a fixed
//! offset from UTC written `+hh:mm`. Each vendor takes more spellings than
//! that, and its lowering says which with these.
//!
//! Verus: out of scope (rule 1): it reads short texts into other texts, and the
//! checks of a module do not rest on it

/// The names of the IANA database without a `/`.
const BARE: [&str; 44] = [
    "CET",
    "CST6CDT",
    "Cuba",
    "EET",
    "EST",
    "EST5EDT",
    "Egypt",
    "Eire",
    "GB",
    "GB-Eire",
    "GMT",
    "GMT+0",
    "GMT-0",
    "GMT0",
    "Greenwich",
    "HST",
    "Hongkong",
    "Iceland",
    "Iran",
    "Israel",
    "Jamaica",
    "Japan",
    "Kwajalein",
    "Libya",
    "MET",
    "MST",
    "MST7MDT",
    "NZ",
    "NZ-CHAT",
    "Navajo",
    "PRC",
    "PST8PDT",
    "Poland",
    "Portugal",
    "ROC",
    "ROK",
    "Singapore",
    "Turkey",
    "UCT",
    "UTC",
    "Universal",
    "W-SU",
    "WET",
    "Zulu",
];

/// Whether a text is written as a name of the IANA database: one of its few
/// names without a `/`, or parts of letters with one between them. Whether the
/// database has that name is for the evaluator to say, which refuses it by name.
pub(crate) fn is_name(of: &str) -> bool {
    let part = |part: &str| {
        part.starts_with(|c: char| c.is_ascii_uppercase())
            && part
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'+'))
    };
    BARE.contains(&of) || (of.contains('/') && of.split('/').all(part))
}

/// An offset as the MIR writes it, from its sign, one or two digits of hours
/// and, after a `:`, one or two of minutes.
pub(crate) fn offset(of: &str) -> Option<String> {
    let (sign, rest) = of.split_at_checked(1)?;
    if !matches!(sign, "+" | "-") {
        return None;
    }
    let (hours, minutes) = rest.split_once(':').unwrap_or((rest, "0"));
    let number = |digits: &str, most: u8| {
        let written = matches!(digits.len(), 1 | 2) && digits.bytes().all(|b| b.is_ascii_digit());
        let number: u8 = digits.parse().ok().filter(|_| written)?;
        (number <= most).then_some(number)
    };
    let (hours, minutes) = (number(hours, 23)?, number(minutes, 59)?);
    Some(format!("{sign}{hours:02}:{minutes:02}"))
}

/// How far an offset of [`offset`] is ahead of UTC, in seconds; 0 for the names
/// of UTC, and `None` for a zone whose clocks may change.
pub(crate) fn ahead(zone: &str) -> Option<i64> {
    if matches!(zone, "UTC" | "GMT") {
        return Some(0);
    }
    opentide_mir::fixed_zone(zone)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_offset_has_two_digits_of_each() {
        for (of, made) in [
            ("-8", "-08:00"),
            ("+08", "+08:00"),
            ("+5:30", "+05:30"),
            ("-08:00", "-08:00"),
            ("+0", "+00:00"),
            ("+23:59", "+23:59"),
        ] {
            assert_eq!(offset(of).as_deref(), Some(made), "{of}");
        }
        for of in [
            "", "8", "+", "+24", "+5:60", "+5:", "+123", "+1:234", "++5", "+5:3x", "é5", "−5",
        ] {
            assert_eq!(offset(of), None, "{of}");
        }
    }

    #[test]
    fn a_name_is_one_the_database_may_have() {
        for of in [
            "Europe/Paris",
            "America/Argentina/Buenos_Aires",
            "Etc/GMT+8",
            "America/Port-au-Prince",
            "UTC",
            "Japan",
        ] {
            assert!(is_name(of), "{of}");
        }
        for of in [
            "PST",
            "GMT-8",
            "UTC+2",
            "-08:00",
            "",
            "/",
            "Europe/",
            "europe/paris",
            "a b/C",
        ] {
            assert!(!is_name(of), "{of}");
        }
        assert!(BARE.is_sorted());
    }

    #[test]
    fn a_fixed_zone_has_a_distance() {
        assert_eq!(ahead("GMT"), Some(0));
        assert_eq!(ahead("-08:00"), Some(-28_800));
        assert_eq!(ahead("Europe/Paris"), None);
    }
}
