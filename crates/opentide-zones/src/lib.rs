//! The IANA time zone database, taken as given by the proofs of the detection
//! MIR.
//!
//! `opentide-semantics` names the file of each zone and does not say what is in
//! it. What the file means is defined there, and `opentide-mir` is proved to
//! read it so. Nothing else belongs in this crate (specs/mir.md, "What is
//! trusted").
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::zone::zone_file;

verus! {

/// The TZif file (RFC 9636) of a zone; `None` when the database has no zone of
/// this name. Letter case counts, as in the database.
#[verifier::external_body]
pub fn file(zone: &str) -> (r: Option<&'static [u8]>)
    ensures
        match r {
            Some(f) => zone_file(zone@) == Some(f@),
            None => zone_file(zone@) is None,
        },
{
    match jiff_tzdb::get(zone) {
        Some((name, file)) if name == zone => Some(file),
        _ => None,
    }
}

} // verus!
/// The version of the database, such as `2026f`.
#[must_use]
pub fn version() -> &'static str {
    jiff_tzdb::VERSION
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_version_is_the_compiled_databases() {
        assert_eq!(version(), jiff_tzdb::VERSION);
        // A year and the letter of its release, such as `2026f`.
        let (year, release) = version().split_at(4);
        assert!(year.parse::<u16>().is_ok_and(|y| y >= 2024), "{year}");
        assert!(release.bytes().all(|b| b.is_ascii_lowercase()), "{release}");
        assert!(!release.is_empty());
    }

    #[test]
    fn a_name_is_the_databases_own() {
        assert!(file("Europe/Paris").is_some_and(|f| f.starts_with(b"TZif")));
        assert!(file("europe/paris").is_none());
        assert!(file("Mars/Olympus").is_none());
        assert!(file("").is_none());
    }
}
