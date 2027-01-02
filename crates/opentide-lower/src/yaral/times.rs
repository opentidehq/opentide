//! `timestamp.*`: the part or the text of a time, and a time zone.
//!
//! Verus: proved in #5246

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::dates::zone_text;

/// A time zone as the MIR writes it: a name of the IANA database, or an offset
/// from UTC, `(+|-)H[H][:M[M]]`. Google says that `EST` and `PST` are none
/// (<https://cloud.google.com/chronicle/docs/yara-l/functions>).
// unproved(vendor): which texts are a name of the database is its table; the meaning names the
// answer `zone_text`, and the tests of it below hold it
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Some(zone) => zone_text(written@) == Some(zone@),
            None => zone_text(written@) is None,
        },
)]
pub(super) fn zone_of(written: &str) -> Option<String> {
    let named = crate::zone::is_name(written)
        && (written == "UTC" || written == "GMT" || written.contains('/'));
    crate::zone::offset(written).or_else(|| named.then(|| written.to_owned()))
}

#[cfg(test)]
mod tests {
    use super::zone_of;

    #[test]
    fn a_zone_is_written_as_the_mir_has_it() {
        assert_eq!(zone_of("-8").as_deref(), Some("-08:00"));
        assert_eq!(zone_of("+5:30").as_deref(), Some("+05:30"));
        assert_eq!(zone_of("GMT").as_deref(), Some("GMT"));
        assert_eq!(zone_of("Europe/London").as_deref(), Some("Europe/London"));
        for of in ["PST", "EST", "CET", "GMT-8", ""] {
            assert_eq!(zone_of(of), None, "{of}");
        }
    }
}
