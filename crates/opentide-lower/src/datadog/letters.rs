//! Unicode's letter cases, as the standard library has them.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning;

/// Whether a character is of upper case.
// unproved(library): Unicode's tables, in the standard library
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::is_upper(c),
)]
pub fn is_upper(c: char) -> bool {
    c.is_uppercase()
}

/// Whether a character is of lower case.
// unproved(library): Unicode's tables, in the standard library
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::is_lower(c),
)]
pub fn is_lower(c: char) -> bool {
    c.is_lowercase()
}

/// A name in lower case.
// unproved(library): Unicode's tables, in the standard library
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == meaning::lower(of@),
)]
pub fn lower(of: &str) -> String {
    of.to_lowercase()
}
