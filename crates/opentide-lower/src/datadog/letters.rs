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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn letter_case_is_unicodes() {
        for (c, up, low) in [
            ('A', true, false),
            ('a', false, true),
            ('É', true, false),
            ('é', false, true),
            ('1', false, false),
            ('ǅ', false, false),
            ('漢', false, false),
        ] {
            assert_eq!((is_upper(c), is_lower(c)), (up, low), "{c}");
        }
        assert_eq!(lower("Env-É_1"), "env-é_1");
        assert_eq!(lower(""), "");
    }
}
