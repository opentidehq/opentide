//! Whether a text is outside a key's closed list (leql-1.0, L10): `leql_unknown_value`.
//!
//! The substring search is `opentide_core::datasets::places`. A case-insensitive operator
//! compares both sides lower-cased, which the caller does (`str::to_lowercase`, not proved).
//!
//! Proved with Verus, for every list and text: [`unlisted`] is `true` exactly when no listed
//! value is, starts with or contains the text, as the operator asks, in the listed values as
//! written, or lower-cased when the operator ignores case. [`verdict`] is `Unlisted`
//! (`leql_unknown_value`) exactly when the text is outside the list under the operator's case
//! rule, an equality's in every letter case; `OtherCase` (`leql_value_case`) exactly when a
//! case-exact `=` or `IN` names a listed value in another letter case.

#[cfg(verus_keep_ghost)]
use opentide_core::datasets::occurs_at;
use opentide_core::datasets::places;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

/// What an operator asks of a listed value.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Test {
    /// The value is the text (`=`, `!=`, `IN`, `IIN`).
    Equals,
    /// The value starts with the text (`STARTS-WITH` and its forms).
    Starts,
    /// The value contains the text (`CONTAINS`, its forms, and `loose`).
    Contains,
}

/// A value of a closed list, and the same lower-cased.
#[verus_verify]
pub(crate) struct Listed {
    pub(crate) written: String,
    pub(crate) lower: String,
}

/// A text of the query, and the same lower-cased.
#[verus_verify]
pub(crate) struct Sought {
    pub(crate) written: String,
    pub(crate) lower: String,
}

/// Whether no value of `listed` passes `test` with `sought`, ignoring case or not.
#[verus_spec(r =>
    ensures
        r == absent(listed@, *sought, test, ignore_case),
)]
pub(crate) fn unlisted(listed: &[Listed], sought: &Sought, test: Test, ignore_case: bool) -> bool {
    let needle = if ignore_case {
        sought.lower.as_str()
    } else {
        sought.written.as_str()
    };
    let needle = needle.as_bytes();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= listed@.len(),
            needle@ == sought_bytes(*sought, ignore_case),
            forall|k: int|
                0 <= k < i ==> !passes(
                    folded(#[trigger] listed@[k], ignore_case),
                    needle@,
                    test,
                ),
        decreases listed@.len() - i,
    ))]
    while i < listed.len() {
        let value = &listed[i];
        let value = if ignore_case {
            value.lower.as_str()
        } else {
            value.written.as_str()
        };
        let (whole, start, within) = places(value.as_bytes(), needle);
        let found = match test {
            Test::Equals => whole,
            Test::Starts => start,
            Test::Contains => within,
        };
        if found {
            proof! { assert(passes(folded(listed@[i as int], ignore_case), needle@, test)); }
            return false;
        }
        i += 1;
    }
    true
}

/// Where a text stands against a closed list.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Verdict {
    /// The operator takes it.
    Listed,
    /// Listed only in another letter case: `leql_value_case`.
    OtherCase,
    /// Outside the list: `leql_unknown_value`.
    Unlisted,
}

/// The verdict on `sought`. `ignore_case` is the operator's case rule; `warns` is set for `=`
/// and `IN`, whose case rule Rapid7 does not document.
#[verus_spec(r => ensures r == verdict_spec(listed@, *sought, test, ignore_case, warns))]
pub(crate) fn verdict(
    listed: &[Listed],
    sought: &Sought,
    test: Test,
    ignore_case: bool,
    warns: bool,
) -> Verdict {
    let equals = matches!(test, Test::Equals);
    if unlisted(listed, sought, test, ignore_case || equals) {
        Verdict::Unlisted
    } else if warns && equals && !ignore_case && unlisted(listed, sought, test, false) {
        Verdict::OtherCase
    } else {
        Verdict::Listed
    }
}

// The contract. Ghost only, erased from a normal build.
verus! {

pub(crate) open spec fn folded(v: Listed, ignore_case: bool) -> Seq<u8> {
    if ignore_case {
        encode_utf8(v.lower@)
    } else {
        encode_utf8(v.written@)
    }
}

pub(crate) open spec fn sought_bytes(v: Sought, ignore_case: bool) -> Seq<u8> {
    if ignore_case {
        encode_utf8(v.lower@)
    } else {
        encode_utf8(v.written@)
    }
}

pub(crate) open spec fn passes(value: Seq<u8>, text: Seq<u8>, test: Test) -> bool {
    match test {
        Test::Equals => value == text,
        Test::Starts => occurs_at(value, text, 0),
        Test::Contains => exists|k: int| occurs_at(value, text, k),
    }
}

pub(crate) open spec fn absent(
    listed: Seq<Listed>,
    sought: Sought,
    test: Test,
    ignore_case: bool,
) -> bool {
    forall|i: int|
        0 <= i < listed.len() ==> !passes(
            folded(#[trigger] listed[i], ignore_case),
            sought_bytes(sought, ignore_case),
            test,
        )
}

pub(crate) open spec fn verdict_spec(
    listed: Seq<Listed>,
    sought: Sought,
    test: Test,
    ignore_case: bool,
    warns: bool,
) -> Verdict {
    if absent(listed, sought, test, ignore_case || test is Equals) {
        Verdict::Unlisted
    } else if warns && test is Equals && !ignore_case && absent(listed, sought, test, false) {
        Verdict::OtherCase
    } else {
        Verdict::Listed
    }
}

} // verus!
