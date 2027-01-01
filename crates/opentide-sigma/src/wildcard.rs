//! The wildcards of a Sigma value: a `*` or a `?` that no backslash escapes.
//!
//! A backslash takes the character after it, so `\*` is a star, `\?` a question mark and `\\` a
//! backslash. Whether a `*` or a `?` is a wildcard is therefore a question of the backslashes
//! right before it: an even run of them (none included) leaves it bare, an odd one escapes it.
//! The three functions below read a value that way, from its bytes: a backslash, a `*` and a `?`
//! are ASCII, and no byte of a longer character is any of them, so a byte at a time reads what a
//! character at a time does.
//!
//! Proved: [`has_wildcard`] says whether any position is a bare wildcard, and [`wildcards`]
//! lists every bare wildcard, in order, each on a char boundary (it is an ASCII byte), and
//! no other. The hint's pieces and the search's check use them, so there is one reading.
//!
//! Verus: proved in #4120

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

/// How many backslashes end `b[..i]`: the run right before position `i`.
pub open spec fn run_before(b: Seq<u8>, i: int) -> nat
    decreases i,
{
    if i <= 0 || i > b.len() {
        0
    } else if b[i - 1] == 0x5Cu8 {
        run_before(b, i - 1) + 1
    } else {
        0
    }
}

/// Position `i` of `b` is a bare wildcard: a `*` or a `?` after an even run of backslashes (each
/// pair of them is one escaped backslash, and an odd one leaves a backslash for the wildcard).
pub open spec fn wild_at(b: Seq<u8>, i: int) -> bool {
    &&& 0 <= i < b.len()
    &&& b[i] == 0x2Au8 || b[i] == 0x3Fu8
    &&& run_before(b, i) % 2 == 0
}

/// One byte on: the run of backslashes before `i + 1` is one longer after a backslash and none
/// after any other byte, so the escape flag (`run % 2 == 1`) is the loop's, and position `i` is a
/// wildcard exactly when the flag is down and its byte is a `*` or a `?`.
proof fn lemma_wild_step(b: Seq<u8>, i: int, escaped: bool)
    requires
        0 <= i < b.len(),
        escaped == (run_before(b, i) % 2 == 1),
    ensures
        wild_at(b, i) == (!escaped && (b[i] == 0x2Au8 || b[i] == 0x3Fu8)),
        (run_before(b, i + 1) % 2 == 1) == (if escaped {
            false
        } else {
            b[i] == 0x5Cu8
        }),
{
}

} // verus!

/// Whether `text` has a `*` or a `?` a backslash does not escape.
#[must_use]
#[verus_spec(r =>
    ensures
        r == exists|i: int| wild_at(text.spec_bytes(), i),
)]
pub(crate) fn has_wildcard(text: &str) -> bool {
    let b = text.as_bytes();
    let mut escaped = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b@ == text.spec_bytes(),
            0 <= i <= b@.len(),
            escaped == (run_before(b@, i as int) % 2 == 1),
            forall|j: int| 0 <= j < i ==> !wild_at(b@, j),
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        proof! { lemma_wild_step(b@, i as int, escaped); }
        let c = b[i];
        if escaped {
            escaped = false;
        } else if c == b'\\' {
            escaped = true;
        } else if c == b'*' || c == b'?' {
            proof! { assert(wild_at(text.spec_bytes(), i as int)); }
            return true;
        }
        i += 1;
    }
    false
}

/// The byte offset of each `*` and `?` of `text` that a backslash does not escape, in order.
#[must_use]
#[verus_spec(r =>
    ensures
        forall|k: int| 0 <= k < r@.len() ==> wild_at(text.spec_bytes(), #[trigger] r@[k] as int),
        forall|k: int, l: int| 0 <= k < l < r@.len() ==> r@[k] < r@[l],
        forall|i: int| wild_at(text.spec_bytes(), i) ==> r@.contains(i as usize),
)]
pub(crate) fn wildcards(text: &str) -> Vec<usize> {
    let b = text.as_bytes();
    let mut found: Vec<usize> = Vec::new();
    let mut escaped = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b@ == text.spec_bytes(),
            0 <= i <= b@.len(),
            escaped == (run_before(b@, i as int) % 2 == 1),
            forall|k: int| 0 <= k < found@.len() ==> wild_at(b@, #[trigger] found@[k] as int) && found@[k] < i,
            forall|k: int, l: int| 0 <= k < l < found@.len() ==> found@[k] < found@[l],
            forall|j: int| 0 <= j < i && wild_at(b@, j) ==> found@.contains(j as usize),
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        proof! { lemma_wild_step(b@, i as int, escaped); }
        let c = b[i];
        if escaped {
            escaped = false;
        } else if c == b'\\' {
            escaped = true;
        } else if c == b'*' || c == b'?' {
            proof_decl! { let ghost before = found@; }
            found.push(i);
            proof! {
                assert(found@ == before.push(i));
                assert forall|j: int| 0 <= j < i + 1 && wild_at(b@, j) implies found@.contains(
                    j as usize,
                ) by {
                    if j < i {
                        let k = choose|k: int| 0 <= k < before.len() && before[k] == j as usize;
                        assert(found@[k] == j as usize);
                    } else {
                        assert(found@[found@.len() - 1] == i);
                    }
                }
            }
        }
        i += 1;
    }
    found
}
