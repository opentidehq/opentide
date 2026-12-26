//! The columns that the names of a query are.
//!
//! What is proved: each is the column that `meaning` says.
use vstd::prelude::*;

use super::letters::{is_upper, lower};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, is_tag, key_of, other};

/// Whether a name is a tag's: neither an attribute's, nor a reserved one.
#[verus_spec(r =>
    ensures
        r == is_tag(name@),
)]
pub fn a_tag(name: &str) -> bool {
    let first = name.chars().next();
    let marked = matches!(first, Some('@' | '#'));
    !marked && !reserved(name)
}

/// Whether a name is that of a reserved attribute.
#[verus_spec(r =>
    ensures
        r == meaning::reserved(name@),
)]
fn reserved(name: &str) -> bool {
    same(name, "device")
        || same(name, "host")
        || same(name, "message")
        || same(name, "service")
        || same(name, "source")
        || same(name, "status")
        || same(name, "trace_id")
}

/// Whether two texts are the same.
#[verus_spec(r =>
    ensures
        r == (a@ == b@),
)]
pub fn same(a: &str, b: &str) -> bool {
    a == b
}

/// A tag's key in lower case, where it has a capital: it may be another tag.
#[verus_spec(r =>
    ensures
        r is None ==> forall|q: Asked| #[trigger] key_of(q, name@) == name@,
        r matches Some(low) ==> forall|q: Asked| #[trigger] key_of(q, name@) == if other(q, "tag_key_case"@) { low@ } else { name@ },
)]
pub fn other_key(name: &str) -> Option<String> {
    if a_tag(name) && has_upper(name) {
        Some(lower(name))
    } else {
        None
    }
}

/// Whether a text has a character of upper case.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < of@.len() && meaning::is_upper(#[trigger] of@[i]),
)]
pub fn has_upper(of: &str) -> bool {
    let mut has = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            has == exists|i: int| 0 <= i < iter.index() && meaning::is_upper(#[trigger] of@[i]),
    ))]
    for c in of.chars() {
        proof_decl! { let ghost n = iter.index() as int; }
        if is_upper(c) {
            has = true;
            proof! { assert(of@[n] == c); }
        }
    }
    has
}
