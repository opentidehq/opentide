//! Whether two queries are the same query (leql-1.0, L8): the comparison deploy makes between
//! the query Rapid7 answers and the compiled one (rapid7-1.0, "Reading a rule"). White space
//! between tokens does not count, nor do quotes around the event type of the `from` clause, nor
//! the ASCII case of the language's words (leql-1.0, "Words"); a query that does not parse is
//! compared as text.
//!
//! Proved with Verus: [`equal`] answers `true` exactly when the two readings are equal, as
//! token sequences with the `from` value unquoted and the language's words in lower case, or as
//! texts. The comparison is therefore an
//! equivalence (`lemma_equivalence`): reflexive, symmetric and transitive. Cutting a query into
//! its tokens is the lexer's work, which this does not prove beyond its tiling.

use crate::quoted::body;
#[cfg(verus_keep_ghost)]
use crate::quoted::{body_spec, closed_whole};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// One significant token of a query.
#[verus_verify]
#[derive(Debug)]
pub(crate) struct Token<'a> {
    pub(crate) text: &'a str,
    /// It is the event type of the `from` clause.
    pub(crate) from_value: bool,
    /// It is a word of the language, whose case does not count.
    pub(crate) word: bool,
}

/// What a query is compared as.
#[verus_verify]
#[derive(Debug)]
pub(crate) enum Reading<'a> {
    /// It parses: its tokens.
    Tokens(Vec<Token<'a>>),
    /// It does not: its text.
    Text(&'a str),
}

/// The bytes a token stands for, before the case of a word is dropped.
#[verus_spec(r => ensures r@ == written(*token))]
fn bytes_of<'a>(token: &Token<'a>) -> &'a [u8] {
    if token.from_value {
        let inner = body(token.text);
        if let Some(inner) = inner {
            return inner.as_bytes();
        }
    }
    token.text.as_bytes()
}

/// `c`, in lower case when `fold`.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r == folded(c, fold))]
fn fold_byte(c: u8, fold: bool) -> u8 {
    if fold && b'A' <= c && c <= b'Z' {
        c + 32
    } else {
        c
    }
}

/// Whether two byte strings are equal, each without its ASCII case when its `fold` is set.
#[verus_spec(r => ensures r == (fold_all(a@, fa) == fold_all(b@, fb)))]
fn same_bytes(a: &[u8], fa: bool, b: &[u8], fb: bool) -> bool {
    proof_decl! {
        let ghost x = fold_all(a@, fa);
        let ghost y = fold_all(b@, fb);
    }
    if a.len() != b.len() {
        proof! { assert(x.len() != y.len()); }
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            x == fold_all(a@, fa),
            y == fold_all(b@, fb),
            forall|k: int| 0 <= k < i ==> x[k] == y[k],
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if fold_byte(a[i], fa) != fold_byte(b[i], fb) {
            proof! { assert(x[i as int] != y[i as int]); }
            return false;
        }
        i += 1;
    }
    proof! { assert(x =~= y); }
    true
}

/// Whether two readings are of the same query.
#[verus_spec(r => ensures r == (view_of(*a) == view_of(*b)))]
pub(crate) fn equal(a: &Reading<'_>, b: &Reading<'_>) -> bool {
    match (a, b) {
        (Reading::Text(a), Reading::Text(b)) => {
            proof! {
                assert(fold_all(a.spec_bytes(), false) =~= a.spec_bytes());
                assert(fold_all(b.spec_bytes(), false) =~= b.spec_bytes());
            }
            same_bytes(a.as_bytes(), false, b.as_bytes(), false)
        }
        (Reading::Tokens(left), Reading::Tokens(right)) => {
            proof_decl! {
                let ghost x = left@.map_values(|t: Token| canonical(t));
                let ghost y = right@.map_values(|t: Token| canonical(t));
            }
            if left.len() != right.len() {
                proof! { assert(x.len() != y.len()); }
                return false;
            }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= left@.len(),
                    left@.len() == right@.len(),
                    x == left@.map_values(|t: Token| canonical(t)),
                    y == right@.map_values(|t: Token| canonical(t)),
                    view_of(*a) == Compared::Tokens(x),
                    view_of(*b) == Compared::Tokens(y),
                    forall|k: int| 0 <= k < i ==> x[k] == y[k],
                decreases left@.len() - i,
            ))]
            while i < left.len() {
                let (one, other) = (&left[i], &right[i]);
                if !same_bytes(bytes_of(one), one.word, bytes_of(other), other.word) {
                    proof! { assert(x[i as int] != y[i as int]); }
                    return false;
                }
                i += 1;
            }
            proof! { assert(x =~= y); }
            true
        }
        _ => false,
    }
}

// The contract. Ghost only, erased from a normal build.
verus! {

/// `c`, in lower case when `fold`.
pub(crate) open spec fn folded(c: u8, fold: bool) -> u8 {
    if fold && 0x41 <= c && c <= 0x5a {
        (c + 32) as u8
    } else {
        c
    }
}

/// Each byte of `b`, in lower case when `fold`.
pub(crate) open spec fn fold_all(b: Seq<u8>, fold: bool) -> Seq<u8> {
    Seq::new(b.len(), |i: int| folded(b[i], fold))
}

/// What a token stands for: its bytes, those between the quotes for a quoted event type, a
/// word of the language in lower case.
pub(crate) open spec fn canonical(t: Token) -> Seq<u8> {
    fold_all(written(t), t.word)
}

/// The bytes of a token, those between the quotes for a quoted event type.
pub(crate) open spec fn written(t: Token) -> Seq<u8> {
    let b = t.text.spec_bytes();
    if t.from_value && closed_whole(b) {
        body_spec(b)
    } else {
        b
    }
}

/// A reading as the value two queries are compared by.
#[cfg(verus_keep_ghost)]
pub(crate) enum Compared {
    Tokens(Seq<Seq<u8>>),
    Text(Seq<u8>),
}

pub(crate) open spec fn view_of(r: Reading) -> Compared {
    match r {
        Reading::Tokens(tokens) => Compared::Tokens(tokens@.map_values(|t: Token| canonical(t))),
        Reading::Text(text) => Compared::Text(text.spec_bytes()),
    }
}

/// Comparing by `view_of` is an equivalence.
proof fn lemma_equivalence(a: Reading, b: Reading, c: Reading)
    ensures
        view_of(a) == view_of(a),
        view_of(a) == view_of(b) ==> view_of(b) == view_of(a),
        view_of(a) == view_of(b) && view_of(b) == view_of(c) ==> view_of(a) == view_of(c),
{
}

} // verus!
