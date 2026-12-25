//! Whether two queries are the same query (leql-1.0, L8): the comparison deploy makes between
//! the query Rapid7 answers and the compiled one (rapid7-1.0, "Reading a rule"). White space
//! between tokens does not count, nor do quotes around the event type of the `from` clause; a
//! query that does not parse is compared as text.
//!
//! Proved with Verus: [`equal`] answers `true` exactly when the two readings are equal, as
//! token sequences with the `from` value unquoted, or as texts. The comparison is therefore an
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

/// The bytes a token stands for.
#[verus_spec(r => ensures r@ == canonical(*token))]
fn bytes_of<'a>(token: &Token<'a>) -> &'a [u8] {
    if token.from_value {
        let inner = body(token.text);
        if let Some(inner) = inner {
            return inner.as_bytes();
        }
    }
    token.text.as_bytes()
}

/// Whether two byte strings are equal.
#[verus_spec(r => ensures r == (a@ == b@))]
fn same_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    proof! { assert(a@ =~= b@); }
    true
}

/// Whether two readings are of the same query.
#[verus_spec(r => ensures r == (view_of(*a) == view_of(*b)))]
pub(crate) fn equal(a: &Reading<'_>, b: &Reading<'_>) -> bool {
    match (a, b) {
        (Reading::Text(a), Reading::Text(b)) => same_bytes(a.as_bytes(), b.as_bytes()),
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
                if !same_bytes(bytes_of(&left[i]), bytes_of(&right[i])) {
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

/// What a token stands for: its bytes, those between the quotes for a quoted event type.
pub(crate) open spec fn canonical(t: Token) -> Seq<u8> {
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
