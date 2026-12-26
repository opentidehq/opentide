//! What the proofs take from the standard library beyond `vstd`'s own
//! specifications: one `assume_specification` for each function, in this one
//! module (ADR 0021, `docs/internal/proofs.md`'s trusted base).
//!
//! A normal build erases an `assume_specification` whole, so none of it is
//! code. A proof run expands each to an `unsafe fn` the verifier reads and
//! never runs, which the workspace's `unsafe_code = "deny"` refuses: the
//! attribute below allows it for that run alone, and `cargo xtask
//! verify-scope` fails on an `allow` of the lint anywhere else.
//!
//! Each specification states what the standard library documents of the
//! function and no more; a function whose answer a proof does not read has
//! none beyond "it returns". Callers call the function itself, never a
//! wrapper.
#![cfg_attr(verus_keep_ghost, allow(unsafe_code))]

#[cfg(verus_keep_ghost)]
use core::alloc::Allocator;
#[cfg(verus_keep_ghost)]
use core::cmp::Ordering;
#[cfg(verus_keep_ghost)]
use core::str::Chars;
#[cfg(verus_keep_ghost)]
use std::sync::Arc;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::is_white_space;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{decode_utf8, valid_utf8};

verus! {

// ---- Characters ----
/// A Unicode scalar value: not a surrogate, at most `10FFFF`.
pub open spec fn is_char_value(v: nat) -> bool {
    v < 0xD800 || (0xE000 <= v <= 0x10FFFF)
}

/// `char::from_u32` is the character whose value is `v` for a Unicode scalar
/// value, and `None` for any other.
pub assume_specification[ char::from_u32 ](v: u32) -> (r: Option<char>)
    ensures
        r is Some <==> is_char_value(v as nat),
        r matches Some(c) ==> c as u32 == v,
;

/// `char::is_alphanumeric` (Unicode's Alphabetic and Numeric) returns, and
/// nothing is claimed of the answer: the proofs that call it hold for either.
pub assume_specification[ char::is_alphanumeric ](c: char) -> bool
;

// ---- Time ----
/// How many nanoseconds a `Duration` lasts.
pub uninterp spec fn nanos(of: core::time::Duration) -> nat;

/// Its whole length in nanoseconds.
pub assume_specification[ core::time::Duration::as_nanos ](of: &core::time::Duration) -> (r: u128)
    ensures
        r == nanos(*of),
;

/// So many seconds.
pub assume_specification[ core::time::Duration::from_secs ](secs: u64) -> (r: core::time::Duration)
    ensures
        nanos(r) == secs * 1_000_000_000,
;

/// So many minutes. It panics where their seconds do not fit in a `u64`.
pub assume_specification[ core::time::Duration::from_mins ](mins: u64) -> (r: core::time::Duration)
    requires
        mins * 60 <= u64::MAX,
    ensures
        nanos(r) == mins * 60 * 1_000_000_000,
;

/// So many hours. It panics where their seconds do not fit in a `u64`.
pub assume_specification[ core::time::Duration::from_hours ](hours: u64) -> (r:
    core::time::Duration)
    requires
        hours * 3600 <= u64::MAX,
    ensures
        nanos(r) == hours * 3600 * 1_000_000_000,
;

// ---- Text ----
/// `s` without its leading white space (Unicode's `White_Space`).
pub open spec fn trim_start(s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s[0]) {
        trim_start(s.skip(1))
    } else {
        s
    }
}

/// `s` without its trailing white space.
pub open spec fn trim_end(s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s.last()) {
        trim_end(s.drop_last())
    } else {
        s
    }
}

/// `s` without its surrounding white space.
pub open spec fn trimmed(s: Seq<char>) -> Seq<char> {
    trim_end(trim_start(s))
}

/// `str::trim` is the text without its surrounding white space.
pub assume_specification[ str::trim ](s: &str) -> (r: &str)
    ensures
        r@ == trimmed(s@),
;

/// The error `str::from_utf8` gives: no proof reads it.
#[verifier::external_type_specification]
#[verifier::external_body]
#[expect(dead_code, reason = "the proxy only names the type to the verifier")]
pub struct ExUtf8Error(std::str::Utf8Error);

/// The error `String::from_utf8` gives: no proof reads it.
#[verifier::external_type_specification]
#[verifier::external_body]
#[expect(dead_code, reason = "the proxy only names the type to the verifier")]
pub struct ExFromUtf8Error(std::string::FromUtf8Error);

/// `str::from_utf8` accepts exactly the bytes that are UTF-8
/// (`vstd::utf8::valid_utf8`, which transcribes the Unicode standard), and
/// the text it gives is those bytes.
pub assume_specification[ core::str::from_utf8 ](v: &[u8]) -> (r: Result<&str, std::str::Utf8Error>)
    ensures
        r is Ok <==> valid_utf8(v@),
        r matches Ok(s) ==> s.spec_bytes() == v@,
;

/// `String::from_utf8` accepts exactly the bytes that are UTF-8, and the
/// string it gives is the characters they encode.
pub assume_specification[ String::from_utf8 ](v: Vec<u8>) -> (r: Result<
    String,
    std::string::FromUtf8Error,
>)
    ensures
        r is Ok <==> valid_utf8(v@),
        r matches Ok(s) ==> s@ == decode_utf8(v@),
;

/// `String::with_capacity` gives an empty string: the capacity is room
/// reserved, not text.
pub assume_specification[ String::with_capacity ](capacity: usize) -> (r: String)
    ensures
        r@ == Seq::<char>::empty(),
;

/// `String::reserve` keeps the text; the capacity is not modelled.
pub assume_specification[ String::reserve ](s: &mut String, additional: usize)
    ensures
        final(s)@ == old(s)@,
;

/// `String::shrink_to_fit` keeps the text; the capacity is not modelled.
pub assume_specification[ String::shrink_to_fit ](s: &mut String)
    ensures
        final(s)@ == old(s)@,
;

/// `Vec::shrink_to_fit` keeps the items; the capacity is not modelled.
pub assume_specification<T, A: Allocator>[ Vec::<T, A>::shrink_to_fit ](v: &mut Vec<T, A>)
    ensures
        final(v)@ == old(v)@,
;

// ---- Order ----
/// `m` against `n` as integers.
pub open spec fn compare(m: int, n: int) -> Ordering {
    if m < n {
        Ordering::Less
    } else if m == n {
        Ordering::Equal
    } else {
        Ordering::Greater
    }
}

/// The order `f64::total_cmp` ranks floats by (IEEE 754's totalOrder): an
/// integer key of each float's bits.
pub uninterp spec fn total_key(x: f64) -> int;

/// `f64::total_cmp` is a total order of every float: `total_key`'s.
pub assume_specification[ f64::total_cmp ](a: &f64, b: &f64) -> (r: Ordering)
    ensures
        r == compare(total_key(*a), total_key(*b)),
;

/// The lexicographic order of two texts by their characters' code points.
pub open spec fn lex(a: Seq<char>, b: Seq<char>) -> Ordering
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() == 0 {
            Ordering::Equal
        } else {
            Ordering::Less
        }
    } else if b.len() == 0 {
        Ordering::Greater
    } else if a[0] != b[0] {
        compare(a[0] as int, b[0] as int)
    } else {
        lex(a.drop_first(), b.drop_first())
    }
}

/// `str`'s `Ord`: its UTF-8 bytes compared lexicographically, which orders
/// two texts as their characters' code points do.
pub assume_specification[ <str as Ord>::cmp ](a: &str, b: &str) -> (r: Ordering)
    ensures
        r == lex(a@, b@),
;

/// `Chars::as_str` is what the iterator has not read yet.
pub assume_specification<'a>[ Chars::<'a>::as_str ](chars: &Chars<'a>) -> (r: &'a str)
    ensures
        r@ == IteratorSpec::remaining(chars),
;

// ---- Numbers and values ----
/// `f64::is_finite` is `is_finite_spec`, which `vstd` defines from the bits.
pub assume_specification[ f64::is_finite ](x: f64) -> (r: bool)
    ensures
        r == x.is_finite_spec(),
;

/// `f64::to_bits` is `to_bits_spec`, by which `vstd` tells doubles apart.
pub assume_specification[ f64::to_bits ](x: f64) -> (r: u64)
    ensures
        r == x.to_bits_spec(),
;

/// `mem::replace` gives back what was there and leaves `src`.
pub assume_specification<T>[ core::mem::replace::<T> ](dest: &mut T, src: T) -> (r: T)
    ensures
        r == *old(dest),
        *final(dest) == src,
;

/// `Arc::ptr_eq`: two handles on one allocation hold the same value. Nothing is known when they
/// are not.
pub assume_specification<T: ?Sized, A: Allocator>[ Arc::<T, A>::ptr_eq ](
    a: &Arc<T, A>,
    b: &Arc<T, A>,
) -> (r: bool)
    ensures
        r ==> *a == *b,
;

} // verus!
