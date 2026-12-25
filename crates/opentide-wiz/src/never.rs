//! Verus: proved in #5173
//!
//! specs/platforms/wiz-1.0.md, "Filters that never match", and Verification V10.
//!
//! [`never`] takes conditions that hold together on one field and reports only when no value
//! meets them all, under any [`Reading`]: whether strings are compared without their letter
//! case (by any folding that works character by character and is ASCII lower case on ASCII),
//! what an absent field reads as (nothing, or the empty string), what a range test does with
//! an IPv4-mapped address, and whatever the operators it does not compare answer. It is
//! sound, not complete: numbers past 2⁵³, times with a leap second or a fraction past the
//! ninth digit and addresses [`crate::cidr`] does not read give no report.
#![expect(
    clippy::many_single_char_names,
    reason = "two values `a` and `b`, read as `s` and `t` or `x` and `y`"
)]
#![expect(
    clippy::assign_op_pattern,
    clippy::cast_lossless,
    clippy::cast_sign_loss,
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::manual_range_contains,
    reason = "the proved form: Verus has no specification of what the lint asks for"
)]

use vstd::prelude::*;

use crate::cidr::{self, Range};
use crate::filter::{Value, bytes_eq};
use crate::time::instant_of;

/// An operator of a filter kind, as far as a check reads it.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    /// `isSet`.
    IsSet,
    /// `equals`.
    Equals,
    /// `notEquals`.
    NotEquals,
    /// `startsWith`.
    StartsWith,
    /// `doesNotStartWith`.
    NotStartsWith,
    /// `endsWith`.
    EndsWith,
    /// `doesNotEndWith`.
    NotEndsWith,
    /// `contains`.
    Contains,
    /// `doesNotContain`.
    NotContains,
    /// `containsAll`.
    ContainsAll,
    /// `isInRange`.
    InRange,
    /// `isNotInRange`.
    NotInRange,
    /// `before`.
    Before,
    /// `after`.
    After,
    /// `inLast`.
    InLast,
    /// `beforeLast`.
    BeforeLast,
    /// `greaterThan`.
    Greater,
    /// `lessThan`.
    Less,
    /// A raw record leaf's `path`.
    Path,
    /// Any other: nothing is read into it.
    Other,
}

/// One operator on one field. The field is the member `name` of the catalogue's group
/// `group`, and for a raw record path its `path`.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub struct Cond<'a> {
    /// The group the field's key is in.
    pub group: usize,
    /// The key's name in it.
    pub name: &'a [u8],
    /// The raw record path, else empty.
    pub path: &'a [u8],
    /// The operator.
    pub op: Op,
    /// The node of the operator's value.
    pub value: usize,
    /// The node of the leaf it is written in.
    pub leaf: usize,
}

/// How two values are compared.
#[verus_verify]
#[derive(Clone, Copy)]
enum Test {
    /// The same string byte for byte, or the same value.
    Same,
    /// One value of a field may equal both.
    May,
    /// The first starts with the second, byte for byte.
    Starts,
    /// The first ends with the second.
    Ends,
    /// The first contains the second.
    Has,
    /// The same three with ASCII letters lower-cased; true for a string that is not ASCII.
    FoldStarts,
    /// See [`Test::FoldStarts`].
    FoldEnds,
    /// See [`Test::FoldStarts`].
    FoldHas,
    /// The second is a string that is not empty.
    NonEmpty,
    /// The second is an ASCII string.
    Ascii,
    /// The first range lies inside the second.
    Inside,
    /// The ranges share no address.
    Disjoint,
    /// The first number is above the second.
    Above,
    /// The first time is later than the second.
    Later,
}

/// The greatest whole number every one of which a 64-bit float holds: 2⁵³.
#[verus_verify]
pub const EXACT: i64 = 9_007_199_254_740_992;

/// The first address of `::ffff:0:0/96`, the IPv4-mapped addresses.
#[verus_verify]
pub const MAPPED_LO: u128 = 0xffff_0000_0000;

/// The last of them.
#[verus_verify]
pub const MAPPED_HI: u128 = 0xffff_ffff_ffff;

/// The node at `i`; `null` past the tree.
#[verus_spec(r => ensures *r == val_at(tree@, i))]
pub(crate) fn val(tree: &[Value], i: usize) -> &Value {
    if i < tree.len() {
        &tree[i]
    } else {
        &Value::Null
    }
}

/// The values of the operator's value at `v`: a list's items, else `v` itself.
#[verus_spec(r => ensures r@ == vals_of(tree@, v as int))]
pub(crate) fn vals(tree: &[Value], v: usize) -> Vec<usize> {
    if v < tree.len() {
        if let Value::List(items) = &tree[v] {
            let mut out: Vec<usize> = Vec::new();
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= items@.len(),
                    out@ == items@.take(i as int),
                decreases items@.len() - i,
            ))]
            while i < items.len() {
                out.push(items[i]);
                proof! { assert(out@ =~= items@.take(i + 1)); }
                i += 1;
            }
            proof! { assert(out@ =~= items@); }
            return out;
        }
    }
    let out = vec![v];
    proof! { assert(out@ =~= seq![v]); }
    out
}

/// Whether `b` is at `at` of `a`.
#[verus_spec(r =>
    requires at + b@.len() <= a@.len(),
    ensures r == (a@.subrange(at as int, at + b@.len()) == b@),
)]
fn is_at(a: &[u8], at: usize, b: &[u8]) -> bool {
    let mut i = 0;
    // Known to fit a `usize`, so that `at + i` does.
    let _len = a.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= b@.len(),
            _len == a@.len(),
            at + b@.len() <= a@.len(),
            forall|k: int| 0 <= k < i ==> a@[at + k] == b@[k],
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        if a[at + i] != b[i] {
            proof! { assert(a@.subrange(at as int, at + b@.len())[i as int] == a@[at + i]); }
            return false;
        }
        i += 1;
    }
    proof! { assert(a@.subrange(at as int, at + b@.len()) =~= b@); }
    true
}

/// Whether `a` starts with `b`.
#[verus_spec(r => ensures r == starts(a@, b@))]
fn starts_with(a: &[u8], b: &[u8]) -> bool {
    b.len() <= a.len() && is_at(a, 0, b)
}

/// Whether `a` ends with `b`.
#[verus_spec(r => ensures r == ends(a@, b@))]
fn ends_with(a: &[u8], b: &[u8]) -> bool {
    b.len() <= a.len() && is_at(a, a.len() - b.len(), b)
}

/// Whether `b` is somewhere in `a`.
#[verus_spec(r => ensures r == has(a@, b@))]
fn has_part(a: &[u8], b: &[u8]) -> bool {
    if b.len() > a.len() {
        return false;
    }
    let last = a.len() - b.len();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= last,
            last + b@.len() == a@.len(),
            forall|k: int| 0 <= k < at ==> #[trigger] a@.subrange(k, k + b@.len()) != b@,
        decreases last - at,
    ))]
    while at < last {
        if is_at(a, at, b) {
            return true;
        }
        at += 1;
    }
    is_at(a, last, b)
}

/// `a` with ASCII upper case lowered.
#[verus_spec(r => ensures r@ == lower(a@))]
fn lowered(a: &[u8]) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len(),
            out@ == lower(a@.take(i as int)),
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        let b = a[i];
        out.push(if b'A' <= b && b <= b'Z' { b + 32 } else { b });
        proof! { assert(out@ =~= lower(a@.take(i + 1))); }
        i += 1;
    }
    proof! { assert(a@.take(i as int) =~= a@); }
    out
}

/// Whether every byte is ASCII.
#[verus_spec(r => ensures r == ascii(a@))]
fn is_ascii_text(a: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] a@[k] < 128,
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] >= 128 {
            return false;
        }
        i += 1;
    }
    true
}

/// A 64-bit float's bits as a number that orders as the float does, `-0.0` as `0.0`.
#[verus_spec(r => ensures r == float_key(bits))]
fn key_of_bits(bits: u64) -> i128 {
    let sign: u64 = 0x8000_0000_0000_0000;
    if bits >= sign {
        -((bits - sign) as i128)
    } else {
        bits as i128
    }
}

/// The key of the float that holds the whole number `n`, for `n` up to 2⁵³.
#[verus_spec(r =>
    ensures
        r matches Some(k) ==> int_key(n) == Some(k as int),
        r is None ==> int_key(n) is None,
)]
fn key_of_int(n: i64) -> Option<i128> {
    if n < -EXACT || n > EXACT {
        return None;
    }
    if n == 0 {
        return Some(0);
    }
    let magnitude: u64 = if n < 0 { (-n) as u64 } else { n as u64 };
    let top: u64 = 0x10_0000_0000_0000;
    let bits: u64 = if magnitude >= 2 * top {
        (1023 + 53) * top
    } else {
        let mut m = magnitude;
        let mut k: u64 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                top == 0x10_0000_0000_0000u64,
                k <= 52,
                1 <= m < 2 * top,
                normal(magnitude, 0) == normal(m, k),
            decreases 52 - k,
        ))]
        while k < 52 && m < top {
            m = 2 * m;
            k += 1;
        }
        proof! { lemma_normal(magnitude, 0); }
        if m < top {
            return None;
        }
        (1023 + 52 - k) * top + (m - top)
    };
    Some(if n < 0 { -(bits as i128) } else { bits as i128 })
}

/// The key of a number: none for a whole number past 2⁵³ or anything else.
#[verus_spec(r =>
    ensures
        r matches Some(k) ==> num_key(*v) == Some(k as int),
        r is None ==> num_key(*v) is None,
)]
fn key_of(v: &Value) -> Option<i128> {
    match v {
        Value::Int(n) => key_of_int(*n),
        Value::Float(bits) => Some(key_of_bits(*bits)),
        _ => None,
    }
}

/// Whether the ranges share no address, under any reading of an IPv4-mapped one.
#[verus_spec(r => ensures r == apart(a, b))]
fn ranges_apart(a: Range, b: Range) -> bool {
    let mapped_a = a.v6 && a.lo <= MAPPED_HI && a.hi >= MAPPED_LO;
    let mapped_b = b.v6 && b.lo <= MAPPED_HI && b.hi >= MAPPED_LO;
    !mapped_a && !mapped_b && (a.v6 != b.v6 || a.hi < b.lo || b.hi < a.lo)
}

/// `test` of the values `a` and `b`.
#[verus_spec(r => ensures r == test_of(test, *a, *b))]
fn check(test: Test, a: &Value, b: &Value) -> bool {
    match test {
        Test::NonEmpty => match b {
            Value::String(t) => !t.is_empty(),
            _ => false,
        },
        Test::Ascii => match b {
            Value::String(t) => is_ascii_text(t.as_slice()),
            _ => false,
        },
        Test::Same | Test::May => match (a, b) {
            (Value::String(s), Value::String(t)) => {
                if bytes_eq(s.as_slice(), t.as_slice()) {
                    true
                } else if let Test::May = test {
                    !(is_ascii_text(s.as_slice())
                        && is_ascii_text(t.as_slice())
                        && !bytes_eq(
                            lowered(s.as_slice()).as_slice(),
                            lowered(t.as_slice()).as_slice(),
                        ))
                } else {
                    false
                }
            }
            (Value::Bool(x), Value::Bool(y)) => *x == *y,
            (Value::Int(_) | Value::Float(_), Value::Int(_) | Value::Float(_)) => {
                let equal = match (a, b) {
                    (Value::Int(x), Value::Int(y)) => *x == *y,
                    _ => false,
                };
                match (key_of(a), key_of(b)) {
                    (Some(x), Some(y)) => equal || x == y,
                    _ => equal || matches!(test, Test::May),
                }
            }
            _ => false,
        },
        Test::Starts | Test::Ends | Test::Has => match (a, b) {
            (Value::String(s), Value::String(t)) => match test {
                Test::Starts => starts_with(s.as_slice(), t.as_slice()),
                Test::Ends => ends_with(s.as_slice(), t.as_slice()),
                _ => has_part(s.as_slice(), t.as_slice()),
            },
            _ => false,
        },
        Test::FoldStarts | Test::FoldEnds | Test::FoldHas => match (a, b) {
            (Value::String(s), Value::String(t)) => {
                if is_ascii_text(s.as_slice()) && is_ascii_text(t.as_slice()) {
                    let (s, t) = (lowered(s.as_slice()), lowered(t.as_slice()));
                    match test {
                        Test::FoldStarts => starts_with(s.as_slice(), t.as_slice()),
                        Test::FoldEnds => ends_with(s.as_slice(), t.as_slice()),
                        _ => has_part(s.as_slice(), t.as_slice()),
                    }
                } else {
                    true
                }
            }
            _ => true,
        },
        Test::Inside | Test::Disjoint => match (a, b) {
            (Value::String(s), Value::String(t)) => {
                match (cidr::parse(s.as_slice()), cidr::parse(t.as_slice())) {
                    (Some(x), Some(y)) => match test {
                        Test::Inside => x.v6 == y.v6 && y.lo <= x.lo && x.hi <= y.hi,
                        _ => ranges_apart(x, y),
                    },
                    _ => false,
                }
            }
            _ => false,
        },
        Test::Above => match (key_of(a), key_of(b)) {
            (Some(x), Some(y)) => x > y,
            _ => false,
        },
        Test::Later => match (a, b) {
            (Value::String(s), Value::String(t)) => {
                match (instant_of(s.as_slice()), instant_of(t.as_slice())) {
                    (Some(x), Some(y)) => x > y,
                    _ => false,
                }
            }
            _ => false,
        },
    }
}

/// Whether `test(a, b)` holds for every value `b` of the node `v`.
#[verus_spec(r => ensures r == every(tree@, v as int, test, *a))]
fn every_item(tree: &[Value], v: usize, test: Test, a: &Value) -> bool {
    let items = vals(tree, v);
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= items@.len(),
            items@ == vals_of(tree@, v as int),
            forall|k: int| 0 <= k < j ==> test_of(test, *a, #[trigger] val_at(tree@, items@[k])),
        decreases items@.len() - j,
    ))]
    while j < items.len() {
        if !check(test, a, val(tree, items[j])) {
            return false;
        }
        j += 1;
    }
    true
}

/// Whether `test(a, b)` holds for some value `b` of some condition of `op`.
#[verus_spec(r => ensures r == covered(tree@, conds@, op, test, *a))]
fn some_covers(tree: &[Value], conds: &[Cond<'_>], op: Op, test: Test, a: &Value) -> bool {
    let mut m = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m <= conds@.len(),
            forall|k: int| 0 <= k < m && (#[trigger] conds@[k]).op == op
                ==> !any(tree@, conds@[k].value as int, test, *a),
        decreases conds@.len() - m,
    ))]
    while m < conds.len() {
        if same_op(conds[m].op, op) {
            let items = vals(tree, conds[m].value);
            let mut j = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    m < conds@.len(),
                    conds@[m as int].op == op,
                    j <= items@.len(),
                    items@ == vals_of(tree@, conds@[m as int].value as int),
                    forall|k: int| 0 <= k < j ==> !test_of(test, *a, #[trigger] val_at(tree@, items@[k])),
                decreases items@.len() - j,
            ))]
            while j < items.len() {
                if check(test, a, val(tree, items[j])) {
                    proof! { assert(any(tree@, conds@[m as int].value as int, test, *a)); }
                    return true;
                }
                j += 1;
            }
        }
        m += 1;
    }
    false
}

/// Whether two operators are one.
#[verus_spec(r => ensures r == (a == b))]
fn same_op(a: Op, b: Op) -> bool {
    a as u8 == b as u8
}

/// Whether there is an `op` condition with a value, every value of which some `other`
/// condition covers by `test`.
#[verus_spec(r => ensures r == all_covered(tree@, conds@, op, other, test))]
fn each_covered(tree: &[Value], conds: &[Cond<'_>], op: Op, other: Op, test: Test) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= conds@.len(),
            forall|k: int| 0 <= k < i ==> !covered_cond(tree@, conds@, #[trigger] conds@[k], op, other, test),
        decreases conds@.len() - i,
    ))]
    while i < conds.len() {
        if same_op(conds[i].op, op) {
            let items = vals(tree, conds[i].value);
            let mut j = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    j <= items@.len(),
                    items@ == vals_of(tree@, conds@[i as int].value as int),
                    forall|k: int| 0 <= k < j ==> covered(tree@, conds@, other, test, #[trigger] val_at(tree@, items@[k])),
                ensures
                    j == items@.len() || !covered(tree@, conds@, other, test, val_at(tree@, items@[j as int])),
                decreases items@.len() - j,
            ))]
            while j < items.len() {
                if !some_covers(tree, conds, other, test, val(tree, items[j])) {
                    break;
                }
                j += 1;
            }
            if j == items.len() && !items.is_empty() {
                proof! { assert(covered_cond(tree@, conds@, conds@[i as int], op, other, test)); }
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Whether there is an `op` and an `other` condition, each with a value, every pair of whose
/// values passes `test`.
#[verus_spec(r => ensures r == some_pair(tree@, conds@, op, other, test))]
fn each_pair(tree: &[Value], conds: &[Cond<'_>], op: Op, other: Op, test: Test) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= conds@.len(),
            forall|k: int, m: int| 0 <= k < i && 0 <= m < conds@.len() ==> !#[trigger] pair(
                tree@, conds@[k], conds@[m], op, other, test),
        decreases conds@.len() - i,
    ))]
    while i < conds.len() {
        let mut m = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < conds@.len(),
                m <= conds@.len(),
                forall|k: int| 0 <= k < m ==> !#[trigger] pair(tree@, conds@[i as int], conds@[k], op, other, test),
            decreases conds@.len() - m,
        ))]
        while m < conds.len() {
            if same_op(conds[i].op, op)
                && same_op(conds[m].op, other)
                && all_pass(tree, conds[i].value, conds[m].value, test)
            {
                proof! { assert(pair(tree@, conds@[i as int], conds@[m as int], op, other, test)); }
                return true;
            }
            m += 1;
        }
        i += 1;
    }
    false
}

/// Whether both nodes have values and every pair of them passes `test`.
#[verus_spec(r => ensures r == all_pairs(tree@, v as int, w as int, test))]
fn all_pass(tree: &[Value], v: usize, w: usize, test: Test) -> bool {
    let items = vals(tree, v);
    if items.is_empty() || vals(tree, w).is_empty() {
        return false;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= items@.len(),
            items@ == vals_of(tree@, v as int),
            forall|k: int| 0 <= k < j ==> every(tree@, w as int, test, #[trigger] val_at(tree@, items@[k])),
        decreases items@.len() - j,
    ))]
    while j < items.len() {
        if !every_item(tree, w, test, val(tree, items[j])) {
            return false;
        }
        j += 1;
    }
    true
}

/// Whether no event with the `equals` value `a` passes the negations and the string
/// operators of these conditions.
#[verus_spec(r => ensures r == banned(tree@, conds@, *a))]
fn is_banned(tree: &[Value], conds: &[Cond<'_>], a: &Value) -> bool {
    proof! { reveal(banned); }
    if some_covers(tree, conds, Op::NotEquals, Test::Same, a)
        || some_covers(tree, conds, Op::NotStartsWith, Test::Starts, a)
        || some_covers(tree, conds, Op::NotEndsWith, Test::Ends, a)
        || some_covers(tree, conds, Op::NotContains, Test::Has, a)
    {
        return true;
    }
    let Value::String(s) = a else {
        return false;
    };
    if !is_ascii_text(s.as_slice()) {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= conds@.len(),
            forall|k: int| 0 <= k < i ==> !fails(tree@, #[trigger] conds@[k], *a),
            a matches Value::String(t) && ascii(t@),
            !covered(tree@, conds@, Op::NotEquals, Test::Same, *a),
            !covered(tree@, conds@, Op::NotStartsWith, Test::Starts, *a),
            !covered(tree@, conds@, Op::NotEndsWith, Test::Ends, *a),
            !covered(tree@, conds@, Op::NotContains, Test::Has, *a),
        decreases conds@.len() - i,
    ))]
    while i < conds.len() {
        let c = &conds[i];
        let failed = match c.op {
            Op::StartsWith => {
                every_item(tree, c.value, Test::Ascii, a)
                    && !some_item(tree, c.value, Test::FoldStarts, a)
            }
            Op::EndsWith => {
                every_item(tree, c.value, Test::Ascii, a)
                    && !some_item(tree, c.value, Test::FoldEnds, a)
            }
            Op::Contains => {
                every_item(tree, c.value, Test::Ascii, a)
                    && !some_item(tree, c.value, Test::FoldHas, a)
            }
            Op::ContainsAll => {
                every_item(tree, c.value, Test::Ascii, a)
                    && !every_item(tree, c.value, Test::FoldHas, a)
            }
            _ => false,
        };
        if failed {
            proof! {
                reveal(banned);
                assert(fails(tree@, conds@[i as int], *a));
            }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether `test(a, b)` holds for some value `b` of the node `v`.
#[verus_spec(r => ensures r == any(tree@, v as int, test, *a))]
fn some_item(tree: &[Value], v: usize, test: Test, a: &Value) -> bool {
    let items = vals(tree, v);
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= items@.len(),
            items@ == vals_of(tree@, v as int),
            forall|k: int| 0 <= k < j ==> !test_of(test, *a, #[trigger] val_at(tree@, items@[k])),
        decreases items@.len() - j,
    ))]
    while j < items.len() {
        if check(test, a, val(tree, items[j])) {
            return true;
        }
        j += 1;
    }
    false
}

/// Whether some value of the node may be one every `equals` condition takes and the other
/// conditions do not rule out.
#[verus_spec(r => ensures r == live(tree@, conds@, *a))]
fn is_live(tree: &[Value], conds: &[Cond<'_>], a: &Value) -> bool {
    if is_banned(tree, conds, a) {
        return false;
    }
    let mut m = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m <= conds@.len(),
            !banned(tree@, conds@, *a),
            forall|k: int| 0 <= k < m && (#[trigger] conds@[k]).op == Op::Equals
                ==> shares(tree@, conds@, conds@[k].value as int, *a),
        decreases conds@.len() - m,
    ))]
    while m < conds.len() {
        if same_op(conds[m].op, Op::Equals) {
            let items = vals(tree, conds[m].value);
            let mut j = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    m < conds@.len(),
                    j <= items@.len(),
                    items@ == vals_of(tree@, conds@[m as int].value as int),
                    forall|k: int| 0 <= k < j ==> !partner(tree@, conds@, *a, #[trigger] val_at(tree@, items@[k])),
                ensures
                    j == items@.len() ==> forall|k: int| 0 <= k < j
                        ==> !partner(tree@, conds@, *a, #[trigger] val_at(tree@, items@[k])),
                    j < items@.len() ==> partner(tree@, conds@, *a, val_at(tree@, items@[j as int])),
                    j <= items@.len(),
                decreases items@.len() - j,
            ))]
            while j < items.len() {
                let b = val(tree, items[j]);
                if check(Test::May, a, b) && !is_banned(tree, conds, b) {
                    break;
                }
                j += 1;
            }
            if j == items.len() {
                proof! { assert(!shares(tree@, conds@, conds@[m as int].value as int, *a)); }
                return false;
            }
            proof! { assert(shares(tree@, conds@, conds@[m as int].value as int, *a)); }
        }
        m += 1;
    }
    true
}

/// Whether an `equals` has no value left.
#[verus_spec(r => ensures r == excluded(tree@, conds@))]
fn is_excluded(tree: &[Value], conds: &[Cond<'_>]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= conds@.len(),
            forall|k: int| 0 <= k < i ==> !spent(tree@, conds@, #[trigger] conds@[k]),
        decreases conds@.len() - i,
    ))]
    while i < conds.len() {
        if same_op(conds[i].op, Op::Equals) {
            let items = vals(tree, conds[i].value);
            let mut j = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    j <= items@.len(),
                    items@ == vals_of(tree@, conds@[i as int].value as int),
                    forall|k: int| 0 <= k < j ==> !live(tree@, conds@, #[trigger] val_at(tree@, items@[k])),
                ensures
                    j <= items@.len(),
                    j == items@.len() ==> forall|k: int| 0 <= k < j
                        ==> !live(tree@, conds@, #[trigger] val_at(tree@, items@[k])),
                    j < items@.len() ==> live(tree@, conds@, val_at(tree@, items@[j as int])),
                decreases items@.len() - j,
            ))]
            while j < items.len() {
                if is_live(tree, conds, val(tree, items[j])) {
                    break;
                }
                j += 1;
            }
            if j == items.len() {
                proof! { assert(spent(tree@, conds@, conds@[i as int])); }
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Whether `isSet` is `false` beside an operator no absent field passes.
#[verus_spec(r => ensures r == unset(tree@, conds@))]
fn is_unset(tree: &[Value], conds: &[Cond<'_>]) -> bool {
    let mut off = false;
    let mut needs = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= conds@.len(),
            off == exists|k: int| 0 <= k < i && is_off(tree@, #[trigger] conds@[k]),
            needs == exists|k: int| 0 <= k < i && needs_value(tree@, #[trigger] conds@[k]),
        decreases conds@.len() - i,
    ))]
    while i < conds.len() {
        let c = &conds[i];
        let now_off = matches!(c.op, Op::IsSet) && matches!(val(tree, c.value), Value::Bool(false));
        let now_needs = match c.op {
            Op::InRange | Op::Before | Op::After | Op::InLast | Op::BeforeLast => true,
            Op::Equals | Op::StartsWith | Op::EndsWith | Op::Contains | Op::ContainsAll => {
                !vals(tree, c.value).is_empty()
                    && every_item(tree, c.value, Test::NonEmpty, &Value::Null)
            }
            _ => false,
        };
        proof! {
            assert(now_off == is_off(tree@, conds@[i as int]));
            assert(now_needs == needs_value(tree@, conds@[i as int]));
        }
        off = off || now_off;
        needs = needs || now_needs;
        i += 1;
    }
    off && needs
}

/// Whether no value of one field passes all of `conds`: one of the spec's cases holds.
#[must_use]
#[verus_spec(r =>
    ensures
        r == never_cases(tree@, conds@),
        r ==> unsatisfiable(tree@, conds@),
)]
pub(crate) fn never(tree: &[Value], conds: &[Cond<'_>]) -> bool {
    proof! { lemma_sound(tree@, conds@); }
    if is_unset(tree, conds) {
        return true;
    }
    // A raw record path may reach a list: only `isSet` is read of it.
    if !conds.is_empty() && !conds[0].path.is_empty() {
        return false;
    }
    is_excluded(tree, conds)
        || each_covered(tree, conds, Op::StartsWith, Op::NotStartsWith, Test::Starts)
        || each_covered(tree, conds, Op::EndsWith, Op::NotEndsWith, Test::Ends)
        || each_covered(tree, conds, Op::Contains, Op::NotContains, Test::Has)
        || each_pair(tree, conds, Op::Greater, Op::Less, Test::Above)
        || each_pair(tree, conds, Op::After, Op::Before, Test::Later)
        || each_covered(tree, conds, Op::InRange, Op::NotInRange, Test::Inside)
        || each_pair(tree, conds, Op::InRange, Op::InRange, Test::Disjoint)
}

verus! {

// ---- What the cases are ----
/// The node at `i`; `null` past the tree.
pub open spec fn val_at(tree: Seq<Value>, i: usize) -> Value {
    if i < tree.len() {
        tree[i as int]
    } else {
        Value::Null
    }
}

/// The values of an operator's value.
pub open spec fn vals_of(tree: Seq<Value>, v: int) -> Seq<usize> {
    let one = seq![v as usize];
    if 0 <= v < tree.len() {
        match tree[v] {
            Value::List(items) => items@,
            _ => one,
        }
    } else {
        one
    }
}

/// `b` is at the start of `a`.
pub open spec fn starts(a: Seq<u8>, b: Seq<u8>) -> bool {
    b.len() <= a.len() && a.subrange(0, b.len() as int) == b
}

/// `b` is at the end of `a`.
pub open spec fn ends(a: Seq<u8>, b: Seq<u8>) -> bool {
    b.len() <= a.len() && a.subrange(a.len() - b.len(), a.len() as int) == b
}

/// `b` is somewhere in `a`.
pub open spec fn has(a: Seq<u8>, b: Seq<u8>) -> bool {
    exists|k: int| 0 <= k <= a.len() - b.len() && #[trigger] a.subrange(k, k + b.len()) == b
}

/// An ASCII byte in lower case.
pub open spec fn lower_byte(b: u8) -> u8 {
    if 65 <= b <= 90 {
        (b + 32) as u8
    } else {
        b
    }
}

/// ASCII upper case lowered.
pub open spec fn lower(a: Seq<u8>) -> Seq<u8> {
    a.map_values(|b: u8| lower_byte(b))
}

/// Every byte is ASCII.
pub open spec fn ascii(a: Seq<u8>) -> bool {
    forall|k: int| 0 <= k < a.len() ==> #[trigger] a[k] < 128
}

/// The order of the floats by their bits.
pub open spec fn float_key(bits: u64) -> int {
    if bits >= 0x8000_0000_0000_0000u64 {
        -(bits - 0x8000_0000_0000_0000u64)
    } else {
        bits as int
    }
}

/// `m` doubled until it has 53 bits, with the count of doublings.
pub open spec fn normal(m: u64, k: u64) -> (u64, u64)
    decreases 52 - k,
{
    if k < 52 && m < 0x10_0000_0000_0000u64 {
        normal((2 * m) as u64, (k + 1) as u64)
    } else {
        (m, k)
    }
}

/// The key of the float that holds `n`: its exponent and fraction bits, with its sign.
pub open spec fn int_key(n: i64) -> Option<int> {
    let top = 0x10_0000_0000_0000int;
    let magnitude = if n < 0 {
        -n
    } else {
        n as int
    };
    let p = normal(magnitude as u64, 0);
    let bits = if magnitude >= 2 * top {
        (1023 + 53) * top
    } else {
        (1023 + 52 - p.1) * top + (p.0 - top)
    };
    if n < -EXACT || n > EXACT {
        None
    } else if n == 0 {
        Some(0int)
    } else if magnitude < 2 * top && p.0 < top {
        None
    } else if n < 0 {
        Some(-bits)
    } else {
        Some(bits)
    }
}

/// A number's key.
pub open spec fn num_key(v: Value) -> Option<int> {
    match v {
        Value::Int(n) => int_key(n),
        Value::Float(bits) => Some(float_key(bits)),
        _ => None,
    }
}

/// A number.
pub open spec fn is_number(v: Value) -> bool {
    v is Int || v is Float
}

/// The range a value names.
pub open spec fn range_value(v: Value) -> Option<Range> {
    match v {
        Value::String(s) => cidr::cidr(s@),
        _ => None,
    }
}

/// The range holds IPv4-mapped addresses.
pub open spec fn maps(r: Range) -> bool {
    r.v6 && r.lo <= MAPPED_HI && r.hi >= MAPPED_LO
}

/// No address in both, under any reading of a mapped one.
pub open spec fn apart(a: Range, b: Range) -> bool {
    !maps(a) && !maps(b) && (a.v6 != b.v6 || a.hi < b.lo || b.hi < a.lo)
}

/// The instant a value names.
pub open spec fn time_value(v: Value) -> Option<int> {
    match v {
        Value::String(s) => crate::time::instant(s@),
        _ => None,
    }
}

/// The text of a string.
pub open spec fn text_of(v: Value) -> Option<Seq<u8>> {
    match v {
        Value::String(s) => Some(s@),
        _ => None,
    }
}

/// `test` of two values.
spec fn test_of(test: Test, a: Value, b: Value) -> bool {
    match test {
        Test::NonEmpty => text_of(b) matches Some(t) && t.len() > 0,
        Test::Ascii => text_of(b) matches Some(t) && ascii(t),
        Test::Same | Test::May => match (a, b) {
            (Value::String(s), Value::String(t)) => s@ == t@ || (test is May && !(ascii(s@)
                && ascii(t@) && lower(s@) != lower(t@))),
            (Value::Bool(x), Value::Bool(y)) => x == y,
            _ => is_number(a) && is_number(b) && ((a matches Value::Int(x) && b matches Value::Int(
                y,
            ) && x == y) || if num_key(a) is Some && num_key(b) is Some {
                num_key(a) == num_key(b)
            } else {
                test is May
            }),
        },
        Test::Starts => text_of(a) is Some && text_of(b) is Some && starts(
            text_of(a)->Some_0,
            text_of(b)->Some_0,
        ),
        Test::Ends => text_of(a) is Some && text_of(b) is Some && ends(
            text_of(a)->Some_0,
            text_of(b)->Some_0,
        ),
        Test::Has => text_of(a) is Some && text_of(b) is Some && has(
            text_of(a)->Some_0,
            text_of(b)->Some_0,
        ),
        Test::FoldStarts | Test::FoldEnds | Test::FoldHas => (text_of(a) is Some && text_of(
            b,
        ) is Some && ascii(text_of(a)->Some_0) && ascii(text_of(b)->Some_0)) ==> {
            let s = lower(text_of(a)->Some_0);
            let t = lower(text_of(b)->Some_0);
            if test is FoldStarts {
                starts(s, t)
            } else if test is FoldEnds {
                ends(s, t)
            } else {
                has(s, t)
            }
        },
        Test::Inside => range_value(a) is Some && range_value(b) is Some && {
            let x = range_value(a)->Some_0;
            let y = range_value(b)->Some_0;
            x.v6 == y.v6 && y.lo <= x.lo && x.hi <= y.hi
        },
        Test::Disjoint => range_value(a) is Some && range_value(b) is Some && apart(
            range_value(a)->Some_0,
            range_value(b)->Some_0,
        ),
        Test::Above => num_key(a) is Some && num_key(b) is Some && num_key(a)->Some_0 > num_key(
            b,
        )->Some_0,
        Test::Later => time_value(a) is Some && time_value(b) is Some && time_value(a)->Some_0
            > time_value(b)->Some_0,
    }
}

spec fn every(tree: Seq<Value>, v: int, test: Test, a: Value) -> bool {
    forall|k: int|
        0 <= k < vals_of(tree, v).len() ==> test_of(
            test,
            a,
            #[trigger] val_at(tree, vals_of(tree, v)[k]),
        )
}

spec fn any(tree: Seq<Value>, v: int, test: Test, a: Value) -> bool {
    exists|k: int|
        0 <= k < vals_of(tree, v).len() && test_of(
            test,
            a,
            #[trigger] val_at(tree, vals_of(tree, v)[k]),
        )
}

spec fn covered(tree: Seq<Value>, conds: Seq<Cond<'_>>, op: Op, test: Test, a: Value) -> bool {
    exists|m: int|
        0 <= m < conds.len() && (#[trigger] conds[m]).op == op && any(
            tree,
            conds[m].value as int,
            test,
            a,
        )
}

spec fn covered_cond(
    tree: Seq<Value>,
    conds: Seq<Cond<'_>>,
    c: Cond<'_>,
    op: Op,
    other: Op,
    test: Test,
) -> bool {
    &&& c.op == op
    &&& vals_of(tree, c.value as int).len() > 0
    &&& forall|k: int|
        0 <= k < vals_of(tree, c.value as int).len() ==> covered(
            tree,
            conds,
            other,
            test,
            #[trigger] val_at(tree, vals_of(tree, c.value as int)[k]),
        )
}

spec fn all_covered(tree: Seq<Value>, conds: Seq<Cond<'_>>, op: Op, other: Op, test: Test) -> bool {
    exists|i: int|
        0 <= i < conds.len() && covered_cond(tree, conds, #[trigger] conds[i], op, other, test)
}

spec fn all_pairs(tree: Seq<Value>, v: int, w: int, test: Test) -> bool {
    &&& vals_of(tree, v).len() > 0
    &&& vals_of(tree, w).len() > 0
    &&& forall|k: int|
        0 <= k < vals_of(tree, v).len() ==> every(
            tree,
            w,
            test,
            #[trigger] val_at(tree, vals_of(tree, v)[k]),
        )
}

spec fn pair(tree: Seq<Value>, c: Cond<'_>, d: Cond<'_>, op: Op, other: Op, test: Test) -> bool {
    c.op == op && d.op == other && all_pairs(tree, c.value as int, d.value as int, test)
}

spec fn some_pair(tree: Seq<Value>, conds: Seq<Cond<'_>>, op: Op, other: Op, test: Test) -> bool {
    exists|i: int, m: int|
        0 <= i < conds.len() && 0 <= m < conds.len() && #[trigger] pair(
            tree,
            conds[i],
            conds[m],
            op,
            other,
            test,
        )
}

/// A string operator of the same leaf that `a` fails, ASCII letters folded.
spec fn fails(tree: Seq<Value>, c: Cond<'_>, a: Value) -> bool {
    let v = c.value as int;
    every(tree, v, Test::Ascii, a) && match c.op {
        Op::StartsWith => !any(tree, v, Test::FoldStarts, a),
        Op::EndsWith => !any(tree, v, Test::FoldEnds, a),
        Op::Contains => !any(tree, v, Test::FoldHas, a),
        Op::ContainsAll => !every(tree, v, Test::FoldHas, a),
        _ => false,
    }
}

#[verifier::opaque]
spec fn banned(tree: Seq<Value>, conds: Seq<Cond<'_>>, a: Value) -> bool {
    ||| covered(tree, conds, Op::NotEquals, Test::Same, a)
    ||| covered(tree, conds, Op::NotStartsWith, Test::Starts, a)
    ||| covered(tree, conds, Op::NotEndsWith, Test::Ends, a)
    ||| covered(tree, conds, Op::NotContains, Test::Has, a)
    ||| text_of(a) matches Some(s) && ascii(s) && exists|i: int|
        0 <= i < conds.len() && fails(tree, #[trigger] conds[i], a)
}

/// `b` may be the value `a` is, and nothing rules it out.
spec fn partner(tree: Seq<Value>, conds: Seq<Cond<'_>>, a: Value, b: Value) -> bool {
    test_of(Test::May, a, b) && !banned(tree, conds, b)
}

spec fn shares(tree: Seq<Value>, conds: Seq<Cond<'_>>, v: int, a: Value) -> bool {
    exists|k: int|
        0 <= k < vals_of(tree, v).len() && partner(
            tree,
            conds,
            a,
            #[trigger] val_at(tree, vals_of(tree, v)[k]),
        )
}

/// `a` may be a value every `equals` takes.
spec fn live(tree: Seq<Value>, conds: Seq<Cond<'_>>, a: Value) -> bool {
    !banned(tree, conds, a) && forall|m: int|
        0 <= m < conds.len() && (#[trigger] conds[m]).op == Op::Equals ==> shares(
            tree,
            conds,
            conds[m].value as int,
            a,
        )
}

/// An `equals` with no live value.
spec fn spent(tree: Seq<Value>, conds: Seq<Cond<'_>>, c: Cond<'_>) -> bool {
    c.op == Op::Equals && forall|k: int|
        0 <= k < vals_of(tree, c.value as int).len() ==> !live(
            tree,
            conds,
            #[trigger] val_at(tree, vals_of(tree, c.value as int)[k]),
        )
}

spec fn excluded(tree: Seq<Value>, conds: Seq<Cond<'_>>) -> bool {
    exists|i: int| 0 <= i < conds.len() && spent(tree, conds, #[trigger] conds[i])
}

spec fn is_off(tree: Seq<Value>, c: Cond<'_>) -> bool {
    c.op == Op::IsSet && val_at(tree, c.value) == Value::Bool(false)
}

spec fn needs_value(tree: Seq<Value>, c: Cond<'_>) -> bool {
    match c.op {
        Op::InRange | Op::Before | Op::After | Op::InLast | Op::BeforeLast => true,
        Op::Equals | Op::StartsWith | Op::EndsWith | Op::Contains | Op::ContainsAll => {
            vals_of(tree, c.value as int).len() > 0 && every(
                tree,
                c.value as int,
                Test::NonEmpty,
                Value::Null,
            )
        },
        _ => false,
    }
}

spec fn unset(tree: Seq<Value>, conds: Seq<Cond<'_>>) -> bool {
    &&& exists|k: int| 0 <= k < conds.len() && is_off(tree, #[trigger] conds[k])
    &&& exists|k: int| 0 <= k < conds.len() && needs_value(tree, #[trigger] conds[k])
}

/// The cases of "Filters that never match" that one field's conditions make.
pub closed spec fn never_cases(tree: Seq<Value>, conds: Seq<Cond<'_>>) -> bool {
    unset(tree, conds) || (!of_path(conds) && compared(tree, conds))
}

/// The conditions are on a raw record path.
pub open spec fn of_path(conds: Seq<Cond<'_>>) -> bool {
    conds.len() > 0 && conds[0].path@.len() > 0
}

/// The cases a raw record path is not read for.
spec fn compared(tree: Seq<Value>, conds: Seq<Cond<'_>>) -> bool {
    ||| excluded(tree, conds)
    ||| all_covered(tree, conds, Op::StartsWith, Op::NotStartsWith, Test::Starts)
    ||| all_covered(tree, conds, Op::EndsWith, Op::NotEndsWith, Test::Ends)
    ||| all_covered(tree, conds, Op::Contains, Op::NotContains, Test::Has)
    ||| some_pair(tree, conds, Op::Greater, Op::Less, Test::Above)
    ||| some_pair(tree, conds, Op::After, Op::Before, Test::Later)
    ||| all_covered(tree, conds, Op::InRange, Op::NotInRange, Test::Inside)
    ||| some_pair(tree, conds, Op::InRange, Op::InRange, Test::Disjoint)
}

// ---- What a condition means ----
/// What an operator reads from a field.
pub ghost enum Read {
    /// Nothing: the field is absent, and no value stands for it.
    Nothing,
    /// A string.
    Text(Seq<u8>),
    /// A boolean.
    Flag(bool),
    /// A number, as the key of its float.
    Num(int),
    /// An instant, in nanoseconds.
    Time(int),
    /// An address: whether it is IPv6, and its number.
    Addr(bool, int),
}

/// One field of one event.
pub ghost struct State {
    /// Whether the event has the field.
    pub set: bool,
    /// What an operator other than `isSet` reads.
    pub read: Read,
}

/// The points Wiz has not published, one way of answering them.
pub ghost struct Reading {
    /// Whether string operators ignore letter case.
    pub ignore_case: bool,
    /// The folding they then compare by.
    pub fold: spec_fn(Seq<u8>) -> Seq<u8>,
    /// Whether an IPv4-mapped address and its IPv4 address are one.
    pub conflate: bool,
}

/// An event: the state of each field, a field being its group, its key and its raw record
/// path.
pub type Event = spec_fn((int, Seq<u8>, Seq<u8>)) -> State;

/// Every field of the event is possible.
pub open spec fn possible_event(e: Event) -> bool {
    forall|id: (int, Seq<u8>, Seq<u8>)| possible(#[trigger] e(id))
}

/// An absent field reads as nothing or as the empty string; an IPv4 address is 32 bits.
pub open spec fn possible(st: State) -> bool {
    &&& !st.set ==> st.read is Nothing || (st.read matches Read::Text(s) && s.len() == 0)
    &&& st.read matches Read::Addr(v6, n) ==> !v6 ==> 0 <= n <= 0xffff_ffff
}

/// A folding works part by part, keeps the empty string alone empty, and is ASCII lower
/// case on ASCII.
pub open spec fn good(r: Reading) -> bool {
    &&& forall|x: Seq<u8>, y: Seq<u8>| #[trigger] (r.fold)(x + y) == (r.fold)(x) + (r.fold)(y)
    &&& forall|x: Seq<u8>| (#[trigger] (r.fold)(x)).len() == 0 ==> x.len() == 0
    &&& forall|x: Seq<u8>| ascii(x) ==> #[trigger] (r.fold)(x) == lower(x)
}

/// A string as it is compared.
pub open spec fn norm(r: Reading, s: Seq<u8>) -> Seq<u8> {
    if r.ignore_case {
        (r.fold)(s)
    } else {
        s
    }
}

/// What the operators and values no case compares answer: anything.
pub uninterp spec fn other_holds(v: Value, op: Op, st: State, r: Reading) -> bool;

/// Where a number past 2⁵³ falls: anywhere.
pub uninterp spec fn big_key(n: i64) -> int;

/// The number a bound stands for.
pub open spec fn bound(v: Value) -> int {
    match num_key(v) {
        Some(k) => k,
        None => match v {
            Value::Int(n) => big_key(n),
            _ => 0,
        },
    }
}

/// The address is in the range as written.
pub open spec fn direct(v6: bool, n: int, c: Range) -> bool {
    v6 == c.v6 && c.lo <= n <= c.hi
}

/// The address is in the range, a mapped address and its IPv4 one being one if so read.
pub open spec fn in_range(v6: bool, n: int, c: Range, r: Reading) -> bool {
    direct(v6, n, c) || (r.conflate && if !v6 {
        direct(true, MAPPED_LO + n, c)
    } else {
        MAPPED_LO <= n <= MAPPED_HI && direct(false, n - MAPPED_LO, c)
    })
}

/// The read is one the value equals.
pub open spec fn matches_value(read: Read, v: Value, r: Reading) -> bool {
    match (read, v) {
        (Read::Text(s), Value::String(p)) => norm(r, s) == norm(r, p@),
        (Read::Flag(a), Value::Bool(b)) => a == b,
        (Read::Num(x), Value::Int(_)) => x == bound(v),
        (Read::Num(x), Value::Float(_)) => x == bound(v),
        _ => false,
    }
}

/// The read is in the range the value names.
pub open spec fn matches_range(st: State, v: Value, r: Reading) -> bool {
    st.read matches Read::Addr(v6, n) && match range_value(v) {
        Some(c) => in_range(v6, n, c, r),
        None => other_holds(v, Op::InRange, st, r),
    }
}

/// The string passes the positive operator for the value.
pub open spec fn passes(op: Op, s: Seq<u8>, v: Value, r: Reading) -> bool {
    text_of(v) matches Some(p) && match op {
        Op::StartsWith => starts(norm(r, s), norm(r, p)),
        Op::EndsWith => ends(norm(r, s), norm(r, p)),
        _ => has(norm(r, s), norm(r, p)),
    }
}

/// The read passes `op` for some of the values at `v`.
pub open spec fn holds_some(tree: Seq<Value>, op: Op, v: int, st: State, r: Reading) -> bool {
    exists|k: int|
        0 <= k < vals_of(tree, v).len() && holds_item(
            op,
            #[trigger] val_at(tree, vals_of(tree, v)[k]),
            st,
            r,
        )
}

/// The read passes the positive operator `op` for one value.
pub open spec fn holds_item(op: Op, v: Value, st: State, r: Reading) -> bool {
    match op {
        Op::Equals => matches_value(st.read, v, r),
        Op::InRange => matches_range(st, v, r),
        _ => st.read matches Read::Text(s) && passes(op, s, v, r),
    }
}

/// The instant is on the side of the time that `after` or `before` asks.
pub open spec fn in_time(op: Op, x: int, v: Value, st: State, r: Reading) -> bool {
    match time_value(v) {
        Some(t) => if op == Op::After {
            x >= t
        } else {
            x <= t
        },
        None => other_holds(v, op, st, r),
    }
}

/// The number is on the side of the bound that `greaterThan` or `lessThan` asks.
pub open spec fn in_bound(op: Op, x: int, v: Value) -> bool {
    if op == Op::Greater {
        x >= bound(v)
    } else {
        x <= bound(v)
    }
}

/// Whether the field passes the operator `op` with the value at node `v`. A negation holds
/// exactly when its operator does not.
pub open spec fn op_holds(tree: Seq<Value>, op: Op, v: usize, st: State, r: Reading) -> bool {
    let value = val_at(tree, v);
    let at = v as int;
    match op {
        Op::IsSet => value matches Value::Bool(b) ==> st.set == b,
        Op::Equals | Op::StartsWith | Op::EndsWith | Op::Contains | Op::InRange => holds_some(
            tree,
            op,
            at,
            st,
            r,
        ),
        Op::NotEquals => !holds_some(tree, Op::Equals, at, st, r),
        Op::NotStartsWith => !holds_some(tree, Op::StartsWith, at, st, r),
        Op::NotEndsWith => !holds_some(tree, Op::EndsWith, at, st, r),
        Op::NotContains => !holds_some(tree, Op::Contains, at, st, r),
        Op::NotInRange => !holds_some(tree, Op::InRange, at, st, r),
        Op::ContainsAll => st.read matches Read::Text(s) && forall|k: int|
            0 <= k < vals_of(tree, at).len() ==> passes(
                Op::Contains,
                s,
                #[trigger] val_at(tree, vals_of(tree, at)[k]),
                r,
            ),
        Op::After | Op::Before => st.read matches Read::Time(x) && forall|k: int|
            0 <= k < vals_of(tree, at).len() ==> in_time(
                op,
                x,
                #[trigger] val_at(tree, vals_of(tree, at)[k]),
                st,
                r,
            ),
        Op::InLast | Op::BeforeLast => st.read is Time && other_holds(value, op, st, r),
        Op::Greater | Op::Less => st.read matches Read::Num(x) && forall|k: int|
            0 <= k < vals_of(tree, at).len() ==> in_bound(
                op,
                x,
                #[trigger] val_at(tree, vals_of(tree, at)[k]),
            ),
        Op::Path | Op::Other => true,
    }
}

/// Every condition on this one field holds.
pub open spec fn all_on(tree: Seq<Value>, conds: Seq<Cond<'_>>, st: State, r: Reading) -> bool {
    forall|k: int|
        0 <= k < conds.len() ==> op_holds(tree, (#[trigger] conds[k]).op, conds[k].value, st, r)
}

/// No field of any event passes every condition, under any reading.
pub open spec fn unsatisfiable(tree: Seq<Value>, conds: Seq<Cond<'_>>) -> bool {
    forall|st: State, r: Reading| good(r) && possible(st) ==> !#[trigger] all_on(tree, conds, st, r)
}

// ---- Each case is sound ----
proof fn lemma_norm_parts(r: Reading, x: Seq<u8>, p: Seq<u8>, y: Seq<u8>)
    requires
        good(r),
    ensures
        norm(r, x + p + y) == norm(r, x) + norm(r, p) + norm(r, y),
{
    if r.ignore_case {
        assert((r.fold)(x + p + y) == (r.fold)(x + p) + (r.fold)(y));
        assert((r.fold)(x + p) == (r.fold)(x) + (r.fold)(p));
    }
}

proof fn lemma_starts_parts(a: Seq<u8>, p: Seq<u8>)
    ensures
        starts(a, p) <==> exists|y: Seq<u8>| a == #[trigger] (p + y),
{
    if starts(a, p) {
        assert(a =~= p + a.skip(p.len() as int));
    }
    if exists|y: Seq<u8>| a == #[trigger] (p + y) {
        let y = choose|y: Seq<u8>| a == #[trigger] (p + y);
        assert(a.subrange(0, p.len() as int) =~= p);
    }
}

proof fn lemma_ends_parts(a: Seq<u8>, p: Seq<u8>)
    ensures
        ends(a, p) <==> exists|x: Seq<u8>| a == #[trigger] (x + p),
{
    if ends(a, p) {
        assert(a =~= a.take(a.len() - p.len()) + p);
    }
    if exists|x: Seq<u8>| a == #[trigger] (x + p) {
        let x = choose|x: Seq<u8>| a == #[trigger] (x + p);
        assert(a.subrange(a.len() - p.len(), a.len() as int) =~= p);
    }
}

proof fn lemma_has_parts(a: Seq<u8>, p: Seq<u8>)
    ensures
        has(a, p) <==> exists|x: Seq<u8>, y: Seq<u8>| a == #[trigger] (x + p + y),
{
    if has(a, p) {
        let k = choose|k: int|
            0 <= k <= a.len() - p.len() && #[trigger] a.subrange(k, k + p.len()) == p;
        assert(a =~= a.take(k) + p + a.skip(k + p.len()));
    }
    if exists|x: Seq<u8>, y: Seq<u8>| a == #[trigger] (x + p + y) {
        let (x, y) = choose|x: Seq<u8>, y: Seq<u8>| a == #[trigger] (x + p + y);
        assert(a.subrange(x.len() as int, (x.len() + p.len()) as int) =~= p);
    }
}

/// What holds byte for byte of `a` and `p` holds of them as compared.
proof fn lemma_norm_keeps(r: Reading, a: Seq<u8>, p: Seq<u8>)
    requires
        good(r),
    ensures
        starts(a, p) ==> starts(norm(r, a), norm(r, p)),
        ends(a, p) ==> ends(norm(r, a), norm(r, p)),
        has(a, p) ==> has(norm(r, a), norm(r, p)),
{
    lemma_starts_parts(a, p);
    lemma_starts_parts(norm(r, a), norm(r, p));
    lemma_ends_parts(a, p);
    lemma_ends_parts(norm(r, a), norm(r, p));
    lemma_has_parts(a, p);
    lemma_has_parts(norm(r, a), norm(r, p));
    let empty = Seq::<u8>::empty();
    if starts(a, p) {
        let y = choose|y: Seq<u8>| a == #[trigger] (p + y);
        lemma_norm_parts(r, empty, p, y);
        assert(empty + p + y =~= p + y);
        assert(norm(r, empty) =~= empty) by {
            if r.ignore_case {
                assert(ascii(empty));
                assert(lower(empty) =~= empty);
            }
        }
        assert(norm(r, a) =~= norm(r, p) + norm(r, y));
    }
    if ends(a, p) {
        let x = choose|x: Seq<u8>| a == #[trigger] (x + p);
        lemma_norm_parts(r, x, p, empty);
        assert(x + p + empty =~= x + p);
        assert(norm(r, empty) =~= empty) by {
            if r.ignore_case {
                assert(ascii(empty));
                assert(lower(empty) =~= empty);
            }
        }
        assert(norm(r, a) =~= norm(r, x) + norm(r, p));
    }
    if has(a, p) {
        let (x, y) = choose|x: Seq<u8>, y: Seq<u8>| a == #[trigger] (x + p + y);
        lemma_norm_parts(r, x, p, y);
    }
}

/// Starting, ending and containing carry over.
proof fn lemma_chain(a: Seq<u8>, p: Seq<u8>, q: Seq<u8>)
    ensures
        starts(a, p) && starts(p, q) ==> starts(a, q),
        ends(a, p) && ends(p, q) ==> ends(a, q),
        has(a, p) && has(p, q) ==> has(a, q),
{
    if starts(a, p) && starts(p, q) {
        assert(a.subrange(0, q.len() as int) =~= p.subrange(0, q.len() as int));
    }
    if ends(a, p) && ends(p, q) {
        assert(a.subrange(a.len() - q.len(), a.len() as int) =~= p.subrange(
            p.len() - q.len(),
            p.len() as int,
        ));
    }
    if has(a, p) && has(p, q) {
        let i = choose|k: int|
            0 <= k <= a.len() - p.len() && #[trigger] a.subrange(k, k + p.len()) == p;
        let j = choose|k: int|
            0 <= k <= p.len() - q.len() && #[trigger] p.subrange(k, k + q.len()) == q;
        assert(a.subrange(i + j, i + j + q.len()) =~= a.subrange(i, i + p.len()).subrange(
            j,
            j + q.len(),
        ));
    }
}

/// Lower case carries the three over.
proof fn lemma_lower_keeps(a: Seq<u8>, p: Seq<u8>)
    ensures
        starts(a, p) ==> starts(lower(a), lower(p)),
        ends(a, p) ==> ends(lower(a), lower(p)),
        has(a, p) ==> has(lower(a), lower(p)),
{
    if starts(a, p) {
        assert(lower(a).subrange(0, p.len() as int) =~= lower(a.subrange(0, p.len() as int)));
    }
    if ends(a, p) {
        assert(lower(a).subrange(a.len() - p.len(), a.len() as int) =~= lower(
            a.subrange(a.len() - p.len(), a.len() as int),
        ));
    }
    if has(a, p) {
        let k = choose|k: int|
            0 <= k <= a.len() - p.len() && #[trigger] a.subrange(k, k + p.len()) == p;
        assert(lower(a).subrange(k, k + p.len()) =~= lower(a.subrange(k, k + p.len())));
    }
}

/// ASCII strings compared alike under the reading are alike in lower case, and the three
/// that hold as compared hold in lower case.
proof fn lemma_fold_ascii(r: Reading, a: Seq<u8>, p: Seq<u8>)
    requires
        good(r),
        ascii(a),
        ascii(p),
    ensures
        starts(norm(r, a), norm(r, p)) ==> starts(lower(a), lower(p)),
        ends(norm(r, a), norm(r, p)) ==> ends(lower(a), lower(p)),
        has(norm(r, a), norm(r, p)) ==> has(lower(a), lower(p)),
        norm(r, a) == norm(r, p) ==> lower(a) == lower(p),
{
    lemma_lower_keeps(a, p);
    if !r.ignore_case && a == p {
    }
}

/// An `equals` value the read matches passes what the read passes: nothing rules it out.
proof fn lemma_not_banned(tree: Seq<Value>, conds: Seq<Cond<'_>>, st: State, r: Reading, a: Value)
    requires
        good(r),
        all_on(tree, conds, st, r),
        matches_value(st.read, a, r),
    ensures
        !banned(tree, conds, a),
{
    reveal(banned);
    if covered(tree, conds, Op::NotEquals, Test::Same, a) {
        let m = choose|m: int|
            0 <= m < conds.len() && (#[trigger] conds[m]).op == Op::NotEquals && any(
                tree,
                conds[m].value as int,
                Test::Same,
                a,
            );
        let v = conds[m].value as int;
        let j = choose|j: int|
            0 <= j < vals_of(tree, v).len() && test_of(
                Test::Same,
                a,
                #[trigger] val_at(tree, vals_of(tree, v)[j]),
            );
        assert(op_holds(tree, conds[m].op, conds[m].value, st, r));
        assert(holds_item(Op::Equals, val_at(tree, vals_of(tree, v)[j]), st, r));
    }
    lemma_not_part(tree, conds, st, r, a, Op::NotStartsWith, Op::StartsWith, Test::Starts);
    lemma_not_part(tree, conds, st, r, a, Op::NotEndsWith, Op::EndsWith, Test::Ends);
    lemma_not_part(tree, conds, st, r, a, Op::NotContains, Op::Contains, Test::Has);
    if text_of(a) matches Some(s) && ascii(s) && exists|i: int|
        0 <= i < conds.len() && fails(tree, #[trigger] conds[i], a) {
        let s = text_of(a)->Some_0;
        let i = choose|i: int| 0 <= i < conds.len() && fails(tree, #[trigger] conds[i], a);
        let c = conds[i];
        let v = c.value as int;
        assert(op_holds(tree, c.op, c.value, st, r));
        let w = st.read->Text_0;
        assert(norm(r, w) == norm(r, s));
        assert forall|k: int|
            0 <= k < vals_of(tree, v).len() && passes(
                c.op,
                w,
                #[trigger] val_at(tree, vals_of(tree, v)[k]),
                r,
            ) implies test_of(
            if c.op == Op::StartsWith {
                Test::FoldStarts
            } else if c.op == Op::EndsWith {
                Test::FoldEnds
            } else {
                Test::FoldHas
            },
            a,
            val_at(tree, vals_of(tree, v)[k]),
        ) by {
            let item = val_at(tree, vals_of(tree, v)[k]);
            assert(test_of(Test::Ascii, a, item));
            lemma_fold_ascii(r, s, text_of(item)->Some_0);
        }
        match c.op {
            Op::StartsWith | Op::EndsWith | Op::Contains => {
                assert(holds_some(tree, c.op, v, st, r));
                let k = choose|k: int|
                    0 <= k < vals_of(tree, v).len() && holds_item(
                        c.op,
                        #[trigger] val_at(tree, vals_of(tree, v)[k]),
                        st,
                        r,
                    );
                assert(passes(c.op, w, val_at(tree, vals_of(tree, v)[k]), r));
            },
            Op::ContainsAll => {
                assert forall|k: int| 0 <= k < vals_of(tree, v).len() implies test_of(
                    Test::FoldHas,
                    a,
                    #[trigger] val_at(tree, vals_of(tree, v)[k]),
                ) by {
                    let item = val_at(tree, vals_of(tree, v)[k]);
                    assert(passes(Op::Contains, w, item, r));
                    assert(test_of(Test::Ascii, a, item));
                    lemma_fold_ascii(r, s, text_of(item)->Some_0);
                }
            },
            _ => {},
        }
    }
}

proof fn lemma_not_part(
    tree: Seq<Value>,
    conds: Seq<Cond<'_>>,
    st: State,
    r: Reading,
    a: Value,
    not: Op,
    op: Op,
    test: Test,
)
    requires
        good(r),
        all_on(tree, conds, st, r),
        matches_value(st.read, a, r),
        (not == Op::NotStartsWith && op == Op::StartsWith && test == Test::Starts) || (not
            == Op::NotEndsWith && op == Op::EndsWith && test == Test::Ends) || (not
            == Op::NotContains && op == Op::Contains && test == Test::Has),
    ensures
        !covered(tree, conds, not, test, a),
{
    if covered(tree, conds, not, test, a) {
        let m = choose|m: int|
            0 <= m < conds.len() && (#[trigger] conds[m]).op == not && any(
                tree,
                conds[m].value as int,
                test,
                a,
            );
        let v = conds[m].value as int;
        let j = choose|j: int|
            0 <= j < vals_of(tree, v).len() && test_of(
                test,
                a,
                #[trigger] val_at(tree, vals_of(tree, v)[j]),
            );
        let item = val_at(tree, vals_of(tree, v)[j]);
        assert(op_holds(tree, conds[m].op, conds[m].value, st, r));
        lemma_norm_keeps(r, text_of(a)->Some_0, text_of(item)->Some_0);
        assert(holds_item(op, item, st, r));
    }
}

proof fn lemma_excluded(tree: Seq<Value>, conds: Seq<Cond<'_>>, st: State, r: Reading)
    requires
        good(r),
        all_on(tree, conds, st, r),
        excluded(tree, conds),
    ensures
        false,
{
    let i = choose|i: int| 0 <= i < conds.len() && spent(tree, conds, #[trigger] conds[i]);
    let v = conds[i].value as int;
    assert(op_holds(tree, conds[i].op, conds[i].value, st, r));
    assert(holds_some(tree, Op::Equals, v, st, r));
    let j = choose|j: int|
        0 <= j < vals_of(tree, v).len() && holds_item(
            Op::Equals,
            #[trigger] val_at(tree, vals_of(tree, v)[j]),
            st,
            r,
        );
    let a = val_at(tree, vals_of(tree, v)[j]);
    lemma_not_banned(tree, conds, st, r, a);
    assert forall|m: int|
        0 <= m < conds.len() && (#[trigger] conds[m]).op == Op::Equals implies shares(
        tree,
        conds,
        conds[m].value as int,
        a,
    ) by {
        let w = conds[m].value as int;
        assert(op_holds(tree, conds[m].op, conds[m].value, st, r));
        assert(holds_some(tree, Op::Equals, w, st, r));
        let k = choose|k: int|
            0 <= k < vals_of(tree, w).len() && holds_item(
                Op::Equals,
                #[trigger] val_at(tree, vals_of(tree, w)[k]),
                st,
                r,
            );
        let b = val_at(tree, vals_of(tree, w)[k]);
        lemma_not_banned(tree, conds, st, r, b);
        if a is String && b is String {
            let (s, t) = (text_of(a)->Some_0, text_of(b)->Some_0);
            if ascii(s) && ascii(t) {
                lemma_fold_ascii(r, s, t);
            }
        }
        assert(partner(tree, conds, a, b));
    }
    assert(live(tree, conds, a));
}

proof fn lemma_unset(tree: Seq<Value>, conds: Seq<Cond<'_>>, st: State, r: Reading)
    requires
        good(r),
        possible(st),
        all_on(tree, conds, st, r),
        unset(tree, conds),
    ensures
        false,
{
    let o = choose|k: int| 0 <= k < conds.len() && is_off(tree, #[trigger] conds[k]);
    assert(op_holds(tree, conds[o].op, conds[o].value, st, r));
    assert(!st.set);
    let i = choose|k: int| 0 <= k < conds.len() && needs_value(tree, #[trigger] conds[k]);
    let c = conds[i];
    let v = c.value as int;
    assert(op_holds(tree, c.op, c.value, st, r));
    let empty = Seq::<u8>::empty();
    assert(ascii(empty));
    assert(lower(empty) =~= empty);
    assert(norm(r, empty) =~= empty);
    match c.op {
        Op::Equals | Op::StartsWith | Op::EndsWith | Op::Contains => {
            let k = choose|k: int|
                0 <= k < vals_of(tree, v).len() && holds_item(
                    c.op,
                    #[trigger] val_at(tree, vals_of(tree, v)[k]),
                    st,
                    r,
                );
            let item = val_at(tree, vals_of(tree, v)[k]);
            assert(test_of(Test::NonEmpty, Value::Null, item));
        },
        Op::ContainsAll => {
            let item = val_at(tree, vals_of(tree, v)[0]);
            assert(test_of(Test::NonEmpty, Value::Null, item));
            assert(passes(Op::Contains, empty, item, r));
        },
        Op::InRange => {
            let k = choose|k: int|
                0 <= k < vals_of(tree, v).len() && holds_item(
                    c.op,
                    #[trigger] val_at(tree, vals_of(tree, v)[k]),
                    st,
                    r,
                );
        },
        _ => {},
    }
}

/// A value of the `op` condition every one of whose values is covered is the one the read
/// passes.
proof fn lemma_parts(
    tree: Seq<Value>,
    conds: Seq<Cond<'_>>,
    st: State,
    r: Reading,
    op: Op,
    not: Op,
    test: Test,
)
    requires
        good(r),
        all_on(tree, conds, st, r),
        all_covered(tree, conds, op, not, test),
        (not == Op::NotStartsWith && op == Op::StartsWith && test == Test::Starts) || (not
            == Op::NotEndsWith && op == Op::EndsWith && test == Test::Ends) || (not
            == Op::NotContains && op == Op::Contains && test == Test::Has) || (op == Op::InRange
            && not == Op::NotInRange && test == Test::Inside),
    ensures
        false,
{
    let i = choose|i: int|
        0 <= i < conds.len() && covered_cond(tree, conds, #[trigger] conds[i], op, not, test);
    let v = conds[i].value as int;
    assert(op_holds(tree, conds[i].op, conds[i].value, st, r));
    let j = choose|j: int|
        0 <= j < vals_of(tree, v).len() && holds_item(
            op,
            #[trigger] val_at(tree, vals_of(tree, v)[j]),
            st,
            r,
        );
    let a = val_at(tree, vals_of(tree, v)[j]);
    assert(covered(tree, conds, not, test, a));
    let m = choose|m: int|
        0 <= m < conds.len() && (#[trigger] conds[m]).op == not && any(
            tree,
            conds[m].value as int,
            test,
            a,
        );
    let w = conds[m].value as int;
    let k = choose|k: int|
        0 <= k < vals_of(tree, w).len() && test_of(
            test,
            a,
            #[trigger] val_at(tree, vals_of(tree, w)[k]),
        );
    let b = val_at(tree, vals_of(tree, w)[k]);
    assert(op_holds(tree, conds[m].op, conds[m].value, st, r));
    if op != Op::InRange {
        let s = st.read->Text_0;
        let p = text_of(a)->Some_0;
        let q = text_of(b)->Some_0;
        lemma_norm_keeps(r, p, q);
        lemma_chain(norm(r, s), norm(r, p), norm(r, q));
    }
    assert(holds_item(op, b, st, r));
}

proof fn lemma_above(tree: Seq<Value>, conds: Seq<Cond<'_>>, st: State, r: Reading)
    requires
        all_on(tree, conds, st, r),
    ensures
        !some_pair(tree, conds, Op::Greater, Op::Less, Test::Above),
{
    if some_pair(tree, conds, Op::Greater, Op::Less, Test::Above) {
        let (i, m) = choose|i: int, m: int|
            0 <= i < conds.len() && 0 <= m < conds.len() && #[trigger] pair(
                tree,
                conds[i],
                conds[m],
                Op::Greater,
                Op::Less,
                Test::Above,
            );
        let (v, w) = (conds[i].value as int, conds[m].value as int);
        assert(op_holds(tree, conds[i].op, conds[i].value, st, r));
        assert(op_holds(tree, conds[m].op, conds[m].value, st, r));
        let first = val_at(tree, vals_of(tree, v)[0]);
        let second = val_at(tree, vals_of(tree, w)[0]);
        assert(every(tree, w, Test::Above, first));
        assert(test_of(Test::Above, first, second));
        assert(in_bound(Op::Greater, st.read->Num_0, first));
        assert(in_bound(Op::Less, st.read->Num_0, second));
    }
}

proof fn lemma_later(tree: Seq<Value>, conds: Seq<Cond<'_>>, st: State, r: Reading)
    requires
        all_on(tree, conds, st, r),
    ensures
        !some_pair(tree, conds, Op::After, Op::Before, Test::Later),
{
    if some_pair(tree, conds, Op::After, Op::Before, Test::Later) {
        let (i, m) = choose|i: int, m: int|
            0 <= i < conds.len() && 0 <= m < conds.len() && #[trigger] pair(
                tree,
                conds[i],
                conds[m],
                Op::After,
                Op::Before,
                Test::Later,
            );
        assert(op_holds(tree, conds[i].op, conds[i].value, st, r));
        assert(op_holds(tree, conds[m].op, conds[m].value, st, r));
        let (v, w) = (conds[i].value as int, conds[m].value as int);
        let first = val_at(tree, vals_of(tree, v)[0]);
        let second = val_at(tree, vals_of(tree, w)[0]);
        assert(every(tree, w, Test::Later, first));
        assert(test_of(Test::Later, first, second));
        assert(st.read is Time);
        assert(in_time(Op::After, st.read->Time_0, first, st, r));
        assert(in_time(Op::Before, st.read->Time_0, second, st, r));
    }
}

proof fn lemma_disjoint(tree: Seq<Value>, conds: Seq<Cond<'_>>, st: State, r: Reading)
    requires
        possible(st),
        all_on(tree, conds, st, r),
    ensures
        !some_pair(tree, conds, Op::InRange, Op::InRange, Test::Disjoint),
{
    if some_pair(tree, conds, Op::InRange, Op::InRange, Test::Disjoint) {
        let (i, m) = choose|i: int, m: int|
            0 <= i < conds.len() && 0 <= m < conds.len() && #[trigger] pair(
                tree,
                conds[i],
                conds[m],
                Op::InRange,
                Op::InRange,
                Test::Disjoint,
            );
        let (v, w) = (conds[i].value as int, conds[m].value as int);
        assert(op_holds(tree, conds[i].op, conds[i].value, st, r));
        assert(op_holds(tree, conds[m].op, conds[m].value, st, r));
        let j = choose|j: int|
            0 <= j < vals_of(tree, v).len() && holds_item(
                Op::InRange,
                #[trigger] val_at(tree, vals_of(tree, v)[j]),
                st,
                r,
            );
        let k = choose|k: int|
            0 <= k < vals_of(tree, w).len() && holds_item(
                Op::InRange,
                #[trigger] val_at(tree, vals_of(tree, w)[k]),
                st,
                r,
            );
        let a = val_at(tree, vals_of(tree, v)[j]);
        assert(every(tree, w, Test::Disjoint, a));
        assert(test_of(Test::Disjoint, a, val_at(tree, vals_of(tree, w)[k])));
    }
}

/// V10: a reported field has no value that passes all its conditions.
pub proof fn lemma_sound(tree: Seq<Value>, conds: Seq<Cond<'_>>)
    ensures
        never_cases(tree, conds) ==> unsatisfiable(tree, conds),
{
    if never_cases(tree, conds) {
        assert forall|st: State, r: Reading| good(r) && possible(st) implies !#[trigger] all_on(
            tree,
            conds,
            st,
            r,
        ) by {
            if all_on(tree, conds, st, r) {
                lemma_above(tree, conds, st, r);
                lemma_later(tree, conds, st, r);
                lemma_disjoint(tree, conds, st, r);
                if unset(tree, conds) {
                    lemma_unset(tree, conds, st, r);
                }
                if excluded(tree, conds) {
                    lemma_excluded(tree, conds, st, r);
                }
                if all_covered(tree, conds, Op::StartsWith, Op::NotStartsWith, Test::Starts) {
                    lemma_parts(
                        tree,
                        conds,
                        st,
                        r,
                        Op::StartsWith,
                        Op::NotStartsWith,
                        Test::Starts,
                    );
                }
                if all_covered(tree, conds, Op::EndsWith, Op::NotEndsWith, Test::Ends) {
                    lemma_parts(tree, conds, st, r, Op::EndsWith, Op::NotEndsWith, Test::Ends);
                }
                if all_covered(tree, conds, Op::Contains, Op::NotContains, Test::Has) {
                    lemma_parts(tree, conds, st, r, Op::Contains, Op::NotContains, Test::Has);
                }
                if all_covered(tree, conds, Op::InRange, Op::NotInRange, Test::Inside) {
                    lemma_parts(tree, conds, st, r, Op::InRange, Op::NotInRange, Test::Inside);
                }
            }
        }
    }
}

proof fn lemma_normal(m: u64, k: u64)
    ensures
        normal(m, k).1 >= k,
{
    lemma_normal_bound(m, k);
}

proof fn lemma_normal_bound(m: u64, k: u64)
    ensures
        normal(m, k).1 >= k,
    decreases 52 - k,
{
    if k < 52 && m < 0x10_0000_0000_0000u64 {
        lemma_normal_bound((2 * m) as u64, (k + 1) as u64);
    }
}

} // verus!
