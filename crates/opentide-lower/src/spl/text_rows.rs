//! How `fits` and `leads` unfold for the rows of `sort`'s patterns, where runs end and what the
//! classes take.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{blanks, hex_digit, hex_length, is_blank};
#[cfg(verus_keep_ghost)]
use super::patterned::{
    Pat, Sign, all_have, fits, has, is_one, item_fits, items_have, leads, middle, run_to,
};
#[cfg(verus_keep_ghost)]
use super::text_shapes::*;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::leading;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

verus! {

// ---- Rows
/// What takes one character fits one place further on.
pub(in crate::spl) proof fn lemma_one_fits(a: Pat, t: Text, i: nat, j: nat)
    requires
        is_one(a),
    ensures
        fits(a, t, i, j) <==> i < t.len() && j == i + 1 && has(a, t[i as int]),
{
}

/// What a row of an item and a rest [`fits`].
pub(in crate::spl) proof fn lemma_then(a: Pat, sign: Sign, b: Pat, t: Text, i: nat, j: nat)
    ensures
        fits(then(a, sign, b), t, i, j) == exists|m: nat| #[trigger]
            middle(m) && item_fits(a, sign, t, i, m) && fits(b, t, m, j),
{
    let p = then(a, sign, b);
    assert(p == Pat::Then(Box::new(a), sign, Box::new(b)));
    if fits(p, t, i, j) {
        let m = choose|m: nat| #[trigger]
            middle(m) && item_fits(a, sign, t, i, m) && fits(b, t, m, j);
        assert(middle(m) && item_fits(a, sign, t, i, m) && fits(b, t, m, j));
    }
    if exists|m: nat| #[trigger] middle(m) && item_fits(a, sign, t, i, m) && fits(b, t, m, j) {
        let m = choose|m: nat| #[trigger]
            middle(m) && item_fits(a, sign, t, i, m) && fits(b, t, m, j);
        assert(fits(p, t, i, j));
    }
}

pub(in crate::spl) proof fn lemma_once_fits(a: Pat, b: Pat, t: Text, i: nat, j: nat)
    ensures
        fits(then(a, Sign::Once, b), t, i, j) <==> exists|m: nat| #[trigger]
            fits(a, t, i, m) && fits(b, t, m, j),
{
    lemma_then(a, Sign::Once, b, t, i, j);
    assert forall|m: nat| #[trigger] middle(m) implies item_fits(a, Sign::Once, t, i, m) == fits(
        a,
        t,
        i,
        m,
    ) by {}
    if fits(then(a, Sign::Once, b), t, i, j) {
        let m = choose|m: nat| #[trigger]
            middle(m) && item_fits(a, Sign::Once, t, i, m) && fits(b, t, m, j);
        assert(middle(m));
        assert(fits(a, t, i, m) && fits(b, t, m, j));
    }
    if exists|m: nat| #[trigger] fits(a, t, i, m) && fits(b, t, m, j) {
        let m = choose|m: nat| #[trigger] fits(a, t, i, m) && fits(b, t, m, j);
        assert(middle(m) && item_fits(a, Sign::Once, t, i, m) && fits(b, t, m, j));
    }
}

pub(in crate::spl) proof fn lemma_one_then_fits(a: Pat, b: Pat, t: Text, i: nat, j: nat)
    requires
        is_one(a),
    ensures
        fits(then(a, Sign::Once, b), t, i, j) <==> i < t.len() && has(a, t[i as int]) && fits(
            b,
            t,
            i + 1,
            j,
        ),
{
    lemma_once_fits(a, b, t, i, j);
    assert forall|m: nat|
        fits(a, t, i, m) <==> i < t.len() && m == i + 1 && has(a, t[i as int]) by {
        lemma_one_fits(a, t, i, m);
    }
    assert(i < t.len() && has(a, t[i as int]) && fits(b, t, i + 1, j) ==> fits(a, t, i, i + 1));
}

pub(in crate::spl) proof fn lemma_maybe_fits(a: Pat, b: Pat, t: Text, i: nat, j: nat)
    ensures
        fits(then(a, Sign::Maybe, b), t, i, j) <==> fits(b, t, i, j) || exists|m: nat| #[trigger]
            fits(a, t, i, m) && fits(b, t, m, j),
{
    lemma_then(a, Sign::Maybe, b, t, i, j);
    assert forall|m: nat| #[trigger] middle(m) implies item_fits(a, Sign::Maybe, t, i, m) == (i == m
        || fits(a, t, i, m)) by {}
    if fits(then(a, Sign::Maybe, b), t, i, j) {
        let m = choose|m: nat| #[trigger]
            middle(m) && item_fits(a, Sign::Maybe, t, i, m) && fits(b, t, m, j);
        assert(middle(m));
        assert(i == m || fits(a, t, i, m));
    }
    if fits(b, t, i, j) {
        assert(middle(i) && item_fits(a, Sign::Maybe, t, i, i) && fits(b, t, i, j));
    }
    if exists|m: nat| #[trigger] fits(a, t, i, m) && fits(b, t, m, j) {
        let m = choose|m: nat| #[trigger] fits(a, t, i, m) && fits(b, t, m, j);
        assert(middle(m) && item_fits(a, Sign::Maybe, t, i, m) && fits(b, t, m, j));
    }
}

pub(in crate::spl) proof fn lemma_maybe_one_fits(a: Pat, b: Pat, t: Text, i: nat, j: nat)
    requires
        is_one(a),
    ensures
        fits(then(a, Sign::Maybe, b), t, i, j) <==> fits(b, t, i, j) || (i < t.len() && has(
            a,
            t[i as int],
        ) && fits(b, t, i + 1, j)),
{
    lemma_maybe_fits(a, b, t, i, j);
    assert forall|m: nat|
        fits(a, t, i, m) <==> i < t.len() && m == i + 1 && has(a, t[i as int]) by {
        lemma_one_fits(a, t, i, m);
    }
    assert(i < t.len() && has(a, t[i as int]) && fits(b, t, i + 1, j) ==> fits(a, t, i, i + 1));
}

pub(in crate::spl) proof fn lemma_once_leads(a: Pat, b: Pat, t: Text, i: nat)
    ensures
        leads(then(a, Sign::Once, b), t, i) <==> exists|m: nat| #[trigger]
            fits(a, t, i, m) && leads(b, t, m),
{
    if leads(then(a, Sign::Once, b), t, i) {
        let j = choose|j: nat| #[trigger] fits(then(a, Sign::Once, b), t, i, j);
        lemma_once_fits(a, b, t, i, j);
        let m = choose|m: nat| #[trigger] fits(a, t, i, m) && fits(b, t, m, j);
        assert(leads(b, t, m));
    }
    if exists|m: nat| #[trigger] fits(a, t, i, m) && leads(b, t, m) {
        let m = choose|m: nat| #[trigger] fits(a, t, i, m) && leads(b, t, m);
        let j = choose|j: nat| #[trigger] fits(b, t, m, j);
        lemma_once_fits(a, b, t, i, j);
    }
}

pub(in crate::spl) proof fn lemma_one_leads(a: Pat, b: Pat, t: Text, i: nat)
    requires
        is_one(a),
    ensures
        leads(then(a, Sign::Once, b), t, i) <==> i < t.len() && has(a, t[i as int]) && leads(
            b,
            t,
            i + 1,
        ),
{
    lemma_once_leads(a, b, t, i);
    assert forall|m: nat|
        fits(a, t, i, m) <==> i < t.len() && m == i + 1 && has(a, t[i as int]) by {
        lemma_one_fits(a, t, i, m);
    }
    assert(i < t.len() && has(a, t[i as int]) && leads(b, t, i + 1) ==> fits(a, t, i, i + 1));
}

pub(in crate::spl) proof fn lemma_maybe_one_leads(a: Pat, b: Pat, t: Text, i: nat)
    requires
        is_one(a),
    ensures
        leads(then(a, Sign::Maybe, b), t, i) <==> leads(b, t, i) || (i < t.len() && has(
            a,
            t[i as int],
        ) && leads(b, t, i + 1)),
{
    let p = then(a, Sign::Maybe, b);
    if leads(p, t, i) {
        let j = choose|j: nat| #[trigger] fits(p, t, i, j);
        lemma_maybe_one_fits(a, b, t, i, j);
    }
    if leads(b, t, i) {
        let j = choose|j: nat| #[trigger] fits(b, t, i, j);
        lemma_maybe_one_fits(a, b, t, i, j);
    }
    if i < t.len() && has(a, t[i as int]) && leads(b, t, i + 1) {
        let j = choose|j: nat| #[trigger] fits(b, t, i + 1, j);
        lemma_maybe_one_fits(a, b, t, i, j);
    }
}

pub(in crate::spl) proof fn lemma_either_leads(a: Pat, b: Pat, t: Text, i: nat)
    ensures
        leads(either(a, b), t, i) <==> leads(a, t, i) || leads(b, t, i),
{
    if leads(either(a, b), t, i) {
        let j = choose|j: nat| #[trigger] fits(either(a, b), t, i, j);
        assert(fits(a, t, i, j) || fits(b, t, i, j));
    }
    if leads(a, t, i) {
        let j = choose|j: nat| #[trigger] fits(a, t, i, j);
        assert(fits(either(a, b), t, i, j));
    }
    if leads(b, t, i) {
        let j = choose|j: nat| #[trigger] fits(b, t, i, j);
        assert(fits(either(a, b), t, i, j));
    }
}

pub(in crate::spl) proof fn lemma_just_fits(a: Pat, t: Text, i: nat, j: nat)
    ensures
        fits(just(a), t, i, j) <==> fits(a, t, i, j),
{
    lemma_once_fits(a, Pat::Nothing, t, i, j);
    assert(fits(Pat::Nothing, t, j, j));
    assert forall|m: nat| #[trigger] fits(Pat::Nothing, t, m, j) implies m == j by {}
}

pub(in crate::spl) proof fn lemma_grouped_fits(a: Pat, t: Text, i: nat, j: nat)
    ensures
        fits(group(a), t, i, j) == fits(a, t, i, j),
        fits(held(a), t, i, j) == fits(a, t, i, j),
{
    reveal_with_fuel(fits, 2);
}

/// A row of one item, and a group of either kind, lead where what stands in them does.
pub(in crate::spl) proof fn lemma_wrapped(a: Pat, t: Text, i: nat)
    ensures
        leads(just(a), t, i) <==> leads(a, t, i),
        leads(group(a), t, i) <==> leads(a, t, i),
        leads(held(a), t, i) <==> leads(a, t, i),
{
    if leads(a, t, i) {
        let j = choose|j: nat| #[trigger] fits(a, t, i, j);
        lemma_just_fits(a, t, i, j);
        lemma_grouped_fits(a, t, i, j);
    }
    if leads(just(a), t, i) {
        let j = choose|j: nat| #[trigger] fits(just(a), t, i, j);
        lemma_just_fits(a, t, i, j);
    }
    if leads(group(a), t, i) {
        let j = choose|j: nat| #[trigger] fits(group(a), t, i, j);
        lemma_grouped_fits(a, t, i, j);
    }
    if leads(held(a), t, i) {
        let j = choose|j: nat| #[trigger] fits(held(a), t, i, j);
        lemma_grouped_fits(a, t, i, j);
    }
}

pub(in crate::spl) proof fn lemma_one_item_leads(a: Pat, t: Text, i: nat)
    requires
        is_one(a),
    ensures
        leads(a, t, i) <==> i < t.len() && has(a, t[i as int]),
        leads(just(a), t, i) <==> i < t.len() && has(a, t[i as int]),
{
    lemma_wrapped(a, t, i);
    if leads(a, t, i) {
        let j = choose|j: nat| #[trigger] fits(a, t, i, j);
        lemma_one_fits(a, t, i, j);
    }
    if i < t.len() && has(a, t[i as int]) {
        lemma_one_fits(a, t, i, i + 1);
    }
}

pub(in crate::spl) proof fn lemma_end_leads(t: Text, i: nat)
    ensures
        leads(just(Pat::End), t, i) <==> i == t.len(),
{
    lemma_wrapped(Pat::End, t, i);
    if i == t.len() {
        assert(fits(Pat::End, t, i, i));
    }
}

pub(in crate::spl) proof fn lemma_nothing_leads(t: Text, i: nat)
    ensures
        leads(Pat::Nothing, t, i),
{
    assert(fits(Pat::Nothing, t, i, i));
}

pub(in crate::spl) proof fn lemma_start_leads(b: Pat, t: Text)
    ensures
        leads(then(Pat::Start, Sign::Once, b), t, 0) <==> leads(b, t, 0),
{
    lemma_once_leads(Pat::Start, b, t, 0);
    assert(fits(Pat::Start, t, 0, 0));
}

// ---- Runs
pub(in crate::spl) proof fn lemma_run(a: Pat, t: Text, i: nat)
    requires
        i <= t.len(),
    ensures
        i <= run_to(a, t, i) <= t.len(),
        all_have(a, t, i, run_to(a, t, i)),
        run_to(a, t, i) < t.len() ==> has(a, t[run_to(a, t, i) as int]) == false,
    decreases t.len() - i,
{
    if i < t.len() && has(a, t[i as int]) {
        lemma_run(a, t, i + 1);
    }
}

pub(in crate::spl) proof fn lemma_run_most(a: Pat, t: Text, i: nat, m: nat)
    requires
        all_have(a, t, i, m),
    ensures
        m <= run_to(a, t, i),
{
    lemma_run(a, t, i);
    let e = run_to(a, t, i);
    if m > e {
        assert(has(a, t[e as int]));
    }
}

pub(in crate::spl) proof fn lemma_all_have(a: Pat, t: Text, i: nat, m: nat)
    requires
        i <= t.len(),
    ensures
        all_have(a, t, i, m) <==> i <= m <= run_to(a, t, i),
{
    lemma_run(a, t, i);
    if all_have(a, t, i, m) {
        lemma_run_most(a, t, i, m);
    }
}

/// `a*` or `a+` before a row: the run ends at some place up to its end.
pub(in crate::spl) proof fn lemma_many_fits(a: Pat, sign: Sign, b: Pat, t: Text, i: nat, j: nat)
    requires
        i <= t.len(),
        sign is Many || sign is Some,
    ensures
        fits(then(a, sign, b), t, i, j) <==> exists|m: nat| #[trigger]
            fits(b, t, m, j) && i <= m <= run_to(a, t, i) && (sign is Some ==> i < m),
{
    let p = then(a, sign, b);
    lemma_then(a, sign, b, t, i, j);
    assert forall|m: nat| #[trigger] middle(m) implies item_fits(a, sign, t, i, m) == (all_have(
        a,
        t,
        i,
        m,
    ) && (sign is Some ==> i < m)) by {}
    if fits(p, t, i, j) {
        let m = choose|m: nat| #[trigger]
            middle(m) && item_fits(a, sign, t, i, m) && fits(b, t, m, j);
        assert(middle(m));
        lemma_all_have(a, t, i, m);
        assert(fits(b, t, m, j));
    }
    if exists|m: nat| #[trigger]
        fits(b, t, m, j) && i <= m <= run_to(a, t, i) && (sign is Some ==> i < m) {
        let m = choose|m: nat| #[trigger]
            fits(b, t, m, j) && i <= m <= run_to(a, t, i) && (sign is Some ==> i < m);
        lemma_all_have(a, t, i, m);
        assert(middle(m) && item_fits(a, sign, t, i, m) && fits(b, t, m, j));
    }
}

/// Where what follows cannot start with a character of the run, the run is taken whole.
pub(in crate::spl) proof fn lemma_whole_run(a: Pat, sign: Sign, b: Pat, t: Text, i: nat)
    requires
        i <= t.len(),
        sign is Many || sign is Some,
        forall|m: nat| m < t.len() && has(a, t[m as int]) ==> !#[trigger] leads(b, t, m),
    ensures
        leads(then(a, sign, b), t, i) <==> leads(b, t, run_to(a, t, i)) && (sign is Some ==> i
            < run_to(a, t, i)),
{
    let p = then(a, sign, b);
    let e = run_to(a, t, i);
    lemma_run(a, t, i);
    if leads(p, t, i) {
        let j = choose|j: nat| #[trigger] fits(p, t, i, j);
        lemma_many_fits(a, sign, b, t, i, j);
        let m = choose|m: nat| #[trigger]
            fits(b, t, m, j) && i <= m <= run_to(a, t, i) && (sign is Some ==> i < m);
        assert(leads(b, t, m));
        if m < e {
            assert(has(a, t[m as int]));
        }
    }
    if leads(b, t, e) && (sign is Some ==> i < e) {
        let j = choose|j: nat| #[trigger] fits(b, t, e, j);
        lemma_many_fits(a, sign, b, t, i, j);
    }
}

/// `a+` at the end of a row.
pub(in crate::spl) proof fn lemma_some_end_leads(a: Pat, t: Text, i: nat)
    requires
        is_one(a),
        i <= t.len(),
    ensures
        leads(then(a, Sign::Some, Pat::Nothing), t, i) <==> i < t.len() && has(a, t[i as int]),
{
    let p = then(a, Sign::Some, Pat::Nothing);
    if leads(p, t, i) {
        let j = choose|j: nat| #[trigger] fits(p, t, i, j);
        lemma_many_fits(a, Sign::Some, Pat::Nothing, t, i, j);
        lemma_run(a, t, i);
    }
    if i < t.len() && has(a, t[i as int]) {
        lemma_run(a, t, i + 1);
        lemma_many_fits(a, Sign::Some, Pat::Nothing, t, i, i + 1);
        assert(fits(Pat::Nothing, t, i + 1, i + 1));
    }
}

// ---- The classes
pub(in crate::spl) proof fn lemma_blank_has(c: char)
    ensures
        has(blank(), c) == is_blank(c),
{
    reveal_with_fuel(items_have, 3);
}

pub(in crate::spl) proof fn lemma_hex_has(c: char)
    ensures
        has(hex_digits(), c) == (hex_digit(c) is Some),
        has(hex_counts(), c) == (hex_digit(c) is Some && c != '0'),
{
    reveal_with_fuel(items_have, 4);
}

pub(in crate::spl) proof fn lemma_few_has(c: char)
    ensures
        has(plus_minus(), c) == (c == '+' || c == '-'),
        has(ex(), c) == (c == 'x' || c == 'X'),
        has(one_to_nine(), c) == ('1' <= c <= '9'),
        has(first_mark(), c) == (is_blank(c) || c == '+' || c == '.'),
{
    reveal_with_fuel(items_have, 5);
}

pub(in crate::spl) proof fn lemma_digit_run(t: Text, i: nat)
    requires
        i <= t.len(),
    ensures
        run_to(Pat::Digit, t, i) == i + leading(t.skip(i as int)),
    decreases t.len() - i,
{
    if i < t.len() {
        assert(t.skip(i as int).skip(1) =~= t.skip((i + 1) as int));
        lemma_digit_run(t, i + 1);
    }
}

pub(in crate::spl) proof fn lemma_zero_run(t: Text, i: nat)
    requires
        i <= t.len(),
    ensures
        run_to(Pat::One('0'), t, i) == i + zeros(t.skip(i as int)),
    decreases t.len() - i,
{
    if i < t.len() {
        assert(t.skip(i as int).skip(1) =~= t.skip((i + 1) as int));
        lemma_zero_run(t, i + 1);
    }
}

pub(in crate::spl) proof fn lemma_blank_run(t: Text, i: nat)
    requires
        i <= t.len(),
    ensures
        run_to(blank(), t, i) == i + blanks(t.skip(i as int)),
    decreases t.len() - i,
{
    if i < t.len() {
        lemma_blank_has(t[i as int]);
        assert(t.skip(i as int).skip(1) =~= t.skip((i + 1) as int));
        lemma_blank_run(t, i + 1);
    }
}

pub(in crate::spl) proof fn lemma_hex_run(t: Text, i: nat)
    requires
        i <= t.len(),
    ensures
        run_to(hex_digits(), t, i) == i + hex_length(t.skip(i as int)),
    decreases t.len() - i,
{
    if i < t.len() {
        lemma_hex_has(t[i as int]);
        assert(t.skip(i as int).skip(1) =~= t.skip((i + 1) as int));
        lemma_hex_run(t, i + 1);
    }
}

/// The blanks at the start of a pattern are all taken where what follows cannot start with one.
pub(in crate::spl) proof fn lemma_behind_blanks(more: Pat, t: Text)
    requires
        forall|m: nat| m < t.len() && is_blank(t[m as int]) ==> !#[trigger] leads(more, t, m),
    ensures
        leads(behind_blanks(more), t, 0) <==> leads(more, t, blanks(t)),
        blanks(t) <= t.len(),
{
    lemma_start_leads(then(blank(), Sign::Many, more), t);
    assert forall|m: nat| m < t.len() && has(blank(), t[m as int]) implies !#[trigger] leads(
        more,
        t,
        m,
    ) by {
        lemma_blank_has(t[m as int]);
    }
    lemma_whole_run(blank(), Sign::Many, more, t, 0);
    lemma_blank_run(t, 0);
    lemma_run(blank(), t, 0);
    assert(t.skip(0) =~= t);
}

} // verus!
