//! Each pattern of `sort`'s keys finds what the predicate beside it in
//! [`text_shapes`](super::text_shapes) says, and the groups of three of them hold the number that a
//! text starts with, a hexadecimal one's sign and digits, and the four numbers of an address.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    blanks, hex_digit, hex_length, is_blank, is_hex, octets, whole,
};
#[cfg(verus_keep_ghost)]
use super::mixed::{ADDRESS, ALONE, DIGITS, HEX, NEGATIVE, PADDED, PLAIN, SIGNED};
#[cfg(verus_keep_ghost)]
use super::patterned::{
    Item, Pat, Sign, ascii_digit, fits, from_start, groups, has, is_read, items_have, leads,
    run_to, walk, written,
};
#[cfg(verus_keep_ghost)]
use super::stages::NUMBER;
#[cfg(verus_keep_ghost)]
use super::text_parts::{
    bare, ends_zero, hex_whole, lemma_bare_fits, lemma_decimal_leads, lemma_decimal_length,
    lemma_grouped_maybe, lemma_hex_body, lemma_hex_fits, lemma_leading_none, lemma_no_more_leads,
    lemma_nonzero_hex_leads, lemma_nonzero_leads, lemma_point_end_leads, lemma_prefix_leads,
    lemma_run_from, lemma_zero_hex_leads, lemma_zeros_most, mantissa_pat, power_pat,
    starts_decimal,
};
#[cfg(verus_keep_ghost)]
use super::text_rows::{
    lemma_behind_blanks, lemma_digit_run, lemma_either_leads, lemma_end_leads, lemma_few_has,
    lemma_grouped_fits, lemma_just_fits, lemma_many_fits, lemma_maybe_fits, lemma_maybe_one_fits,
    lemma_maybe_one_leads, lemma_once_leads, lemma_one_fits, lemma_one_item_leads, lemma_one_leads,
    lemma_one_then_fits, lemma_run, lemma_start_leads, lemma_whole_run, lemma_wrapped,
    lemma_zero_run,
};
#[cfg(verus_keep_ghost)]
use super::text_shapes::*;
#[cfg(verus_keep_ghost)]
use super::text_walks::{
    dotted, four_pat, lemma_behind_blanks_walks, lemma_dotted_leads, lemma_dotted_parts,
    lemma_dotted_walks, lemma_four_walks, lemma_held_walks, lemma_hex_sign_walks,
    lemma_hex_tail_walks, lemma_last_leads, lemma_mantissa_walks, lemma_once_walks, lemma_part,
    lemma_power_walks, lemma_start_walks,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{State, fresh};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{is_number, leading, split, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

verus! {

// ---- The texts of the patterns
pub(in crate::spl) proof fn lemma_number_written()
    ensures
        written(number_pat()) == NUMBER@,
        is_read(number_pat(), 2),
        from_start(number_pat()),
{
    reveal_strlit(r"^[\t-\r ]*([+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)");
    assert(written(number_pat()) =~= seq![
        '^',
        '[',
        '\\',
        't',
        '-',
        '\\',
        'r',
        ' ',
        ']',
        '*',
        '(',
        '[',
        '+',
        '-',
        ']',
        '?',
        '(',
        '?',
        ':',
        '\\',
        'd',
        '+',
        '\\',
        '.',
        '?',
        '\\',
        'd',
        '*',
        '|',
        '\\',
        '.',
        '\\',
        'd',
        '+',
        ')',
        '(',
        '?',
        ':',
        '[',
        'e',
        'E',
        ']',
        '[',
        '+',
        '-',
        ']',
        '?',
        '\\',
        'd',
        '+',
        ')',
        '?',
        ')',
    ]) by (compute);
    assert(written(number_pat()) =~= NUMBER@);
    assert(is_read(number_pat(), 2)) by (compute);
    assert(from_start(number_pat())) by (compute);
}

pub(in crate::spl) proof fn lemma_alone_written()
    ensures
        written(alone_pat()) == ALONE@,
        is_read(alone_pat(), 2),
        from_start(alone_pat()),
{
    reveal_strlit(r"^[\t-\r ]*[+-]?(?:0[xX][0-9a-fA-F]+|(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)\z");
    assert(written(alone_pat()) =~= seq![
        '^',
        '[',
        '\\',
        't',
        '-',
        '\\',
        'r',
        ' ',
        ']',
        '*',
        '[',
        '+',
        '-',
        ']',
        '?',
        '(',
        '?',
        ':',
        '0',
        '[',
        'x',
        'X',
        ']',
        '[',
        '0',
        '-',
        '9',
        'a',
        '-',
        'f',
        'A',
        '-',
        'F',
        ']',
        '+',
        '|',
        '(',
        '?',
        ':',
        '\\',
        'd',
        '+',
        '\\',
        '.',
        '?',
        '\\',
        'd',
        '*',
        '|',
        '\\',
        '.',
        '\\',
        'd',
        '+',
        ')',
        '(',
        '?',
        ':',
        '[',
        'e',
        'E',
        ']',
        '[',
        '+',
        '-',
        ']',
        '?',
        '\\',
        'd',
        '+',
        ')',
        '?',
        ')',
        '\\',
        'z',
    ]) by (compute);
    assert(written(alone_pat()) =~= ALONE@);
    assert(is_read(alone_pat(), 2)) by (compute);
    assert(from_start(alone_pat())) by (compute);
}

pub(in crate::spl) proof fn lemma_hex_written()
    ensures
        written(hex_pat()) == HEX@,
        is_read(hex_pat(), 2),
        from_start(hex_pat()),
{
    reveal_strlit(r"^[\t-\r ]*([+-]?)0[xX]([0-9a-fA-F]+)");
    assert(written(hex_pat()) =~= seq![
        '^',
        '[',
        '\\',
        't',
        '-',
        '\\',
        'r',
        ' ',
        ']',
        '*',
        '(',
        '[',
        '+',
        '-',
        ']',
        '?',
        ')',
        '0',
        '[',
        'x',
        'X',
        ']',
        '(',
        '[',
        '0',
        '-',
        '9',
        'a',
        '-',
        'f',
        'A',
        '-',
        'F',
        ']',
        '+',
        ')',
    ]) by (compute);
    assert(written(hex_pat()) =~= HEX@);
    assert(is_read(hex_pat(), 2)) by (compute);
    assert(from_start(hex_pat())) by (compute);
}

pub(in crate::spl) proof fn lemma_address_written()
    ensures
        written(address_pat()) == ADDRESS@,
        is_read(address_pat(), 2),
        from_start(address_pat()),
{
    reveal_strlit(r"^(\d+)\.(\d+)\.(\d+)\.(\d+)\z");
    assert(written(address_pat()) =~= seq![
        '^',
        '(',
        '\\',
        'd',
        '+',
        ')',
        '\\',
        '.',
        '(',
        '\\',
        'd',
        '+',
        ')',
        '\\',
        '.',
        '(',
        '\\',
        'd',
        '+',
        ')',
        '\\',
        '.',
        '(',
        '\\',
        'd',
        '+',
        ')',
        '\\',
        'z',
    ]) by (compute);
    assert(written(address_pat()) =~= ADDRESS@);
    assert(is_read(address_pat(), 2)) by (compute);
    assert(from_start(address_pat())) by (compute);
}

pub(in crate::spl) proof fn lemma_plain_written()
    ensures
        written(plain_pat()) == PLAIN@,
        is_read(plain_pat(), 2),
        from_start(plain_pat()),
{
    reveal_strlit(r"^(?:0|-?[1-9]\d*)?\z");
    assert(written(plain_pat()) =~= seq![
        '^',
        '(',
        '?',
        ':',
        '0',
        '|',
        '-',
        '?',
        '[',
        '1',
        '-',
        '9',
        ']',
        '\\',
        'd',
        '*',
        ')',
        '?',
        '\\',
        'z',
    ]) by (compute);
    assert(written(plain_pat()) =~= PLAIN@);
    assert(is_read(plain_pat(), 2)) by (compute);
    assert(from_start(plain_pat())) by (compute);
}

pub(in crate::spl) proof fn lemma_negative_written()
    ensures
        written(negative_pat()) == NEGATIVE@,
        is_read(negative_pat(), 2),
        from_start(negative_pat()),
{
    reveal_strlit(r"^[\t-\r ]*-(?:0*(?:\.0*)?[1-9]|0[xX]0*[1-9a-fA-F])");
    assert(written(negative_pat()) =~= seq![
        '^',
        '[',
        '\\',
        't',
        '-',
        '\\',
        'r',
        ' ',
        ']',
        '*',
        '-',
        '(',
        '?',
        ':',
        '0',
        '*',
        '(',
        '?',
        ':',
        '\\',
        '.',
        '0',
        '*',
        ')',
        '?',
        '[',
        '1',
        '-',
        '9',
        ']',
        '|',
        '0',
        '[',
        'x',
        'X',
        ']',
        '0',
        '*',
        '[',
        '1',
        '-',
        '9',
        'a',
        '-',
        'f',
        'A',
        '-',
        'F',
        ']',
        ')',
    ]) by (compute);
    assert(written(negative_pat()) =~= NEGATIVE@);
    assert(is_read(negative_pat(), 2)) by (compute);
    assert(from_start(negative_pat())) by (compute);
}

pub(in crate::spl) proof fn lemma_signed_written()
    ensures
        written(signed_pat()) == SIGNED@,
        is_read(signed_pat(), 2),
        from_start(signed_pat()),
{
    reveal_strlit(
        r"^(?:[\t-\r +.]|-(?:\.|0+(?:\z|[^0-9xX.]|\.0*(?:\z|[^0-9]))|00+[xX]|0[xX]0*(?:\z|[^0-9a-fA-F])))",
    );
    assert(written(signed_pat()) =~= seq![
        '^',
        '(',
        '?',
        ':',
        '[',
        '\\',
        't',
        '-',
        '\\',
        'r',
        ' ',
        '+',
        '.',
        ']',
        '|',
        '-',
        '(',
        '?',
        ':',
        '\\',
        '.',
        '|',
        '0',
        '+',
        '(',
        '?',
        ':',
        '\\',
        'z',
        '|',
        '[',
        '^',
        '0',
        '-',
        '9',
        'x',
        'X',
        '.',
        ']',
        '|',
        '\\',
        '.',
        '0',
        '*',
        '(',
        '?',
        ':',
        '\\',
        'z',
        '|',
        '[',
        '^',
        '0',
        '-',
        '9',
        ']',
        ')',
        ')',
        '|',
        '0',
        '0',
        '+',
        '[',
        'x',
        'X',
        ']',
        '|',
        '0',
        '[',
        'x',
        'X',
        ']',
        '0',
        '*',
        '(',
        '?',
        ':',
        '\\',
        'z',
        '|',
        '[',
        '^',
        '0',
        '-',
        '9',
        'a',
        '-',
        'f',
        'A',
        '-',
        'F',
        ']',
        ')',
        ')',
        ')',
    ]) by (compute);
    assert(written(signed_pat()) =~= SIGNED@);
    assert(is_read(signed_pat(), 2)) by (compute);
    assert(from_start(signed_pat())) by (compute);
}

pub(in crate::spl) proof fn lemma_digits_written()
    ensures
        written(digits_pat()) == DIGITS@,
        is_read(digits_pat(), 2),
        from_start(digits_pat()),
{
    reveal_strlit(r"^\d+\z");
    assert(written(digits_pat()) =~= seq!['^', '\\', 'd', '+', '\\', 'z']) by (compute);
    assert(written(digits_pat()) =~= DIGITS@);
    assert(is_read(digits_pat(), 2)) by (compute);
    assert(from_start(digits_pat())) by (compute);
}

pub(in crate::spl) proof fn lemma_padded_written()
    ensures
        written(padded_pat()) == PADDED@,
        is_read(padded_pat(), 2),
        from_start(padded_pat()),
{
    reveal_strlit(r"^0\d");
    assert(written(padded_pat()) =~= seq!['^', '0', '\\', 'd']) by (compute);
    assert(written(padded_pat()) =~= PADDED@);
    assert(is_read(padded_pat(), 2)) by (compute);
    assert(from_start(padded_pat())) by (compute);
}

// ---- What they find
pub(in crate::spl) proof fn lemma_number_leads(t: Text)
    ensures
        leads(number_pat(), t, 0) <==> decimal_start(t) is Some,
{
    let dec = decimal_pat(Pat::Nothing);
    let signed = then(plus_minus(), Sign::Maybe, dec);
    let more = just(held(signed));
    assert forall|m: nat| m <= t.len() implies #[trigger] leads(more, t, m) == (starts_decimal(t, m)
        || (m < t.len() && (t[m as int] == '+' || t[m as int] == '-') && starts_decimal(
        t,
        m + 1,
    ))) by {
        lemma_wrapped(held(signed), t, m);
        lemma_wrapped(signed, t, m);
        lemma_maybe_one_leads(plus_minus(), dec, t, m);
        lemma_decimal_leads(t, m);
        if m < t.len() {
            lemma_few_has(t[m as int]);
            lemma_decimal_leads(t, m + 1);
        }
    }
    assert forall|m: nat| m < t.len() && is_blank(t[m as int]) implies !#[trigger] leads(
        more,
        t,
        m,
    ) by {}
    lemma_behind_blanks(more, t);
    let b = blanks(t);
    let r = rest(t);
    let u = unsigned(r);
    if b < t.len() && (t[b as int] == '+' || t[b as int] == '-') {
        assert(r[0] == t[b as int]);
        assert(u =~= t.skip((b + 1) as int));
        lemma_decimal_length(t, b + 1);
    } else {
        if b < t.len() {
            assert(r[0] == t[b as int]);
        }
        assert(u =~= t.skip(b as int));
        lemma_decimal_length(t, b);
    }
}

pub(in crate::spl) proof fn lemma_alone_leads(t: Text)
    ensures
        leads(alone_pat(), t, 0) <==> alone(t),
{
    let n = t.len();
    let hex = then(
        Pat::One('0'),
        Sign::Once,
        then(ex(), Sign::Once, then(hex_digits(), Sign::Some, Pat::Nothing)),
    );
    let dec = decimal_pat(Pat::Nothing);
    let both = group(either(hex, dec));
    let end = just(Pat::End);
    let last = then(both, Sign::Once, end);
    let more = then(plus_minus(), Sign::Maybe, last);
    assert forall|m: nat| m <= n implies #[trigger] leads(last, t, m) == (hex_whole(
        t.skip(m as int),
    ) || bare(t.skip(m as int))) by {
        lemma_once_leads(both, end, t, m);
        lemma_grouped_fits(either(hex, dec), t, m, n);
        assert(fits(either(hex, dec), t, m, n) == (fits(hex, t, m, n) || fits(dec, t, m, n)));
        lemma_end_leads(t, n);
        assert(leads(last, t, m) <==> fits(both, t, m, n)) by {
            if leads(last, t, m) {
                let k = choose|k: nat| #[trigger] fits(both, t, m, k) && leads(end, t, k);
                lemma_end_leads(t, k);
            }
        }
        lemma_bare_fits(t, m);
        lemma_hex_fits(t, m);
    }
    assert forall|m: nat| m < n && is_blank(t[m as int]) implies !#[trigger] leads(more, t, m) by {
        lemma_maybe_one_leads(plus_minus(), last, t, m);
        lemma_few_has(t[m as int]);
        assert(t.skip(m as int)[0] == t[m as int]);
        lemma_leading_none(t.skip(m as int));
    }
    lemma_behind_blanks(more, t);
    let b = blanks(t);
    let r = rest(t);
    let u = unsigned(r);
    lemma_maybe_one_leads(plus_minus(), last, t, b);
    assert(is_number(r) == bare(u));
    assert(alone(t) == (bare(u) || hex_whole(u)));
    if b < n {
        lemma_few_has(t[b as int]);
        assert(r[0] == t[b as int]);
        assert(r.skip(1) =~= t.skip((b + 1) as int));
        if t[b as int] == '+' || t[b as int] == '-' {
            lemma_leading_none(r);
        }
    }
}

pub(in crate::spl) proof fn lemma_hex_leads(t: Text)
    ensures
        leads(hex_pat(), t, 0) <==> is_hex(unsigned(rest(t))),
{
    let tail = then(
        Pat::One('0'),
        Sign::Once,
        then(ex(), Sign::Once, just(held(then(hex_digits(), Sign::Some, Pat::Nothing)))),
    );
    let more = then(held(then(plus_minus(), Sign::Maybe, Pat::Nothing)), Sign::Once, tail);
    assert forall|m: nat| m < t.len() && is_blank(t[m as int]) implies !#[trigger] leads(
        more,
        t,
        m,
    ) by {
        lemma_grouped_maybe(plus_minus(), tail, t, m);
        lemma_few_has(t[m as int]);
        lemma_hex_body(t, m);
    }
    lemma_behind_blanks(more, t);
    let b = blanks(t);
    let r = rest(t);
    lemma_grouped_maybe(plus_minus(), tail, t, b);
    lemma_hex_body(t, b);
    if b < t.len() {
        lemma_few_has(t[b as int]);
        lemma_hex_body(t, b + 1);
        assert(r.skip(1) =~= t.skip((b + 1) as int));
        assert(r[0] == t[b as int]);
    }
}

pub(in crate::spl) proof fn lemma_address_leads(t: Text)
    ensures
        leads(address_pat(), t, 0) <==> octets(t) is Some,
{
    let point = Pat::Escaped('.');
    let last = then(four_pat(), Sign::Once, just(Pat::End));
    let third = then(four_pat(), Sign::Once, then(point, Sign::Once, last));
    let second = then(four_pat(), Sign::Once, then(point, Sign::Once, third));
    let first = then(four_pat(), Sign::Once, then(point, Sign::Once, second));
    assert(address_pat() == then(Pat::Start, Sign::Once, first));
    lemma_start_leads(first, t);
    assert(leads(first, t, 0) <==> dotted(t, 0, 4)) by {
        reveal_with_fuel(dotted, 4);
        lemma_dotted_leads(second, t, 0);
        let d1 = run_to(Pat::Digit, t, 0);
        lemma_run(Pat::Digit, t, 0);
        if d1 < t.len() {
            lemma_dotted_leads(third, t, d1 + 1);
            let d2 = run_to(Pat::Digit, t, d1 + 1);
            lemma_run(Pat::Digit, t, d1 + 1);
            if d2 < t.len() {
                lemma_dotted_leads(last, t, d2 + 1);
                let d3 = run_to(Pat::Digit, t, d2 + 1);
                lemma_run(Pat::Digit, t, d2 + 1);
                if d3 < t.len() {
                    lemma_last_leads(t, d3 + 1);
                }
            }
        }
    }
    lemma_dotted_parts(t, 0, 4);
    assert(t.skip(0) =~= t);
}

pub(in crate::spl) proof fn lemma_plain_leads(t: Text)
    ensures
        leads(plain_pat(), t, 0) <==> plain(t),
{
    let digits = then(Pat::Digit, Sign::Many, Pat::Nothing);
    let head = then(one_to_nine(), Sign::Once, digits);
    let counted = then(Pat::One('-'), Sign::Maybe, head);
    let zero = just(Pat::One('0'));
    let both = group(either(zero, counted));
    let end = just(Pat::End);
    let n = t.len();
    lemma_start_leads(then(both, Sign::Maybe, end), t);
    assert(fits(Pat::Nothing, t, n, n));
    assert forall|s: nat| #[trigger]
        fits(head, t, s, n) <==> s < t.len() && '1' <= t[s as int] <= '9' && run_to(
            Pat::Digit,
            t,
            s + 1,
        ) == n by {
        lemma_one_then_fits(one_to_nine(), digits, t, s, n);
        if s < t.len() {
            lemma_few_has(t[s as int]);
            lemma_many_fits(Pat::Digit, Sign::Many, Pat::Nothing, t, s + 1, n);
            lemma_run(Pat::Digit, t, s + 1);
        }
    }
    lemma_grouped_fits(either(zero, counted), t, 0, n);
    assert(fits(either(zero, counted), t, 0, n) == (fits(zero, t, 0, n) || fits(counted, t, 0, n)));
    lemma_just_fits(Pat::One('0'), t, 0, n);
    lemma_one_fits(Pat::One('0'), t, 0, n);
    lemma_maybe_one_fits(Pat::One('-'), head, t, 0, n);
    assert(leads(then(both, Sign::Maybe, end), t, 0) <==> n == 0 || fits(both, t, 0, n)) by {
        if leads(then(both, Sign::Maybe, end), t, 0) {
            let k = choose|k: nat| #[trigger] fits(then(both, Sign::Maybe, end), t, 0, k);
            lemma_maybe_fits(both, end, t, 0, k);
            lemma_just_fits(Pat::End, t, 0, k);
            if !fits(end, t, 0, k) {
                let m = choose|m: nat| #[trigger] fits(both, t, 0, m) && fits(end, t, m, k);
                lemma_just_fits(Pat::End, t, m, k);
            }
        }
        lemma_just_fits(Pat::End, t, n, n);
        if n == 0 || fits(both, t, 0, n) {
            lemma_maybe_fits(both, end, t, 0, n);
        }
    }
    let body = if t.len() > 0 && t[0] == '-' {
        t.skip(1)
    } else {
        t
    };
    assert(t.skip(0) =~= t);
    if n > 0 {
        lemma_digit_run(t, 1);
        if t.len() > 1 {
            lemma_digit_run(t, 2);
            assert(t.skip(1).skip(1) =~= t.skip(2));
        }
        assert(t == seq!['0'] <==> n == 1 && t[0] == '0') by {
            if n == 1 && t[0] == '0' {
                assert(t =~= seq!['0']);
            }
        }
    }
}

pub(in crate::spl) proof fn lemma_negative_leads(t: Text)
    ensures
        leads(negative_pat(), t, 0) <==> negative(t),
{
    let hex = then(Pat::One('0'), Sign::Once, nonzero_hex_pat());
    let both = group(either(nonzero_pat(), hex));
    let more = then(Pat::One('-'), Sign::Once, just(both));
    assert forall|m: nat| m < t.len() && is_blank(t[m as int]) implies !#[trigger] leads(
        more,
        t,
        m,
    ) by {
        lemma_one_leads(Pat::One('-'), just(both), t, m);
    }
    lemma_behind_blanks(more, t);
    let b = blanks(t);
    let r = rest(t);
    lemma_one_leads(Pat::One('-'), just(both), t, b);
    if b < t.len() {
        assert(r[0] == t[b as int]);
        assert(r.skip(1) =~= t.skip((b + 1) as int));
        lemma_wrapped(both, t, b + 1);
        lemma_wrapped(either(nonzero_pat(), hex), t, b + 1);
        lemma_either_leads(nonzero_pat(), hex, t, b + 1);
        lemma_nonzero_leads(t, b + 1);
        lemma_zero_hex_leads(t, b + 1);
    }
}

pub(in crate::spl) proof fn lemma_signed_leads(t: Text)
    ensures
        leads(signed_pat(), t, 0) <==> marked(t),
{
    let zero = Pat::One('0');
    let digits = Item::Range('0', '9');
    let point = then(
        Pat::Escaped('.'),
        Sign::Once,
        then(zero, Sign::Many, just(no_more(seq![digits]))),
    );
    let end = group(
        either(
            just(Pat::End),
            either(
                just(
                    Pat::Class(true, seq![digits, Item::One('x'), Item::One('X'), Item::One('.')]),
                ),
                point,
            ),
        ),
    );
    let not_hex = seq![digits, Item::Range('a', 'f'), Item::Range('A', 'F')];
    let hex = no_more(not_hex);
    let m1 = just(Pat::Escaped('.'));
    let m2 = then(zero, Sign::Some, just(end));
    let m3 = then(zero, Sign::Once, then(zero, Sign::Some, just(ex())));
    let m4 = then(zero, Sign::Once, then(ex(), Sign::Once, then(zero, Sign::Many, just(hex))));
    let minus = either(m1, either(m2, either(m3, m4)));
    let after = then(Pat::One('-'), Sign::Once, just(group(minus)));
    let all = either(just(first_mark()), after);
    lemma_start_leads(just(group(all)), t);
    lemma_wrapped(group(all), t, 0);
    lemma_wrapped(all, t, 0);
    lemma_either_leads(just(first_mark()), after, t, 0);
    lemma_one_item_leads(first_mark(), t, 0);
    lemma_one_leads(Pat::One('-'), just(group(minus)), t, 0);
    if t.len() > 0 {
        lemma_few_has(t[0]);
        let m: nat = 1;
        let u = t.skip(1);
        lemma_wrapped(group(minus), t, m);
        lemma_wrapped(minus, t, m);
        lemma_either_leads(m1, either(m2, either(m3, m4)), t, m);
        lemma_either_leads(m2, either(m3, m4), t, m);
        lemma_either_leads(m3, m4, t, m);
        lemma_one_item_leads(Pat::Escaped('.'), t, m);
        // zeros and what ends them
        assert forall|x: nat| x < t.len() && has(zero, t[x as int]) implies !#[trigger] leads(
            just(end),
            t,
            x,
        ) by {
            lemma_wrapped(end, t, x);
            lemma_point_end_leads(t, x);
        }
        lemma_whole_run(zero, Sign::Some, just(end), t, m);
        lemma_run(zero, t, m);
        let z = run_to(zero, t, m);
        lemma_wrapped(end, t, z);
        lemma_point_end_leads(t, z);
        assert(leads(m2, t, m) <==> m < z && ends_zero(t, z));
        // two zeros and `x`
        lemma_one_leads(zero, then(zero, Sign::Some, just(ex())), t, m);
        if t.len() > 1 {
            assert forall|x: nat| x < t.len() && has(zero, t[x as int]) implies !#[trigger] leads(
                just(ex()),
                t,
                x,
            ) by {
                lemma_one_item_leads(ex(), t, x);
                lemma_few_has(t[x as int]);
            }
            lemma_whole_run(zero, Sign::Some, just(ex()), t, 2);
            lemma_run(zero, t, 2);
            let y = run_to(zero, t, 2);
            lemma_one_item_leads(ex(), t, y);
            if y < t.len() {
                lemma_few_has(t[y as int]);
            }
        }
        // `0x`, zeros and no hexadecimal digit

        lemma_prefix_leads(then(zero, Sign::Many, just(hex)), t, m);
        if t.len() > 2 {
            assert forall|x: nat| x < t.len() && has(zero, t[x as int]) implies !#[trigger] leads(
                just(hex),
                t,
                x,
            ) by {
                lemma_wrapped(hex, t, x);
                lemma_no_more_leads(not_hex, t, x);
                reveal_with_fuel(items_have, 4);
            }
            lemma_whole_run(zero, Sign::Many, just(hex), t, 3);
            lemma_run(zero, t, 3);
            let w = run_to(zero, t, 3);
            lemma_wrapped(hex, t, w);
            lemma_no_more_leads(not_hex, t, w);
            if w < t.len() {
                assert(items_have(not_hex, t[w as int]) == (hex_digit(t[w as int]) is Some)) by {
                    reveal_with_fuel(items_have, 4);
                }
            }
        }
        // what the predicate asks

        if t.len() > 1 {
            assert(u[0] == t[1]);
            lemma_zero_run(t, 1);
            assert(past_zeros(u) =~= t.skip(z as int));
            lemma_zeros_most(u);
            if z < t.len() {
                assert(t.skip(z as int)[0] == t[z as int]);
                if t[z as int] == '.' {
                    lemma_zero_run(t, z + 1);
                    lemma_run(zero, t, z + 1);
                    let w = run_to(zero, t, z + 1);
                    assert(t.skip(z as int).skip(1) =~= t.skip((z + 1) as int));
                    assert(past_zeros(t.skip((z + 1) as int)) =~= t.skip(w as int));
                    if w < t.len() {
                        assert(t.skip(w as int)[0] == t[w as int]);
                    }
                }
            }
            if t.len() > 2 {
                assert(u[1] == t[2]);
                assert(u.skip(2) =~= t.skip(3));
                lemma_zero_run(t, 3);
                lemma_run(zero, t, 3);
                let w = run_to(zero, t, 3);
                assert(past_zeros(u.skip(2)) =~= t.skip(w as int));
                if w < t.len() {
                    assert(t.skip(w as int)[0] == t[w as int]);
                }
                if t[1] == '0' && (t[2] == 'x' || t[2] == 'X') {
                    assert(z == 2) by {
                        lemma_run_from(zero, t, 1, 2);
                    }
                }
            }
        }
    }
}

pub(in crate::spl) proof fn lemma_digits_leads(t: Text)
    ensures
        leads(digits_pat(), t, 0) <==> all_digits(t),
{
    let tail = just(Pat::End);
    lemma_start_leads(then(Pat::Digit, Sign::Some, tail), t);
    assert forall|m: nat| m < t.len() && has(Pat::Digit, t[m as int]) implies !#[trigger] leads(
        tail,
        t,
        m,
    ) by {
        lemma_end_leads(t, m);
    }
    lemma_whole_run(Pat::Digit, Sign::Some, tail, t, 0);
    lemma_digit_run(t, 0);
    assert(t.skip(0) =~= t);
    lemma_end_leads(t, leading(t));
}

pub(in crate::spl) proof fn lemma_padded_leads(t: Text)
    ensures
        leads(padded_pat(), t, 0) <==> t.len() > 1 && t[0] == '0' && ascii_digit(t[1]),
{
    let tail = then(Pat::One('0'), Sign::Once, just(Pat::Digit));
    lemma_start_leads(tail, t);
    lemma_one_leads(Pat::One('0'), just(Pat::Digit), t, 0);
    lemma_one_item_leads(Pat::Digit, t, 1);
}

// ---- What their groups hold
/// The group of `NUMBER` holds the number that the text starts with.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_number_walks(t: Text)
    requires
        decimal_start(t) is Some,
    ensures
        groups(number_pat()) == 1,
        ({
            let from = blanks(t);
            let to = from + decimal_start(t)->0.len();
            &&& to <= t.len()
            &&& t.subrange(from as int, to as int) == decimal_start(t)->0
            &&& walk(number_pat(), 0, t, fresh(0, 1)) == Some(
                State { at: to, groups: seq![Some((from, to))] },
            )
        }),
{
    let dec = decimal_pat(Pat::Nothing);
    let signed = then(plus_minus(), Sign::Maybe, dec);
    let more = just(held(signed));
    assert(number_pat() == behind_blanks(more));
    assert(groups(number_pat()) == 1) by {
        reveal_with_fuel(groups, 12);
    }
    let (b, r) = (blanks(t), rest(t));
    let u = unsigned(r);
    let st = fresh(0, 1);
    assert(st.at == 0 && st.groups.len() == 1);
    lemma_behind_blanks_walks(more, t, st.groups);
    assert(st == State { at: 0, groups: st.groups });
    let s0 = State { at: b, groups: st.groups };
    let sign = b < t.len() && (t[b as int] == '+' || t[b as int] == '-');
    let m = if sign {
        b + 1
    } else {
        b
    };
    assert(r.len() == t.len() - b);
    if b < t.len() {
        assert(r[0] == t[b as int]);
        lemma_few_has(t[b as int]);
    }
    assert(u =~= t.skip(m as int)) by {
        if sign {
            assert(r.skip(1) =~= t.skip((b + 1) as int));
        }
    }
    lemma_decimal_length(t, m);
    assert(starts_decimal(t, m));
    let x = State { at: m, groups: st.groups };
    let whole = leading(u);
    let tail = u.skip(whole as int);
    let mantissa = if tail.len() > 0 && tail[0] == '.' && whole + leading(tail.skip(1)) > 0 {
        whole + 1 + leading(tail.skip(1))
    } else {
        whole
    };
    lemma_mantissa_walks(t, m, st.groups);
    let k = m + mantissa;
    let s1 = State { at: k, groups: st.groups };
    assert(u.skip(mantissa as int) =~= t.skip(k as int));
    lemma_power_walks(t, k, st.groups);
    let n = decimal_length(u);
    assert(n == mantissa + power_length(t.skip(k as int)));
    let to = m + n;
    let s2 = State { at: to, groups: st.groups };
    let g = group(mantissa_pat());
    let power = then(group(power_pat()), Sign::Maybe, Pat::Nothing);
    assert(dec == then(g, Sign::Once, power));
    assert(walk(g, 1, t, x) == Some(s1)) by {
        reveal_with_fuel(walk, 2);
    }
    assert(groups(g) == 0) by {
        reveal_with_fuel(groups, 8);
    }
    lemma_once_walks(g, power, 1, t, x, s1);
    assert(walk(dec, 1, t, x) == Some(s2));
    assert(walk(signed, 1, t, s0) == Some(s2)) by {
        reveal_with_fuel(walk, 2);
        lemma_one_item_leads(plus_minus(), t, b);
        assert(groups(plus_minus()) == 0);
    }
    lemma_held_walks(signed, 0, t, s0, s2);
    let s3 = State { at: to, groups: st.groups.update(0, Some((b, to))) };
    lemma_once_walks(held(signed), Pat::Nothing, 0, t, s0, s3);
    assert(groups(held(signed)) == 1) by {
        reveal_with_fuel(groups, 10);
    }
    assert(walk(Pat::Nothing, 1, t, s3) == Some(s3)) by {
        assert(fits(Pat::Nothing, t, to, to));
    }
    assert(s3.groups =~= seq![Some((b, to))]);
    assert(decimal_start(t)->0 =~= t.subrange(b as int, to as int));
}

/// The groups of `HEX` hold the sign and the digits.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_hex_walks(t: Text)
    requires
        is_hex(unsigned(rest(t))),
    ensures
        groups(hex_pat()) == 2,
        ({
            let (from, r) = (blanks(t), rest(t));
            let body = unsigned(r);
            let at = (from + r.len() - body.len()) as nat;
            let to = at + 2 + hex_length(body.skip(2));
            &&& to <= t.len()
            &&& t.subrange(from as int, at as int) == if body == r {
                Seq::empty()
            } else {
                seq![r[0]]
            }
            &&& t.subrange(at + 2int, to as int) == body.skip(2).take(
                hex_length(body.skip(2)) as int,
            )
            &&& walk(hex_pat(), 0, t, fresh(0, 2)) == Some(
                State { at: to, groups: seq![Some((from, at)), Some((at + 2, to))] },
            )
        }),
{
    let digits = then(hex_digits(), Sign::Some, Pat::Nothing);
    let sign = then(plus_minus(), Sign::Maybe, Pat::Nothing);
    let tail = then(ex(), Sign::Once, just(held(digits)));
    let after = then(Pat::One('0'), Sign::Once, tail);
    let more = then(held(sign), Sign::Once, after);
    assert(hex_pat() == behind_blanks(more));
    assert(groups(hex_pat()) == 2) by {
        reveal_with_fuel(groups, 10);
    }
    let (b, r) = (blanks(t), rest(t));
    let body = unsigned(r);
    let at = (b + r.len() - body.len()) as nat;
    let st = fresh(0, 2);
    assert(st.at == 0 && st.groups.len() == 2);
    lemma_behind_blanks_walks(more, t, st.groups);
    assert(st == State { at: 0, groups: st.groups });
    let s0 = State { at: b, groups: st.groups };
    let signed = body != r;
    assert(body =~= t.skip(at as int)) by {
        if r.len() > 0 && (r[0] == '+' || r[0] == '-') {
            assert(r.skip(1) =~= t.skip((b + 1) as int));
        }
    }
    assert(is_hex(body));
    assert(body[0] == t[at as int] && body[1] == t[at + 1int]);
    assert(signed ==> r.len() > 0 && at == b + 1 && (r[0] == '+' || r[0] == '-') && r[0]
        == t[b as int]);
    assert(!signed ==> at == b);
    lemma_hex_sign_walks(t, b, at, st.groups);
    let s1 = State { at: at, groups: st.groups.update(0, Some((b, at))) };
    let to = at + 2 + hex_length(body.skip(2));
    assert(body.skip(2) =~= t.skip((at + 2) as int));
    assert(hex_length(t.skip((at + 2) as int)) > 0);
    lemma_hex_tail_walks(t, at, s1.groups);
    let s5 = State { at: to, groups: s1.groups.update(1, Some((at + 2, to))) };
    assert(s5.groups =~= seq![Some((b, at)), Some((at + 2, to))]);
    assert(t.subrange(b as int, at as int) =~= if body == r {
        Seq::empty()
    } else {
        seq![r[0]]
    });
    assert(t.subrange(at + 2int, to as int) =~= body.skip(2).take(hex_length(body.skip(2)) as int));
}

/// The groups of `ADDRESS` hold the four numbers.
pub(in crate::spl) proof fn lemma_address_walks(t: Text)
    requires
        octets(t) is Some,
    ensures
        groups(address_pat()) == 4,
        octets(t)->0.len() == 4,
        walk(address_pat(), 0, t, fresh(0, 4)) matches Some(x) && x.groups.len() == 4 && forall|
            k: int,
        |
            0 <= k < 4 ==> (#[trigger] x.groups[k] matches Some((from, to)) && from <= to <= t.len()
                && whole(t.subrange(from as int, to as int)) == Some(octets(t)->0[k])),
{
    let point = Pat::Escaped('.');
    let last = then(four_pat(), Sign::Once, just(Pat::End));
    let third = then(four_pat(), Sign::Once, then(point, Sign::Once, last));
    let second = then(four_pat(), Sign::Once, then(point, Sign::Once, third));
    let first = then(four_pat(), Sign::Once, then(point, Sign::Once, second));
    assert(address_pat() == then(Pat::Start, Sign::Once, first));
    reveal_with_fuel(groups, 20);
    assert(groups(address_pat()) == 4);
    let parts = split(t, "."@);
    assert(t.skip(0) =~= t);
    assert forall|x: int| 0 <= x < 4 implies whole(#[trigger] parts[x]) is Some by {}
    lemma_dotted_parts(t, 0, 4);
    reveal_with_fuel(dotted, 4);
    let d1 = run_to(Pat::Digit, t, 0);
    let d2 = run_to(Pat::Digit, t, d1 + 1);
    let d3 = run_to(Pat::Digit, t, d2 + 1);
    let d4 = run_to(Pat::Digit, t, d3 + 1);
    let st = fresh(0, 4);
    assert(st.at == 0 && st.groups.len() == 4);
    lemma_start_walks(first, t, st);
    lemma_dotted_walks(second, 0, t, st);
    let s1 = State { at: d1 + 1, groups: st.groups.update(0, Some((0, d1))) };
    lemma_dotted_walks(third, 1, t, s1);
    let s2 = State { at: d2 + 1, groups: s1.groups.update(1, Some((d1 + 1, d2))) };
    lemma_dotted_walks(last, 2, t, s2);
    let s3 = State { at: d3 + 1, groups: s2.groups.update(2, Some((d2 + 1, d3))) };
    lemma_four_walks(just(Pat::End), 3, t, s3);
    let s4 = State { at: d4, groups: s3.groups.update(3, Some((d3 + 1, d4))) };
    assert(walk(just(Pat::End), 4, t, s4) == Some(s4)) by {
        reveal_with_fuel(walk, 3);
        assert(fits(Pat::End, t, d4, d4));
        assert(fits(Pat::Nothing, t, d4, d4));
    }
    assert(walk(address_pat(), 0, t, st) == Some(s4));
    // the parts are what the groups hold
    lemma_part(t, 0);
    lemma_part(t, d1 + 1);
    lemma_part(t, d2 + 1);
    lemma_part(t, d3 + 1);
    let p2 = split(t.skip((d1 + 1) as int), "."@);
    let p3 = split(t.skip((d2 + 1) as int), "."@);
    let p4 = split(t.skip((d3 + 1) as int), "."@);
    assert(parts[0] == t.subrange(0, d1 as int));
    assert(parts[1] == p2[0] && p2[0] == t.subrange((d1 + 1) as int, d2 as int));
    assert(parts[2] == p2[1] && p2[1] == p3[0] && p3[0] == t.subrange((d2 + 1) as int, d3 as int));
    assert(parts[3] == p2[2] && p2[2] == p3[1] && p3[1] == p4[0]);
    assert(p4[0] == t.subrange((d3 + 1) as int, d4 as int));
    let four = octets(t)->0;
    assert forall|k: int| 0 <= k < 4 implies (#[trigger] s4.groups[k] matches Some((from, to))
        && from <= to <= t.len() && whole(t.subrange(from as int, to as int)) == Some(four[k])) by {
        assert(four[k] == whole(parts[k])->0);
        assert(whole(parts[k]) is Some);
    }
}

} // verus!
