//! The pieces of a glob as a regular expression of
//! [`opentide_semantics::regular`]: the text it is written as is what
//! [`globbed`] writes, and it takes what the pieces take.
use opentide_semantics::pattern::{Named, alike, among};
use opentide_semantics::regular::{
    Bit, Bound, Span, bit_text, bound_text, cut, is_bit, is_row, is_single, is_span, row_text,
    rows_text, sign_text, spans_text, take, takes as bit_takes,
};
use opentide_semantics::text::ascii_lower;
use opentide_semantics::value::Text;
use opentide_semantics::words::Case;
use opentide_spec::char_utf8_len;
use vstd::prelude::*;

use crate::falco::fnmatch::{Member, has, some_has};
use crate::falco::globbed;
use crate::falco::meaning::case_of;

use super::gathered::{Piece, Run, is_written};
use super::rows::{are_low, held, is_good, row, takes, wide};

verus! {

/// Whether no character between two places is a `/`.
pub open spec fn no_slash(s: Text, from: int, to: int) -> bool {
    forall|k: int| from <= k < to ==> #[trigger] s[k] != '/'
}

// Rows.
pub proof fn lemma_take_one(of: Bit, case: Case, s: Text, from: int, to: int)
    ensures
        take(seq![of], case, s, from, to) == bit_takes(of, case, s, from, to),
{
    reveal_with_fuel(take, 2);
    reveal_with_fuel(bit_takes, 2);
    let all = seq![of];
    assert(all[0] == of);
    assert(all.skip(1) =~= Seq::<Bit>::empty());
    if bit_takes(of, case, s, from, to) {
        assert(cut(to) && take(all.skip(1), case, s, to, to));
    }
    if take(all, case, s, from, to) {
        let mid = choose|mid: int| #[trigger]
            cut(mid) && bit_takes(all[0], case, s, from, mid) && take(
                all.skip(1),
                case,
                s,
                mid,
                to,
            );
        assert(mid == to);
    }
}

/// One row behind another takes what the one takes and then the other.
pub proof fn lemma_take_join(a: Seq<Bit>, b: Seq<Bit>, case: Case, s: Text, from: int, to: int)
    ensures
        take(a + b, case, s, from, to) == exists|mid: int| #[trigger]
            take(a, case, s, from, mid) && take(b, case, s, mid, to),
    decreases a.len(),
{
    reveal_with_fuel(take, 2);
    reveal_with_fuel(bit_takes, 2);
    if a.len() == 0 {
        assert(a + b =~= b);
        if take(b, case, s, from, to) {
            lemma_take_inside(b, case, s, from, to);
            assert(take(a, case, s, from, from));
        }
        if exists|mid: int| #[trigger] take(a, case, s, from, mid) && take(b, case, s, mid, to) {
            let mid = choose|mid: int| #[trigger]
                take(a, case, s, from, mid) && take(b, case, s, mid, to);
            assert(mid == from);
        }
    } else {
        let all = a + b;
        let less = a.skip(1);
        assert(all[0] == a[0]);
        assert(all.skip(1) =~= less + b);
        if take(all, case, s, from, to) {
            let first = choose|m: int| #[trigger]
                cut(m) && bit_takes(all[0], case, s, from, m) && take(all.skip(1), case, s, m, to);
            lemma_take_join(less, b, case, s, first, to);
            let mid = choose|mid: int| #[trigger]
                take(less, case, s, first, mid) && take(b, case, s, mid, to);
            assert(cut(first) && bit_takes(a[0], case, s, from, first));
            assert(take(a, case, s, from, mid));
        }
        if exists|mid: int| #[trigger] take(a, case, s, from, mid) && take(b, case, s, mid, to) {
            let mid = choose|mid: int| #[trigger]
                take(a, case, s, from, mid) && take(b, case, s, mid, to);
            let first = choose|m: int| #[trigger]
                cut(m) && bit_takes(a[0], case, s, from, m) && take(a.skip(1), case, s, m, mid);
            lemma_take_join(less, b, case, s, first, to);
            assert(take(less, case, s, first, mid));
            assert(cut(first) && bit_takes(all[0], case, s, from, first));
        }
    }
}

pub proof fn lemma_take_inside(of: Seq<Bit>, case: Case, s: Text, from: int, to: int)
    requires
        take(of, case, s, from, to),
    ensures
        0 <= from <= to <= s.len(),
    decreases of.len(),
{
    reveal_with_fuel(take, 2);
    reveal_with_fuel(bit_takes, 2);
    if of.len() > 0 {
        let mid = choose|mid: int| #[trigger]
            cut(mid) && bit_takes(of[0], case, s, from, mid) && take(of.skip(1), case, s, mid, to);
        lemma_take_inside(of.skip(1), case, s, mid, to);
    }
}

pub proof fn lemma_row_text_join(a: Seq<Bit>, b: Seq<Bit>)
    ensures
        row_text(a + b) == row_text(a) + row_text(b),
        is_row(a + b) == (is_row(a) && is_row(b)),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(row_text(a) + row_text(b) =~= row_text(b));
    } else {
        lemma_row_text_join(a.skip(1), b);
        assert((a + b)[0] == a[0]);
        assert((a + b).skip(1) =~= a.skip(1) + b);
        assert(row_text(a + b) =~= row_text(a) + row_text(b));
    }
}

pub proof fn lemma_row_one(of: Bit)
    ensures
        row_text(seq![of]) == bit_text(of),
        is_row(seq![of]) == is_bit(of),
{
    let all = seq![of];
    assert(all[0] == of);
    assert(all.skip(1) =~= Seq::<Bit>::empty());
    assert(row_text(all.skip(1)) =~= Seq::<char>::empty());
    assert(row_text(all) =~= bit_text(of));
    assert(is_row(all.skip(1)));
}

// Characters as themselves.
pub open spec fn signs(of: Text) -> Seq<Bit> {
    of.map_values(|c: char| Bit::Sign(c))
}

pub proof fn lemma_signs_text(of: Text)
    ensures
        row_text(signs(of)) == globbed::escaped(of),
        is_row(signs(of)),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(signs(of) =~= Seq::<Bit>::empty());
    } else {
        let less = of.drop_last();
        let last = of.last();
        lemma_signs_text(less);
        assert(signs(of) =~= signs(less) + seq![Bit::Sign(last)]);
        lemma_row_text_join(signs(less), seq![Bit::Sign(last)]);
        lemma_row_one(Bit::Sign(last));
        assert(sign_text(last) == globbed::sign_of(last));
    }
}

pub proof fn lemma_signs_take(of: Text, case: Case, s: Text, from: int, to: int)
    requires
        0 <= from <= s.len(),
    ensures
        take(signs(of), case, s, from, to) == (to == from + of.len() && to <= s.len() && forall|
            k: int,
        |
            0 <= k < of.len() ==> alike(case, #[trigger] of[k], s[from + k])),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(signs(of) =~= Seq::<Bit>::empty());
    } else {
        let less = of.skip(1);
        let first = Bit::Sign(of[0]);
        assert(signs(of) =~= seq![first] + signs(less));
        lemma_take_join(seq![first], signs(less), case, s, from, to);
        assert forall|k: int| 0 <= k < less.len() implies #[trigger] less[k] == of[k + 1] by {}
        if take(signs(of), case, s, from, to) {
            let mid = choose|mid: int| #[trigger]
                take(seq![first], case, s, from, mid) && take(signs(less), case, s, mid, to);
            lemma_take_one(first, case, s, from, mid);
            lemma_signs_take(less, case, s, from + 1, to);
            assert forall|k: int| 0 <= k < of.len() implies alike(
                case,
                #[trigger] of[k],
                s[from + k],
            ) by {
                if k > 0 {
                    assert(less[k - 1] == of[k]);
                    assert(alike(case, less[k - 1], s[from + 1 + (k - 1)]));
                }
            }
        }
        if to == from + of.len() && to <= s.len() && forall|k: int|
            0 <= k < of.len() ==> alike(case, #[trigger] of[k], s[from + k]) {
            assert forall|k: int| 0 <= k < less.len() implies alike(
                case,
                #[trigger] less[k],
                s[from + 1 + k],
            ) by {
                assert(alike(case, of[k + 1], s[from + (k + 1)]));
            }
            lemma_signs_take(less, case, s, from + 1, to);
            assert(alike(case, of[0], s[from + 0]));
            assert(cut(from + 1));
            lemma_take_one(first, case, s, from, from + 1);
            assert(take(seq![first], case, s, from, from + 1));
        }
    }
}

// Classes.
/// A character of a class as it is.
pub open spec fn plain(c: char) -> Bound {
    Bound { of: c, hex: false }
}

/// A character of a class as `\x` and two digits.
pub open spec fn code(c: char) -> Bound {
    Bound { of: c, hex: true }
}

pub open spec fn just(c: Bound) -> Span {
    Span { low: c, high: c }
}

pub open spec fn span(low: Bound, high: Bound) -> Span {
    Span { low, high }
}

/// Whether some range of a class has a character.
pub open spec fn hit(spans: Seq<Span>, case: Case, c: char) -> bool {
    exists|i: int, d: char|
        0 <= i < spans.len() && (#[trigger] spans[i]).low.of <= d <= spans[i].high.of
            && #[trigger] alike(case, d, c)
}

/// The other case of a letter, or the character.
pub open spec fn other(c: char) -> char {
    if globbed::is_capital(c) {
        (c as u32 + 32) as u8 as char
    } else if globbed::is_small(c) {
        (c as u32 - 32) as u8 as char
    } else {
        c
    }
}

/// Whether one range has a character: itself, or where letters count in either
/// case, its other case.
pub open spec fn within(of: Span, case: Case, c: char) -> bool {
    of.low.of <= c <= of.high.of || (case is Ascii && of.low.of <= other(c) <= of.high.of)
}

pub proof fn lemma_within(of: Span, case: Case, c: char)
    requires
        case is Exact || case is Ascii,
    ensures
        (exists|d: char| of.low.of <= d <= of.high.of && #[trigger] alike(case, d, c)) == within(
            of,
            case,
            c,
        ),
{
    if of.low.of <= c <= of.high.of {
        assert(alike(case, c, c));
    }
    if case is Ascii && of.low.of <= other(c) <= of.high.of {
        assert(alike(case, other(c), c));
    }
    if exists|d: char| of.low.of <= d <= of.high.of && #[trigger] alike(case, d, c) {
        let d = choose|d: char| of.low.of <= d <= of.high.of && #[trigger] alike(case, d, c);
        if d != c {
            assert(case is Ascii);
            assert(d == other(c));
        }
    }
}

pub proof fn lemma_hit_one(of: Span, case: Case, c: char)
    requires
        case is Exact || case is Ascii,
    ensures
        hit(seq![of], case, c) == within(of, case, c),
{
    let all = seq![of];
    lemma_within(of, case, c);
    assert(all[0] == of);
    if hit(all, case, c) {
        let (i, d) = choose|i: int, d: char|
            0 <= i < all.len() && (#[trigger] all[i]).low.of <= d <= all[i].high.of
                && #[trigger] alike(case, d, c);
        assert(of.low.of <= d <= of.high.of && alike(case, d, c));
    }
    if within(of, case, c) {
        let d = choose|d: char| of.low.of <= d <= of.high.of && #[trigger] alike(case, d, c);
        assert(all[0].low.of <= d <= all[0].high.of && alike(case, d, c));
    }
}

pub proof fn lemma_hit_join(a: Seq<Span>, b: Seq<Span>, case: Case, c: char)
    ensures
        hit(a + b, case, c) == (hit(a, case, c) || hit(b, case, c)),
{
    let all = a + b;
    if hit(a, case, c) {
        let (i, d) = choose|i: int, d: char|
            0 <= i < a.len() && (#[trigger] a[i]).low.of <= d <= a[i].high.of && #[trigger] alike(
                case,
                d,
                c,
            );
        assert(all[i] == a[i]);
        assert(all[i].low.of <= d <= all[i].high.of && alike(case, d, c));
    }
    if hit(b, case, c) {
        let (i, d) = choose|i: int, d: char|
            0 <= i < b.len() && (#[trigger] b[i]).low.of <= d <= b[i].high.of && #[trigger] alike(
                case,
                d,
                c,
            );
        assert(all[i + a.len()] == b[i]);
        assert(all[i + a.len()].low.of <= d <= all[i + a.len()].high.of && alike(case, d, c));
    }
    if hit(all, case, c) {
        let (i, d) = choose|i: int, d: char|
            0 <= i < all.len() && (#[trigger] all[i]).low.of <= d <= all[i].high.of
                && #[trigger] alike(case, d, c);
        if i < a.len() {
            assert(a[i] == all[i]);
            assert(a[i].low.of <= d <= a[i].high.of && alike(case, d, c));
        } else {
            assert(b[i - a.len()] == all[i]);
            assert(b[i - a.len()].low.of <= d <= b[i - a.len()].high.of && alike(case, d, c));
        }
    }
}

pub proof fn lemma_spans_join(a: Seq<Span>, b: Seq<Span>)
    ensures
        spans_text(a + b) == spans_text(a) + spans_text(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(spans_text(a) + spans_text(b) =~= spans_text(b));
    } else {
        lemma_spans_join(a.skip(1), b);
        assert((a + b)[0] == a[0]);
        assert((a + b).skip(1) =~= a.skip(1) + b);
        assert(spans_text(a + b) =~= spans_text(a) + spans_text(b));
    }
}

/// The ranges of a named class.
pub open spec fn named_spans(of: Named) -> Seq<Span> {
    let digit = span(plain('0'), plain('9'));
    let upper = span(plain('A'), plain('Z'));
    let lower = span(plain('a'), plain('z'));
    match of {
        Named::Alnum => seq![digit, upper, lower],
        Named::Alpha => seq![upper, lower],
        Named::Blank => seq![just(code('\t')), just(plain(' '))],
        Named::Cntrl => seq![span(code('\0'), code('\u{1f}')), just(code('\u{7f}'))],
        Named::Digit => seq![digit],
        Named::Graph => seq![span(code('!'), code('~'))],
        Named::Lower => seq![lower],
        Named::Print => seq![span(code(' '), code('~'))],
        Named::Punct => seq![
            span(code('!'), code('/')),
            span(code(':'), code('@')),
            span(code('['), code('`')),
            span(code('{'), code('~')),
        ],
        Named::SpacePerl => seq![span(code('\t'), code('\r')), just(plain(' '))],
        Named::Upper => seq![upper],
        Named::Xdigit => seq![digit, span(plain('A'), plain('F')), span(plain('a'), plain('f'))],
        _ => Seq::empty(),
    }
}

/// Whether a class is one of the C library's.
pub open spec fn is_class(of: Named) -> bool {
    of is Alnum || of is Alpha || of is Blank || of is Cntrl || of is Digit || of is Graph
        || of is Lower || of is Print || of is Punct || of is SpacePerl || of is Upper
        || of is Xdigit || of is Word
}

/// The ranges of a member.
pub open spec fn member_spans(of: Member) -> Seq<Span> {
    match of {
        Member::Range(low, high) => seq![span(plain(low), plain(high))],
        Member::Class(of) => named_spans(of),
        _ => Seq::empty(),
    }
}

pub open spec fn spans_of(of: Seq<Member>) -> Seq<Span>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        spans_of(of.drop_last()) + member_spans(of.last())
    }
}

/// A member of a bracket that is written.
pub open spec fn is_plain_member(of: Member, folds: bool) -> bool {
    &&& of matches Member::Range(low, high) ==> low <= high && high <= '\u{7f}'
    &&& of matches Member::Class(named) ==> is_class(named) && !(named is Word)
    &&& of is Range || of is Class
    &&& folds ==> !globbed::cased(of)
}

proof fn lemma_unroll(of: Seq<Span>)
    requires
        of.len() > 0,
    ensures
        spans_text(of) == bound_text(of[0].low) + (if of[0].low == of[0].high {
            Seq::empty()
        } else {
            seq!['-'] + bound_text(of[0].high)
        }) + spans_text(of.skip(1)),
{
}

proof fn lemma_named_text(of: Named)
    requires
        is_class(of),
        !(of is Word),
    ensures
        spans_text(named_spans(of)) == globbed::named_text(of),
        named_spans(of).len() > 0,
        forall|i: int| 0 <= i < named_spans(of).len() ==> is_span(#[trigger] named_spans(of)[i]),
{
    reveal_strlit("0-9A-Za-z");
    reveal_strlit("A-Za-z");
    reveal_strlit("\\x09 ");
    reveal_strlit("\\x00-\\x1f\\x7f");
    reveal_strlit("0-9");
    reveal_strlit("\\x21-\\x7e");
    reveal_strlit("a-z");
    reveal_strlit("\\x20-\\x7e");
    reveal_strlit("\\x21-\\x2f\\x3a-\\x40\\x5b-\\x60\\x7b-\\x7e");
    reveal_strlit("\\x09-\\x0d ");
    reveal_strlit("A-Z");
    reveal_strlit("0-9A-Fa-f");
    reveal_with_fuel(spans_text, 5);
    assert(spans_text(named_spans(of)) =~= globbed::named_text(of));
}

/// A member's ranges are written as it is, and have what it has.
proof fn lemma_member(of: Member, folds: bool)
    requires
        is_plain_member(of, folds),
    ensures
        spans_text(member_spans(of)) == globbed::member_text(of),
        member_spans(of).len() > 0,
        forall|i: int| 0 <= i < member_spans(of).len() ==> is_span(#[trigger] member_spans(of)[i]),
{
    match of {
        Member::Range(low, high) => {
            let one = span(plain(low), plain(high));
            let all = seq![one];
            assert(all[0] == one);
            lemma_unroll(all);
            assert(all.skip(1) =~= Seq::<Span>::empty());
            reveal_strlit("-");
            assert(bound_text(plain(low)) == globbed::in_class(low));
            assert(bound_text(plain(high)) == globbed::in_class(high));
            assert(spans_text(all) =~= globbed::member_text(of));
        },
        Member::Class(named) => lemma_named_text(named),
        _ => {},
    }
}

/// A byte of the classes of the C library.
proof fn lemma_named_has(of: Named, folds: bool, c: char)
    requires
        is_class(of),
        !(of is Word),
        folds ==> !(of is Upper || of is Lower),
    ensures
        hit(named_spans(of), case_of(folds), c) == (c < '\u{80}' && among(of, c)),
{
    reveal(among);
    let case = case_of(folds);
    let all = named_spans(of);
    assert forall|a: Span| #![trigger seq![a]] hit(seq![a], case, c) == within(a, case, c) by {
        lemma_hit_one(a, case, c);
    }
    if all.len() == 1 {
        assert(all =~= seq![all[0]]);
    } else if all.len() == 2 {
        assert(all =~= seq![all[0]] + seq![all[1]]);
        lemma_hit_join(seq![all[0]], seq![all[1]], case, c);
    } else if all.len() == 3 {
        assert(all =~= seq![all[0]] + seq![all[1]] + seq![all[2]]);
        lemma_hit_join(seq![all[0]] + seq![all[1]], seq![all[2]], case, c);
        lemma_hit_join(seq![all[0]], seq![all[1]], case, c);
    } else if all.len() == 4 {
        assert(all =~= seq![all[0]] + seq![all[1]] + seq![all[2]] + seq![all[3]]);
        lemma_hit_join(seq![all[0]] + seq![all[1]] + seq![all[2]], seq![all[3]], case, c);
        lemma_hit_join(seq![all[0]] + seq![all[1]], seq![all[2]], case, c);
        lemma_hit_join(seq![all[0]], seq![all[1]], case, c);
    }
}

proof fn lemma_member_has(of: Member, folds: bool, c: char)
    requires
        is_plain_member(of, folds),
    ensures
        hit(member_spans(of), case_of(folds), c) == (c < '\u{80}' && has(of, c as u8, folds)),
{
    match of {
        Member::Range(low, high) => {
            let one = span(plain(low), plain(high));
            lemma_hit_one(one, case_of(folds), c);
            if c < '\u{80}' {
                assert(c as u8 as char == c);
            }
        },
        Member::Class(named) => {
            lemma_named_has(named, folds, c);
            if c < '\u{80}' {
                assert(c as u8 as char == c);
            }
        },
        _ => {},
    }
}

/// The members of a bracket are written as their ranges, which have what they
/// have.
pub proof fn lemma_members(of: Seq<Member>, folds: bool, c: char)
    requires
        forall|i: int| 0 <= i < of.len() ==> is_plain_member(#[trigger] of[i], folds),
    ensures
        spans_text(spans_of(of)) == globbed::members_text(of),
        of.len() > 0 ==> spans_of(of).len() > 0,
        forall|i: int| 0 <= i < spans_of(of).len() ==> is_span(#[trigger] spans_of(of)[i]),
        hit(spans_of(of), case_of(folds), c) == held(of, c, folds),
    decreases of.len(),
{
    if of.len() > 0 {
        let less = of.drop_last();
        let last = of.last();
        assert forall|i: int| 0 <= i < less.len() implies is_plain_member(
            #[trigger] less[i],
            folds,
        ) by {
            assert(less[i] == of[i]);
        }
        assert(is_plain_member(of[of.len() - 1], folds));
        lemma_members(less, folds, c);
        lemma_member(last, folds);
        lemma_member_has(last, folds, c);
        lemma_spans_join(spans_of(less), member_spans(last));
        lemma_hit_join(spans_of(less), member_spans(last), case_of(folds), c);
        assert forall|i: int| 0 <= i < spans_of(of).len() implies is_span(
            #[trigger] spans_of(of)[i],
        ) by {
            if i >= spans_of(less).len() {
                assert(spans_of(of)[i] == member_spans(last)[i - spans_of(less).len()]);
            } else {
                assert(spans_of(of)[i] == spans_of(less)[i]);
            }
        }
        assert(held(of, c, folds) == (held(less, c, folds) || (c < '\u{80}' && has(
            last,
            c as u8,
            folds,
        )))) by {
            if c < '\u{80}' {
                let b = c as u8;
                if some_has(less, b, folds) {
                    let i = choose|i: int| 0 <= i < less.len() && has(#[trigger] less[i], b, folds);
                    assert(of[i] == less[i]);
                }
                if has(last, b, folds) {
                    assert(of[of.len() - 1] == last);
                }
                if some_has(of, b, folds) {
                    let i = choose|i: int| 0 <= i < of.len() && has(#[trigger] of[i], b, folds);
                    if i < less.len() {
                        assert(less[i] == of[i]);
                    }
                }
            }
        }
    } else {
        assert(spans_of(of) =~= Seq::<Span>::empty());
    }
}

} // verus!
