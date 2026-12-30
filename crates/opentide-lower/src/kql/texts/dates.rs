//! What the letters of `format_datetime` are to a module's `format_time`: each
//! run of letters is one `%` letter, and a format that the meaning's `stamp` reads
//! is written as the same text.
use opentide_semantics::dated::{Piece, all_written, format_time, pieces};
use opentide_semantics::text::{civil, last_digits, second};
use opentide_semantics::value::Text;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
use vstd::prelude::*;

use crate::kql::meaning::times::{date_of, day, delimiter, field, run, stamp};

verus! {

/// The letters of `format_time` for a run of one letter, where the meaning's
/// `stamp` has a field for it, or leaves the letter open (`h`, `t`).
pub(in crate::kql) open spec fn letters_of(c: char, many: nat) -> Option<Text> {
    if c == 'y' && many == 4 {
        Some("%Y"@)
    } else if c == 'y' && many == 2 {
        Some("%y"@)
    } else if c == 'M' && many == 2 {
        Some("%m"@)
    } else if c == 'd' && many == 2 {
        Some("%d"@)
    } else if c == 'H' && many == 2 {
        Some("%H"@)
    } else if c == 'h' && many == 2 {
        Some("%I"@)
    } else if c == 'm' && many == 2 {
        Some("%M"@)
    } else if c == 's' && many == 2 {
        Some("%S"@)
    } else if c == 't' && many == 2 {
        Some("%p"@)
    } else if c == 'f' && many == 3 {
        Some("%3f"@)
    } else if c == 'f' && many == 6 {
        Some("%6f"@)
    } else {
        None
    }
}

/// The part of `format_time` that the letters of a run are.
pub(in crate::kql) open spec fn piece_of(c: char, many: nat) -> Piece {
    if c == 'y' && many == 4 {
        Piece::Year
    } else if c == 'y' && many == 2 {
        Piece::ShortYear
    } else if c == 'M' && many == 2 {
        Piece::Month { short: false }
    } else if c == 'd' && many == 2 {
        Piece::Day { short: false }
    } else if c == 'H' && many == 2 {
        Piece::Hour { short: false }
    } else if c == 'h' && many == 2 {
        Piece::Twelve { short: false }
    } else if c == 'm' && many == 2 {
        Piece::Minute
    } else if c == 's' && many == 2 {
        Piece::Second
    } else if c == 't' && many == 2 {
        Piece::Half
    } else if c == 'f' && many == 3 {
        Piece::Milli
    } else {
        Piece::Micro
    }
}

/// A format of `format_datetime` in `format_time`'s letters: a character that
/// stands for itself, or a run of one letter that has its letters.
pub(in crate::kql) open spec fn strf(format: Text) -> Option<Text>
    decreases format.len(),
{
    if format.len() == 0 {
        Some(Seq::empty())
    } else if delimiter(format[0]) {
        match strf(format.skip(1)) {
            Some(rest) => Some(seq![format[0]] + rest),
            None => None,
        }
    } else {
        let many = run(format, format[0]);
        match letters_of(format[0], many) {
            Some(l) if 0 < many <= format.len() => match strf(format.skip(many as int)) {
                Some(rest) => Some(l + rest),
                None => None,
            },
            _ => None,
        }
    }
}

/// How many of a letter a text begins with, by its places.
pub(in crate::kql) proof fn lemma_run_is(s: Text, c: char, n: nat)
    requires
        n <= s.len(),
        forall|k: int| 0 <= k < n ==> s[k] == c,
        n == s.len() || s[n as int] != c,
    ensures
        run(s, c) == n,
    decreases n,
{
    if n > 0 {
        assert(s.drop_first() == s.skip(1));
        assert(s.skip(1)[n as int - 1] == s[n as int] || n == s.len());
        lemma_run_is(s.skip(1), c, (n - 1) as nat);
        reveal_with_fuel(run, 2);
    } else if s.len() > 0 {
        reveal_with_fuel(run, 2);
    } else {
        reveal_with_fuel(run, 2);
    }
}

/// A letter that stands alone after a `%` is a part.
proof fn lemma_one_letter(x: char, rest: Text, part: Piece)
    requires
        x == 'Y' && part == Piece::Year || x == 'y' && part == Piece::ShortYear || x == 'm' && part
            == (Piece::Month { short: false }) || x == 'd' && part == (Piece::Day { short: false })
            || x == 'H' && part == (Piece::Hour { short: false }) || x == 'I' && part == (
        Piece::Twelve { short: false }) || x == 'M' && part == Piece::Minute || x == 'S' && part
            == Piece::Second || x == 'p' && part == Piece::Half,
    ensures
        pieces(seq!['%', x] + rest) == match pieces(rest) {
            Some(ps) => Some(seq![part] + ps),
            None => None,
        },
{
    reveal_with_fuel(pieces, 2);
    let all = seq!['%', x] + rest;
    assert(all[0] == '%');
    assert(all.skip(1) =~= seq![x] + rest);
    assert(all.skip(2) =~= rest);
}

/// `%3f` and `%6f` are one part.
proof fn lemma_fraction(n: char, rest: Text, part: Piece)
    requires
        n == '3' && part == Piece::Milli || n == '6' && part == Piece::Micro,
    ensures
        pieces(seq!['%', n, 'f'] + rest) == match pieces(rest) {
            Some(ps) => Some(seq![part] + ps),
            None => None,
        },
{
    reveal_with_fuel(pieces, 2);
    let all = seq!['%', n, 'f'] + rest;
    assert(all[0] == '%');
    assert(all.skip(1) =~= seq![n, 'f'] + rest);
    assert(all.skip(3) =~= rest);
}

/// The letters of a run are one part.
pub(in crate::kql) proof fn lemma_letters_pieces(c: char, many: nat, l: Text, rest: Text)
    requires
        letters_of(c, many) == Some(l),
    ensures
        pieces(l + rest) == match pieces(rest) {
            Some(ps) => Some(seq![piece_of(c, many)] + ps),
            None => None,
        },
{
    reveal_strlit("%Y");
    reveal_strlit("%y");
    reveal_strlit("%m");
    reveal_strlit("%d");
    reveal_strlit("%H");
    reveal_strlit("%I");
    reveal_strlit("%M");
    reveal_strlit("%S");
    reveal_strlit("%p");
    reveal_strlit("%3f");
    reveal_strlit("%6f");
    if c == 'f' {
        assert(l =~= seq![
            '%',
            if many == 3 {
                '3'
            } else {
                '6'
            },
            'f',
        ]);
        lemma_fraction(
            if many == 3 {
                '3'
            } else {
                '6'
            },
            rest,
            piece_of(c, many),
        );
    } else {
        let x = l[1];
        assert(l =~= seq!['%', x]);
        lemma_one_letter(x, rest, piece_of(c, many));
    }
}

/// What the first parts write does not depend on those after them.
proof fn lemma_written_prefix(
    a: Seq<Piece>,
    b: Seq<Piece>,
    n: nat,
    c: opentide_semantics::text::Civil,
    ahead: int,
)
    requires
        n <= a.len(),
        n <= b.len(),
        forall|i: int| 0 <= i < n ==> a[i] == b[i],
    ensures
        all_written(a, n, c, ahead) == all_written(b, n, c, ahead),
    decreases n,
{
    if n > 0 {
        lemma_written_prefix(a, b, (n - 1) as nat, c, ahead);
        reveal_with_fuel(all_written, 2);
    }
}

/// Parts side by side write what each writes.
pub(in crate::kql) proof fn lemma_written_concat(
    a: Seq<Piece>,
    b: Seq<Piece>,
    k: nat,
    c: opentide_semantics::text::Civil,
    ahead: int,
)
    requires
        k <= b.len(),
    ensures
        all_written(a + b, (a.len() + k) as nat, c, ahead) == all_written(a, a.len(), c, ahead)
            + all_written(b, k, c, ahead),
    decreases k,
{
    if k == 0 {
        lemma_written_prefix(a + b, a, a.len(), c, ahead);
        reveal_with_fuel(all_written, 2);
        assert(all_written(b, 0, c, ahead) == Seq::<char>::empty());
        assert(all_written(a, a.len(), c, ahead) + Seq::<char>::empty() =~= all_written(
            a,
            a.len(),
            c,
            ahead,
        ));
    } else {
        lemma_written_concat(a, b, (k - 1) as nat, c, ahead);
        reveal_with_fuel(all_written, 2);
        assert((a + b)[(a.len() + k - 1) as int] == b[k as int - 1]);
        assert(all_written(a, a.len(), c, ahead) + all_written(b, (k - 1) as nat, c, ahead)
            + opentide_semantics::dated::written(b[k as int - 1], c, ahead) =~= all_written(
            a,
            a.len(),
            c,
            ahead,
        ) + (all_written(b, (k - 1) as nat, c, ahead) + opentide_semantics::dated::written(
            b[k as int - 1],
            c,
            ahead,
        )));
    }
}

/// The time of day and the date, as the module's `civil` has them and the
/// meaning's `field` does.
proof fn lemma_civil_utc(at: int)
    ensures
        civil("UTC"@, at).year == date_of(at).0,
        civil("UTC"@, at).month == date_of(at).1,
        civil("UTC"@, at).day == date_of(at).2,
        civil("UTC"@, at).second == (at % day()) / second(),
        civil("UTC"@, at).nano == at % second(),
{
    reveal_strlit("UTC");
    let s = second();
    let q = at / s;
    let a = at % s;
    let k = q / 86400;
    let m = q % 86400;
    assert(at == s * q + a);
    assert(q == 86400 * k + m);
    assert(at == day() * k + (s * m + a)) by (nonlinear_arith)
        requires
            at == s * q + a,
            q == 86400 * k + m,
            day() == 86400 * s,
    ;
    assert(0 <= s * m + a < day()) by (nonlinear_arith)
        requires
            0 <= m < 86400,
            0 <= a < s,
            s == 1_000_000_000,
            day() == 86400 * s,
    ;
    lemma_fundamental_div_mod_converse(at, day(), k, s * m + a);
    lemma_fundamental_div_mod_converse(s * m + a, s, m, a);
    assert(at / day() == k);
    assert(at % day() == s * m + a);
    assert((at % day()) / s == m);
    assert(civil("UTC"@, at).second == m);
}

/// A number's last digits are so many.
proof fn lemma_digits_len(n: int, many: nat)
    ensures
        last_digits(n, many).len() == many,
    decreases many,
{
    if many > 0 {
        lemma_digits_len(n / 10, (many - 1) as nat);
    }
}

/// Powers of ten.
pub open spec fn ten(e: nat) -> int
    decreases e,
{
    if e == 0 {
        1
    } else {
        10 * ten((e - 1) as nat)
    }
}

/// A power of ten is above 0.
proof fn lemma_ten_above_0(e: nat)
    ensures
        ten(e) > 0,
    decreases e,
{
    if e > 0 {
        lemma_ten_above_0((e - 1) as nat);
    }
}

/// `last_digits` of the leading digits of a number.
proof fn lemma_leading_digits(n: int, many: nat, keep: nat)
    requires
        0 <= n,
        keep <= many,
    ensures
        last_digits(n, many).take(keep as int) == last_digits(n / ten((many - keep) as nat), keep),
    decreases many,
{
    lemma_digits_len(n, many);
    if keep == many {
        assert(last_digits(n, many).take(keep as int) =~= last_digits(n, many));
    } else {
        let drop = (many - keep) as nat;
        lemma_digits_len(n / 10, (many - 1) as nat);
        lemma_leading_digits(n / 10, (many - 1) as nat, keep);
        assert(last_digits(n, many).take(keep as int) =~= last_digits(
            n / 10,
            (many - 1) as nat,
        ).take(keep as int));
        reveal_with_fuel(ten, 2);
        assert(ten(drop) == 10 * ten((drop - 1) as nat));
        lemma_ten_above_0((drop - 1) as nat);
        vstd::arithmetic::div_mod::lemma_div_denominator(n, 10, ten((drop - 1) as nat));
        assert((n / 10) / ten((drop - 1) as nat) == n / ten(drop));
    }
}

/// What the letters of a run write of a time, as the meaning's field.
proof fn lemma_written_field(c: char, many: nat, at: int)
    requires
        letters_of(c, many) is Some,
        field(at, c, many) is Some,
    ensures
        opentide_semantics::dated::written(piece_of(c, many), civil("UTC"@, at), 0) == field(
            at,
            c,
            many,
        )->0,
{
    lemma_civil_utc(at);
    reveal_with_fuel(ten, 5);
    let k = civil("UTC"@, at);
    let s = second();
    if c == 'f' {
        let a = at % s;
        let ticks = a / 100;
        assert(0 <= ticks);
        if many == 3 {
            lemma_leading_digits(ticks, 7, 3);
            assert(ten(4) == 10000);
            assert(ticks / 10000 == a / 1_000_000) by {
                vstd::arithmetic::div_mod::lemma_div_denominator(a, 100, 10000);
            }
        } else {
            lemma_leading_digits(ticks, 7, 6);
            assert(ticks / 10 == a / 1000) by {
                vstd::arithmetic::div_mod::lemma_div_denominator(a, 100, 10);
            }
        }
    }
}

/// One part writes what it writes.
proof fn lemma_one_part(p: Piece, c: opentide_semantics::text::Civil, ahead: int)
    ensures
        all_written(seq![p], 1, c, ahead) == opentide_semantics::dated::written(p, c, ahead),
{
    reveal_with_fuel(all_written, 2);
    assert(all_written(seq![p], 0, c, ahead) =~= Seq::<char>::empty());
    assert(Seq::<char>::empty() + opentide_semantics::dated::written(p, c, ahead)
        =~= opentide_semantics::dated::written(p, c, ahead));
}

/// A format that `strf` writes is `format_time`'s of the text that `stamp` writes.
pub(in crate::kql) proof fn lemma_stamped(format: Text, written: Text, shown: Text, at: int)
    requires
        strf(format) == Some(written),
        stamp(format, at) == Some(shown),
    ensures
        pieces(written) is Some,
        all_written(pieces(written)->0, pieces(written)->0.len(), civil("UTC"@, at), 0) == shown,
    decreases format.len(),
{
    let k = civil("UTC"@, at);
    reveal_with_fuel(stamp, 2);
    reveal_with_fuel(strf, 2);
    reveal_with_fuel(pieces, 2);
    if format.len() == 0 {
        assert(written =~= Seq::<char>::empty());
        assert(shown =~= Seq::<char>::empty());
        reveal_with_fuel(all_written, 2);
    } else if delimiter(format[0]) {
        let c = format[0];
        let rest = format.skip(1);
        let r2 = strf(rest)->0;
        let rest_s = stamp(rest, at)->0;
        assert(written == seq![c] + r2);
        assert(shown == seq![c] + rest_s);
        lemma_stamped(rest, r2, rest_s, at);
        let ps = pieces(r2)->0;
        assert(c != '%');
        assert(written.skip(1) =~= r2);
        assert(pieces(written) == Some(seq![Piece::Plain(c)] + ps));
        lemma_written_concat(seq![Piece::Plain(c)], ps, ps.len(), k, 0);
        lemma_one_part(Piece::Plain(c), k, 0);
        assert(opentide_semantics::dated::written(Piece::Plain(c), k, 0) == seq![c]);
    } else {
        let c = format[0];
        let many = run(format, c);
        let l = letters_of(c, many)->0;
        let rest = format.skip(many as int);
        let r2 = strf(rest)->0;
        let rest_s = stamp(rest, at)->0;
        assert(written == l + r2);
        assert(shown == field(at, c, many)->0 + rest_s);
        lemma_stamped(rest, r2, rest_s, at);
        let ps = pieces(r2)->0;
        lemma_letters_pieces(c, many, l, r2);
        lemma_written_field(c, many, at);
        lemma_written_concat(seq![piece_of(c, many)], ps, ps.len(), k, 0);
        lemma_one_part(piece_of(c, many), k, 0);
    }
}

} // verus!
