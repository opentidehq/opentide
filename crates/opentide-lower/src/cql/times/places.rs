//! What a format of `strftime` says of a date, read off its letters: whether it has a
//! day and a month, and how many characters stand before its year.
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::{Piece, is_read, lettered, pieces};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::times::{after_year, before_year, width};
#[cfg(verus_keep_ghost)]
use super::pattern::lemma_part_before;

verus! {

/// What is read of the letters of a format, from some place on.
#[derive(Clone, Copy)]
pub(super) struct Places {
    /// The characters before the year, where each part before it takes the same.
    pub before: Option<i64>,
    /// The characters that all the parts take, on the same terms.
    pub all: Option<i64>,
    /// The characters after the year, on the same terms.
    pub after: Option<i64>,
    pub year: bool,
    pub day: bool,
    pub month: bool,
}

pub(super) open spec fn is_year(p: Piece) -> bool {
    p is Year
}

/// The characters that all the parts take, where each of them takes the same of every text.
pub(super) open spec fn total(ps: Seq<Piece>) -> Option<int>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Some(0int)
    } else {
        match (width(ps[0]), total(ps.skip(1))) {
            (Some(w), Some(t)) => Some(w + t),
            _ => None,
        }
    }
}

/// The parts take what all but the last take, and what the last takes.
proof fn lemma_total_last(ps: Seq<Piece>)
    requires
        ps.len() > 0,
        total(ps) is Some,
    ensures
        width(ps.last()) is Some,
        total(ps.drop_last()) is Some,
        total(ps)->0 == total(ps.drop_last())->0 + width(ps.last())->0,
    decreases ps.len(),
{
    if ps.len() == 1 {
        assert(ps.skip(1) =~= Seq::<Piece>::empty());
        assert(ps.drop_last() =~= Seq::<Piece>::empty());
        assert(ps.last() == ps[0]);
        reveal_with_fuel(total, 2);
    } else {
        let rest = ps.skip(1);
        lemma_total_last(rest);
        assert(rest.last() == ps.last());
        assert(ps.drop_last().skip(1) =~= rest.drop_last());
        assert(ps.drop_last()[0] == ps[0]);
    }
}

/// What one part before some parts leaves after the year.
proof fn lemma_after_one_more(p: Piece, rest: Seq<Piece>)
    ensures
        (exists|k: int| 0 <= k < rest.len() && is_year(#[trigger] rest[k])) ==> after_year(
            seq![p] + rest,
        ) == after_year(rest),
        !(exists|k: int| 0 <= k < rest.len() && is_year(#[trigger] rest[k])) && p is Year && total(
            rest,
        ) is Some ==> after_year(seq![p] + rest) == total(rest),
    decreases rest.len(),
{
    let all = seq![p] + rest;
    if rest.len() == 0 {
        assert(all.last() == p);
    } else {
        let short = rest.drop_last();
        assert(all.last() == rest.last());
        assert(all.drop_last() =~= seq![p] + short);
        lemma_after_one_more(p, short);
        if !(rest.last() is Year) {
            if exists|k: int| 0 <= k < rest.len() && is_year(#[trigger] rest[k]) {
                let k = choose|k: int| 0 <= k < rest.len() && is_year(#[trigger] rest[k]);
                assert(is_year(short[k]));
            } else {
                assert forall|k: int| 0 <= k < short.len() implies !is_year(
                    #[trigger] short[k],
                ) by {
                    assert(short[k] == rest[k]);
                }
                if total(rest) is Some {
                    lemma_total_last(rest);
                }
            }
        } else {
            assert(is_year(rest[rest.len() - 1]));
        }
    }
}

pub(super) open spec fn is_day(p: Piece) -> bool {
    p is Day
}

pub(super) open spec fn is_month(p: Piece) -> bool {
    p is Month || p is MonthName
}

/// What the places say of some parts.
pub(super) open spec fn placed(ps: Seq<Piece>, of: Places) -> bool {
    &&& forall|k: int| 0 <= k < ps.len() ==> is_read(#[trigger] ps[k])
    &&& of.day == exists|k: int| 0 <= k < ps.len() && is_day(#[trigger] ps[k])
    &&& of.month == exists|k: int| 0 <= k < ps.len() && is_month(#[trigger] ps[k])
    &&& of.before matches Some(b) ==> before_year(ps) == Some(b as int) && 0 <= b
    &&& of.before is None ==> before_year(ps) is None
    &&& of.all matches Some(t) ==> total(ps) == Some(t as int) && 0 <= t
    &&& of.after matches Some(a) ==> of.year && after_year(ps) == Some(a as int) && 0 <= a
    &&& of.year == exists|k: int| 0 <= k < ps.len() && is_year(#[trigger] ps[k])
}

/// One part before some parts.
proof fn lemma_one_more(p: Piece, rest: Seq<Piece>, of: Places, made: Places)
    requires
        placed(rest, of),
        is_read(p),
        made.day == (is_day(p) || of.day),
        made.month == (is_month(p) || of.month),
        made.before matches Some(b) ==> 0 <= b && (if p is Year {
            b == 0
        } else {
            width(p) matches Some(w) && (of.before matches Some(a) && b == w + a)
        }),
        made.before is None ==> !(p is Year) && (width(p) is None || of.before is None),
        made.year == (p is Year || of.year),
        made.all matches Some(t) ==> 0 <= t && (width(p) matches Some(w) && (of.all matches Some(a)
            && t == w + a)),
        made.after matches Some(a) ==> 0 <= a && made.year && (if of.year {
            of.after == Some(a)
        } else {
            p is Year && of.all == Some(a)
        }),
    ensures
        placed(seq![p] + rest, made),
{
    let all = seq![p] + rest;
    assert(all.skip(1) =~= rest);
    assert(all[0] == p);
    lemma_after_one_more(p, rest);
    assert((exists|k: int| 0 <= k < all.len() && is_year(#[trigger] all[k])) == made.year) by {
        if is_year(p) {
            assert(is_year(all[0]));
        }
        if of.year {
            let k = choose|k: int| 0 <= k < rest.len() && is_year(#[trigger] rest[k]);
            assert(is_year(all[k + 1]));
        }
        if exists|k: int| 0 <= k < all.len() && is_year(#[trigger] all[k]) {
            let k = choose|k: int| 0 <= k < all.len() && is_year(#[trigger] all[k]);
            if k > 0 {
                assert(is_year(rest[k - 1]));
            }
        }
    }
    assert forall|k: int| 0 <= k < all.len() implies is_read(#[trigger] all[k]) by {
        if k > 0 {
            assert(all[k] == rest[k - 1]);
        }
    }
    assert((exists|k: int| 0 <= k < all.len() && is_day(#[trigger] all[k])) == made.day) by {
        if is_day(p) {
            assert(is_day(all[0]));
        }
        if of.day {
            let k = choose|k: int| 0 <= k < rest.len() && is_day(#[trigger] rest[k]);
            assert(is_day(all[k + 1]));
        }
        if exists|k: int| 0 <= k < all.len() && is_day(#[trigger] all[k]) {
            let k = choose|k: int| 0 <= k < all.len() && is_day(#[trigger] all[k]);
            if k > 0 {
                assert(is_day(rest[k - 1]));
            }
        }
    }
    assert((exists|k: int| 0 <= k < all.len() && is_month(#[trigger] all[k])) == made.month) by {
        if is_month(p) {
            assert(is_month(all[0]));
        }
        if of.month {
            let k = choose|k: int| 0 <= k < rest.len() && is_month(#[trigger] rest[k]);
            assert(is_month(all[k + 1]));
        }
        if exists|k: int| 0 <= k < all.len() && is_month(#[trigger] all[k]) {
            let k = choose|k: int| 0 <= k < all.len() && is_month(#[trigger] all[k]);
            if k > 0 {
                assert(is_month(rest[k - 1]));
            }
        }
    }
}

/// The part that letters start with, and how many of them it is.
pub(super) open spec fn first_part(s: Text) -> Option<(Piece, int)> {
    if s.len() == 0 {
        None
    } else if s[0] != '%' {
        Some((Piece::Plain(s[0]), 1))
    } else {
        match lettered(s.skip(1)) {
            Some((made, many)) => if made.len() == 1 && 0 < many && 1 + many <= s.len() {
                Some((made[0], 1 + many))
            } else {
                None
            },
            None => None,
        }
    }
}

/// The parts of a format are its first and those of the rest.
proof fn lemma_first_part(s: Text)
    requires
        first_part(s) is Some,
    ensures
        ({
            let (p, n) = first_part(s)->0;
            pieces(s) == match pieces(s.skip(n)) {
                Some(rest) => Some(seq![p] + rest),
                None => None,
            }
        }),
{
    let (p, n) = first_part(s)->0;
    let part = s.take(n);
    assert(part + s.skip(n) =~= s);
    if s[0] != '%' {
        lemma_part_before(part, s.skip(n), seq![p]);
    } else {
        assert(part.skip(1) + s.skip(n) =~= s.skip(1));
        assert(lettered(s.skip(1)) matches Some((made, _)) && made =~= seq![p]);
        lemma_part_before(part, s.skip(n), seq![p]);
    }
}

} // verus!

/// The part at a place, its width, and how many letters it is.
#[verus_spec(r =>
    requires
        i < f@.len(),
    ensures
        r matches Some((letters, many, year, day, month)) ==> (first_part(f@.skip(i as int)) matches Some(
            (p, n),
        ) && n == many && i + many <= f@.len() && is_read(p) && (p is Year) == year && is_day(p) == day
            && is_month(p) == month && (letters matches Some(w) ==> width(p) == Some(w as int) && 0 <= w <= 9) && (letters is None ==> width(p) is None)),
)]
fn part_at(f: &[char], i: usize) -> Option<(Option<i64>, usize, bool, bool, bool)> {
    let n = f.len();
    proof_decl! { let ghost s = f@.skip(i as int); }
    proof! { assert(s[0] == f@[i as int]); }
    if f[i] != '%' {
        return Some((Some(1), 1, false, false, false));
    }
    if i + 1 >= n {
        return None;
    }
    let letter = f[i + 1];
    proof! {
        assert(s.skip(1)[0] == letter);
        if i + 2 < n {
            assert(s.skip(1)[1] == f@[i + 2]);
        }
    }
    if letter == '-' || letter == '3' || letter == '6' || letter == '9' {
        if i + 2 >= n {
            return None;
        }
        let second = f[i + 2];
        return match (letter, second) {
            ('-', 'm') => Some((None, 3, false, false, true)),
            ('-', 'd') => Some((None, 3, false, true, false)),
            ('-', 'H') => Some((None, 3, false, false, false)),
            ('3', 'f') => Some((Some(3), 3, false, false, false)),
            ('6', 'f') => Some((Some(6), 3, false, false, false)),
            ('9', 'f') => Some((Some(9), 3, false, false, false)),
            _ => None,
        };
    }
    match letter {
        'Y' => Some((Some(4), 2, true, false, false)),
        'm' => Some((Some(2), 2, false, false, true)),
        'd' => Some((Some(2), 2, false, true, false)),
        'H' | 'M' | 'S' => Some((Some(2), 2, false, false, false)),
        '%' => Some((Some(1), 2, false, false, false)),
        'b' => Some((Some(3), 2, false, false, true)),
        'B' => Some((None, 2, false, false, true)),
        _ => None,
    }
}

/// What the letters of a format say from a place on.
#[verus_spec(r =>
    requires
        i <= f@.len() <= 1024,
    ensures
        r matches Some(of) ==> (pieces(f@.skip(i as int)) matches Some(ps) && placed(ps, of)) && (of.before matches Some(
            b,
        ) ==> b <= 9 * (f@.len() - i)) && (of.all matches Some(t) ==> t <= 9 * (f@.len() - i)) && (of.after matches Some(
            a,
        ) ==> a <= 9 * (f@.len() - i)),
    decreases f@.len() - i,
)]
pub(super) fn places(f: &[char], i: usize) -> Option<Places> {
    if i == f.len() {
        proof! {
            reveal(pieces);
            assert(f@.skip(i as int) =~= Seq::<char>::empty());
        }
        return Some(Places {
            before: None,
            all: Some(0),
            after: None,
            year: false,
            day: false,
            month: false,
        });
    }
    let (letters, many, year, day, month) = part_at(f, i)?;
    let rest = places(f, i + many)?;
    let before = if year {
        Some(0)
    } else {
        match (letters, rest.before) {
            (Some(w), Some(b)) => Some(w + b),
            _ => None,
        }
    };
    let all = match (letters, rest.all) {
        (Some(w), Some(t)) => Some(w + t),
        _ => None,
    };
    let after = if rest.year {
        rest.after
    } else if year {
        rest.all
    } else {
        None
    };
    let made = Places {
        before,
        all,
        after,
        year: year || rest.year,
        day: day || rest.day,
        month: month || rest.month,
    };
    proof! {
        let s = f@.skip(i as int);
        let (p, _) = first_part(s)->0;
        assert(s.skip(many as int) =~= f@.skip(i + many));
        lemma_first_part(s);
        let ps = pieces(f@.skip(i + many))->0;
        lemma_one_more(p, ps, rest, made);
    }
    Some(made)
}
