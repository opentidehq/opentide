//! Lengths, parts and replacements of texts (specs/mir.md, "Functions").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::function as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, find, fold, joined, split as formal_split, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_semantics::words::{Case, TextUnit};

use crate::matching::{folded, starts_at};

/// How many units a character takes.
#[verus_spec(r =>
    ensures
        r == formal::unit_len(c, unit),
        1 <= r <= 4,
)]
fn units(c: char, unit: TextUnit) -> u8 {
    let n = c as u32;
    match unit {
        TextUnit::Char => 1,
        TextUnit::Utf16 => {
            if n < 0x1_0000 {
                1
            } else {
                2
            }
        }
        TextUnit::Byte => {
            if n < 0x80 {
                1
            } else if n < 0x800 {
                2
            } else if n < 0x1_0000 {
                3
            } else {
                4
            }
        }
    }
}

/// How many units a text takes.
#[verus_spec(r =>
    ensures
        r == formal::length(s@, unit),
        r <= 0x7_ffff_ffff_ffff_ffff,
)]
pub(crate) fn length(s: &[char], unit: TextUnit) -> u128 {
    let size = s.len();
    let mut out: u128 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len() == size,
            out == formal::length(s@.take(i as int), unit),
            out <= 4 * i,
        decreases s@.len() - i,
    ))]
    while i < size {
        proof! {
            let next = s@.take(i + 1);
            assert(next.drop_last() =~= s@.take(i as int));
            assert(next.last() == s@[i as int]);
        }
        out += u128::from(units(s[i], unit));
        i += 1;
    }
    proof! { assert(s@.take(i as int) =~= s@); }
    out
}

/// The characters that lie whole between two places, counted in units.
#[verus_spec(r =>
    ensures
        r@ == formal::between(s@, unit, start as int, stop as int),
)]
pub(crate) fn between(s: &[char], unit: TextUnit, start: i128, stop: i128) -> Vec<char> {
    let size = s.len();
    let mut out: Vec<char> = Vec::new();
    let mut here: i128 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len() == size,
            here == formal::length(s@.take(i as int), unit),
            here <= 4 * i,
            out@ == formal::between(s@.take(i as int), unit, start as int, stop as int),
        decreases s@.len() - i,
    ))]
    while i < size {
        proof! {
            let next = s@.take(i + 1);
            assert(next.drop_last() =~= s@.take(i as int));
            assert(next.last() == s@[i as int]);
        }
        let after = here + i128::from(units(s[i], unit));
        if start <= here && after <= stop {
            out.push(s[i]);
        }
        here = after;
        i += 1;
    }
    proof! { assert(s@.take(i as int) =~= s@); }
    out
}

/// Whether a character is one of some.
#[verus_spec(r =>
    ensures
        r == of@.contains(c),
)]
fn is_one(c: char, of: &[char]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] of@[k] != c,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i] == c {
            return true;
        }
        i += 1;
    }
    false
}

/// The characters of a slice from one place up to another.
#[verus_spec(r =>
    requires
        from <= to <= s@.len(),
    ensures
        r@ == s@.subrange(from as int, to as int),
)]
pub(crate) fn cut_out(s: &[char], from: usize, to: usize) -> Vec<char> {
    let mut out: Vec<char> = Vec::with_capacity(to - from);
    more(&mut out, s, from, to);
    proof! { assert(out@ =~= s@.subrange(from as int, to as int)); }
    out
}

/// Adds the characters of a slice from one place up to another.
#[verus_spec(
    requires
        from <= to <= s@.len(),
    ensures
        final(out)@ == old(out)@ + s@.subrange(from as int, to as int),
)]
fn more(out: &mut Vec<char>, s: &[char], from: usize, to: usize) {
    let mut i = from;
    proof! { assert(out@ =~= old(out)@ + s@.subrange(from as int, from as int)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= s@.len(),
            out@ == old(out)@ + s@.subrange(from as int, i as int),
        decreases to - i,
    ))]
    while i < to {
        out.push(s[i]);
        i += 1;
        proof! { assert(out@ =~= old(out)@ + s@.subrange(from as int, i as int)); }
    }
}

verus! {

/// What the trimming of some characters takes away.
pub open(crate) spec fn some_of(chars: Text) -> spec_fn(char) -> bool {
    |c: char| chars.contains(c)
}

} // verus!

/// Without some characters at the start.
#[verus_spec(r =>
    ensures
        r@ == formal::trimmed_start(s@, some_of(chars@)),
)]
pub(crate) fn trimmed_start(s: &[char], chars: &[char]) -> Vec<char> {
    let mut from: usize = 0;
    proof! { assert(s@.skip(0) =~= s@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= s@.len(),
            formal::trimmed_start(s@, some_of(chars@))
                == formal::trimmed_start(s@.skip(from as int), some_of(chars@)),
        ensures
            from == s@.len() || !chars@.contains(s@[from as int]),
        decreases s@.len() - from,
    ))]
    while from < s.len() {
        if !is_one(s[from], chars) {
            break;
        }
        proof! { assert(s@.skip(from as int).skip(1) =~= s@.skip(from + 1)); }
        from += 1;
    }
    proof! { assert(s@.skip(from as int) =~= s@.subrange(from as int, s@.len() as int)); }
    cut_out(s, from, s.len())
}

/// And at the end.
#[verus_spec(r =>
    ensures
        r@ == formal::trimmed_end(s@, some_of(chars@)),
)]
pub(crate) fn trimmed_end(s: &[char], chars: &[char]) -> Vec<char> {
    let mut to = s.len();
    proof! { assert(s@.take(to as int) =~= s@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            to <= s@.len(),
            formal::trimmed_end(s@, some_of(chars@))
                == formal::trimmed_end(s@.take(to as int), some_of(chars@)),
        ensures
            to == 0 || !chars@.contains(s@[to - 1]),
        decreases to,
    ))]
    while to > 0 {
        if !is_one(s[to - 1], chars) {
            break;
        }
        proof! { assert(s@.take(to as int).drop_last() =~= s@.take(to - 1)); }
        to -= 1;
    }
    proof! { assert(s@.take(to as int) =~= s@.subrange(0, to as int)); }
    cut_out(s, 0, to)
}

verus! {

/// Some texts, as the definition has them.
pub open(crate) spec fn texts_of(of: Seq<Vec<char>>) -> Seq<Text> {
    of.map_values(|s: Vec<char>| s@)
}

} // verus!

/// Texts with a separator between them.
#[verus_spec(r =>
    ensures
        r@ == joined(texts_of(parts@), by@),
)]
pub(crate) fn join(parts: &Vec<Vec<char>>, by: &[char]) -> Vec<char> {
    let mut out: Vec<char> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            out@ == joined(texts_of(parts@).take(i as int), by@),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        let part = &parts[i];
        proof! {
            let next = texts_of(parts@).take(i + 1);
            assert(next.drop_last() =~= texts_of(parts@).take(i as int));
            assert(next.last() == part@);
            assert(part@.subrange(0, part@.len() as int) =~= part@);
            assert(by@.subrange(0, by@.len() as int) =~= by@);
            assert(Seq::<char>::empty() + part@ =~= part@);
        }
        if i > 0 {
            more(&mut out, by, 0, by.len());
        }
        more(&mut out, part.as_slice(), 0, part.len());
        i += 1;
    }
    proof! { assert(texts_of(parts@).take(i as int) =~= texts_of(parts@)); }
    out
}

/// The first place from another on where a text occurs.
#[verus_spec(r =>
    requires
        from <= s@.len(),
    ensures
        match r {
            Some(at) => find(s@, v@, from as nat) == Some(at as nat) && from <= at && at + v@.len()
                <= s@.len(),
            None => find(s@, v@, from as nat) is None,
        },
)]
pub(crate) fn first_of(s: &[char], v: &[char], from: usize) -> Option<usize> {
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= s@.len(),
            find(s@, v@, from as nat) == find(s@, v@, at as nat),
        decreases s@.len() - at,
    ))]
    loop {
        if starts_at(s, at, v) {
            return Some(at);
        }
        if at == s.len() {
            proof! { reveal_with_fuel(find, 2); }
            return None;
        }
        at += 1;
    }
}

verus! {

/// Where a text occurs in the rest of another.
proof fn lemma_find_rest(s: Text, v: Text, from: int, at: nat)
    requires
        0 <= from <= s.len(),
        from <= at,
    ensures
        find(s, v, at) == match find(s.skip(from), v, (at - from) as nat) {
            Some(n) => Some((n + from) as nat),
            None => None,
        },
    decreases s.len() + 1 - at,
{
    if at <= s.len() {
        assert(s.skip(from).skip(at - from) =~= s.skip(at as int));
        lemma_find_rest(s, v, from, at + 1);
    }
}

} // verus!

/// The parts of a text between a separator; the whole text for an empty one.
#[verus_spec(r =>
    ensures
        texts_of(r@) == formal_split(s@, by@),
)]
pub(crate) fn split(s: &[char], by: &[char]) -> Vec<Vec<char>> {
    let mut out: Vec<Vec<char>> = Vec::new();
    let size = s.len();
    let mut from: usize = 0;
    proof! {
        assert(s@.skip(0) =~= s@);
        assert(texts_of(out@) + formal_split(s@, by@) =~= formal_split(s@, by@));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= s@.len() == size,
            texts_of(out@) + formal_split(s@.skip(from as int), by@) == formal_split(s@, by@),
        decreases s@.len() - from,
    ))]
    loop {
        proof_decl! { let ghost (was, rest) = (texts_of(out@), s@.skip(from as int)); }
        proof! { lemma_find_rest(s@, by@, from as int, from as nat); }
        if !by.is_empty() {
            if let Some(at) = first_of(s, by, from) {
                let part = cut_out(s, from, at);
                proof! { assert(part@ =~= rest.take(at - from)); }
                out.push(part);
                proof! {
                    assert(texts_of(out@) =~= was.push(part@));
                    let next = rest.skip(at - from + by@.len());
                    assert(next =~= s@.skip(at + by@.len()));
                    assert(texts_of(out@) + formal_split(next, by@)
                        =~= was + (seq![part@] + formal_split(next, by@)));
                }
                from = at + by.len();
                continue;
            }
        }
        let part = cut_out(s, from, size);
        proof! { assert(part@ =~= rest); }
        out.push(part);
        proof! { assert(texts_of(out@) =~= was + seq![rest]); }
        return out;
    }
}

verus! {

/// A text folded by a case that keeps its length.
proof fn lemma_folds(case: Case, s: Text, from: int, to: int)
    requires
        case is Exact || case is Ascii,
        0 <= from <= to <= s.len(),
    ensures
        fold(case, s).len() == s.len(),
        fold(case, s.subrange(from, to)) == fold(case, s).subrange(from, to),
{
    assert(fold(case, s.subrange(from, to)) =~= fold(case, s).subrange(from, to));
}

/// The one start of a text that is a value but for the letters from A to Z has
/// its length.
proof fn lemma_alike(s: Text, v: Text, case: Case, n: nat)
    requires
        case is Exact || case is Ascii,
        n <= v.len(),
    ensures
        formal::alike(s, v, case, n) == if starts(fold(case, s), fold(case, v)) {
            Some(v.len())
        } else {
            None
        },
    decreases v.len() - n,
{
    lemma_folds(case, v, 0, 0);
    lemma_folds(case, s, 0, 0);
    if n <= s.len() {
        lemma_folds(case, s, 0, n as int);
        assert(s.subrange(0, n as int) =~= s.take(n as int));
        assert(fold(case, s).subrange(0, n as int) =~= fold(case, s).take(n as int));
        lemma_folds(case, s.take(n as int), 0, 0);
        if n < v.len() {
            lemma_alike(s, v, case, n + 1);
        } else if fold(case, s.take(n as int)) != fold(case, v) {
            lemma_longer(s, v, case, n + 1);
        }
    }
}

/// No longer start is.
proof fn lemma_longer(s: Text, v: Text, case: Case, n: nat)
    requires
        case is Exact || case is Ascii,
        n > v.len(),
    ensures
        formal::alike(s, v, case, n) is None,
    decreases s.len() + 1 - n,
{
    if n <= s.len() {
        lemma_folds(case, v, 0, 0);
        lemma_folds(case, s.take(n as int), 0, 0);
        lemma_longer(s, v, case, n + 1);
    }
}

} // verus!

/// The text with a value for each occurrence of another, or for the first;
/// `None` where the letter case takes Unicode's tables.
#[verus_spec(r =>
    ensures
        r is None ==> case is Simple || case is Full,
        r matches Some(r) ==> r@ == formal::swapped(s@, what@, new@, case, first),
)]
pub(crate) fn swapped(
    s: &[char],
    what: &[char],
    new: &[char],
    case: Case,
    first: bool,
) -> Option<Vec<char>> {
    let (plain, wanted) = (folded(case, s)?, folded(case, what)?);
    let mut out: Vec<char> = Vec::new();
    if what.is_empty() {
        more(&mut out, s, 0, s.len());
        proof! { assert(out@ =~= s@); }
        return Some(out);
    }
    let mut from: usize = 0;
    proof! {
        lemma_folds(case, s@, 0, 0);
        lemma_folds(case, what@, 0, 0);
        assert(s@.skip(0) =~= s@);
        assert(new@.subrange(0, new@.len() as int) =~= new@);
        let all = formal::swapped(s@, what@, new@, case, first);
        assert(Seq::<char>::empty() + all =~= all);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            case is Exact || case is Ascii,
            from <= s@.len(),
            what@.len() > 0,
            plain@ == fold(case, s@),
            plain@.len() == s@.len(),
            wanted@ == fold(case, what@),
            wanted@.len() == what@.len(),
            new@.subrange(0, new@.len() as int) == new@,
            out@ + formal::swapped(s@.skip(from as int), what@, new@, case, first)
                == formal::swapped(s@, what@, new@, case, first),
        decreases s@.len() - from,
    ))]
    while from < s.len() {
        proof_decl! { let ghost (was, rest) = (out@, s@.skip(from as int)); }
        proof! {
            lemma_folds(case, s@, from as int, s@.len() as int);
            assert(s@.subrange(from as int, s@.len() as int) =~= rest);
            assert(plain@.subrange(from as int, s@.len() as int) =~= plain@.skip(from as int));
            lemma_folds(case, rest, 0, 0);
            lemma_alike(rest, what@, case, 1);
        }
        if starts_at(plain.as_slice(), from, wanted.as_slice()) {
            more(&mut out, new, 0, new.len());
            from += what.len();
            proof! { assert(rest.skip(what@.len() as int) =~= s@.skip(from as int)); }
            if first {
                more(&mut out, s, from, s.len());
                proof! {
                    assert(s@.subrange(from as int, s@.len() as int) =~= s@.skip(from as int));
                    assert(out@ =~= was + (new@ + s@.skip(from as int)));
                }
                return Some(out);
            }
            proof! {
                let left = formal::swapped(s@.skip(from as int), what@, new@, case, first);
                assert(out@ + left =~= was + (new@ + left));
            }
        } else {
            out.push(s[from]);
            from += 1;
            proof! {
                assert(rest.skip(1) =~= s@.skip(from as int));
                let left = formal::swapped(s@.skip(from as int), what@, new@, case, first);
                assert(out@ + left =~= was + (seq![rest[0]] + left));
            }
        }
    }
    proof! { assert(out@ + s@.skip(from as int) =~= out@); }
    Some(out)
}
