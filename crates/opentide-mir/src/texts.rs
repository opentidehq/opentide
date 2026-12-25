//! Lengths, parts and replacements of texts (specs/mir.md, "Functions").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::function as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{find, fold, joined, split as formal_split, starts};
use opentide_semantics::unicode::Property;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_space;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_semantics::words::{Case, TextUnit};

use crate::matching::starts_at;
use crate::unicode::{folded, has, push_folded};
#[cfg(verus_keep_ghost)]
use crate::unicode::{lemma_fold_add, lemma_fold_push};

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

/// What trimming takes away.
#[verus_verify]
#[derive(Clone, Copy)]
pub(crate) enum Trimmed<'a> {
    /// These characters.
    Chars(&'a [char]),
    /// Unicode's white space.
    Space,
}

/// Whether it takes a character away.
#[verus_spec(r =>
    ensures
        r == cut_of(of)(c),
)]
fn is_cut(of: Trimmed<'_>, c: char) -> bool {
    proof! { reveal(unicode_space); }
    match of {
        Trimmed::Chars(chars) => is_one(c, chars),
        Trimmed::Space => has(Property::Space, c),
    }
}

verus! {

/// Whether trimming takes a character away.
pub open(crate) spec fn cut_of(of: Trimmed) -> spec_fn(char) -> bool {
    match of {
        Trimmed::Chars(chars) => |c: char| chars@.contains(c),
        Trimmed::Space => |c: char| unicode_space(c),
    }
}

} // verus!

/// Without some characters at the start.
#[verus_spec(r =>
    ensures
        r@ == formal::trimmed_start(s@, cut_of(of)),
)]
pub(crate) fn trimmed_start(s: &[char], of: Trimmed<'_>) -> Vec<char> {
    let mut from: usize = 0;
    proof! { assert(s@.skip(0) =~= s@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= s@.len(),
            formal::trimmed_start(s@, cut_of(of))
                == formal::trimmed_start(s@.skip(from as int), cut_of(of)),
        ensures
            from == s@.len() || !cut_of(of)(s@[from as int]),
        decreases s@.len() - from,
    ))]
    while from < s.len() {
        if !is_cut(of, s[from]) {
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
        r@ == formal::trimmed_end(s@, cut_of(of)),
)]
pub(crate) fn trimmed_end(s: &[char], of: Trimmed<'_>) -> Vec<char> {
    let mut to = s.len();
    proof! { assert(s@.take(to as int) =~= s@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            to <= s@.len(),
            formal::trimmed_end(s@, cut_of(of))
                == formal::trimmed_end(s@.take(to as int), cut_of(of)),
        ensures
            to == 0 || !cut_of(of)(s@[to - 1]),
        decreases to,
    ))]
    while to > 0 {
        if !is_cut(of, s[to - 1]) {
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
pub(crate) proof fn lemma_find_rest(s: Text, v: Text, from: int, at: nat)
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

/// Where the characters of a text begin once it is folded: how long each of its
/// starts is then.
pub open(crate) spec fn are_places(case: Case, s: Text, places: Seq<usize>) -> bool {
    &&& places.len() == s.len() + 1
    &&& forall|i: int| 0 <= i <= s.len() ==> #[trigger] places[i] == fold(case, s.take(i)).len()
}

/// A part of a text, folded, is a part of the folded text.
proof fn lemma_part(case: Case, s: Text, places: Seq<usize>, from: int, to: int)
    requires
        are_places(case, s, places),
        0 <= from <= to <= s.len(),
    ensures
        places[from] <= places[to] <= fold(case, s).len(),
        fold(case, s.subrange(from, to)) == fold(case, s).subrange(
            places[from] as int,
            places[to] as int,
        ),
{
    let (a, b, c) = (s.take(from), s.subrange(from, to), s.skip(to));
    lemma_fold_add(case, a, b);
    lemma_fold_add(case, a + b, c);
    assert(a + b =~= s.take(to));
    assert(a + b + c =~= s);
    assert(fold(case, b) =~= fold(case, s).subrange(places[from] as int, places[to] as int));
}

/// No start of a text is a value, from a length on.
proof fn lemma_none(s: Text, v: Text, case: Case, n: nat)
    requires
        forall|m: int| n <= m <= s.len() ==> fold(case, #[trigger] s.take(m)) != fold(case, v),
    ensures
        formal::alike(s, v, case, n) is None,
    decreases s.len() + 1 - n,
{
    if n <= s.len() {
        assert(fold(case, s.take(n as int)) != fold(case, v));
        lemma_none(s, v, case, n + 1);
    }
}

} // verus!

/// A text folded, and where each of its characters begins then.
#[verus_spec(r =>
    ensures
        r.0@ == fold(case, s@),
        are_places(case, s@, r.1@),
)]
fn placed(case: Case, s: &[char]) -> (Vec<char>, Vec<usize>) {
    let mut all: Vec<char> = Vec::with_capacity(s.len());
    let mut places: Vec<usize> = Vec::with_capacity(s.len());
    let mut i: usize = 0;
    proof! {
        lemma_fold_push(case, s@, 'a');
        assert(s@.take(0) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            all@ == fold(case, s@.take(i as int)),
            places@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] places@[k] == fold(case, s@.take(k)).len(),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        places.push(all.len());
        push_folded(&mut all, case, s[i]);
        proof! {
            lemma_fold_push(case, s@.take(i as int), s@[i as int]);
            assert(s@.take(i as int).push(s@[i as int]) =~= s@.take(i + 1));
        }
        i += 1;
    }
    places.push(all.len());
    proof! { assert(s@.take(i as int) =~= s@); }
    (all, places)
}

/// How long the shortest part of a text from a place on is that is a value but
/// for letter case.
#[verus_spec(r =>
    requires
        from <= s@.len(),
        plain@ == fold(case, s@),
        are_places(case, s@, places@),
        wanted@ == fold(case, v@),
    ensures
        match r {
            Some(n) => formal::alike(s@.skip(from as int), v@, case, 1) == Some(n as nat)
                && 1 <= n <= s@.len() - from,
            None => formal::alike(s@.skip(from as int), v@, case, 1) is None,
        },
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract reads them")
)]
fn alike_at(
    s: &[char],
    v: &[char],
    case: Case,
    plain: &[char],
    places: &[usize],
    wanted: &[char],
    from: usize,
) -> Option<usize> {
    let size = s.len() - from;
    proof_decl! { let ghost rest = s@.skip(from as int); }
    proof! {
        assert forall|m: int| 0 <= m <= rest.len() implies {
            &&& places@[from as int] <= places@[from + m] <= plain@.len()
            &&& fold(case, #[trigger] rest.take(m)) == plain@.subrange(
                places@[from as int] as int, places@[from + m] as int)
        } by {
            assert(rest.take(m) =~= s@.subrange(from as int, from + m));
            lemma_part(case, s@, places@, from as int, from + m);
        }
        assert(rest.take(0) =~= Seq::empty());
    }
    let start = places[from];
    if !starts_at(plain, start, wanted) {
        proof! {
            assert forall|m: int| 1 <= m <= rest.len() implies fold(case, #[trigger] rest.take(m))
                != fold(case, v@) by {
                if fold(case, rest.take(m)) == wanted@ {
                    let after = plain@.skip(start as int);
                    assert(after.take(wanted@.len() as int) =~= wanted@);
                }
            }
            lemma_none(rest, v@, case, 1);
        }
        return None;
    }
    proof! {
        assert(plain@.skip(start as int).take(wanted@.len() as int) =~= plain@.subrange(
            start as int, start + wanted@.len()));
    }
    let mut n: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= n <= size + 1,
            size == s@.len() - from,
            size < usize::MAX,
            rest == s@.skip(from as int),
            places@.len() == s@.len() + 1,
            start == places@[from as int],
            start + wanted@.len() <= plain@.len(),
            wanted@ == fold(case, v@),
            wanted@ == plain@.subrange(start as int, start + wanted@.len()),
            plain@ == fold(case, s@),
            are_places(case, s@, places@),
            formal::alike(rest, v@, case, 1) == formal::alike(rest, v@, case, n as nat),
        decreases size + 1 - n,
    ))]
    while n <= size {
        proof! {
            assert(rest.take(n as int) =~= s@.subrange(from as int, from + n));
            lemma_part(case, s@, places@, from as int, from + n);
            assert(fold(case, rest.take(n as int)).len() == places@[from + n] - start);
        }
        let part = places[from + n] - start;
        if part == wanted.len() {
            return Some(n);
        }
        if part > wanted.len() {
            // It only grows.
            proof! {
                assert forall|m: int| n <= m <= rest.len() implies fold(
                    case, #[trigger] rest.take(m)) != fold(case, v@) by {
                    assert(rest.take(m) =~= s@.subrange(from as int, from + m));
                    lemma_part(case, s@, places@, from as int, from + m);
                    lemma_part(case, s@, places@, from + n, from + m);
                }
                lemma_none(rest, v@, case, n as nat);
            }
            return None;
        }
        n += 1;
    }
    None
}

/// The text with a value for each occurrence of another, or for the first.
#[verus_spec(r =>
    ensures
        r@ == formal::swapped(s@, what@, new@, case, first),
)]
pub(crate) fn swapped(
    s: &[char],
    what: &[char],
    new: &[char],
    case: Case,
    first: bool,
) -> Vec<char> {
    let mut out: Vec<char> = Vec::new();
    if what.is_empty() {
        more(&mut out, s, 0, s.len());
        proof! { assert(out@ =~= s@); }
        return out;
    }
    let (plain, places) = placed(case, s);
    let wanted = folded(case, what);
    let mut from: usize = 0;
    proof! {
        assert(s@.skip(0) =~= s@);
        assert(new@.subrange(0, new@.len() as int) =~= new@);
        let all = formal::swapped(s@, what@, new@, case, first);
        assert(Seq::<char>::empty() + all =~= all);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= s@.len(),
            what@.len() > 0,
            plain@ == fold(case, s@),
            are_places(case, s@, places@),
            wanted@ == fold(case, what@),
            new@.subrange(0, new@.len() as int) == new@,
            out@ + formal::swapped(s@.skip(from as int), what@, new@, case, first)
                == formal::swapped(s@, what@, new@, case, first),
        decreases s@.len() - from,
    ))]
    while from < s.len() {
        proof_decl! { let ghost (was, rest) = (out@, s@.skip(from as int)); }
        let found = alike_at(
            s,
            what,
            case,
            plain.as_slice(),
            places.as_slice(),
            wanted.as_slice(),
            from,
        );
        if let Some(n) = found {
            more(&mut out, new, 0, new.len());
            from += n;
            proof! { assert(rest.skip(n as int) =~= s@.skip(from as int)); }
            if first {
                more(&mut out, s, from, s.len());
                proof! {
                    assert(s@.subrange(from as int, s@.len() as int) =~= s@.skip(from as int));
                    assert(out@ =~= was + (new@ + s@.skip(from as int)));
                }
                return out;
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
    out
}
