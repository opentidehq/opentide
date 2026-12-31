//! What a character is in Unicode's tables, found by halving them, and the
//! letter case of texts (specs/mir.md, "Unicode").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, fold};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{
    self as formal, cased_after, cased_before, lowered, one_to_many, one_to_one,
};
use opentide_semantics::unicode::{Mapping, Property, WordBreak};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_semantics::words::Case;

use crate::matching::lower;
use crate::read::characters;

/// Whether a character has a property.
#[verus_spec(r =>
    ensures
        r == formal::has(p, c),
)]
pub(crate) fn has(p: Property, c: char) -> bool {
    let table = opentide_unicode::spans(p);
    let mut low: usize = 0;
    let mut high = table.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= high <= table@.len(),
            opentide_unicode::apart(table@),
            forall|i: int| 0 <= i < low ==> (#[trigger] table@[i]).1 < c,
            forall|i: int| high <= i < table@.len() ==> c < (#[trigger] table@[i]).0,
            forall|c: char| #[trigger] formal::has(p, c) <==> exists|i: int|
                0 <= i < table@.len() && (#[trigger] table@[i]).0 <= c <= table@[i].1,
        decreases high - low,
    ))]
    while low < high {
        let mid = low + (high - low) / 2;
        let (first, last) = table[mid];
        proof! { assert(table@[mid as int].0 <= table@[mid as int].1); }
        if c < first {
            high = mid;
        } else if last < c {
            low = mid + 1;
        } else {
            return true;
        }
    }
    false
}

/// A character's `Word_Break`.
#[verus_spec(r =>
    ensures
        r == formal::word_break(c),
)]
pub(crate) fn word_break(c: char) -> WordBreak {
    let table = opentide_unicode::breaks();
    let mut low: usize = 0;
    let mut high = table.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= high <= table@.len(),
            forall|i: int| 0 <= i < table@.len() ==> (#[trigger] table@[i]).0 <= table@[i].1,
            forall|i: int, j: int| 0 <= i < j < table@.len()
                ==> (#[trigger] table@[i]).1 < (#[trigger] table@[j]).0,
            forall|i: int| 0 <= i < low ==> (#[trigger] table@[i]).1 < c,
            forall|i: int| high <= i < table@.len() ==> c < (#[trigger] table@[i]).0,
            forall|i: int, c: char| 0 <= i < table@.len() && (#[trigger] table@[i]).0 <= c
                <= table@[i].1 ==> #[trigger] formal::word_break(c) == table@[i].2,
            forall|c: char| #[trigger] formal::word_break(c) is Other || exists|i: int|
                0 <= i < table@.len() && (#[trigger] table@[i]).0 <= c <= table@[i].1,
        decreases high - low,
    ))]
    while low < high {
        let mid = low + (high - low) / 2;
        let (first, last, kind) = table[mid];
        proof! { assert(table@[mid as int].0 <= table@[mid as int].1); }
        if c < first {
            high = mid;
        } else if last < c {
            low = mid + 1;
        } else {
            return kind;
        }
    }
    WordBreak::Other
}

/// A character's `General_Category`.
#[verus_spec(r =>
    ensures
        r == formal::category(c),
)]
pub fn category(c: char) -> (char, char) {
    let table = opentide_unicode::categories();
    let mut low: usize = 0;
    let mut high = table.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= high <= table@.len(),
            forall|i: int| 0 <= i < table@.len() ==> (#[trigger] table@[i]).0 <= table@[i].1,
            forall|i: int, j: int| 0 <= i < j < table@.len()
                ==> (#[trigger] table@[i]).1 < (#[trigger] table@[j]).0,
            forall|i: int| 0 <= i < low ==> (#[trigger] table@[i]).1 < c,
            forall|i: int| high <= i < table@.len() ==> c < (#[trigger] table@[i]).0,
            forall|i: int, c: char| 0 <= i < table@.len() && (#[trigger] table@[i]).0 <= c
                <= table@[i].1 ==> #[trigger] formal::category(c) == table@[i].2,
            forall|c: char| #[trigger] formal::category(c) == ('C', 'n') || exists|i: int|
                0 <= i < table@.len() && (#[trigger] table@[i]).0 <= c <= table@[i].1,
        decreases high - low,
    ))]
    while low < high {
        let mid = low + (high - low) / 2;
        let (first, last, kind) = table[mid];
        proof! { assert(table@[mid as int].0 <= table@[mid as int].1); }
        if c < first {
            high = mid;
        } else if last < c {
            low = mid + 1;
        } else {
            return kind;
        }
    }
    ('C', 'n')
}

/// The characters that are folded to the same one as this.
#[verus_spec(r =>
    ensures
        forall|x: char| r@.contains(x) <==> #[trigger] formal::simple_fold(x) == formal::simple_fold(c),
)]
pub(crate) fn fellows(c: char) -> Vec<char> {
    proof! { reveal(formal::simple_fold); }
    let to = one(Mapping::Fold, c);
    let table = opentide_unicode::unfolded();
    let mut out: Vec<char> = Vec::new();
    // What it is folded to is a fellow, as long as that is folded to itself.
    if one(Mapping::Fold, to) == to {
        out.push(to);
        proof! { assert(out@[0] == to); }
    }
    let mut low: usize = 0;
    let mut high = table.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= high <= table@.len(),
            forall|i: int, j: int| 0 <= i < j < table@.len()
                ==> (#[trigger] table@[i]).0 <= (#[trigger] table@[j]).0,
            forall|i: int| 0 <= i < low ==> (#[trigger] table@[i]).0 < to,
            forall|i: int| high <= i < table@.len() ==> to <= (#[trigger] table@[i]).0,
        decreases high - low,
    ))]
    while low < high {
        let mid = low + (high - low) / 2;
        let (key, _) = table[mid];
        proof! { assert(table@[mid as int].0 == key); }
        if key < to {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    proof_decl! { let ghost start = low; }
    let mut i = low;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= i <= table@.len(),
            forall|j: int| start <= j < i ==> out@.contains((#[trigger] table@[j]).1),
            forall|i: int| start <= i < table@.len() ==> to <= (#[trigger] table@[i]).0,
            to == one_to_one(Mapping::Fold, c),
            one_to_one(Mapping::Fold, to) == to ==> out@.contains(to),
            forall|x: char| #[trigger] out@.contains(x) ==> one_to_one(Mapping::Fold, x) == to,
            forall|i: int, j: int| 0 <= i < j < table@.len()
                ==> (#[trigger] table@[i]).0 <= (#[trigger] table@[j]).0,
            forall|i: int| 0 <= i < start ==> (#[trigger] table@[i]).0 < to,
            forall|i: int| 0 <= i < table@.len()
                ==> formal::simple(Mapping::Fold, (#[trigger] table@[i]).1) == Some(table@[i].0),
        decreases table@.len() - i,
    ))]
    while i < table.len() && table[i].0 == to {
        let (_, from) = table[i];
        proof! { assert(table@[i as int].0 == to && table@[i as int].1 == from); }
        proof_decl! { let ghost before = out@; }
        out.push(from);
        proof! {
            assert(out@[before.len() as int] == from);
            assert forall|x: char| #[trigger] before.contains(x) implies out@.contains(x) by {
                let k = choose|k: int| 0 <= k < before.len() && before[k] == x;
                assert(out@[k] == x);
            }
            assert forall|x: char| #[trigger] out@.contains(x) implies one_to_one(
                Mapping::Fold,
                x,
            ) == to by {
                let k = choose|k: int| 0 <= k < out@.len() && out@[k] == x;
                if k < before.len() {
                    assert(before[k] == x);
                    assert(before.contains(x));
                }
            }
        }
        i += 1;
    }
    proof! {
        assert forall|x: char| one_to_one(Mapping::Fold, x) == to implies #[trigger] out@.contains(x) by {
            if formal::simple(Mapping::Fold, x) is Some {
                let j = choose|j: int| 0 <= j < table@.len() && (#[trigger] table@[j]).1 == x;
                assert(table@[j].0 == to);
                if j >= i {
                    assert(table@[i as int].0 <= table@[j].0);
                }
            }
        }
    }
    out
}

/// Whether a character is found under another letter case, in ASCII or in Unicode's
/// simple folding: some other character is folded to the same one.
#[verus_spec(r =>
    ensures
        !r ==> forall|x: char| #[trigger] formal::simple_fold(x) == formal::simple_fold(c) ==> x == c,
        !r ==> forall|x: char| #[trigger] ascii_lower(x) == ascii_lower(c) ==> x == c,
)]
pub fn has_case(c: char) -> bool {
    if c.is_ascii_alphabetic() {
        return true;
    }
    let all = fellows(c);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] all@[j] == c,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i] != c {
            return true;
        }
        i += 1;
    }
    proof! {
        assert forall|x: char| #[trigger] formal::simple_fold(x) == formal::simple_fold(c) implies x == c by {
            assert(all@.contains(x));
        }
    }
    false
}

/// Whether the characters that ASCII takes for the same letter are those that
/// Unicode's simple folding does. Of the letters A to Z only K and S have another:
/// the Kelvin sign and the long s.
#[verus_spec(r =>
    ensures
        r ==> forall|x: char| (#[trigger] formal::simple_fold(x) == formal::simple_fold(c)) == (
            ascii_lower(x) == ascii_lower(c)),
)]
pub fn folds_as_ascii(c: char) -> bool {
    let (low, high) = (c.to_ascii_lowercase(), c.to_ascii_uppercase());
    let all = fellows(c);
    let (mut has_low, mut has_high) = (false, false);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] all@[j] == low || all@[j] == high,
            has_low ==> all@.contains(low),
            has_high ==> all@.contains(high),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let x = all[i];
        proof! { assert(all@[i as int] == x); }
        if x == low {
            has_low = true;
        }
        if x == high {
            has_high = true;
        }
        if x != low && x != high {
            return false;
        }
        i += 1;
    }
    has_low && has_high
}

/// The one character a character is mapped to, or itself.
#[verus_spec(r =>
    ensures
        r == one_to_one(m, c),
)]
pub fn one(m: Mapping, c: char) -> char {
    let table = opentide_unicode::singles(m);
    let mut low: usize = 0;
    let mut high = table.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= high <= table@.len(),
            forall|i: int, j: int| 0 <= i < j < table@.len()
                ==> (#[trigger] table@[i]).0 < (#[trigger] table@[j]).0,
            forall|i: int| 0 <= i < low ==> (#[trigger] table@[i]).0 < c,
            forall|i: int| high <= i < table@.len() ==> c < (#[trigger] table@[i]).0,
            forall|i: int| 0 <= i < table@.len()
                ==> formal::simple(m, (#[trigger] table@[i]).0) == Some(table@[i].1),
            forall|c: char| #[trigger] formal::simple(m, c) is Some ==> exists|i: int|
                0 <= i < table@.len() && (#[trigger] table@[i]).0 == c,
        decreases high - low,
    ))]
    while low < high {
        let mid = low + (high - low) / 2;
        let (from, to) = table[mid];
        proof! { assert(table@[mid as int].0 == from); }
        if c == from {
            return to;
        }
        if c < from {
            high = mid;
        } else {
            low = mid + 1;
        }
    }
    c
}

/// The text it is mapped to whatever the language, where that is another.
#[verus_spec(r =>
    ensures
        match r {
            Some(to) => formal::special(m, c) == Some(to@),
            None => formal::special(m, c) is None,
        },
)]
fn special(m: Mapping, c: char) -> Option<&'static str> {
    let table = opentide_unicode::several(m);
    let mut low: usize = 0;
    let mut high = table.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= high <= table@.len(),
            forall|i: int, j: int| 0 <= i < j < table@.len()
                ==> (#[trigger] table@[i]).0 < (#[trigger] table@[j]).0,
            forall|i: int| 0 <= i < low ==> (#[trigger] table@[i]).0 < c,
            forall|i: int| high <= i < table@.len() ==> c < (#[trigger] table@[i]).0,
            forall|i: int| 0 <= i < table@.len()
                ==> formal::special(m, (#[trigger] table@[i]).0) == Some(table@[i].1@),
            forall|c: char| #[trigger] formal::special(m, c) is Some ==> exists|i: int|
                0 <= i < table@.len() && (#[trigger] table@[i]).0 == c,
        decreases high - low,
    ))]
    while low < high {
        let mid = low + (high - low) / 2;
        let (from, to) = table[mid];
        proof! { assert(table@[mid as int].0 == from); }
        if c == from {
            return Some(to);
        }
        if c < from {
            high = mid;
        } else {
            low = mid + 1;
        }
    }
    None
}

/// Puts a character's full mapping behind a text.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + one_to_many(m, c),
)]
fn push_mapped(out: &mut Vec<char>, m: Mapping, c: char) {
    match special(m, c) {
        None => {
            out.push(one(m, c));
            proof! { assert(out@ =~= old(out)@ + seq![one_to_one(m, c)]); }
        }
        Some(to) => {
            let to = characters(to);
            let mut i: usize = 0;
            proof! { assert(out@ =~= old(out)@ + to@.take(0)); }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= to@.len(),
                    out@ == old(out)@ + to@.take(i as int),
                decreases to@.len() - i,
            ))]
            while i < to.len() {
                out.push(to[i]);
                i += 1;
                proof! { assert(out@ =~= old(out)@ + to@.take(i as int)); }
            }
            proof! { assert(to@.take(i as int) =~= to@); }
        }
    }
}

verus! {

/// What a character is folded to.
pub open(crate) spec fn fold_one(case: Case, c: char) -> Text {
    match case {
        Case::Exact => seq![c],
        Case::Ascii => seq![ascii_lower(c)],
        Case::Simple => seq![formal::simple_fold(c)],
        Case::Full => formal::full_fold(c),
    }
}

/// A text with one more character is folded to one with what that is folded to.
pub(crate) proof fn lemma_fold_push(case: Case, s: Text, c: char)
    ensures
        fold(case, s.push(c)) == fold(case, s) + fold_one(case, c),
        fold(case, Seq::empty()) == Seq::<char>::empty(),
{
    let none = Seq::<char>::empty();
    match case {
        Case::Exact => {
            assert(s.push(c) =~= s + seq![c]);
        },
        Case::Full => {
            let of = |c: char| formal::full_fold(c);
            assert(s.push(c).map_values(of) =~= s.map_values(of).push(of(c)));
            s.map_values(of).lemma_flatten_push(of(c));
            assert(none.map_values(of) =~= Seq::empty());
        },
        _ => {
            assert(fold(case, s.push(c)) =~= fold(case, s) + fold_one(case, c));
        },
    }
    assert(fold(case, none) =~= none);
}

/// Two texts are folded one behind the other.
pub(crate) proof fn lemma_fold_add(case: Case, a: Text, b: Text)
    ensures
        fold(case, a + b) == fold(case, a) + fold(case, b),
    decreases b.len(),
{
    if b.len() == 0 {
        lemma_fold_push(case, a, 'a');
        assert(a + b =~= a);
        assert(b =~= Seq::empty());
        assert(fold(case, a) + fold(case, b) =~= fold(case, a));
    } else {
        let rest = b.drop_last();
        lemma_fold_add(case, a, rest);
        lemma_fold_push(case, a + rest, b.last());
        lemma_fold_push(case, rest, b.last());
        assert((a + rest).push(b.last()) =~= a + b);
        assert(rest.push(b.last()) =~= b);
        assert((fold(case, a) + fold(case, rest)) + fold_one(case, b.last()) =~= fold(case, a) + (
        fold(case, rest) + fold_one(case, b.last())));
    }
}

} // verus!

/// Puts what a character is folded to behind a text.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + fold_one(case, c),
)]
pub(crate) fn push_folded(out: &mut Vec<char>, case: Case, c: char) {
    proof! {
        reveal(formal::simple_fold);
        reveal(formal::full_fold);
    }
    match case {
        Case::Exact => out.push(c),
        Case::Ascii => out.push(lower(c)),
        Case::Simple => out.push(one(Mapping::Fold, c)),
        Case::Full => push_mapped(out, Mapping::Fold, c),
    }
    proof! { assert(out@ =~= old(out)@ + fold_one(case, c)); }
}

/// "Letter case: as written; A–Z only; Unicode simple or full case folding."
#[verus_spec(r =>
    ensures
        r@ == fold(case, s@),
)]
pub(crate) fn folded(case: Case, s: &[char]) -> Vec<char> {
    let mut all: Vec<char> = Vec::with_capacity(s.len());
    let mut i: usize = 0;
    proof! {
        lemma_fold_push(case, s@, 'a');
        assert(s@.take(0) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            all@ == fold(case, s@.take(i as int)),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        push_folded(&mut all, case, s[i]);
        proof! {
            lemma_fold_push(case, s@.take(i as int), s@[i as int]);
            assert(s@.take(i as int).push(s@[i as int]) =~= s@.take(i + 1));
        }
        i += 1;
    }
    proof! { assert(s@.take(i as int) =~= s@); }
    all
}

/// Whether a cased letter stands before a place, with none but case-ignorable
/// characters between.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        r == exists|j: int| #[trigger] cased_before(s@, at as int, j),
)]
fn follows_cased(s: &[char], at: usize) -> bool {
    let mut i = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= at <= s@.len(),
            forall|k: int| i <= k < at ==> formal::has(Property::CaseIgnorable, #[trigger] s@[k]),
            forall|j: int| #[trigger] cased_before(s@, at as int, j) ==> j < i,
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        if has(Property::Cased, s[i]) {
            proof! { assert(cased_before(s@, at as int, i as int)); }
            return true;
        }
        if !has(Property::CaseIgnorable, s[i]) {
            proof! {
                assert forall|j: int| #[trigger] cased_before(s@, at as int, j) implies false by {
                    assert(j <= i);
                    if j < i {
                        assert(formal::has(Property::CaseIgnorable, s@[i as int]));
                    }
                }
            }
            return false;
        }
    }
    false
}

/// Whether one stands behind it so.
#[verus_spec(r =>
    requires
        at < s@.len(),
    ensures
        r == exists|j: int| #[trigger] cased_after(s@, at as int, j),
)]
fn leads_to_cased(s: &[char], at: usize) -> bool {
    let many = s.len();
    let mut i = at + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at < i <= many,
            many == s@.len(),
            forall|k: int| at < k < i ==> formal::has(Property::CaseIgnorable, #[trigger] s@[k]),
            forall|j: int| #[trigger] cased_after(s@, at as int, j) ==> j >= i,
        decreases many - i,
    ))]
    while i < many {
        if has(Property::Cased, s[i]) {
            proof! { assert(cased_after(s@, at as int, i as int)); }
            return true;
        }
        if !has(Property::CaseIgnorable, s[i]) {
            proof! {
                assert forall|j: int| #[trigger] cased_after(s@, at as int, j) implies false by {
                    if j > i {
                        assert(formal::has(Property::CaseIgnorable, s@[i as int]));
                    }
                }
            }
            return false;
        }
        i += 1;
    }
    false
}

/// A text in Unicode's lower case, or in its upper case.
#[verus_spec(r =>
    ensures
        r@ == if upper {
            formal::unicode_upper(s@, full)
        } else {
            formal::unicode_lower(s@, full)
        },
)]
pub fn cased(s: &[char], full: bool, upper: bool) -> Vec<char> {
    proof! {
        reveal(formal::unicode_upper);
        reveal(formal::unicode_lower);
    }
    let m = if upper {
        Mapping::Upper
    } else {
        Mapping::Lower
    };
    let mut out: Vec<char> = Vec::with_capacity(s.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost each = Seq::new(
            s@.len(),
            |i: int| if upper {
                one_to_many(m, s@[i])
            } else {
                lowered(s@, i)
            },
        );
    }
    proof! {
        assert(each.take(0) =~= Seq::empty());
        assert(each.take(0).flatten() =~= Seq::<char>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            m == if upper { Mapping::Upper } else { Mapping::Lower },
            each == Seq::new(
                s@.len(),
                |i: int| if upper { one_to_many(m, s@[i]) } else { lowered(s@, i) },
            ),
            full ==> out@ == each.take(i as int).flatten(),
            !full ==> out@.len() == i && forall|k: int| 0 <= k < i
                ==> #[trigger] out@[k] == one_to_one(m, s@[k]),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        let c = s[i];
        proof_decl! { let ghost was = out@; }
        if !full {
            out.push(one(m, c));
        } else if !upper && c == 'Σ' && follows_cased(s, i) && !leads_to_cased(s, i) {
            out.push('ς');
            proof! { assert(out@ =~= was + each[i as int]); }
        } else {
            push_mapped(&mut out, m, c);
        }
        proof! {
            if full {
                assert(out@ == was + each[i as int]);
                each.take(i as int).lemma_flatten_push(each[i as int]);
                assert(each.take(i as int).push(each[i as int]) =~= each.take(i + 1));
            }
        }
        i += 1;
    }
    proof! {
        assert(each.take(i as int) =~= each);
        if full && upper {
            assert(each =~= s@.map_values(|c: char| one_to_many(Mapping::Upper, c)));
        } else if full {
            assert(each =~= Seq::new(s@.len(), |i: int| lowered(s@, i)));
        } else {
            assert(out@ =~= s@.map_values(|c: char| one_to_one(m, c)));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{folds_as_ascii, has_case};

    #[test]
    fn a_character_has_a_case_where_another_folds_to_it() {
        for c in ['a', 'Z', 'k', 'é', 'Σ', 'ß', 'ſ', '\u{212a}'] {
            assert!(has_case(c), "{c:?}");
        }
        for c in ['1', '-', ' ', '中', 'ا', 'ª'] {
            assert!(!has_case(c), "{c:?}");
        }
    }

    #[test]
    fn only_k_and_s_fold_to_more_in_unicode_than_in_ascii() {
        for c in '\0'..='\x7f' {
            assert_eq!(folds_as_ascii(c), !"kKsS".contains(c), "{c:?}");
        }
        for (c, alike) in [('é', false), ('中', true), ('\u{212a}', false)] {
            assert_eq!(folds_as_ascii(c), alike, "{c:?}");
        }
    }
}
