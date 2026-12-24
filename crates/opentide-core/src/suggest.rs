//! "Did you mean" suggestions: the allowed value a mistyped one most likely
//! means.
//!
//! One rule for every caller (vocabulary values, configuration choices, CLI
//! commands and options), so the editor, `validate` and the CLI never suggest
//! different things for the same typo:
//!
//! 1. **The same word wins outright.** A candidate equal to the value once
//!    case, whitespace, `-` and `_` are ignored (`AMBER` → `amber`,
//!    `localised_incident` → `Localised incident`) is the answer
//!    (`docs/internal/cli-experience.md`, "Forgiving input").
//! 2. **Otherwise the fewest edits.** The optimal string alignment distance
//!    ([`strsim::osa_distance`]: insertions, deletions, substitutions and
//!    transpositions of adjacent characters, each one edit) between the
//!    lower-cased spellings, counted in characters. A candidate qualifies when
//!    it is at most [`max_edits`] away (a third of the length, at least one
//!    edit: the bound rustc uses for its own suggestions), measured twice: over
//!    the whole value, and over the words that hold the part that differs
//!    once the prefix and suffix both spellings share are set aside. A typo
//!    is a few edits in one word, adjacent or not (`SecurityEve` →
//!    `SecurityEvent`, two letters cut); a different word is many, and
//!    sharing ` incident` with it does not make `Big incident` a typo of
//!    `Minor incident` (`big`/`minor`: four edits in a five-letter word).
//!    A caller with its own bound ([`closest_within`], [`ranked`]) caps both.
//! 3. **Ties** go to the candidate whose start matches best
//!    ([`strsim::jaro_winkler`]), then to the one that sorts first, so the
//!    result never depends on the order the candidates came in.
//!
//! [`best`] applies rules 1 and 3, with the fewest edits between them, and no
//! bound: for a check whose own threshold decides whether a near miss is
//! reported at all.
//!
//! This is deliberately an edit distance, not a ratio of matching blocks
//! (`difflib.get_close_matches`): such a ratio suggests unrelated words that
//! share letters (`Big incident` → `Substantial incident`).
//!
//! Proved with Verus (#2609): the bag distance ([`bag_distance`], and the
//! counts one value keeps for many candidates) is the characters one spelling
//! has that the other lacks, and never more than the optimal string alignment
//! distance (`lemma_bag_le_osa`); a shared prefix and suffix change neither
//! (`lemma_bag_cut`). [`Candidates::ranked`] keeps a candidate exactly when
//! its per-candidate screen does, and the screen's cuts (the difference in
//! length, the bag distance) only drop a candidate whose distance between the
//! middles is past the bound. The tie order is total over candidates of
//! distinct texts (`lemma_order`), so sorting by it puts them in one order
//! whatever order they came in. `strsim`'s distance, `f64::total_cmp`,
//! `str`'s order and `Chars::as_str` are trusted, and the bound from the
//! words is taken as given (`docs/internal/proofs.md`).

use std::cmp::Ordering;

#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::{compare, lex, total_key};
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

/// The most edits a candidate may be from a value of `len` characters and
/// still be suggested: a third of the length, at least one.
#[verus_spec(r => ensures r >= 1, r == (if len < 3 { 3 } else { len }) / 3)]
pub fn max_edits(len: usize) -> usize {
    len.max(3) / 3
}

/// `value` without case, whitespace, `-` or `_`: two spellings that fold to
/// the same string are the same word.
pub fn fold(value: &str) -> String {
    value
        .chars()
        .filter(|c| !c.is_whitespace() && *c != '-' && *c != '_')
        .flat_map(char::to_lowercase)
        .collect()
}

/// The candidate `value` most likely means, if any is close enough
/// ([`max_edits`]).
pub fn closest<'a>(value: &str, candidates: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    suggestions(value, candidates, 1).into_iter().next()
}

/// The candidate `value` most likely means, within `edits` edits.
pub fn closest_within<'a>(
    value: &str,
    candidates: impl IntoIterator<Item = &'a str>,
    edits: usize,
) -> Option<&'a str> {
    ranked(value, candidates, edits, 1).into_iter().next()
}

/// Up to `limit` candidates `value` may mean, best first ([`max_edits`]).
pub fn suggestions<'a>(
    value: &str,
    candidates: impl IntoIterator<Item = &'a str>,
    limit: usize,
) -> Vec<&'a str> {
    ranked(value, candidates, max_edits(value.chars().count()), limit)
}

/// Up to `limit` candidates within `edits` edits of `value`, best first.
/// A candidate equal to `value` once folded ([`fold`]) qualifies whatever
/// `edits` is, and ranks before every other.
pub fn ranked<'a>(
    value: &str,
    candidates: impl IntoIterator<Item = &'a str>,
    edits: usize,
    limit: usize,
) -> Vec<&'a str> {
    let candidates: Vec<&'a str> = candidates.into_iter().collect();
    Candidates::new(candidates.iter().copied())
        .ranked(value, edits, limit)
        .into_iter()
        .map(|index| candidates[index])
        .collect()
}

/// The candidate the shared order (rules 1 and 3, with the fewest edits
/// between) puts first, with no bound on the edits: for a check whose own
/// threshold decides whether a near miss is reported at all, and which only
/// needs this rule to choose among the candidates it accepted.
///
/// Whether a diagnostic is reported, and at what severity, is a contract
/// (plan §3, invariant 3), so a check that reports only near misses (an ECS
/// field, a CIM data model, a KQL column of a documented table) keeps its own
/// threshold; what it suggests comes from here, as everywhere else. `Some`
/// whenever `candidates` is not empty, even when the value itself is among
/// them.
pub fn best<'a>(value: &str, candidates: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    let lower = value.to_lowercase();
    let folded = fold(value);
    candidates
        .into_iter()
        .map(|candidate| {
            let other = candidate.to_lowercase();
            let (a, b) = middles(&lower, &other);
            Scored {
                candidate,
                index: 0,
                same_word: fold(candidate) == folded,
                distance: osa_distance(a, b),
                prefix: strsim::jaro_winkler(&lower, &other),
            }
        })
        .min_by(Scored::order)
        .map(|s| s.candidate)
}

/// Candidates prepared once (lower-cased, folded, measured) for many
/// lookups: a field's allowed values, checked for every value of a
/// workspace. Results are indices into the candidates as given.
#[derive(Debug, Clone, Default)]
pub struct Candidates {
    items: Vec<Prepared>,
}

#[derive(Debug, Clone)]
struct Prepared {
    index: usize,
    text: String,
    lower: String,
    folded: String,
    length: usize,
}

impl Candidates {
    /// Prepares `candidates`; a repeated one keeps its first index.
    pub fn new<'a>(candidates: impl IntoIterator<Item = &'a str>) -> Self {
        let mut seen = std::collections::HashSet::new();
        let items = candidates
            .into_iter()
            .enumerate()
            .filter(|(_, text)| seen.insert(*text))
            .map(|(index, text)| {
                let lower = text.to_lowercase();
                Prepared {
                    index,
                    text: text.to_owned(),
                    length: lower.chars().count(),
                    folded: fold(text),
                    lower,
                }
            })
            .collect();
        Self { items }
    }

    /// The index of the candidate `value` most likely means ([`max_edits`]).
    pub fn closest(&self, value: &str) -> Option<usize> {
        self.ranked(value, max_edits(value.chars().count()), 1)
            .into_iter()
            .next()
    }

    /// The indices of up to `limit` candidates within `edits` edits of
    /// `value`, best first ([`ranked`]).
    pub fn ranked(&self, value: &str, edits: usize, limit: usize) -> Vec<usize> {
        let folded = fold(value);
        let lower = value.to_lowercase();
        let length = lower.chars().count();
        // The value's letters, counted once for every candidate's bag
        // distance (ADR 0014, rule 1).
        let value_bag = Bag::new(&lower);
        let mut scored: Vec<Scored<'_>> = Vec::new();
        for item in &self.items {
            if item.text == value {
                continue;
            }
            let same_word = item.folded == folded;
            // The same word qualifies whatever its distance; any other only
            // within the bound (`screen`).
            let distance = if same_word {
                measure(&lower, &item.lower)
            } else {
                let Some(distance) = screen(
                    &lower,
                    length,
                    value_bag.as_ref(),
                    &item.lower,
                    item.length,
                    edits,
                ) else {
                    continue;
                };
                distance
            };
            scored.push(Scored {
                candidate: &item.text,
                index: item.index,
                same_word,
                distance,
                prefix: strsim::jaro_winkler(&lower, &item.lower),
            });
        }
        scored.sort_by(Scored::order);
        scored.into_iter().take(limit).map(|s| s.index).collect()
    }
}

/// `a` and `b` around the prefix and the suffix they share, cut by whole
/// characters.
struct Shared {
    /// The shared prefix's length in bytes.
    prefix: usize,
    /// The shared suffix's length in bytes, taken from what the prefix
    /// leaves, so the two never overlap.
    suffix: usize,
}

fn shared(a: &str, b: &str) -> Shared {
    let (x, y) = skip_prefix(a, b);
    let (middle, _) = skip_suffix(x, y);
    Shared {
        prefix: a.len() - x.len(),
        suffix: x.len() - middle.len(),
    }
}

/// The whole words of `a` and `b` that hold their differing part
/// ([`middles`]): the middles widened, through the shared prefix and suffix,
/// to the nearest whitespace on each side. A typo is bound by the length of
/// the word it is in, so `SecurityEve` (two letters cut from a thirteen-letter
/// name) is a typo of `SecurityEvent`, while `Big incident` is not one of
/// `Minor incident`: its differing word, `big`/`minor`, is too short for four
/// edits.
#[expect(
    clippy::string_slice,
    reason = "`shared` measures the prefix and the suffix in whole characters, and the cuts inside them follow or start at a whitespace character"
)]
fn words<'s>(a: &'s str, b: &'s str) -> (&'s str, &'s str) {
    let Shared { prefix, suffix } = shared(a, b);
    // The prefix and the suffix are the same text in both spellings.
    let start = a[..prefix]
        .char_indices()
        .rev()
        .find(|(_, c)| c.is_whitespace())
        .map_or(0, |(i, c)| i + c.len_utf8());
    let tail = &a[a.len() - suffix..];
    let end = suffix
        - tail
            .char_indices()
            .find(|(_, c)| c.is_whitespace())
            .map_or(suffix, |(i, _)| i);
    (&a[start..a.len() - end], &b[start..b.len() - end])
}

/// `strsim::osa_distance`: the optimal string alignment distance, counted in
/// characters.
#[must_use]
#[verus_verify(external_body)]
#[verus_spec(r => ensures r as int == osa(a@, b@))]
pub fn osa_distance(a: &str, b: &str) -> usize {
    strsim::osa_distance(a, b)
}

/// `a` and `b` after the prefix they share.
#[verus_spec(r =>
    ensures
        r.0@ == a@.skip(prefix_len(a@, b@) as int),
        r.1@ == b@.skip(prefix_len(a@, b@) as int),
)]
fn skip_prefix<'s>(a: &'s str, b: &'s str) -> (&'s str, &'s str) {
    let mut left = a.chars();
    let mut right = b.chars();
    proof_decl! { let ghost mut p = Seq::<char>::empty(); }
    proof! { assert(a@ == p + left.remaining()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a@ == p + left.remaining(),
            b@ == p + right.remaining(),
            prefix_len(a@, b@) == p.len() + prefix_len(left.remaining(), right.remaining()),
        decreases left.remaining().len(),
    ))]
    loop {
        let (rx, ry) = (left.as_str(), right.as_str());
        proof_decl! { let ghost (before_x, before_y) = (left.remaining(), right.remaining()); }
        match (left.next(), right.next()) {
            (Some(one), Some(other)) => {
                if one != other {
                    proof! { assert(prefix_len(before_x, before_y) == 0); }
                    proof! { assert(a@.skip(p.len() as int) =~= rx@); }
                    proof! { assert(b@.skip(p.len() as int) =~= ry@); }
                    return (rx, ry);
                }
                proof! {
                    assert(before_x =~= seq![one] + left.remaining());
                    assert(before_y =~= seq![one] + right.remaining());
                    assert(before_x.drop_first() =~= left.remaining());
                    assert(before_y.drop_first() =~= right.remaining());
                    assert(p + before_x =~= p.push(one) + left.remaining());
                    assert(p + before_y =~= p.push(one) + right.remaining());
                    p = p.push(one);
                };
            }
            _ => {
                proof! { assert(prefix_len(before_x, before_y) == 0); }
                proof! { assert(a@.skip(p.len() as int) =~= rx@); }
                proof! { assert(b@.skip(p.len() as int) =~= ry@); }
                return (rx, ry);
            }
        }
    }
}

/// `a` and `b` before the suffix they share.
#[verus_spec(r =>
    ensures
        r.0@ == a@.take(a@.len() - suffix_len(a@, b@)),
        r.1@ == b@.take(b@.len() - suffix_len(a@, b@)),
)]
fn skip_suffix<'s>(a: &'s str, b: &'s str) -> (&'s str, &'s str) {
    let mut left = a.chars();
    let mut right = b.chars();
    proof_decl! { let ghost mut s = Seq::<char>::empty(); }
    proof! { assert(a@ == left.remaining() + s); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a@ == left.remaining() + s,
            b@ == right.remaining() + s,
            suffix_len(a@, b@) == s.len() + suffix_len(left.remaining(), right.remaining()),
        decreases left.remaining().len(),
    ))]
    loop {
        let (rx, ry) = (left.as_str(), right.as_str());
        proof_decl! { let ghost (before_x, before_y) = (left.remaining(), right.remaining()); }
        match (left.next_back(), right.next_back()) {
            (Some(one), Some(other)) => {
                if one != other {
                    proof! { assert(suffix_len(before_x, before_y) == 0); }
                    proof! { assert(a@.take(a@.len() - s.len()) =~= rx@); }
                    proof! { assert(b@.take(b@.len() - s.len()) =~= ry@); }
                    return (rx, ry);
                }
                proof! {
                    assert(before_x =~= left.remaining().push(one));
                    assert(before_y =~= right.remaining().push(one));
                    assert(before_x.drop_last() =~= left.remaining());
                    assert(before_y.drop_last() =~= right.remaining());
                    assert(before_x + s =~= left.remaining() + (seq![one] + s));
                    assert(before_y + s =~= right.remaining() + (seq![one] + s));
                    s = seq![one] + s;
                };
            }
            _ => {
                proof! { assert(suffix_len(before_x, before_y) == 0); }
                proof! { assert(a@.take(a@.len() - s.len()) =~= rx@); }
                proof! { assert(b@.take(b@.len() - s.len()) =~= ry@); }
                return (rx, ry);
            }
        }
    }
}

/// What is left of `a` and `b` once the prefix and the suffix they share are
/// set aside: the part an edit has to change.
#[verus_spec(r => ensures (r.0@, r.1@) == mid(a@, b@), ends(a@, b@, r.0@, r.1@))]
fn middles<'s>(a: &'s str, b: &'s str) -> (&'s str, &'s str) {
    let (after_a, after_b) = skip_prefix(a, b);
    let r = skip_suffix(after_a, after_b);
    proof! {
        lemma_mid(a@, b@);
    }
    r
}

/// The number of characters of `s`.
#[verus_spec(r => ensures r == s@.len())]
fn char_count(s: &str) -> usize {
    let mut chars = s.chars();
    let mut count = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            count + chars.remaining().len() == s@.len(),
            s@.len() <= s.len(),
        ensures
            count == s@.len(),
        decreases chars.remaining().len(),
    ))]
    #[expect(
        clippy::while_let_loop,
        reason = "Verus has no `while let`: the loop carries its invariants"
    )]
    loop {
        match chars.next() {
            Some(_) => count += 1,
            None => break,
        }
    }
    count
}

/// `max_edits` of the whole words of `value` and `other` that hold their
/// middles (`words`).
#[verus_verify(external_body)]
#[verus_spec(r => ensures r as int == word_limit(value@, other@))]
fn word_bound(value: &str, other: &str) -> usize {
    let (wa, wb) = words(value, other);
    max_edits(wa.chars().count().max(wb.chars().count()))
}

/// The distance between `value` and `other` (lower-cased spellings), when it
/// is within the bound: the optimal string alignment distance between their
/// middles, `None` past `screen_bound`. The cheap cuts come first (the
/// difference in length, the bag distance), and each only drops a candidate
/// whose distance is past the bound (`lemma_osa_gap`, `lemma_bag_cut`).
#[verus_spec(r =>
    requires
        value_len == value@.len(),
        other_len == other@.len(),
        value_bag matches Some(bag) ==> bag.wf() && bag.spelling@ == value@,
    ensures
        r is None ==> osa(mid(value@, other@).0, mid(value@, other@).1) > screen_bound(
            value@,
            other@,
            edits as int,
        ),
        r matches Some(d) ==> d == osa(mid(value@, other@).0, mid(value@, other@).1) && d
            <= screen_bound(value@, other@, edits as int),
)]
fn screen(
    value: &str,
    value_len: usize,
    value_bag: Option<&Bag>,
    other: &str,
    other_len: usize,
    edits: usize,
) -> Option<usize> {
    proof_decl! { let ghost (ma, mb) = mid(value@, other@); }
    proof! {
        lemma_mid(value@, other@);
        lemma_bag_cut(value@, other@, ma, mb);
        lemma_osa_gap(ma, mb);
        let (p, s) = choose|p: Seq<char>, s: Seq<char>| value@ == p + ma + s && other@ == p + mb
            + s;
        assert(value@.len() == p.len() + ma.len() + s.len());
        assert(other@.len() == p.len() + mb.len() + s.len());
    }
    // The distance is at least the difference in length: skip the rest.
    #[expect(
        clippy::manual_abs_diff,
        reason = "vstd has no specification of `abs_diff`"
    )]
    let gap = if value_len >= other_len {
        value_len - other_len
    } else {
        other_len - value_len
    };
    if gap > edits {
        return None;
    }
    // Nor fewer than the characters one has that the other lacks, the same
    // over the whole spellings as over what lies between their shared prefix
    // and suffix: measured first, as most candidates of a near length stop
    // here, before the distance (most of what an unknown name cost).
    let bag = match value_bag {
        Some(counted) => counted.distance(other),
        None => bag_distance(value, other),
    };
    let past_edits = match bag {
        Some(d) => d > edits,
        None => false,
    };
    if past_edits {
        return None;
    }
    // A common prefix and suffix cost no edit: measure what lies between,
    // against a third of the words it falls in.
    let (a, b) = middles(value, other);
    let words = word_bound(value, other);
    let bound = if edits <= words { edits } else { words };
    let (len_a, len_b) = (char_count(a), char_count(b));
    #[expect(
        clippy::manual_abs_diff,
        reason = "vstd has no specification of `abs_diff`"
    )]
    let middle_gap = if len_a >= len_b {
        len_a - len_b
    } else {
        len_b - len_a
    };
    if middle_gap > bound {
        return None;
    }
    let past_bound = match bag {
        Some(d) => d > bound,
        None => false,
    };
    if past_bound {
        return None;
    }
    #[cfg(test)]
    tests::DISTANCES.with(|n| n.set(n.get() + 1));
    let distance = osa_distance(a, b);
    if distance > bound {
        return None;
    }
    Some(distance)
}

/// The distance between the middles of `value` and `other`, with no bound:
/// for a candidate that is the same word.
#[verus_spec(r => ensures r == osa(mid(value@, other@).0, mid(value@, other@).1))]
fn measure(value: &str, other: &str) -> usize {
    let (a, b) = middles(value, other);
    #[cfg(test)]
    tests::DISTANCES.with(|n| n.set(n.get() + 1));
    osa_distance(a, b)
}

/// `counts` with each ASCII character of `a` counted once more: a count
/// past `u32::MAX` included, as a count is as wide as a spelling's length.
#[verus_spec(
    requires
        a.is_ascii(),
        forall|k: int| 0 <= k < 128 ==> old(counts)@[k] + a@.len() <= usize::MAX,
    ensures
        forall|c: char|
            c <= '\u{7f}' ==> final(counts)@[c as int] == old(counts)@[c as int] + #[trigger] a@.to_multiset().count(
                c,
            ),
)]
fn add_letters(counts: &mut [usize; 128], a: &str) {
    proof_decl! { let ghost start = counts@; }
    let bytes = a.as_bytes();
    proof! {
        vstd::string::is_ascii_spec_bytes(a);
    }
    let mut at = 0;
    proof! {
        lemma_none_counted(a@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= bytes@.len() == a@.len(),
            bytes@ == Seq::new(a@.len(), |k: int| a@[k] as u8),
            vstd::utf8::is_ascii_chars(a@),
            forall|k: int| 0 <= k < 128 ==> start[k] + a@.len() <= usize::MAX,
            counts@.len() == 128,
            forall|c: char|
                c <= '\u{7f}' ==> counts@[c as int] == start[c as int] + #[trigger] a@.take(
                    at as int,
                ).to_multiset().count(c),
        decreases bytes.len() - at,
    ))]
    while at < bytes.len() {
        let slot = usize::from(bytes[at]);
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms,
                vstd::multiset::group_multiset_properties, vstd::seq_lib::group_to_multiset_ensures;

            let c = a@[at as int];
            assert(a@.take(at + 1) =~= a@.take(at as int).push(c));
            assert(slot == c as int);
            lemma_count_le(a@.take(at as int), c);
            assert(counts@[c as int] == start[c as int] + a@.take(at as int).to_multiset().count(c));
        }
        counts[slot] += 1;
        at += 1;
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms,
                vstd::multiset::group_multiset_properties, vstd::seq_lib::group_to_multiset_ensures;

            assert(a@.take(at as int) =~= a@.take(at - 1).push(a@[at - 1]));
        };
    }
    proof! { assert(a@.take(at as int) =~= a@); }
}

/// The characters `a` has that `b` lacks, or the reverse, whichever is more,
/// counting repeats: a lower bound of the edit distance, Levenshtein's or
/// the optimal string alignment's (an insertion or a deletion changes it by
/// one, a substitution by at most one, a transposition not at all), and far
/// cheaper to measure. `None` when either is not ASCII.
#[must_use]
#[verus_spec(r =>
    ensures
        r is Some <==> a.is_ascii() && b.is_ascii(),
        r matches Some(d) ==> d as int == bag(a@, b@),
)]
pub fn bag_distance(a: &str, b: &str) -> Option<usize> {
    if !a.is_ascii() || !b.is_ascii() {
        return None;
    }
    #[cfg(test)]
    tests::VALUES_COUNTED.with(|n| n.set(n.get() + 1));
    // The characters both share, counting repeats: `a` has `a.len() -
    // shared` the other lacks, and `b` has `b.len() - shared`. One pass over
    // each spelling, where summing all 128 counts cost more than the
    // spellings themselves on the short names it measures (ADR 0014). A
    // count is a `usize`, as no spelling holds more bytes than that.
    let (bytes_a, bytes_b) = (a.as_bytes(), b.as_bytes());
    proof! {
        vstd::string::is_ascii_spec_bytes(a);
        vstd::string::is_ascii_spec_bytes(b);
        assert(bytes_a@.len() == a@.len());
        assert(bytes_b@.len() == b@.len());
    }
    proof_decl! { let ghost (am, bs) = (a@.to_multiset(), b@); }
    let len_a = bytes_a.len();
    let mut counts = [0usize; 128];
    proof! { assert(counts@ =~= Seq::new(128, |k: int| 0usize)); }
    add_letters(&mut counts, a);
    proof! { assert(counted(counts@, am)); }
    let mut shared = 0usize;
    let mut at = 0;
    proof! {
        broadcast use vstd::multiset::group_multiset_axioms,
            vstd::multiset::group_multiset_properties, vstd::seq_lib::group_to_multiset_ensures;

        assert(bs.take(0) =~= Seq::<char>::empty());
        assert forall|c: char| c <= '\u{7f}' implies counts@[c as int] + #[trigger] am.intersection_with(
            bs.take(0).to_multiset(),
        ).count(c) == am.count(c) by {
            assert(am.intersection_with(bs.take(0).to_multiset()).count(c) == 0);
        }
        lemma_shared_bounded(am, bs.take(0).to_multiset());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= bytes_b@.len() == bs.len(),
            bs == b@,
            bytes_b@ == Seq::new(bs.len(), |k: int| bs[k] as u8),
            vstd::utf8::is_ascii_chars(bs),
            left_over(counts@, am, bs.take(at as int).to_multiset()),
            shared == shared_len(am, bs.take(at as int).to_multiset()),
        decreases bytes_b.len() - at,
    ))]
    while at < bytes_b.len() {
        let byte = bytes_b[at];
        let slot = usize::from(byte);
        proof_decl! { let ghost c = bs[at as int]; }
        proof_decl! { let ghost n = bs.take(at as int).to_multiset(); }
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms,
                vstd::multiset::group_multiset_properties, vstd::seq_lib::group_to_multiset_ensures;

            assert(bs.take(at + 1) =~= bs.take(at as int).push(c));
            assert(slot == c as int);
            assert(counts@[c as int] + am.intersection_with(n).count(c) == am.count(c));
            lemma_shared_bounded(am, n);
        }
        if counts[slot] > 0 {
            counts[slot] -= 1;
            shared += 1;
            proof! {
                broadcast use vstd::multiset::group_multiset_axioms,
                    vstd::multiset::group_multiset_properties;

                assert(am.intersection_with(n.insert(c)) =~= am.intersection_with(n).insert(c));
            };
        } else {
            proof! {
                broadcast use vstd::multiset::group_multiset_axioms,
                    vstd::multiset::group_multiset_properties;

                assert(am.intersection_with(n.insert(c)) =~= am.intersection_with(n));
            };
        }
        at += 1;
    }
    proof! {
        assert(bs.take(at as int) =~= bs);
        lemma_shared_bounded(am, bs.to_multiset());
        vstd::seq_lib::to_multiset_len(bs);
    }
    let longer = if len_a >= bytes_b.len() {
        len_a
    } else {
        bytes_b.len()
    };
    Some(longer - shared)
}

/// One spelling's letters, counted once, for its [`bag_distance`] to many
/// others: each measure copies the 128 counts instead of counting the
/// spelling again. `None` for a spelling that is not ASCII, or too long for
/// a count to fit a byte.
#[verus_verify]
struct Bag {
    counts: [u8; 128],
    len: usize,
    /// The spelling counted (ghost: the proofs read it).
    #[cfg(verus_keep_ghost_body)]
    spelling: Ghost<Seq<char>>,
}

#[verus_verify]
impl Bag {
    #[verus_spec(r =>
        ensures
            r is Some <==> a.is_ascii() && a@.len() <= 255,
            r matches Some(bag) ==> bag.wf() && bag.spelling@ == a@,
    )]
    fn new(a: &str) -> Option<Self> {
        let bytes = a.as_bytes();
        proof! {
            vstd::string::is_ascii_spec_bytes(a);
        }
        if !a.is_ascii() || bytes.len() > usize::from(u8::MAX) {
            return None;
        }
        #[cfg(test)]
        tests::VALUES_COUNTED.with(|n| n.set(n.get() + 1));
        let mut counts = [0u8; 128];
        proof! { assert(counts@ =~= Seq::new(128, |k: int| 0u8)); }
        proof! { assert(a@.len() <= 255); }
        let mut at = 0;
        proof! {
            lemma_none_counted(a@);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at <= bytes@.len() == a@.len() <= 255,
                bytes@ == Seq::new(a@.len(), |k: int| a@[k] as u8),
                vstd::utf8::is_ascii_chars(a@),
                counts@.len() == 128,
                forall|c: char|
                    c <= '\u{7f}' ==> counts@[c as int] as int == #[trigger] a@.take(
                        at as int,
                    ).to_multiset().count(c),
            decreases bytes.len() - at,
        ))]
        while at < bytes.len() {
            let byte = bytes[at];
            let slot = usize::from(byte);
            proof! {
                broadcast use vstd::multiset::group_multiset_axioms,
                    vstd::multiset::group_multiset_properties,
                    vstd::seq_lib::group_to_multiset_ensures;

                let c = a@[at as int];
                assert(a@.take(at + 1) =~= a@.take(at as int).push(c));
                assert(slot == c as int);
                lemma_count_le(a@.take(at as int), c);
            }
            counts[slot] += 1;
            at += 1;
            proof! {
                broadcast use vstd::multiset::group_multiset_axioms,
                    vstd::multiset::group_multiset_properties,
                    vstd::seq_lib::group_to_multiset_ensures;

                assert(a@.take(at as int) =~= a@.take(at - 1).push(a@[at - 1]));
            };
        }
        proof! { assert(a@.take(at as int) =~= a@); }
        Some(
            #[cfg_attr(verus_keep_ghost, verus_spec(with spelling: Ghost(a@)))]
            Self {
                counts,
                len: a.len(),
            },
        )
    }

    /// [`bag_distance`] from this spelling to `b`.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r is Some <==> b.is_ascii(),
            r matches Some(d) ==> d as int == bag(self.spelling@, b@),
    )]
    fn distance(&self, b: &str) -> Option<usize> {
        if !b.is_ascii() {
            return None;
        }
        let y = b.as_bytes();
        proof! {
            vstd::string::is_ascii_spec_bytes(b);
        }
        proof_decl! { let ghost (am, bs) = (self.spelling@.to_multiset(), b@); }
        let mut counts = self.counts;
        let mut shared = 0usize;
        let mut at = 0;
        proof! {
            broadcast use vstd::multiset::group_multiset_axioms,
                vstd::multiset::group_multiset_properties, vstd::seq_lib::group_to_multiset_ensures;

            assert(bs.take(0) =~= Seq::<char>::empty());
            assert forall|c: char| c <= '\u{7f}' implies counts@[c as int] as int
                + #[trigger] am.intersection_with(bs.take(0).to_multiset()).count(c) == am.count(c) by {
                assert(am.intersection_with(bs.take(0).to_multiset()).count(c) == 0);
            }
            lemma_shared_bounded(am, bs.take(0).to_multiset());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at <= y@.len() == bs.len(),
                bs == b@,
                y@ == Seq::new(bs.len(), |k: int| bs[k] as u8),
                vstd::utf8::is_ascii_chars(bs),
                counts@.len() == 128,
                forall|c: char|
                    c <= '\u{7f}' ==> counts@[c as int] as int + #[trigger] am.intersection_with(
                        bs.take(at as int).to_multiset(),
                    ).count(c) == am.count(c),
                shared == shared_len(am, bs.take(at as int).to_multiset()),
            decreases y.len() - at,
        ))]
        while at < y.len() {
            let byte = y[at];
            let slot = usize::from(byte);
            proof_decl! { let ghost c = bs[at as int]; }
            proof_decl! { let ghost n = bs.take(at as int).to_multiset(); }
            proof! {
                broadcast use vstd::multiset::group_multiset_axioms,
                    vstd::multiset::group_multiset_properties,
                    vstd::seq_lib::group_to_multiset_ensures;

                assert(bs.take(at + 1) =~= bs.take(at as int).push(c));
                assert(slot == c as int);
                assert(counts@[c as int] + am.intersection_with(n).count(c) == am.count(c));
                lemma_shared_bounded(am, n);
            }
            if counts[slot] > 0 {
                counts[slot] -= 1;
                shared += 1;
                proof! {
                    broadcast use vstd::multiset::group_multiset_axioms,
                        vstd::multiset::group_multiset_properties;

                    assert(am.intersection_with(n.insert(c)) =~= am.intersection_with(n).insert(c));
                };
            } else {
                proof! {
                    broadcast use vstd::multiset::group_multiset_axioms,
                        vstd::multiset::group_multiset_properties;

                    assert(am.intersection_with(n.insert(c)) =~= am.intersection_with(n));
                };
            }
            at += 1;
        }
        proof! {
            assert(bs.take(at as int) =~= bs);
            lemma_shared_bounded(am, bs.to_multiset());
            vstd::seq_lib::to_multiset_len(bs);
        }
        let longer = if self.len >= y.len() {
            self.len
        } else {
            y.len()
        };
        Some(longer - shared)
    }
}

#[verus_verify]
struct Scored<'a> {
    candidate: &'a str,
    index: usize,
    same_word: bool,
    distance: usize,
    prefix: f64,
}

#[verus_verify]
impl Scored<'_> {
    #[verus_spec(r => ensures r == order_spec(*a, *b))]
    fn order(a: &Self, b: &Self) -> Ordering {
        if a.same_word != b.same_word {
            return if a.same_word {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        if a.distance != b.distance {
            return if a.distance < b.distance {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        match b.prefix.total_cmp(&a.prefix) {
            Ordering::Equal => a.candidate.cmp(b.candidate),
            other => other,
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// ---------------------------------------------------------------------------
// The edit distance and its lower bound (#2609)
// ---------------------------------------------------------------------------
/// The smaller of `m` and `n`.
pub open spec fn least(m: int, n: int) -> int {
    if m <= n {
        m
    } else {
        n
    }
}

/// The optimal string alignment distance from `a` to `b`, as `strsim`'s
/// `osa_distance` computes it: the fewest insertions, deletions,
/// substitutions and transpositions of two adjacent characters, each one
/// edit, where no part is edited twice. Its table, one cell per pair of
/// prefixes, read from the last characters back.
pub open spec fn osa(a: Seq<char>, b: Seq<char>) -> int
    decreases a.len() + b.len(),
{
    if a.len() == 0 {
        b.len() as int
    } else if b.len() == 0 {
        a.len() as int
    } else {
        let x = a.drop_last();
        let y = b.drop_last();
        let edit = least(
            least(osa(x, b) + 1, osa(a, y) + 1),
            osa(x, y) + if a.last() == b.last() {
                0int
            } else {
                1int
            },
        );
        if a.len() >= 2 && b.len() >= 2 && a.last() != b.last() && a.last() == y.last() && x.last()
            == b.last() {
            least(edit, osa(x.drop_last(), y.drop_last()) + 1)
        } else {
            edit
        }
    }
}

/// How many of the characters of `m` and `n` they share, counting repeats.
pub open spec fn shared_len(m: Multiset<char>, n: Multiset<char>) -> int {
    m.intersection_with(n).len() as int
}

/// The bag distance from `a` to `b`: the characters one has that the other
/// lacks, counting repeats, whichever of the two counts is more.
pub open spec fn bag(a: Seq<char>, b: Seq<char>) -> int {
    (if a.len() >= b.len() {
        a.len() as int
    } else {
        b.len() as int
    }) - shared_len(a.to_multiset(), b.to_multiset())
}

/// `x` and `y` are what is left of `a` and `b` around a prefix and a suffix
/// both share.
pub open spec fn ends(a: Seq<char>, b: Seq<char>, x: Seq<char>, y: Seq<char>) -> bool {
    exists|p: Seq<char>, s: Seq<char>| a == p + x + s && b == p + y + s
}

/// More of either multiset shares no fewer.
proof fn lemma_shared_grows(
    m: Multiset<char>,
    n: Multiset<char>,
    bigger_m: Multiset<char>,
    bigger_n: Multiset<char>,
)
    requires
        m.subset_of(bigger_m),
        n.subset_of(bigger_n),
    ensures
        shared_len(m, n) <= shared_len(bigger_m, bigger_n),
{
    broadcast use vstd::multiset::group_multiset_axioms, vstd::multiset::group_multiset_properties;

    let i = m.intersection_with(n);
    let j = bigger_m.intersection_with(bigger_n);
    assert forall|v: char| #[trigger] i.count(v) <= j.count(v) by {
        assert(i.count(v) == vstd::math::min(m.count(v) as int, n.count(v) as int));
        assert(j.count(v) == vstd::math::min(bigger_m.count(v) as int, bigger_n.count(v) as int));
    }
    assert(i.subset_of(j));
    vstd::multiset::axiom_len_sub(j, i);
}

/// What both share is no more than either holds.
proof fn lemma_shared_bounded(m: Multiset<char>, n: Multiset<char>)
    ensures
        0 <= shared_len(m, n) <= m.len(),
        shared_len(m, n) <= n.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms, vstd::multiset::group_multiset_properties;

    let i = m.intersection_with(n);
    assert forall|v: char| #[trigger] i.count(v) <= m.count(v) && i.count(v) <= n.count(v) by {
        assert(i.count(v) == vstd::math::min(m.count(v) as int, n.count(v) as int));
    }
    assert(i.subset_of(m));
    assert(i.subset_of(n));
    vstd::multiset::axiom_len_sub(m, i);
    vstd::multiset::axiom_len_sub(n, i);
}

/// One more `c` on both sides is one more shared.
proof fn lemma_shared_both(m: Multiset<char>, n: Multiset<char>, c: char)
    ensures
        shared_len(m.insert(c), n.insert(c)) == shared_len(m, n) + 1,
{
    broadcast use vstd::multiset::group_multiset_axioms, vstd::multiset::group_multiset_properties;

    let i = m.intersection_with(n);
    let j = m.insert(c).intersection_with(n.insert(c));
    assert forall|v: char| #[trigger] j.count(v) == i.insert(c).count(v) by {
        assert(j.count(v) == vstd::math::min(
            m.insert(c).count(v) as int,
            n.insert(c).count(v) as int,
        ));
        assert(i.count(v) == vstd::math::min(m.count(v) as int, n.count(v) as int));
    }
    assert(j =~= i.insert(c));
}

/// `m` is part of `m` with one more `c`.
proof fn lemma_insert_grows(m: Multiset<char>, c: char)
    ensures
        m.subset_of(m.insert(c)),
{
    broadcast use vstd::multiset::group_multiset_axioms, vstd::multiset::group_multiset_properties;

    assert forall|v: char| #[trigger] m.count(v) <= m.insert(c).count(v) by {}
}

/// The bag distance is a lower bound of the optimal string alignment
/// distance: an insertion or a deletion changes it by at most one, a
/// substitution by at most one, a transposition not at all.
pub proof fn lemma_bag_le_osa(a: Seq<char>, b: Seq<char>)
    ensures
        bag(a, b) <= osa(a, b),
    decreases a.len() + b.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    lemma_shared_bounded(a.to_multiset(), b.to_multiset());
    if a.len() == 0 || b.len() == 0 {
        return;
    }
    let x = a.drop_last();
    let y = b.drop_last();
    assert(a =~= x.push(a.last()));
    assert(b =~= y.push(b.last()));
    let (am, bm) = (a.to_multiset(), b.to_multiset());
    let (xm, ym) = (x.to_multiset(), y.to_multiset());
    assert(am == xm.insert(a.last()));
    assert(bm == ym.insert(b.last()));
    lemma_insert_grows(xm, a.last());
    lemma_insert_grows(ym, b.last());
    lemma_bag_le_osa(x, b);
    lemma_bag_le_osa(a, y);
    lemma_bag_le_osa(x, y);
    // A deletion, an insertion, a substitution: at most one more.
    lemma_shared_grows(xm, bm, am, bm);
    lemma_shared_grows(am, ym, am, bm);
    lemma_shared_grows(xm, ym, am, bm);
    if a.last() == b.last() {
        lemma_shared_both(xm, ym, a.last());
    }
    if a.len() >= 2 && b.len() >= 2 && a.last() != b.last() && a.last() == y.last() && x.last()
        == b.last() {
        // A transposition: both gain the same two characters.
        let (x2, y2) = (x.drop_last(), y.drop_last());
        let (u, v) = (x.last(), a.last());
        assert(x =~= x2.push(u));
        assert(y =~= y2.push(v));
        let (x2m, y2m) = (x2.to_multiset(), y2.to_multiset());
        assert(xm == x2m.insert(u));
        assert(ym == y2m.insert(v));
        lemma_bag_le_osa(x2, y2);
        lemma_shared_both(x2m, y2m, u);
        lemma_shared_both(x2m.insert(u), y2m.insert(u), v);
        assert(bm =~= y2m.insert(u).insert(v)) by {
            broadcast use
                vstd::multiset::group_multiset_axioms,
                vstd::multiset::group_multiset_properties,
            ;

        }
    }
}

/// A prefix and a suffix both spellings share change no bag distance.
pub proof fn lemma_bag_ends(p: Seq<char>, x: Seq<char>, y: Seq<char>, s: Seq<char>)
    ensures
        bag(p + x + s, p + y + s) == bag(x, y),
{
    broadcast use
        vstd::multiset::group_multiset_axioms,
        vstd::multiset::group_multiset_properties,
        vstd::seq_lib::group_to_multiset_ensures,
    ;

    let (pm, xm, ym, sm) = (p.to_multiset(), x.to_multiset(), y.to_multiset(), s.to_multiset());
    vstd::seq_lib::lemma_multiset_commutative(p, x);
    vstd::seq_lib::lemma_multiset_commutative(p, y);
    vstd::seq_lib::lemma_multiset_commutative(p + x, s);
    vstd::seq_lib::lemma_multiset_commutative(p + y, s);
    let am = (p + x + s).to_multiset();
    let bm = (p + y + s).to_multiset();
    assert(am =~= pm.add(xm).add(sm));
    assert(bm =~= pm.add(ym).add(sm));
    let i = xm.intersection_with(ym);
    let j = am.intersection_with(bm);
    assert forall|v: char| #[trigger] j.count(v) == i.add(pm).add(sm).count(v) by {
        assert(j.count(v) == vstd::math::min(am.count(v) as int, bm.count(v) as int));
        assert(i.count(v) == vstd::math::min(xm.count(v) as int, ym.count(v) as int));
    }
    assert(j =~= i.add(pm).add(sm));
}

/// The bag cut in `Candidates::ranked` keeps every candidate the edit
/// distance keeps: the bag distance between the whole spellings is at most
/// the optimal string alignment distance between their middles, so a bound
/// the distance meets the bag distance meets too.
pub proof fn lemma_bag_cut(value: Seq<char>, other: Seq<char>, a: Seq<char>, b: Seq<char>)
    requires
        ends(value, other, a, b),
    ensures
        bag(value, other) <= osa(a, b),
{
    let (p, s) = choose|p: Seq<char>, s: Seq<char>| value == p + a + s && other == p + b + s;
    lemma_bag_ends(p, a, b, s);
    lemma_bag_le_osa(a, b);
}

/// How many characters `a` and `b` share at their start.
pub open spec fn prefix_len(a: Seq<char>, b: Seq<char>) -> nat
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        1 + prefix_len(a.drop_first(), b.drop_first())
    } else {
        0
    }
}

/// How many characters `a` and `b` share at their end.
pub open spec fn suffix_len(a: Seq<char>, b: Seq<char>) -> nat
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && a.last() == b.last() {
        1 + suffix_len(a.drop_last(), b.drop_last())
    } else {
        0
    }
}

/// What is left of `a` and `b` once the longest prefix they share, then the
/// longest suffix what remains shares, are set aside.
pub open spec fn mid(a: Seq<char>, b: Seq<char>) -> (Seq<char>, Seq<char>) {
    let n = prefix_len(a, b) as int;
    let (x, y) = (a.skip(n), b.skip(n));
    let m = suffix_len(x, y) as int;
    (x.take(x.len() - m), y.take(y.len() - m))
}

proof fn lemma_prefix(a: Seq<char>, b: Seq<char>)
    ensures
        prefix_len(a, b) <= a.len(),
        prefix_len(a, b) <= b.len(),
        a.take(prefix_len(a, b) as int) == b.take(prefix_len(a, b) as int),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        lemma_prefix(a.drop_first(), b.drop_first());
        let n = prefix_len(a, b) as int;
        assert(a.take(n) =~= seq![a[0]] + a.drop_first().take(n - 1));
        assert(b.take(n) =~= seq![b[0]] + b.drop_first().take(n - 1));
    } else {
        assert(a.take(0) =~= b.take(0));
    }
}

proof fn lemma_suffix(a: Seq<char>, b: Seq<char>)
    ensures
        suffix_len(a, b) <= a.len(),
        suffix_len(a, b) <= b.len(),
        a.skip(a.len() - suffix_len(a, b)) == b.skip(b.len() - suffix_len(a, b)),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && a.last() == b.last() {
        lemma_suffix(a.drop_last(), b.drop_last());
        let m = suffix_len(a, b) as int;
        assert(a.skip(a.len() - m) =~= a.drop_last().skip(a.len() - m).push(a.last()));
        assert(b.skip(b.len() - m) =~= b.drop_last().skip(b.len() - m).push(b.last()));
    } else {
        assert(a.skip(a.len() as int) =~= b.skip(b.len() as int));
    }
}

/// `mid` sets aside a prefix and a suffix both share.
proof fn lemma_mid(a: Seq<char>, b: Seq<char>)
    ensures
        ends(a, b, mid(a, b).0, mid(a, b).1),
{
    let n = prefix_len(a, b) as int;
    lemma_prefix(a, b);
    let (x, y) = (a.skip(n), b.skip(n));
    lemma_suffix(x, y);
    let m = suffix_len(x, y) as int;
    let (p, s) = (a.take(n), x.skip(x.len() - m));
    assert(a =~= p + mid(a, b).0 + s);
    assert(b =~= p + mid(a, b).1 + s);
}

/// The optimal string alignment distance is at least the difference in
/// length: each edit changes the length by at most one.
pub proof fn lemma_osa_gap(a: Seq<char>, b: Seq<char>)
    ensures
        osa(a, b) >= a.len() - b.len(),
        osa(a, b) >= b.len() - a.len(),
    decreases a.len() + b.len(),
{
    if a.len() > 0 && b.len() > 0 {
        let (x, y) = (a.drop_last(), b.drop_last());
        lemma_osa_gap(x, b);
        lemma_osa_gap(a, y);
        lemma_osa_gap(x, y);
        if a.len() >= 2 && b.len() >= 2 {
            lemma_osa_gap(x.drop_last(), y.drop_last());
        }
    }
}

/// No distance is more than the longer length: substitute what both have,
/// then delete or insert the rest.
pub proof fn lemma_osa_max(a: Seq<char>, b: Seq<char>)
    ensures
        osa(a, b) <= a.len() || osa(a, b) <= b.len(),
    decreases a.len() + b.len(),
{
    if a.len() > 0 && b.len() > 0 {
        lemma_osa_max(a.drop_last(), b.drop_last());
    }
}

/// The distance is the same in both directions.
proof fn lemma_osa_swap(a: Seq<char>, b: Seq<char>)
    ensures
        osa(a, b) == osa(b, a),
    decreases a.len() + b.len(),
{
    if a.len() > 0 && b.len() > 0 {
        let (x, y) = (a.drop_last(), b.drop_last());
        lemma_osa_swap(x, b);
        lemma_osa_swap(a, y);
        lemma_osa_swap(x, y);
        if a.len() >= 2 && b.len() >= 2 {
            lemma_osa_swap(x.drop_last(), y.drop_last());
        }
    }
}

/// One character more at the end of `b` brings it at most one edit closer.
proof fn lemma_osa_trim(a: Seq<char>, b: Seq<char>, c: char)
    ensures
        osa(a, b) <= osa(a, b.push(c)) + 1,
    decreases a.len() + b.len(),
{
    let longer = b.push(c);
    assert(longer.drop_last() =~= b);
    if a.len() > 0 {
        let x = a.drop_last();
        lemma_osa_trim(x, b, c);
        // Deleting `a`'s last character is one edit.
        assert(osa(a, b) <= osa(x, b) + 1);
        if a.len() >= 2 && longer.len() >= 2 && a.last() != c && a.last() == b.last() && x.last()
            == c {
            let (x2, b2) = (x.drop_last(), b.drop_last());
            assert(osa(a, b) <= osa(x, b2));
            assert(osa(x, b2) <= osa(x2, b2) + 1);
        }
    }
}

/// A character both texts end with costs nothing.
proof fn lemma_osa_append(a: Seq<char>, b: Seq<char>, c: char)
    ensures
        osa(a.push(c), b.push(c)) == osa(a, b),
{
    assert(a.push(c).drop_last() =~= a);
    assert(b.push(c).drop_last() =~= b);
    lemma_osa_trim(a, b, c);
    lemma_osa_trim(b, a, c);
    lemma_osa_swap(a, b);
    lemma_osa_swap(a.push(c), b);
}

/// A character both texts start with costs nothing.
proof fn lemma_osa_prepend(c: char, a: Seq<char>, b: Seq<char>)
    ensures
        osa(seq![c] + a, seq![c] + b) == osa(a, b),
    decreases a.len() + b.len(),
{
    let (ca, cb) = (seq![c] + a, seq![c] + b);
    lemma_osa_gap(ca, cb);
    if a.len() == 0 && b.len() == 0 {
        assert(ca.drop_last() =~= Seq::<char>::empty());
        assert(cb.drop_last() =~= Seq::<char>::empty());
        assert(osa(ca.drop_last(), cb.drop_last()) == 0);
    } else if a.len() == 0 {
        let y = b.drop_last();
        lemma_osa_prepend(c, a, y);
        assert(cb.drop_last() =~= seq![c] + y);
        assert(osa(ca, cb) <= osa(ca, seq![c] + y) + 1);
    } else if b.len() == 0 {
        let x = a.drop_last();
        lemma_osa_prepend(c, x, b);
        assert(ca.drop_last() =~= seq![c] + x);
        assert(osa(ca, cb) <= osa(seq![c] + x, cb) + 1);
    } else {
        let (x, y) = (a.drop_last(), b.drop_last());
        assert(ca.drop_last() =~= seq![c] + x);
        assert(cb.drop_last() =~= seq![c] + y);
        lemma_osa_prepend(c, x, b);
        lemma_osa_prepend(c, a, y);
        lemma_osa_prepend(c, x, y);
        if a.len() >= 2 && b.len() >= 2 {
            let (x2, y2) = (x.drop_last(), y.drop_last());
            assert(ca.drop_last().drop_last() =~= seq![c] + x2);
            assert(cb.drop_last().drop_last() =~= seq![c] + y2);
            lemma_osa_prepend(c, x2, y2);
        } else if a.len() == 1 && b.len() >= 2 {
            // The only swap new here reaches the shared start, and costs no
            // less than what is there without it.
            lemma_osa_gap(Seq::<char>::empty(), cb.drop_last().drop_last());
            assert(ca.drop_last().drop_last() =~= Seq::<char>::empty());
            lemma_osa_max(a, b);
        } else if b.len() == 1 && a.len() >= 2 {
            lemma_osa_gap(ca.drop_last().drop_last(), Seq::<char>::empty());
            assert(cb.drop_last().drop_last() =~= Seq::<char>::empty());
            lemma_osa_max(a, b);
        }
    }
}

/// A prefix and a suffix both texts share change no distance, so what lies
/// between them decides it.
pub proof fn lemma_osa_ends(p: Seq<char>, x: Seq<char>, y: Seq<char>, s: Seq<char>)
    ensures
        osa(p + x + s, p + y + s) == osa(x, y),
    decreases p.len() + s.len(),
{
    if s.len() > 0 {
        let rest = s.drop_last();
        assert(p + x + s =~= (p + x + rest).push(s.last()));
        assert(p + y + s =~= (p + y + rest).push(s.last()));
        lemma_osa_append(p + x + rest, p + y + rest, s.last());
        lemma_osa_ends(p, x, y, rest);
    } else if p.len() > 0 {
        let rest = p.drop_first();
        assert(p + x + s =~= seq![p[0]] + (rest + x + s));
        assert(p + y + s =~= seq![p[0]] + (rest + y + s));
        lemma_osa_prepend(p[0], rest + x + s, rest + y + s);
        lemma_osa_ends(rest, x, y, s);
    } else {
        assert(p + x + s =~= x);
        assert(p + y + s =~= y);
    }
}

/// The bound a typo in the words holding the middles may take
/// (`max_edits` of the longer of those words, `words`); not proved.
pub uninterp spec fn word_limit(value: Seq<char>, other: Seq<char>) -> int;

/// The bound `screen` measures the middles of `value` and `other` against:
/// `edits`, and no more than a third of the words they fall in.
pub open spec fn screen_bound(value: Seq<char>, other: Seq<char>, edits: int) -> int {
    least(edits, word_limit(value, other))
}

/// Nothing counted yet: no character of an empty prefix.
proof fn lemma_none_counted(a: Seq<char>)
    ensures
        forall|c: char| #[trigger] a.take(0).to_multiset().count(c) == 0,
        a.take(0).to_multiset().len() == 0,
{
    broadcast use vstd::multiset::group_multiset_axioms, vstd::seq_lib::group_to_multiset_ensures;

    assert(a.take(0).len() == 0);
    assert forall|c: char| #[trigger] a.take(0).to_multiset().count(c) == 0 by {
        vstd::multiset::axiom_count_le_len(a.take(0).to_multiset(), c);
    }
}

/// No character is in `s` more often than `s` is long.
proof fn lemma_count_le(s: Seq<char>, c: char)
    ensures
        s.to_multiset().count(c) <= s.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    vstd::multiset::axiom_count_le_len(s.to_multiset(), c);
}

/// The ASCII characters of `m` counted by code: `counts[k]` is how often the
/// character `k` is in `m`.
pub open spec fn counted(counts: Seq<usize>, m: Multiset<char>) -> bool {
    &&& counts.len() == 128
    &&& forall|c: char| c <= '\u{7f}' ==> counts[c as int] == #[trigger] m.count(c)
}

/// The counts left of `m` once `n` took what it shares with it.
pub open spec fn left_over(counts: Seq<usize>, m: Multiset<char>, n: Multiset<char>) -> bool {
    &&& counts.len() == 128
    &&& forall|c: char|
        c <= '\u{7f}' ==> counts[c as int] + #[trigger] m.intersection_with(n).count(c) == m.count(
            c,
        )
}

impl Bag {
    /// The counts are the spelling's, which is ASCII and at most 255 bytes.
    spec fn wf(&self) -> bool {
        &&& self.len == self.spelling@.len() <= 255
        &&& vstd::utf8::is_ascii_chars(self.spelling@)
        &&& self.counts@.len() == 128
        &&& forall|c: char|
            c <= '\u{7f}' ==> self.counts@[c as int] as int
                == #[trigger] self.spelling@.to_multiset().count(c)
    }
}

// ---------------------------------------------------------------------------
// The tie order (#2609)
// ---------------------------------------------------------------------------
/// `lex` is a total order: only a text equals itself, swapping the two
/// reverses the result, and it is transitive.
pub proof fn lemma_lex(a: Seq<char>, b: Seq<char>, c: Seq<char>)
    ensures
        lex(a, b) == Ordering::Equal <==> a == b,
        lex(a, b) == reverse(lex(b, a)),
        lex(a, b) == Ordering::Less && lex(b, c) == Ordering::Less ==> lex(a, c) == Ordering::Less,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 {
        lemma_lex(a.drop_first(), b.drop_first(), c.drop_first());
    } else if a.len() > 0 && b.len() > 0 {
        lemma_lex(a.drop_first(), b.drop_first(), c);
    }
    if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    }
    if a.len() > 0 && b.len() > 0 && a[0] == b[0] && a.drop_first() == b.drop_first() {
        assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
            if i > 0 {
                assert(a[i] == a.drop_first()[i - 1]);
                assert(b[i] == b.drop_first()[i - 1]);
            }
        }
        assert(a =~= b);
    }
}

/// `o` the other way round.
pub open spec fn reverse(o: Ordering) -> Ordering {
    match o {
        Ordering::Less => Ordering::Greater,
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => Ordering::Less,
    }
}

/// The tie order: the same word first, then the fewest edits, then the best
/// start (`total_cmp`, the larger first), then the text.
spec fn order_spec(a: Scored, b: Scored) -> Ordering {
    if a.same_word != b.same_word {
        if a.same_word {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    } else if a.distance != b.distance {
        compare(a.distance as int, b.distance as int)
    } else if total_key(a.prefix) != total_key(b.prefix) {
        compare(total_key(b.prefix), total_key(a.prefix))
    } else {
        lex(a.candidate@, b.candidate@)
    }
}

/// The tie order is total over candidates of distinct texts, as
/// `Candidates::new` keeps them: two compare equal only when their texts
/// are the same, swapping two reverses the result, and it is transitive. So
/// sorting by it puts any set of candidates in one order, whatever order they
/// came in.
proof fn lemma_order(a: Scored, b: Scored, c: Scored)
    ensures
        order_spec(a, b) == Ordering::Equal ==> a.candidate@ == b.candidate@,
        order_spec(a, b) == reverse(order_spec(b, a)),
        order_spec(a, b) == Ordering::Less && order_spec(b, c) == Ordering::Less ==> order_spec(
            a,
            c,
        ) == Ordering::Less,
{
    lemma_lex(a.candidate@, b.candidate@, c.candidate@);
    lemma_lex(b.candidate@, a.candidate@, c.candidate@);
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    thread_local! {
        /// The edit distances [`Candidates::ranked`] measured on this thread.
        pub(super) static DISTANCES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
        /// The spellings whose letters a bag distance counted on this thread.
        pub(super) static VALUES_COUNTED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    /// [`Candidates::ranked`] without the bag-distance cut: what it must
    /// equal.
    fn ranked_by_distance(candidates: &[&str], value: &str, edits: usize) -> Vec<usize> {
        let folded = fold(value);
        let lower = value.to_lowercase();
        let mut scored = Vec::new();
        for (index, text) in candidates.iter().enumerate() {
            let other = text.to_lowercase();
            let same_word = fold(text) == folded;
            if *text == value {
                continue;
            }
            let (a, b) = middles(&lower, &other);
            let (wa, wb) = words(&lower, &other);
            let bound = edits.min(max_edits(wa.chars().count().max(wb.chars().count())));
            let distance = strsim::osa_distance(a, b);
            if !same_word
                && (other.chars().count().abs_diff(lower.chars().count()) > edits
                    || distance > bound)
            {
                continue;
            }
            scored.push(Scored {
                candidate: text,
                index,
                same_word,
                distance,
                prefix: strsim::jaro_winkler(&lower, &other),
            });
        }
        scored.sort_by(Scored::order);
        scored.into_iter().map(|s| s.index).collect()
    }

    /// The cut changes no result: over typos, swaps, words and unrelated
    /// names of the KQL tables, ranked against every table name.
    #[test]
    fn the_bag_distance_cut_keeps_every_result() {
        let names = [
            "SecurityEvent",
            "SigninLogs",
            "AuditLogs",
            "DeviceProcessEvents",
            "Syslog",
            "CommonSecurityLog",
            "AADNonInteractiveUserSignInLogs",
            "Heartbeat",
            "Event",
            "AzureActivity",
            "OfficeActivity",
            "DnsEvents",
            "W3CIISLog",
            "SecurityAlert",
            "SecurityIncident",
            "ThreatIntelligenceIndicator",
            "Device_Events",
            "device events",
            "Événement",
            "Usage",
            "Update",
            "Perf",
            "Alert",
            "AlertEvidence",
        ];
        let probes = [
            "SecurityEvnt",
            "SecuirtyEvent",
            "SignInLogs",
            "signinlog",
            "Syslgo",
            "Hearbteat",
            "AzureActivty",
            "Cisco_Umbrella",
            "imAuthentication",
            "Evnet",
            "Alrt",
            "DeviceEvents",
            "device-events",
            "Evenement",
            "Événemnt",
            "xyz",
            "",
            "Perf",
            "Updtae",
            "ThreatIntel",
        ];
        let prepared = Candidates::new(names);
        for probe in probes {
            for edits in [0, 1, 2, 3, 4, max_edits(probe.chars().count())] {
                assert_eq!(
                    prepared.ranked(probe, edits, names.len()),
                    ranked_by_distance(&names, probe, edits),
                    "{probe:?} within {edits}"
                );
            }
        }
    }

    /// A name near none of a thousand candidates measures the distance to a
    /// few of them, not to each of a near length.
    #[test]
    fn an_unrelated_name_measures_few_distances() {
        let names: Vec<String> = (0..1000)
            .map(|i| {
                format!(
                    "Table{}Logs{}",
                    ["Signin", "Audit", "Device", "Security"][i % 4],
                    i
                )
            })
            .collect();
        let prepared = Candidates::new(names.iter().map(String::as_str));
        DISTANCES.with(|n| n.set(0));
        assert_eq!(prepared.closest("Cisco_Umbrella_Proxy"), None);
        let measured = DISTANCES.with(std::cell::Cell::get);
        assert!(measured <= 20, "{measured} distances measured");
    }

    const TLP: [&str; 4] = ["clear", "green", "amber", "red"];

    #[test]
    fn the_same_word_wins_outright() {
        assert_eq!(closest("AMBER", TLP), Some("amber"));
        assert_eq!(
            closest(
                "localised_incident",
                ["Localised incident", "Local incident"]
            ),
            Some("Localised incident")
        );
        assert_eq!(closest("high", ["High", "Higher"]), Some("High"));
        assert_eq!(closest("dry-run", ["dry_run", "dry"]), Some("dry_run"));
    }

    /// The same word ranks first even when another candidate is fewer edits
    /// away: `a_b_c` is `abc` (two edits) before it is `a_b_x` (one).
    #[test]
    fn the_same_word_ranks_before_a_closer_spelling() {
        assert_eq!(closest("a_b_c", ["a_b_x", "abc"]), Some("abc"));
        assert_eq!(suggestions("a_b_c", ["abc", "a_b_x"], 2), ["abc", "a_b_x"]);
    }

    #[test]
    fn one_edit_finds_the_value() {
        assert_eq!(closest("clearr", TLP), Some("clear"));
        assert_eq!(closest("ambr", TLP), Some("amber"));
        assert_eq!(closest("rde", TLP), Some("red"));
        assert_eq!(closest("gren", TLP), Some("green"));
    }

    #[test]
    fn a_different_word_finds_nothing() {
        assert_eq!(closest("whitish", TLP), None);
        assert_eq!(
            closest("Big incident", ["Substantial incident", "Minor incident"]),
            None
        );
        assert_eq!(closest("", TLP), None);
        assert_eq!(
            closest("Host::Gizmo", ["Host::File", "Host::Process"]),
            None
        );
    }

    #[test]
    fn typos_in_long_phrases_are_found() {
        let severities = [
            "Localised incident",
            "Moderate incident",
            "Substantial incident",
        ];
        assert_eq!(
            closest("Localised incidnet", severities),
            Some("Localised incident")
        );
        assert_eq!(
            closest("Localsed incidnet", severities),
            Some("Localised incident")
        );
        assert_eq!(
            closest("Moderat incident", severities),
            Some("Moderate incident")
        );
        assert_eq!(middles("big incident", "minor incident"), ("big", "minor"));
        assert_eq!(middles("clearr", "clear"), ("r", ""));
        assert_eq!(middles("aa", "aaa"), ("", "a"));
        assert_eq!(middles("zürich", "zürch"), ("i", ""));
    }

    /// Two edits side by side, or two characters cut or added at one place,
    /// are bound by the word they are in, not by the two characters that
    /// differ: a long name keeps its suggestion.
    #[test]
    fn adjacent_edits_and_truncations_are_found() {
        assert_eq!(
            closest("SecurityEve", ["SecurityEvent", "Event"]),
            Some("SecurityEvent")
        );
        assert_eq!(closest("summari", ["summarize"]), Some("summarize"));
        assert_eq!(
            closest("DeviceProcessEven", ["DeviceProcessEvents"]),
            Some("DeviceProcessEvents")
        );
        assert_eq!(closest("plXYet", ["planet"]), Some("planet"));
        let uuid = "00000000-0000-0000-0000-000000000001";
        for typo in [
            "00000000-0000-0000-0000-0000000000ab",
            "00000000-0000-0000-0000-0000000001",
            "00000000-0000-0000-0000-00000000000100",
        ] {
            assert_eq!(closest_within(typo, [uuid], 2), Some(uuid), "{typo}");
        }
        // The caller's bound still caps it.
        assert_eq!(
            closest_within("00000000-0000-0000-0000-000000000abc", [uuid], 2),
            None
        );
        // Only the words that differ count: a short differing word in a
        // phrase is still bound by its own length.
        assert_eq!(words("big incident", "minor incident"), ("big", "minor"));
        assert_eq!(
            words("severe planet incident", "severe glands incident"),
            ("planet", "glands")
        );
        assert_eq!(
            words("securityeve", "securityevent"),
            ("securityeve", "securityevent")
        );
        assert_eq!(words("a bc d", "a bxc d"), ("bc", "bxc"));
        assert_eq!(words("one two", "one two"), ("two", "two"));
    }

    #[test]
    fn the_bound_is_a_third_of_the_length() {
        assert_eq!(max_edits(0), 1);
        assert_eq!(max_edits(3), 1);
        assert_eq!(max_edits(5), 1);
        assert_eq!(max_edits(6), 2);
        assert_eq!(max_edits(9), 3);
        assert_eq!(
            closest_within("T1059.01", ["T1059.001", "T1059"], 1),
            Some("T1059.001")
        );
        assert_eq!(closest_within("T1234.567", ["T1059.001"], 1), None);
    }

    /// The bound is inclusive and exact: a six-letter word takes two edits,
    /// never three, over the whole value and over the part that differs.
    #[test]
    fn the_bound_is_exact() {
        assert_eq!(max_edits("planet".len()), 2);
        // p→g, t→s: two edits, no shared prefix or suffix.
        assert_eq!(closest("planet", ["glanes"]), Some("glanes"));
        // p→g, e→d, t→s: three.
        assert_eq!(closest("planet", ["glands"]), None);
        // In a phrase, the differing middle (`planet`, six letters) is bound
        // to two edits, though the whole phrase would allow seven.
        assert_eq!(
            closest("Severe planet incident", ["Severe glanes incident"]),
            Some("Severe glanes incident")
        );
        assert_eq!(
            closest("Severe planet incident", ["Severe glands incident"]),
            None
        );
    }

    #[test]
    fn ties_do_not_depend_on_the_order_of_the_candidates() {
        let forward = suggestions("bat", ["cat", "bad", "hat"], 3);
        let backward = suggestions("bat", ["hat", "bad", "cat"], 3);
        assert_eq!(forward, backward);
        // `bad` keeps the first two characters; the rest sort by name.
        assert_eq!(forward, ["bad", "cat", "hat"]);
    }

    #[test]
    fn the_value_itself_and_duplicates_are_not_suggested() {
        assert_eq!(suggestions("red", ["red", "rad", "rad"], 5), ["rad"]);
    }

    #[test]
    fn best_orders_without_a_bound() {
        // The same word first, then the fewest edits, then the best start.
        assert_eq!(
            best("Process_Name", ["process_title", "process_name"]),
            Some("process_name")
        );
        assert_eq!(best("stast", ["stash", "stats"]), Some("stats"));
        assert_eq!(best("bat", ["hat", "cat", "bad"]), Some("bad"));
        assert_eq!(best("bat", ["hat", "cat"]), Some("cat"));
        // The same word beats a closer spelling: `a_b_c` is `abc` (two
        // edits) before it is `a_b_x` (one).
        assert_eq!(best("a_b_c", ["a_b_x", "abc"]), Some("abc"));
        // No bound: a far candidate is still the best of one.
        assert_eq!(best("planet", ["glands"]), Some("glands"));
        // The value itself is not skipped: the caller's check chose it.
        assert_eq!(best("red", ["red"]), Some("red"));
        assert_eq!(best("red", []), None);
        // The order of the candidates does not matter.
        assert_eq!(
            best("tabel", ["label", "table"]),
            best("tabel", ["table", "label"])
        );
    }

    #[test]
    fn prepared_candidates_give_indices() {
        let candidates = Candidates::new(["clear", "amber", "clear", "red"]);
        assert_eq!(candidates.closest("ambr"), Some(1));
        assert_eq!(candidates.closest("CLEAR"), Some(0));
        assert_eq!(candidates.closest("rde"), Some(3));
        assert_eq!(candidates.closest("violet"), None);
        assert_eq!(Candidates::default().closest("red"), None);
    }

    #[test]
    fn counts_characters_not_bytes() {
        assert_eq!(closest("Zürch", ["Zürich", "Zug"]), Some("Zürich"));
        // Five characters (one edit) in ten bytes (three): the candidate,
        // two edits away, is out of reach.
        assert_eq!("äöüßé".len(), 10);
        assert_eq!(closest("äöüßé", ["xöüßéy"]), None);
        assert_eq!(closest("äöüßé", ["xöüßé"]), Some("xöüßé"));
        // The same through the prepared candidates vocabularies suggest from.
        assert_eq!(Candidates::new(["xöüßéy"]).closest("äöüßé"), None);
        assert_eq!(Candidates::new(["xöüßé"]).closest("äöüßé"), Some(0));
        assert_eq!(fold("Straße-Nord"), "straßenord");
    }

    /// A count past `u32::MAX`: as `u32` counts, one more copy of a byte
    /// counted `u32::MAX` times overflowed (#2609), a panic in a debug build
    /// and, in a release one, a bag distance too large, which could cut a
    /// candidate the edit distance keeps.
    #[test]
    fn a_count_past_u32_max_does_not_overflow() {
        let full = usize::try_from(u32::MAX).unwrap();
        let mut counts = [0usize; 128];
        counts[usize::from(b'a')] = full;
        add_letters(&mut counts, "aab");
        assert_eq!(counts[usize::from(b'a')], full + 2);
        assert_eq!(counts[usize::from(b'b')], 1);
        assert_eq!(counts[usize::from(b'c')], 0);
    }

    /// The bag distance as first written: the 128 counts summed each way.
    fn bag_distance_by_counts(a: &str, b: &str) -> Option<usize> {
        if !a.is_ascii() || !b.is_ascii() {
            return None;
        }
        let mut counts = [0i32; 128];
        for byte in a.bytes() {
            counts[usize::from(byte)] += 1;
        }
        for byte in b.bytes() {
            counts[usize::from(byte)] -= 1;
        }
        let (mut more, mut fewer) = (0usize, 0usize);
        for count in counts {
            match count.cmp(&0) {
                Ordering::Greater => more += count.unsigned_abs() as usize,
                Ordering::Less => fewer += count.unsigned_abs() as usize,
                Ordering::Equal => {}
            }
        }
        Some(more.max(fewer))
    }

    /// The one-pass bag distance is the counted one, over every pair of a
    /// set of spellings and of generated ones (repeats, empties, non-ASCII).
    #[test]
    fn the_bag_distance_is_the_counted_one() {
        let mut words: Vec<String> = [
            "",
            "a",
            "aa",
            "ab",
            "ba",
            "aab",
            "abb",
            "SecurityEvent",
            "securityevent",
            "SecurityEvnt",
            "DeviceProcessEvents",
            "Événement",
            "src_ip",
            "dest_ip",
            "process.name",
            "AAAAAAAA",
            "~!@#$%^&*()",
            "zzz zzz",
        ]
        .map(str::to_owned)
        .to_vec();
        // A fixed linear congruential sequence over printable ASCII.
        let mut seed: u32 = 7;
        for _ in 0..400 {
            let mut word = String::new();
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            for _ in 0..(seed >> 16) % 14 {
                seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
                word.push(char::from(
                    b'a' + u8::try_from((seed >> 16) % 6).unwrap_or(0),
                ));
            }
            words.push(word);
        }
        for a in &words {
            for b in &words {
                assert_eq!(
                    bag_distance(a, b),
                    bag_distance_by_counts(a, b),
                    "{a:?} {b:?}"
                );
                if let Some(bag) = Bag::new(a) {
                    assert_eq!(bag.distance(b), bag_distance(a, b), "{a:?} {b:?}");
                }
            }
        }
        // A spelling too long for a byte's count is measured as before.
        let long = "a".repeat(300);
        assert!(Bag::new(&long).is_none());
        assert!(Bag::new(&"a".repeat(255)).is_some());
    }

    /// A value's letters are counted once for all the candidates it is
    /// measured against, not once for each (ADR 0014, rule 1).
    #[test]
    fn a_value_is_counted_once() {
        let names: Vec<String> = (0..200).map(|i| format!("proc.field{i}")).collect();
        let prepared = Candidates::new(names.iter().map(String::as_str));
        VALUES_COUNTED.with(|n| n.set(0));
        let _ = prepared.closest("proc.fielx");
        let counted = VALUES_COUNTED.with(std::cell::Cell::get);
        assert_eq!(counted, 1, "{counted} spellings counted");
    }

    /// The shared prefix and suffix are cut by whole characters, whatever
    /// their width.
    #[test]
    fn multi_byte_spellings_are_cut_by_characters() {
        assert_eq!(middles("é😀a😀é", "é😀b😀é"), ("a", "b"));
        assert_eq!(middles("😀", "😀😀"), ("", "😀"));
        assert_eq!(middles("éa", "èa"), ("é", "è"));
        assert_eq!(middles("", "é"), ("", "é"));
        assert_eq!(
            words("é😀 grand incidént", "é😀 grond incidént"),
            ("grand", "grond")
        );
        assert_eq!(words("😀 é", "😀 è"), ("é", "è"));
        let Shared { prefix, suffix, .. } = shared("aé😀", "aè😀");
        assert_eq!((prefix, suffix), (1, "😀".len()));
        assert_eq!(
            closest("Évènement😀", ["Évènemant😀", "Autre"]),
            Some("Évènemant😀")
        );
    }
}
