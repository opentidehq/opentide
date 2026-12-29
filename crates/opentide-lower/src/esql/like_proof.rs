//! The proofs of `LIKE` and `RLIKE`: what the patterns of one are, and what the
//! lowering does with them before it makes a test.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::cased_proof::in_case_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

verus! {

/// A character that a pattern of `LIKE` gives a meaning.
pub(super) open spec fn glob_special(c: char) -> bool {
    c == '*' || c == '?' || c == '\\'
}

/// A character that a pattern of `RLIKE` gives a meaning (Lucene's `RegExp`).
pub(super) open spec fn regex_special(c: char) -> bool {
    c == '.' || c == '?' || c == '+' || c == '*' || c == '|' || c == '{' || c == '}' || c == '['
        || c == ']' || c == '(' || c == ')' || c == '"' || c == '\\' || c == '#' || c == '@' || c
        == '&' || c == '<' || c == '>' || c == '~'
}

/// A character that a pattern gives a meaning.
pub(super) open spec fn special(c: char, regex: bool) -> bool {
    if regex {
        regex_special(c)
    } else {
        glob_special(c)
    }
}

/// Whether a pattern is a text of itself: no character of it has a meaning.
pub(super) open spec fn plain_text(p: Text, regex: bool) -> bool {
    forall|i: int| 0 <= i < p.len() ==> !special(#[trigger] p[i], regex)
}

/// A plain pattern with one more character.
pub(super) proof fn lemma_plain_push(s: Text, c: char, regex: bool)
    ensures
        plain_text(s.push(c), regex) == (plain_text(s, regex) && !special(c, regex)),
{
    if plain_text(s.push(c), regex) {
        assert(s.push(c)[s.len() as int] == c);
        assert forall|i: int| 0 <= i < s.len() implies !special(#[trigger] s[i], regex) by {
            assert(s.push(c)[i] == s[i]);
        }
    }
    if plain_text(s, regex) && !special(c, regex) {
        assert forall|i: int| 0 <= i < s.push(c).len() implies !special(
            #[trigger] s.push(c)[i],
            regex,
        ) by {
            if i < s.len() {
                assert(s.push(c)[i] == s[i]);
            }
        }
    }
}

/// A text of stars alone, and not empty: what `LIKE` of it asks is whether there
/// is a value.
pub(super) open spec fn stars_only(p: Text) -> bool {
    p.len() > 0 && forall|i: int| 0 <= i < p.len() ==> (#[trigger] p[i]) == '*'
}

/// A text of stars alone with one more character.
pub(super) proof fn lemma_stars_push(s: Text, c: char)
    ensures
        (forall|i: int| 0 <= i < s.push(c).len() ==> (#[trigger] s.push(c)[i]) == '*') == ((forall|
            i: int,
        |
            0 <= i < s.len() ==> (#[trigger] s[i]) == '*') && c == '*'),
{
    if forall|i: int| 0 <= i < s.push(c).len() ==> (#[trigger] s.push(c)[i]) == '*' {
        assert(s.push(c)[s.len() as int] == c);
        assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i]) == '*' by {
            assert(s.push(c)[i] == s[i]);
        }
    }
    if (forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]) == '*') && c == '*' {
        assert forall|i: int| 0 <= i < s.push(c).len() implies (#[trigger] s.push(c)[i]) == '*' by {
            if i < s.len() {
                assert(s.push(c)[i] == s[i]);
            }
        }
    }
}

/// The texts that some strings are.
pub(super) open spec fn views(of: Seq<String>) -> Seq<Text> {
    of.map_values(|s: String| s@)
}

/// The texts among some that are in the case that a call puts a text in.
pub(super) open spec fn in_the_case_of(of: Seq<Text>, lower: bool) -> Seq<Text> {
    of.filter(|p: Text| in_case_of(p, lower))
}

/// Filtering one more text.
pub(super) proof fn lemma_filter_push(s: Seq<Text>, x: Text, f: spec_fn(Text) -> bool)
    ensures
        s.push(x).filter(f) == s.filter(f) + (if f(x) {
            seq![x]
        } else {
            Seq::empty()
        }),
{
    reveal(Seq::filter);
    assert(s.push(x).drop_last() =~= s);
    assert(s.push(x).last() == x);
}

/// Whether a pattern is of ASCII alone, each of some are.
pub(super) open spec fn each_ascii(of: Seq<String>, n: int) -> bool {
    forall|i: int| 0 <= i < n ==> super::cased_proof::ascii_text((#[trigger] of[i])@)
}

/// What the engine's automaton for a regular expression says of whether it
/// matches every text; `None` where it tells none.
pub uninterp spec fn regex_all(pattern: Text) -> Option<bool>;

/// What one pattern says of whether it asks only for a value.
pub(super) open spec fn asks_a_value(pattern: Text, regex: bool) -> Option<bool> {
    if regex {
        regex_all(pattern)
    } else {
        Some(stars_only(pattern))
    }
}

/// What a pattern adds to what the patterns before it said.
pub(super) open spec fn every_step(every: Option<bool>, one: Option<bool>) -> Option<bool> {
    if every == Some(true) || one == Some(true) {
        Some(true)
    } else if every == Some(false) && one == Some(false) {
        Some(false)
    } else {
        None
    }
}

/// Whether one of the first `n` patterns asks only for a value: `Some(false)`
/// where none does, `None` where nobody reads that of a regular expression.
pub(super) open spec fn every_of(patterns: Seq<Text>, regex: bool, n: nat) -> Option<bool>
    decreases n,
{
    if n == 0 {
        Some(false)
    } else {
        every_step(every_of(patterns, regex, (n - 1) as nat), asks_a_value(patterns[n - 1], regex))
    }
}

} // verus!
