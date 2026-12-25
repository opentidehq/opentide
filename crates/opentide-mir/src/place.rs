//! The places of a regular expression (specs/mir.md, "Regular expressions",
//! "Places").

use vstd::prelude::*;

use opentide_semantics::pattern::{Edge, Named, Place};
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{char_at, in_word, is_place, marks};

use crate::tree::{is_among, is_digit, is_word_character};
use crate::unicode::category;

/// Whether a character has the category `Mn`.
#[verus_spec(r =>
    ensures
        r == (opentide_semantics::unicode::category(c) == ('M', 'n')),
)]
fn is_mark(c: char) -> bool {
    let (a, b) = category(c);
    a == 'M' && b == 'n'
}

/// Whether the mark at a place stands behind a letter or a digit, other marks
/// between.
#[verus_spec(r =>
    requires
        i < s@.len(),
    ensures
        r == marks(s@, i as int),
)]
fn is_marking(s: &[char], i: usize) -> bool {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j < s@.len(),
            marks(s@, i as int) == marks(s@, j as int),
        decreases j,
    ))]
    while j > 0 && is_mark(s[j]) {
        j -= 1;
    }
    let (a, _) = category(s[j]);
    proof! { reveal_with_fuel(marks, 2); }
    !is_mark(s[j]) && (a == 'L' || is_digit(s[j]))
}

/// Whether the character at a place belongs to a word.
#[verus_spec(r =>
    ensures
        r == in_word(of, s@, i as int),
)]
fn is_in_word(of: Edge, s: &[char], i: usize) -> bool {
    if i >= s.len() {
        return false;
    }
    let c = s[i];
    match of {
        Edge::Ascii => is_among(Named::Word, c),
        Edge::Java => is_among(Named::Word, c) || (is_mark(c) && is_marking(s, i)),
        Edge::Unicode => is_among(Named::UnicodeWord, c),
        Edge::NoJoiner => is_word_character(c),
    }
}

/// Whether a place of the text is one of these.
#[verus_spec(r =>
    ensures
        r == is_place(of, s@, at as int),
)]
pub(crate) fn is_at(of: Place, s: &[char], at: usize) -> bool {
    proof! { reveal(is_place); }
    let n = s.len();
    let before = if at > 0 && at <= n {
        Some(s[at - 1])
    } else {
        None
    };
    let after = if at < n { Some(s[at]) } else { None };
    proof! {
        assert(before == char_at(s@, at - 1));
        assert(after == char_at(s@, at as int));
    }
    let newline_before = matches!(before, Some('\n'));
    let newline_after = matches!(after, Some('\n'));
    let within = matches!(before, Some('\r')) && newline_after;
    let ends_before = !within
        && match before {
            Some(c) => is_among(Named::LineEnd, c),
            None => false,
        };
    let ends_after = !within
        && match after {
            Some(c) => is_among(Named::LineEnd, c),
            None => false,
        };
    match of {
        Place::Start => at == 0,
        Place::End => at == n,
        Place::AfterNewline => at == 0 || newline_before,
        Place::BeforeNewline => at == n || newline_after,
        Place::LineStart => at == 0 || (newline_before && at < n),
        Place::LastNewline => at == n || (newline_after && n - at == 1),
        Place::RubyLineEnd => newline_after || (at == n && !newline_before),
        Place::JavaLineStart => at < n && (at == 0 || ends_before),
        Place::JavaLineEnd => at == n || ends_after,
        Place::LastLineEnd => {
            at == n
                || (ends_after
                    && (n - at == 1
                        || (n - at == 2 && matches!(after, Some('\r')) && s[at + 1] == '\n')))
        }
        Place::Edge(of, edge) => {
            let left = at > 0 && is_in_word(of, s, at - 1);
            (left != is_in_word(of, s, at)) == edge
        }
    }
}
