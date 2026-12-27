//! Patterns over whole elements: a star is any run of them, none too, and
//! every other part of the pattern takes one.
//!
//! [`before`] is the one step of the match, whatever the elements are. The
//! characters of a text are one kind ([`matches()`]); the folders of a path are
//! another (`opentide_schema::configuration::conditions::match_path`). The
//! step works on a row of answers, one per place in the text, so a match costs
//! the pattern times the text at most, whatever the pattern.
//!
//! [`crate::datasets::glob_matches`] is the linear match for a pattern whose
//! only wildcard is `*`: it compares runs of bytes, which a wildcard for one
//! character breaks up.

use vstd::prelude::*;

/// The row of answers for a pattern from one part on, given the row for the
/// pattern after it.
///
/// `after[j]` says whether the rest of the pattern matches the text from place
/// `j`, and `fits[j]` whether this part takes the element at `j`. A star takes
/// any run.
#[must_use]
#[verus_spec(r =>
    requires
        after@.len() == fits@.len() + 1,
    ensures
        r@.len() == after@.len(),
        forall|j: int| 0 <= j < r@.len() ==> #[trigger] r@[j] == if star {
            after@[j] || (j < fits@.len() && r@[j + 1])
        } else {
            j < fits@.len() && fits@[j] && after@[j + 1]
        },
)]
pub fn before(star: bool, fits: &[bool], after: &[bool]) -> Vec<bool> {
    let n = fits.len();
    let mut row: Vec<bool> = Vec::with_capacity(after.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == fits@.len(),
            after@.len() == n + 1,
            i <= n + 1,
            row@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] row@[j] == (!star && j < n && fits@[j]
                && after@[j + 1]),
        decreases n + 1 - i,
    ))]
    while i < after.len() {
        row.push(!star && i < n && fits[i] && after[i + 1]);
        i += 1;
    }
    if star {
        // From the end: a star that matches from `j + 1` on matches from `j`.
        let mut reached = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                star,
                n == fits@.len(),
                after@.len() == n + 1,
                i <= n + 1,
                row@.len() == n + 1,
                i <= n ==> reached == row@[i as int],
                i == n + 1 ==> !reached,
                forall|j: int| i <= j < n + 1 ==> #[trigger] row@[j] == (after@[j] || (j < n
                    && row@[j + 1])),
            decreases i,
        ))]
        while i > 0 {
            i -= 1;
            reached = after[i] || reached;
            row.set(i, reached);
        }
    }
    row
}

/// Whether the whole text matches the pattern: `many` is any run of
/// characters, none too, `one` exactly one character, and any other character
/// itself, letter case included.
#[must_use]
#[verus_spec(r =>
    ensures
        r == glob(pattern@, text@, many, one),
)]
pub fn matches(pattern: &[char], text: &[char], many: char, one: Option<char>) -> bool {
    let n = text.len();
    // The empty pattern matches at the end of the text alone.
    let mut row: Vec<bool> = Vec::with_capacity(n);
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == text@.len(),
            j <= n,
            row@.len() == j,
            forall|k: int| 0 <= k < j ==> !#[trigger] row@[k],
        decreases n - j,
    ))]
    while j < n {
        row.push(false);
        j += 1;
    }
    row.push(true);
    let mut i = pattern.len();
    proof! {
        assert forall|k: int| 0 <= k <= n implies #[trigger] row@[k] == glob(
            pattern@.skip(i as int), text@.skip(k), many, one) by {
            assert(pattern@.skip(i as int).len() == 0);
            assert(text@.skip(k).len() == n - k);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == text@.len(),
            i <= pattern@.len(),
            row@.len() == n + 1,
            forall|k: int| 0 <= k <= n ==> #[trigger] row@[k] == glob(pattern@.skip(i as int),
                text@.skip(k), many, one),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        let part = pattern[i];
        let any = match one {
            Some(single) => part == single,
            None => false,
        };
        let mut fits: Vec<bool> = Vec::with_capacity(n);
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == text@.len(),
                j <= n,
                any == (Some(part) == one),
                fits@.len() == j,
                forall|k: int| 0 <= k < j ==> #[trigger] fits@[k] == (Some(part) == one || part
                    == text@[k]),
            decreases n - j,
        ))]
        while j < n {
            fits.push(any || part == text[j]);
            j += 1;
        }
        let next = before(part == many, fits.as_slice(), row.as_slice());
        proof! {
            let p = pattern@.skip(i as int);
            assert(p[0] == part);
            assert(p.skip(1) =~= pattern@.skip(i + 1));
            lemma_row(p, text@, many, one, fits@, row@, next@, 0);
        }
        row = next;
    }
    proof! {
        assert(pattern@.skip(0) =~= pattern@);
        assert(text@.skip(0) =~= text@);
    }
    row[0]
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether the whole text matches the pattern, character by character.
pub open spec fn glob(p: Seq<char>, t: Seq<char>, many: char, one: Option<char>) -> bool
    decreases p.len() + t.len(),
{
    if p.len() == 0 {
        t.len() == 0
    } else if p[0] == many {
        glob(p.skip(1), t, many, one) || (t.len() > 0 && glob(p, t.skip(1), many, one))
    } else {
        t.len() > 0 && (Some(p[0]) == one || p[0] == t[0]) && glob(p.skip(1), t.skip(1), many, one)
    }
}

/// The row that `before` gives is the row of `glob`, from place `j` on.
proof fn lemma_row(
    p: Seq<char>,
    t: Seq<char>,
    many: char,
    one: Option<char>,
    fits: Seq<bool>,
    after: Seq<bool>,
    row: Seq<bool>,
    j: int,
)
    requires
        p.len() > 0,
        fits.len() == t.len(),
        after.len() == t.len() + 1,
        row.len() == t.len() + 1,
        0 <= j <= t.len() + 1,
        forall|k: int|
            0 <= k < t.len() ==> #[trigger] fits[k] == (Some(p[0]) == one || p[0] == t[k]),
        forall|k: int|
            0 <= k <= t.len() ==> #[trigger] after[k] == glob(p.skip(1), t.skip(k), many, one),
        forall|k: int|
            0 <= k < row.len() ==> #[trigger] row[k] == if p[0] == many {
                after[k] || (k < t.len() && row[k + 1])
            } else {
                k < t.len() && fits[k] && after[k + 1]
            },
    ensures
        forall|k: int| j <= k <= t.len() ==> #[trigger] row[k] == glob(p, t.skip(k), many, one),
    decreases t.len() + 1 - j,
{
    if j <= t.len() {
        lemma_row(p, t, many, one, fits, after, row, j + 1);
        let rest = t.skip(j);
        if j < t.len() {
            assert(rest[0] == t[j]);
            assert(rest.skip(1) =~= t.skip(j + 1));
            assert(fits[j] == (Some(p[0]) == one || p[0] == t[j]));
            assert(after[j + 1] == glob(p.skip(1), t.skip(j + 1), many, one));
        }
        assert(after[j] == glob(p.skip(1), rest, many, one));
        assert(row[j] == glob(p, rest, many, one));
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn on(pattern: &str, text: &str) -> bool {
        let of = |text: &str| text.chars().collect::<Vec<char>>();
        matches(&of(pattern), &of(text), '*', Some('?'))
    }

    #[test]
    fn a_star_is_any_run_and_a_question_mark_one_character() {
        for (pattern, text, expected) in [
            ("", "", true),
            ("", "a", false),
            ("*", "", true),
            ("*", "abc", true),
            ("?", "", false),
            ("?", "é", true),
            ("?", "ab", false),
            ("a*c", "ac", true),
            ("a*c", "abcbc", true),
            ("a*c", "abcb", false),
            ("*b?", "abab", false),
            ("*b?", "ababa", true),
            ("**a", "ba", true),
            ("[SEN]*", "[SEN]x", true),
            ("[SEN]*", "Sx", false),
            ("abc", "abd", false),
            ("abc", "ABC", false),
        ] {
            assert_eq!(on(pattern, text), expected, "{pattern:?} {text:?}");
        }
    }

    #[test]
    fn the_wildcards_are_the_callers() {
        let of = |text: &str| text.chars().collect::<Vec<char>>();
        assert!(matches(&of("a%_"), &of("abc"), '%', Some('_')));
        assert!(!matches(&of("a*"), &of("abc"), '%', Some('_')));
        // With no wildcard for one character, `?` is itself.
        assert!(!matches(&of("a?"), &of("ab"), '*', None));
        assert!(matches(&of("a?"), &of("a?"), '*', None));
    }

    /// The pattern that a match by trying every split takes for ever on.
    #[test]
    fn many_stars_cost_the_pattern_times_the_text() {
        let pattern = "a*".repeat(200) + "b";
        assert!(!on(&pattern, &"a".repeat(2000)));
    }

    #[test]
    fn a_step_reads_the_row_after_it() {
        assert_eq!(
            before(true, &[false, false], &[false, true, false]),
            [true, true, false]
        );
        assert_eq!(
            before(false, &[true, false], &[false, true, true]),
            [true, false, false]
        );
    }
}
