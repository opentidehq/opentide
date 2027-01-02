//! What the texts of [`super::read`] give of what a search writes.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::is_white_space;

#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::unslashed;
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::{trim_end, trimmed};

verus! {

/// What a quoted word holds between its quotes, as it is written, and the quote: what follows a
/// first `"` or `'`, without one more of it at the end where there is one. None for a word that
/// does not begin with a quote.
pub(super) open spec fn quoted_in(t: Text) -> Option<(Text, char)> {
    if t.len() > 0 && (t[0] == '"' || t[0] == '\'') {
        let rest = t.skip(1);
        if rest.len() > 0 && rest.last() == t[0] {
            Some((rest.drop_last(), t[0]))
        } else {
            Some((rest, t[0]))
        }
    } else {
        None
    }
}

/// A text, where it is in double quotes what stands inside them with its escapes read.
pub(super) open spec fn written(t: Text) -> Text {
    match quoted_in(t) {
        Some((inside, quote)) => if quote == '"' {
            unslashed(inside)
        } else {
            t
        },
        None => t,
    }
}

/// A word of a table command: `\\` and `\"` are their second character, a `"` alone is nothing,
/// and every other character is itself.
pub(super) open spec fn bare(t: Text) -> Text
    decreases t.len(),
{
    if t.len() >= 2 && t[0] == '\\' && (t[1] == '\\' || t[1] == '"') {
        seq![t[1]] + bare(t.skip(2))
    } else if t.len() == 0 {
        t
    } else if t[0] == '"' {
        bare(t.skip(1))
    } else {
        seq![t[0]] + bare(t.skip(1))
    }
}

/// Where a character first stands in a text: its length where it does not.
pub(super) open spec fn first_of(t: Text, c: char) -> int
    decreases t.len(),
{
    if t.len() == 0 || t[0] == c {
        0
    } else {
        1 + first_of(t.skip(1), c)
    }
}

/// What stands after the first `=`, without white space around it; else the empty text.
pub(super) open spec fn equalled(t: Text) -> Text {
    let at = first_of(t, '=');
    if at < t.len() {
        trimmed(t.skip(at + 1))
    } else {
        Seq::empty()
    }
}

/// The value of a term that sets the window: without white space around it, and what stands inside
/// either quote as it is written.
pub(super) open spec fn timed_of(t: Text) -> Text {
    match quoted_in(trimmed(t)) {
        Some((inside, _)) => inside,
        None => trimmed(t),
    }
}

/// A text without the backticks at its start.
pub(super) open spec fn behind_ticks(t: Text) -> Text
    decreases t.len(),
{
    if t.len() > 0 && t[0] == '`' {
        behind_ticks(t.skip(1))
    } else {
        t
    }
}

/// A text without the backticks at its end.
pub(super) open spec fn before_ticks(t: Text) -> Text
    decreases t.len(),
{
    if t.len() > 0 && t.last() == '`' {
        before_ticks(t.drop_last())
    } else {
        t
    }
}

/// A macro's call: the name before the first `(`, without white space around it, and what follows
/// that `(`, without white space at its end and then without one `)`.
pub(super) open spec fn called_as(t: Text) -> (Text, Option<Text>) {
    let inside = before_ticks(behind_ticks(t));
    let at = first_of(inside, '(');
    let given = if at < inside.len() {
        let rest = trim_end(inside.skip(at + 1));
        Some(
            if rest.len() > 0 && rest.last() == ')' {
                rest.drop_last()
            } else {
                rest
            },
        )
    } else {
        None
    };
    (trimmed(inside.take(at)), given)
}

} // verus!
