//! The words and arguments that the commands share: what `parser::stats`'s helpers read, for the
//! rules of the commands.

use super::{left, name_or_call, on, reserved, spells, text, value_list};
use crate::syntax::SyntaxKind as K;
use opentide_parse::{Tok, touching};
use vstd::prelude::*;

verus! {

// ---- Words
/// The word `word` in any case, as a command's keyword is read: a name or a field word.
pub open spec fn keyword(t: Seq<Tok>, i: int, word: Seq<char>) -> bool {
    (on(t, i, K::IDENT) || on(t, i, K::FIELD_WORD)) && spells(t[i].text, word)
}

/// Where a stage's arguments end: past the last token, at `|`, `]` or `)`.
pub open spec fn stage_end(t: Seq<Tok>, i: int) -> bool {
    i >= t.len() || on(t, i, K::PIPE) || on(t, i, K::R_BRACKET) || on(t, i, K::R_PAREN)
}

/// Whether token `i` is a name that is no number: a name, a field word or any other word, but
/// `AND`, `OR` and `NOT`.
pub open spec fn name(t: Seq<Tok>, i: int) -> bool {
    (on(t, i, K::IDENT) || on(t, i, K::FIELD_WORD) || on(t, i, K::SEARCH_WORD_TOKEN)) && !reserved(
        t,
        i,
    )
}

/// Whether token `i` can name a field: a [`name`], or a number (`sort 0 a`).
pub open spec fn field(t: Seq<Tok>, i: int) -> bool {
    name(t, i) || on(t, i, K::NUMBER_TOKEN)
}

/// Whether token `i` is a plain name: no field word, no number, and none of `AND`, `OR` and `NOT`.
pub open spec fn identifier(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IDENT) && !reserved(t, i)
}

/// Whether an option starts at token `i`: a [`field`] and `=`.
pub open spec fn option(t: Seq<Tok>, i: int) -> bool {
    field(t, i) && on(t, i + 1, K::EQ)
}

/// Whether token `i` is a name in double quotes, `"Display Name"`.
pub open spec fn quoted_name(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::STRING_TOKEN) && t[i].text.len() > 0 && t[i].text[0] == '"'
}

/// Whether a call starts at token `i`: a name, then `(`, with a blank between them or none.
pub open spec fn call(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IDENT) && on(t, i + 1, K::L_PAREN)
}

/// Whether token `i` is `true` or `false`, in lower or upper case, with no `(` after it: there it
/// names nothing, where a call may start.
pub open spec fn bare_boolean(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IDENT) && (t[i].text == "true"@ || t[i].text == "false"@ || t[i].text == "TRUE"@
        || t[i].text == "FALSE"@) && !on(t, i + 1, K::L_PAREN)
}

// ---- Names
/// Whether token `i` is a word: a name, a number or any other.
pub open spec fn word_token(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IDENT) || on(t, i, K::FIELD_WORD) || on(t, i, K::NUMBER_TOKEN) || on(
        t,
        i,
        K::SEARCH_WORD_TOKEN,
    )
}

/// Whether token `i` is a single quote by itself, which closes nothing.
pub open spec fn lone_quote(t: Seq<Tok>, i: int) -> bool {
    0 <= i < t.len() && t[i].text == "'"@
}

/// Where a name that starts at token `i` ends: a single quote glued to it is part of it (`count'`,
/// `user's`), and past one so are the words and quotes glued on.
pub open spec fn name_end(t: Seq<Tok>, i: int) -> int {
    glued_name(t, i + 1, lone_quote(t, i))
}

/// Where a name ends that goes to token `i` at least; `quoted` once it holds a quote.
pub open spec fn glued_name(t: Seq<Tok>, i: int, quoted: bool) -> int
    decreases t.len() - i,
{
    if 0 <= i < t.len() && touching(t, i - 1) && (lone_quote(t, i) || quoted && word_token(t, i)) {
        glued_name(t, i + 1, true)
    } else {
        i
    }
}

/// Where the commas from token `i` end: there may be none.
pub open spec fn comma_run(t: Seq<Tok>, i: int) -> int
    decreases t.len() - i,
{
    if on(t, i, K::COMMA) {
        comma_run(t, i + 1)
    } else {
        i
    }
}

// ---- Options
/// The name before an option's `=`: a string, or a [`name_end`] word.
pub open spec fn option_name_end(t: Seq<Tok>, i: int) -> int {
    if on(t, i, K::STRING_TOKEN) {
        i + 1
    } else {
        name_end(t, i)
    }
}

/// Whether an option's value starts at token `i`.
pub open spec fn starts_option_value(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::L_PAREN) || on(t, i, K::MACRO_TOKEN) || !reserved(t, i) && (on(t, i, K::IDENT)
        || on(t, i, K::FIELD_WORD) || on(t, i, K::NUMBER_TOKEN) || on(t, i, K::STRING_TOKEN) || on(
        t,
        i,
        K::GLOB_TOKEN,
    ) || on(t, i, K::SEARCH_WORD_TOKEN) || on(t, i, K::CALL_WORD))
}

/// `value_list | MACRO | name ("(" list? ")")? | FIELD_WORD | NUMBER | STRING | GLOB | WORD`: what
/// follows `name=`.
pub open spec fn option_value(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 6nat,
{
    if !starts_option_value(t, i) {
        None
    } else if on(t, i, K::L_PAREN) {
        value_list(t, i, false)
    } else if on(t, i, K::IDENT) {
        name_or_call(t, i)
    } else if on(t, i, K::FIELD_WORD) {
        Some(name_end(t, i))
    } else {
        Some(i + 1)
    }
}

/// `name "=" value`, at a name that an `=` follows: the token after the name is taken as it is.
pub open spec fn command_option(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 7nat,
{
    if i <= option_name_end(t, i) {
        option_value(t, option_name_end(t, i) + 1)
    } else {
        None
    }
}

/// `"PREFIX" "(" text ")"?`, at the keyword.
pub open spec fn prefix_clause(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    if on(t, i + 1, K::L_PAREN) {
        text(t, i + 2)
    } else {
        None
    }
}

// ---- What the rules of the commands need
/// A name takes its first token, and ends in the input.
pub proof fn lemma_name_end(t: Seq<Tok>, i: int)
    requires
        0 <= i < t.len(),
    ensures
        i < name_end(t, i) <= t.len(),
{
    lemma_glued_name(t, i + 1, lone_quote(t, i));
}

/// What is glued to a name goes on, never back.
pub proof fn lemma_glued_name(t: Seq<Tok>, i: int, quoted: bool)
    requires
        0 <= i <= t.len(),
    ensures
        i <= glued_name(t, i, quoted) <= t.len(),
    decreases t.len() - i,
{
    if 0 <= i < t.len() && touching(t, i - 1) && (lone_quote(t, i) || quoted && word_token(t, i)) {
        lemma_glued_name(t, i + 1, true);
    }
}

/// Commas are skipped up to what is none.
pub proof fn lemma_comma_run(t: Seq<Tok>, i: int)
    ensures
        i <= comma_run(t, i),
        !on(t, comma_run(t, i), K::COMMA),
        0 <= i <= t.len() ==> comma_run(t, i) <= t.len(),
    decreases t.len() - i,
{
    if on(t, i, K::COMMA) {
        lemma_comma_run(t, i + 1);
    }
}

/// What is in a directive or a `PREFIX(` ends no earlier than it starts.
pub proof fn lemma_text(t: Seq<Tok>, i: int)
    requires
        0 <= i,
    ensures
        text(t, i) matches Some(e) ==> i <= e,
    decreases crate::grammar::left(t, i),
{
    reveal_with_fuel(text, 2);
    if on(t, i, K::TERM_TEXT_TOKEN) || on(t, i, K::L_PAREN) || on(t, i, K::MACRO_TOKEN) {
        lemma_text(t, i + 1);
    } else if on(t, i, K::L_BRACKET) {
        if let Some(e) = crate::grammar::subsearch(t, i) {
            if crate::grammar::ahead(t, i, e) {
                lemma_text(t, e);
            }
        }
    }
}

} // verus!
