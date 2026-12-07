//! Kibana KQL (`kuery`): what its analysis answers is tied to the text and to
//! the parse, so an analyzer that answers nothing, a parse that counts
//! nothing, or a text slice that is empty fails the replay (#3024).
//!
//! The target's other checks (ranges in the text, the tokens tiling it, the
//! tree being the text, the work done) hold for an `analyze` that returns no
//! findings and no tokens, and for a `parse_tree` that returns 0, as they hold
//! for the real ones. These tie the three together and to the text, each in
//! the direction that a gutted function breaks and a working one never does,
//! on any input (not only the ones that are queries):
//!
//! - `tokens`: a text with a letter or a digit has tokens (a lone `\` is a
//!   character no token takes).
//! - `syntax`: a text the masked parse rejects (`opentide_kuery::parse_tree`
//!   counts errors) has a `KQL syntax error` diagnostic, and a diagnostic of
//!   that kind means the parse has an error.
//! - `whitespace`: a `Kibana needs whitespace` diagnostic names a keyword
//!   that really lacks it, read from the text beside the diagnostic's range
//!   (not from the crate's own `cut`).
//! - `missing`: `the query ends too early` is said only where the text before
//!   it does not end in an operator or a dangling keyword, and `a value is
//!   missing after` only where it does.

use opentide_analysis::HighlightToken;
use opentide_core::{Diagnostic, LineIndex, codes};

use crate::known;

/// The message prefix of a diagnostic made from the parse's first error.
const SYNTAX: &str = "KQL syntax error";

/// The whitespace Kibana's grammar reads (`check.rs`'s `is_kql_space`).
fn is_space(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n' | '\u{00A0}')
}

/// The checks of the module's header on the analysis of `text`.
pub fn exercise(text: &str, diagnostics: &[Diagnostic], tokens: &[HighlightToken]) {
    if text.chars().any(char::is_alphanumeric) && tokens.is_empty() {
        known::fail(
            "kuery_tokens",
            &format!(
                "kuery_tokens: the analysis of a text with a letter or a digit has no tokens: `{}`",
                text.escape_debug()
            ),
        );
        return;
    }
    let lines = LineIndex::new(text);
    let syntax = diagnostics
        .iter()
        .filter(|d| d.code == codes::KUERY_PARSE_ERROR && d.message.starts_with(SYNTAX))
        .count();
    let errors = opentide_kuery::parse_tree(text);
    if (errors > 0) != (syntax > 0) {
        known::fail(
            "kuery_syntax",
            &format!(
                "kuery_syntax: the parse has {errors} error(s) and the analysis {syntax} syntax diagnostic(s): `{}`",
                text.escape_debug()
            ),
        );
        return;
    }
    for d in diagnostics {
        let start = lines.offset(d.range.start);
        let end = lines.offset(d.range.end);
        if d.message.starts_with("Kibana needs whitespace") {
            whitespace(text, d, start, end);
        } else if d.message.starts_with(SYNTAX) {
            missing(text, d, start);
        }
    }
}

/// A `Kibana needs whitespace around|after `word`` finding: the range is the
/// keyword, and the whitespace it needs is not there. `not` needs it after;
/// `and` and `or` before and after.
fn whitespace(text: &str, d: &Diagnostic, start: usize, end: usize) {
    let (Some(word), Some(before), Some(after)) =
        (text.get(start..end), text.get(..start), text.get(end..))
    else {
        return;
    };
    let needs_before = !word.eq_ignore_ascii_case("not");
    let lacks = (needs_before && !before.chars().next_back().is_some_and(is_space))
        || !after.chars().next().is_some_and(is_space);
    if !lacks {
        known::fail(
            "kuery_whitespace",
            &format!(
                "kuery_whitespace: `{word}` is told to lack whitespace, and it has it: `{}` ({})",
                text.escape_debug(),
                d.message
            ),
        );
    }
}

/// The two messages of a missing piece, against the text that comes before
/// them: after an operator or a keyword a value or a query is missing; after
/// anything else the query ends too early.
fn missing(text: &str, d: &Diagnostic, start: usize) {
    let Some(before) = text.get(..start).map(str::trim_end) else {
        return;
    };
    let last = before
        .rsplit(|c: char| is_space(c) || matches!(c, '(' | '{'))
        .next()
        .unwrap_or("");
    let dangling = last.ends_with([':', '<', '>', '='])
        || ["or", "and", "not"]
            .iter()
            .any(|k| last.eq_ignore_ascii_case(k));
    let early = d.message.ends_with("the query ends too early");
    let named = d.message.contains("is missing after");
    if (early && dangling) || (named && !dangling) {
        known::fail(
            "kuery_missing",
            &format!(
                "kuery_missing: `{}` after the text `{}` (last word `{last}`): {}",
                d.message,
                before.escape_debug(),
                text.escape_debug()
            ),
        );
    }
}
