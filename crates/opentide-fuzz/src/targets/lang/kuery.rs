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
//! - `expected`: a syntax error that expects `:` expects a range operator
//!   too, and the other way: Kibana's grammar gives a field either (#3067).
//! - `hover`: an answer is one of the operators' texts and names an operator
//!   the query has; the crate's own table is not read (#3067).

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
        if let Some(fault) = expected_fault(&d.message) {
            known::fail(
                "kuery_expected",
                &format!("kuery_expected: {fault}: `{}`", text.escape_debug()),
            );
            return;
        }
    }
    for offset in hover_offsets(text, tokens) {
        let answer = opentide_kuery::hover(text, offset);
        if let Some(fault) = hover_fault(text, answer.as_deref()) {
            known::fail(
                "kuery_hover",
                &format!(
                    "kuery_hover: at byte {offset} of `{}`: {fault}",
                    text.escape_debug()
                ),
            );
            return;
        }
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

/// What a message that lists what was expected says wrong, if it does: `:` and a range
/// operator are what a field takes next, so a list holds both or neither.
fn expected_fault(message: &str) -> Option<String> {
    let (_, expected) = message.split_once("; expected ")?;
    let colon = expected.contains("`:`");
    let range = expected.contains("a range operator");
    (colon != range).then(|| {
        format!(
            "`{message}` expects {} and not {}",
            if colon { "`:`" } else { "a range operator" },
            if colon { "a range operator" } else { "`:`" }
        )
    })
}

/// The offsets hover is asked at: the text's start and end, and each token's start and end, up
/// to a few dozen.
fn hover_offsets(text: &str, tokens: &[HighlightToken]) -> Vec<usize> {
    let mut at = vec![0, text.len()];
    for token in tokens.iter().take(32) {
        at.push(token.span.start);
        at.push(token.span.end);
    }
    at.sort_unstable();
    at.dedup();
    at
}

/// The operators hover explains, read off the text of its answer (`**`and`** (KQL)`): not
/// the crate's table, so a table or an answer that drifts from it fails.
const OPERATOR_WORDS: [&str; 8] = ["and", "or", "not", ":", "<", "<=", ">", ">="];

/// What an answer of hover says wrong, if it does: it is nothing, or it names one operator, in
/// the format hover writes, and the text has that operator (any case).
fn hover_fault(text: &str, answer: Option<&str>) -> Option<String> {
    let answer = answer?;
    let Some(rest) = answer.strip_prefix("**`") else {
        return Some(format!(
            "the answer `{}` does not start with an operator",
            answer.escape_debug()
        ));
    };
    let Some((word, tail)) = rest.split_once("`** (KQL)\n\n") else {
        return Some(format!(
            "the answer `{}` is not an operator's text",
            answer.escape_debug()
        ));
    };
    if !OPERATOR_WORDS.contains(&word) {
        return Some(format!("`{word}` is no operator"));
    }
    if !tail.contains("[Elastic docs](") {
        return Some(format!("the answer for `{word}` has no link to the docs"));
    }
    if !text.to_ascii_lowercase().contains(word) {
        return Some(format!("the text has no `{word}` to explain"));
    }
    None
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

#[cfg(test)]
mod tests {
    use super::*;

    /// The messages of the crate's analysis of `text`.
    fn messages(text: &str) -> Vec<String> {
        opentide_kuery::analyze(text, |_| false)
            .diagnostics
            .into_iter()
            .map(|d| d.message)
            .collect()
    }

    /// #3067: `SyntaxKind::describe` named no range operator, and the replay held nothing that
    /// says what a field expects: a list with `:` and no range operator is a fault, whichever
    /// is missing.
    #[test]
    fn a_field_expects_a_colon_and_a_range_operator_together() {
        let said = messages("a )");
        let message = said
            .iter()
            .find(|m| m.contains("; expected "))
            .expect("a syntax error that lists what was expected");
        assert!(message.contains("a range operator"), "{message}");
        assert_eq!(expected_fault(message), None);
        let no_range = message.replace(", a range operator", "");
        assert!(expected_fault(&no_range).is_some_and(|f| f.contains("not a range operator")));
        let no_colon = message.replace(", `:`", "");
        assert!(expected_fault(&no_colon).is_some_and(|f| f.contains("not `:`")));
        // Lists with neither, and messages with no list, are no fault.
        assert_eq!(
            expected_fault("KQL syntax error near `)`; expected a value, `not`, or `(`"),
            None
        );
        assert_eq!(
            expected_fault("KQL syntax error: the query ends too early"),
            None
        );
    }

    /// #3067: `hover` answered a fixed text and the replay never read the answer.
    #[test]
    fn hover_is_an_operators_text_for_an_operator_the_query_has() {
        let query = "a and b";
        let answer = opentide_kuery::hover(query, 2).expect("hover on `and`");
        assert_eq!(hover_fault(query, Some(&answer)), None);
        assert_eq!(hover_fault(query, None), None);
        assert!(hover_fault(query, Some("xyzzy")).is_some());
        assert!(hover_fault("a or b", Some(&answer)).is_some_and(|f| f.contains("no `and`")));
        assert!(hover_fault(query, Some(&answer.replace("and", "xor"))).is_some());
        assert!(hover_fault(query, Some(&answer.replace("[Elastic docs](", "("))).is_some());
    }

    /// The checks hold for the analysis of real queries, a range among them.
    #[test]
    fn the_checks_hold_for_queries_with_operators() {
        for query in [
            "a )",
            "a:1 and b >= 2",
            "NOT a < 3 or (b:c)",
            "a: ",
            "x:{y:1 or z <= 4}",
        ] {
            let found = opentide_kuery::analyze(query, |_| false);
            exercise(query, &found.diagnostics, &found.tokens);
        }
    }

    /// The offsets hover is asked at, exactly: the ends of the text and of each token, sorted,
    /// once each (#3067: a function that returned none left hover unexercised).
    #[test]
    fn hover_is_asked_at_the_ends_of_the_text_and_of_each_token() {
        let tokens = |query: &str| opentide_kuery::analyze(query, |_| false).tokens;
        assert_eq!(
            hover_offsets("a and b", &tokens("a and b")),
            [0, 1, 2, 5, 6, 7]
        );
        // The text's end is not a token's: `a )` ends in a token, `a ) ` after it.
        assert_eq!(hover_offsets("a )", &tokens("a )")), [0, 1, 2, 3]);
        assert_eq!(hover_offsets("a ) ", &tokens("a ) ")), [0, 1, 2, 3, 4]);
        assert_eq!(hover_offsets("", &[]), [0]);
        // Only the first 32 tokens are used, so a long query costs a bounded number of hovers.
        let long = "a:1 and ".repeat(40);
        let offsets = hover_offsets(&long, &tokens(&long));
        assert!(offsets.len() <= 2 + 2 * 32, "{}", offsets.len());
        assert!(offsets.len() > 32, "{}", offsets.len());
        assert!(
            offsets.windows(2).all(|pair| pair[0] < pair[1]),
            "{offsets:?}"
        );
    }

    /// What `exercise` fails with, or `None` when it passes.
    fn failure(
        text: &str,
        diagnostics: &[Diagnostic],
        tokens: &[HighlightToken],
    ) -> Option<String> {
        let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            exercise(text, diagnostics, tokens);
        }));
        caught.err().map(|payload| {
            payload
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| payload.downcast_ref::<&str>().map(|m| (*m).to_owned()))
                .unwrap_or_default()
        })
    }

    /// Each check of `exercise` fails on an analysis that breaks it, one case each, and the
    /// real analysis of the same text passes (#3067: replacing `exercise` with nothing passed).
    #[test]
    fn each_check_fails_on_an_analysis_that_breaks_it() {
        let analysis = |query: &str| opentide_kuery::analyze(query, |_| false);
        let good = analysis("a )");
        assert_eq!(failure("a )", &good.diagnostics, &good.tokens), None);

        // No tokens for a text with letters.
        let message = failure("a )", &good.diagnostics, &[]).expect("tokens");
        assert!(message.starts_with("[kuery_tokens]"), "{message}");
        // A text the parse rejects, with no syntax diagnostic.
        let message = failure("a )", &[], &good.tokens).expect("syntax");
        assert!(message.starts_with("[kuery_syntax]"), "{message}");
        // A syntax diagnostic for a text that parses.
        let fine = analysis("a:1");
        let mut broken = good.diagnostics.clone();
        broken.truncate(1);
        let message = failure("a:1", &broken, &fine.tokens).expect("syntax the other way");
        assert!(message.starts_with("[kuery_syntax]"), "{message}");
        // An expected set with `:` and no range operator.
        let mut lopsided = good.diagnostics.clone();
        for d in &mut lopsided {
            d.message = d.message.replace(", a range operator", "");
        }
        let message = failure("a )", &lopsided, &good.tokens).expect("expected");
        assert!(message.starts_with("[kuery_expected]"), "{message}");
    }
}

#[cfg(test)]
mod known_bad {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use opentide_analysis::{AnalyzeRequest, LanguageId, MemoryWorkspace};
    use opentide_core::ByteSpan;

    use super::*;

    /// The analysis of `text` as the target reads it.
    fn analyzed(text: &str) -> (Vec<Diagnostic>, Vec<HighlightToken>) {
        let host = MemoryWorkspace::default();
        let response = opentide_analysis::analyze(
            &host,
            AnalyzeRequest {
                uri: "/w/fuzz.query".to_string(),
                language: LanguageId::Kuery,
                text: text.to_string(),
            },
        );
        (response.diagnostics, response.tokens)
    }

    /// Whether the checks refuse this analysis of `text`.
    fn refused(text: &str, diagnostics: &[Diagnostic], tokens: &[HighlightToken]) -> bool {
        catch_unwind(AssertUnwindSafe(|| exercise(text, diagnostics, tokens))).is_err()
    }

    /// A finding of the parse error code over `start..end` of `text`.
    fn finding(text: &str, start: usize, end: usize, message: &str) -> Diagnostic {
        Diagnostic::error(
            codes::KUERY_PARSE_ERROR,
            message,
            LineIndex::new(text).range(ByteSpan::new(start, end)),
        )
    }

    /// What the analysis answers of a text is what the checks hold: queries,
    /// errors of every kind and no query at all pass.
    #[test]
    fn what_the_analysis_says_of_a_text_passes() {
        for text in [
            "a: b",
            "a:b and c:d",
            "not a:b",
            "a:1and b:2",
            "a:1 and(b:2)",
            "not(a:1)",
            "NOT(a:1)",
            "a: ",
            "a:",
            "a <",
            "(a:",
            "a and",
            "a OR",
            "(not",
            "a b c",
            "a:\"x",
            "()",
            "  ",
            "",
            "\\",
            "\u{a0}a",
        ] {
            let (diagnostics, tokens) = analyzed(text);
            assert!(
                !refused(text, &diagnostics, &tokens),
                "{text:?}: {diagnostics:?}"
            );
        }
    }

    /// A text with a letter has tokens; one with none may have none.
    #[test]
    fn a_text_with_a_letter_or_a_digit_has_tokens() {
        let (diagnostics, tokens) = analyzed("a: b");
        assert!(!tokens.is_empty());
        assert!(refused("a: b", &diagnostics, &[]), "no tokens for `a: b`");
        assert!(refused("7", &analyzed("7").0, &[]), "no tokens for a digit");
        assert!(!refused("  ", &[], &[]), "white space has none");
    }

    /// A text the parse rejects has a syntax diagnostic and one it accepts has
    /// none; a finding that is no syntax error does not count as one.
    #[test]
    fn the_parse_and_the_syntax_diagnostics_agree() {
        let (diagnostics, tokens) = analyzed("a:");
        assert!(opentide_kuery::parse_tree("a:") > 0);
        assert!(!refused("a:", &diagnostics, &tokens));
        assert!(refused("a:", &[], &tokens), "an error and no diagnostic");
        let (clean, tokens) = analyzed("a: b");
        assert_eq!(opentide_kuery::parse_tree("a: b"), 0);
        let syntax = finding("a: b", 0, 4, "KQL syntax error: the query ends too early");
        assert!(
            refused("a: b", &[syntax], &tokens),
            "a diagnostic and no error"
        );
        assert!(!refused("a: b", &clean, &tokens));
        // The code is part of what makes it a syntax error: another finding with
        // the words is not one, and a finding of the code with other words is not.
        let other = Diagnostic::error(
            "kuery_other",
            "KQL syntax error: x",
            LineIndex::new("a: b").range(ByteSpan::new(0, 1)),
        );
        assert!(!refused("a: b", &[other], &tokens));
        let spacing = finding("a: b", 0, 1, "Kibana needs whitespace around `a`");
        assert!(
            !refused("a: b", &[spacing], &tokens),
            "a whitespace finding is no syntax error"
        );
    }

    /// A finding that names a keyword that lacks white space is held to the text:
    /// every white space the grammar reads counts, no other does.
    #[test]
    fn a_keyword_told_to_lack_white_space_really_does() {
        let told = |text: &str, word: &str| {
            let start = text.find(word).expect("the keyword");
            let around = if word.eq_ignore_ascii_case("not") {
                "after"
            } else {
                "around"
            };
            let found = finding(
                text,
                start,
                start + word.len(),
                &format!("Kibana needs whitespace {around} `{word}`"),
            );
            let (mut diagnostics, tokens) = analyzed(text);
            diagnostics.push(found);
            refused(text, &diagnostics, &tokens)
        };
        // It lacks: before, after, both; `not` only after.
        assert!(!told("a:1and b:2", "and"));
        assert!(!told("a:1 and(b:2)", "and"));
        assert!(!told("a:1and(b:2)", "and"));
        assert!(!told("not(a:1)", "not"));
        assert!(!told("(not(a:1))", "not"));
        // It has it: the finding is wrong.
        assert!(told("a:1 and b:2", "and"));
        assert!(told("not a:1", "not"));
        // `not` needs nothing before it.
        assert!(told("(not a:1)", "not"));
        assert!(told("a:1 or b:2", "or"));
        // Each white space of Kibana's grammar is one, on either side.
        for space in [" ", "\t", "\r", "\n", "\u{a0}"] {
            assert!(
                told(&format!("a:1{space}and{space}b:2"), "and"),
                "{space:?}"
            );
            assert!(told(&format!("not{space}a:1"), "not"), "{space:?}");
        }
        // A space that is not one of them is none.
        assert!(!told("a:1\u{2003}and\u{2003}b:2", "and"));
        assert!(!told("not\u{2003}a:1", "not"));
    }

    /// The two messages of a missing piece are held to the text before them.
    #[test]
    fn a_missing_piece_is_named_by_what_comes_before_it() {
        // Each text has a syntax error, so that a finding of the kind agrees with
        // the parse and only what it says is held.
        let at_end = |text: &str, message: &str| {
            assert!(opentide_kuery::parse_tree(text) > 0, "{text:?} parses");
            let (mut diagnostics, tokens) = analyzed(text);
            diagnostics.push(finding(text, text.len(), text.len(), message));
            refused(text, &diagnostics, &tokens)
        };
        let early = "KQL syntax error: the query ends too early";
        let value = "KQL syntax error: a value is missing after `x`";
        let query = "KQL syntax error: a query is missing after `x`";
        // After an operator or a keyword the query is not "too early": it lacks a
        // value or a query.
        for dangling in [
            "a:", "a: ", "a <", "a>", "(a =", "(not", "(Not", "(NOT", "(or", "(OR", "(and", "(AnD",
            "{and",
        ] {
            assert!(at_end(dangling, early), "{dangling:?} is not too early");
            assert!(!at_end(dangling, value), "{dangling:?}");
            assert!(!at_end(dangling, query), "{dangling:?}");
        }
        // After anything else the query ends too early, and lacks no value.
        for plain in [
            "(a", "(a:b", "a:(b", "a:{b", "(a or b", "a:b)", "(order", "(android", "(nothing",
        ] {
            assert!(!at_end(plain, early), "{plain:?}");
            assert!(at_end(plain, value), "{plain:?} lacks no value");
            assert!(at_end(plain, query), "{plain:?} lacks no query");
        }
        // A message of another kind is not held.
        assert!(!at_end("a:", "KQL syntax error: something else"));
        assert!(!at_end("(a", "KQL syntax error: something else"));
    }
}
