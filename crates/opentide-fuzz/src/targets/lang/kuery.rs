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
//!
//! And, with #3604, what the analysis says is held to the text where Kibana's
//! grammar decides it, not only to the parse:
//!
//! - `completion`: after a value and a space, `and` and `or` are offered; after
//!   an unescaped `:`, `<`, `>`, `<=`, `>=`, `(` or `{` (where a value or a query
//!   is due) they are not. (A lone `=` and an escaped `\:` are a value's bytes.)
//! - `escape`: the `\t`, `\r` or `\n` warning's range is that escape.
//! - `implicit`: the value an implicit `and` message says is read as one is an
//!   unquoted literal: no unescaped `"`, `(`, `)`, `{`, `}`, `:`, `<` or `>`
//!   (it named `1}or b` in `(a:1}or b:2)`, fixed with this check).
//! - `recovery`: the text after a stray `)` that parses alone highlights as it
//!   does alone (the recovery reads on, as tree-sitter's does).
//! - `prefix`: a text that a value (and a closing bracket) at its end makes a
//!   query is told what is missing, not that something is wrong.
//! - `ecs`: `ecs_diagnostics`, which a Tide rule over ECS indices adds: a
//!   wildcard named in a mismatch has a `*`; the clause `field: value` of an ECS
//!   field and a value `opentide_ecs::value_problem` refuses is a mismatch, and
//!   one with a `*` on a field that is no string is a mismatch about a
//!   wildcard; and a space Kibana trims from a field name (U+2003, which its
//!   grammar reads as part of the name) changes no finding.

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
    let faults = [
        ("kuery_completion", completion_fault(text, tokens)),
        ("kuery_escape", escape_fault(text, diagnostics)),
        ("kuery_implicit", implicit_fault(diagnostics)),
        ("kuery_recovery", recovery_fault(text, diagnostics, tokens)),
        ("kuery_prefix", prefix_fault(text, diagnostics)),
        ("kuery_ecs", ecs_fault(text)),
    ];
    for (code, fault) in faults {
        if let Some(fault) = fault {
            known::fail(code, &format!("{code}: {fault}: `{}`", text.escape_debug()));
            return;
        }
    }
}

/// Whether `c` is one of the words that join or negate clauses.
fn is_keyword(word: &str) -> bool {
    ["and", "or", "not"]
        .iter()
        .any(|k| word.eq_ignore_ascii_case(k))
}

/// The offsets completion is asked at: hover's, and one past each token that a space
/// follows (where an editor's cursor is after typing a value and a space).
fn completion_offsets(text: &str, tokens: &[HighlightToken]) -> Vec<usize> {
    let mut at = hover_offsets(text, tokens);
    for token in tokens.iter().take(32) {
        if text.as_bytes().get(token.span.end) == Some(&b' ') {
            at.push(token.span.end + 1);
        }
    }
    at.sort_unstable();
    at.dedup();
    at
}

/// What completion at `offset` says wrong of `and` and `or`, given the labels of the
/// keywords it offered.
fn keyword_fault(before: &str, keywords: &[&str]) -> Option<String> {
    let offered = keywords.contains(&"and") || keywords.contains(&"or");
    let trimmed = before.trim_end_matches(is_space);
    let last = trimmed.chars().next_back()?;
    // An operator Kibana's lexer reads: `:`, `<`, `>`, `<=`, `>=`, `(` or `{`, not
    // escaped (`\:` is a value's byte). A lone `=` is a value's character too.
    let head = trimmed
        .get(..trimmed.len() - last.len_utf8())
        .unwrap_or_default();
    let escaped = head.chars().rev().take_while(|c| *c == '\\').count() % 2 == 1;
    let operator = match last {
        ':' | '<' | '>' | '(' | '{' => !escaped,
        '=' => {
            head.ends_with(['<', '>']) && {
                let before_op = head.get(..head.len() - 1).unwrap_or_default();
                before_op.chars().rev().take_while(|c| *c == '\\').count() % 2 == 0
            }
        }
        _ => false,
    };
    if operator {
        return offered.then(|| format!("`and` or `or` is offered after `{last}`"));
    }
    // A value, and a space after it: not inside a quote (no `"` before), not after a
    // keyword (`a and ` wants a query), and no escape to read.
    let word = trimmed
        .rsplit(|c: char| is_space(c) || matches!(c, '(' | ')'))
        .next()
        .unwrap_or_default();
    let after_value = before.len() > trimmed.len()
        && !before.contains(['"', '\\'])
        && (last.is_ascii_alphanumeric() || matches!(last, ')' | '*'))
        && !is_keyword(word);
    (after_value && !offered)
        .then(|| "after a value and a space, `and` and `or` are not offered".to_owned())
}

/// `completion`: [`keyword_fault`] at each offset of [`completion_offsets`].
fn completion_fault(text: &str, tokens: &[HighlightToken]) -> Option<String> {
    for offset in completion_offsets(text, tokens) {
        let Some(before) = text.get(..offset) else {
            continue;
        };
        let items = opentide_kuery::completions(text, offset);
        let keywords: Vec<&str> = items
            .iter()
            .filter(|i| i.kind == opentide_core::CompletionKind::Keyword)
            .map(|i| i.label.as_str())
            .collect();
        if let Some(fault) = keyword_fault(before, &keywords) {
            return Some(format!("at byte {offset}: {fault}"));
        }
    }
    None
}

/// `escape`: each warning of a control escape inside quotes covers a `\` and the letter
/// `t`, `r` or `n` (the code's other warning, `\nOT` unquoted, covers more).
fn escape_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let lines = LineIndex::new(text);
    diagnostics
        .iter()
        .filter(|d| d.code == codes::KUERY_ESCAPE && d.message.contains("inside quotes"))
        .find_map(|d| {
            let range = lines.offset(d.range.start)..lines.offset(d.range.end);
            let covered = text.get(range.clone()).unwrap_or_default();
            (!matches!(covered, "\\t" | "\\r" | "\\n")).then(|| {
                format!(
                    "the escape warning covers `{}` ({range:?})",
                    covered.escape_debug()
                )
            })
        })
}

/// The value an implicit-`and` message says is read as one, if it is one.
fn implicit_value(message: &str) -> Option<&str> {
    let rest = message.split_once("KQL has no implicit `and`; `")?.1;
    rest.split_once("` is read as one value")
        .map(|(value, _)| value)
}

/// The first character of `value` an unquoted literal cannot hold unescaped.
fn unescaped_special(value: &str) -> Option<char> {
    let mut escaped = false;
    for c in value.chars() {
        if escaped {
            escaped = false;
        } else if c == '\\' {
            escaped = true;
        } else if matches!(c, '"' | '(' | ')' | '{' | '}' | ':' | '<' | '>') {
            return Some(c);
        }
    }
    None
}

/// `implicit`: [`implicit_value`] holds no [`unescaped_special`].
fn implicit_fault(diagnostics: &[Diagnostic]) -> Option<String> {
    diagnostics.iter().find_map(|d| {
        let value = implicit_value(&d.message)?;
        let c = unescaped_special(value)?;
        Some(format!(
            "`{value}` is said to be one value, and an unquoted value has no `{c}`"
        ))
    })
}

/// `recovery`: when the first syntax error is a stray `)` at the top level and the text
/// after it parses alone (and does not start with `and`, `or` or `not`, which alone are
/// read as a value), the tokens of that text have the captures they have alone.
fn recovery_fault(
    text: &str,
    diagnostics: &[Diagnostic],
    tokens: &[HighlightToken],
) -> Option<String> {
    let lines = LineIndex::new(text);
    let first = diagnostics
        .iter()
        .find(|d| d.code == codes::KUERY_PARSE_ERROR && d.message.starts_with(SYNTAX))?;
    let at = lines.offset(first.range.start);
    let rest_at = at + 1;
    if text.get(at..rest_at) != Some(")") || !first.message.contains("near `)`") {
        return None;
    }
    // At the top level: a `)` inside a nested query `{ ... }` is recovered there.
    if text.get(..at)?.contains(['{', '"', '\\']) {
        return None;
    }
    let rest = text.get(rest_at..)?;
    let leads_with_keyword = rest
        .split(is_space)
        .find(|w| !w.is_empty())
        .is_some_and(is_keyword);
    if leads_with_keyword || !opentide_kuery::parses(rest) || rest.contains([')', '"', '\\']) {
        return None;
    }
    let analysis = opentide_kuery::analyze(rest, |_| false);
    let alone: Vec<(usize, &str)> = analysis
        .tokens
        .iter()
        .map(|t| (t.span.start + rest_at, t.capture.as_str()))
        .collect();
    let read: Vec<(usize, &str)> = tokens
        .iter()
        .filter(|t| t.span.start >= rest_at)
        .map(|t| (t.span.start, t.capture.as_str()))
        .collect();
    (read != alone).then(|| {
        format!("after the `)` at byte {at} the text highlights {read:?}, and alone {alone:?}")
    })
}

/// What, added at the end of a text, may make it a query: a value, and a bracket closed.
const ENDINGS: [&str; 4] = [" x", "x", "x)", "x}"];

/// The words of a syntax error that says what is missing, not what is wrong.
const MISSING: [&str; 3] = [
    "the query ends too early",
    "is missing after",
    "is never closed",
];

/// `prefix`: a text one of [`ENDINGS`] makes a query has its first syntax error say
/// what is missing ([`MISSING`]).
fn prefix_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let first = diagnostics
        .iter()
        .find(|d| d.code == codes::KUERY_PARSE_ERROR && d.message.starts_with(SYNTAX))?;
    if MISSING.iter().any(|m| first.message.contains(m)) {
        return None;
    }
    let base = text.trim_end_matches(is_space);
    let ending = ENDINGS
        .iter()
        .find(|e| opentide_kuery::parse_tree(&format!("{base}{e}")) == 0)?;
    Some(format!(
        "`{ending}` at its end makes it a query, and its syntax error says `{}`",
        first.message
    ))
}

/// The clause `NAME: VALUE` that `text` is, when it is only that: a plain name and a
/// plain value, no quote, escape, bracket or operator besides the one `:`.
fn clause(text: &str) -> Option<(&str, &str)> {
    let (name, value) = text.split_once(':')?;
    let (name, value) = (name.trim_matches(is_space), value.trim_matches(is_space));
    let plain_name = !name.is_empty()
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '@'));
    let plain_value = !value.is_empty()
        && value
            .chars()
            .all(|c| !is_space(c) && !c.is_whitespace() && !"\"\\(){}:<>".contains(c))
        && !is_keyword(value);
    (plain_name && plain_value).then_some((name, value))
}

/// `text` with a U+2003 before each `:` that ends a field name, when it has no quote or
/// escape to read past; `None` when it has none to put.
fn padded(text: &str) -> Option<String> {
    if text.contains(['"', '\\']) {
        return None;
    }
    let mut out = String::with_capacity(text.len() + 8);
    let mut prev = ' ';
    let mut put = false;
    for c in text.chars() {
        if c == ':' && (prev.is_ascii_alphanumeric() || matches!(prev, '.' | '_' | '@')) {
            out.push('\u{2003}');
            put = true;
        }
        out.push(c);
        prev = c;
    }
    put.then_some(out)
}

/// The codes of `ecs_diagnostics(text)`, sorted.
fn ecs_codes(found: &[Diagnostic]) -> Vec<&str> {
    let mut codes: Vec<&str> = found.iter().map(|d| d.code.as_str()).collect();
    codes.sort_unstable();
    codes
}

/// `ecs`: the checks of the module's header on `ecs_diagnostics`.
fn ecs_fault(text: &str) -> Option<String> {
    let found = opentide_kuery::ecs_diagnostics(text);
    let again = padded(text).map(|padded| opentide_kuery::ecs_diagnostics(&padded));
    ecs_answer_fault(text, &found, again.as_deref())
}

/// [`ecs_fault`] on the findings of `text` and those of its [`padded`] text.
fn ecs_answer_fault(
    text: &str,
    found: &[Diagnostic],
    again: Option<&[Diagnostic]>,
) -> Option<String> {
    let lines = LineIndex::new(text);
    let mismatches: Vec<&Diagnostic> = found
        .iter()
        .filter(|d| d.code == codes::ECS_TYPE_MISMATCH)
        .collect();
    for d in &mismatches {
        let covered = text
            .get(lines.offset(d.range.start)..lines.offset(d.range.end))
            .unwrap_or_default();
        if d.message.contains("rejects a wildcard") && !covered.contains('*') {
            return Some(format!(
                "a mismatch about a wildcard covers `{}`, no `*`",
                covered.escape_debug()
            ));
        }
    }
    // `field: *` asks whether the field exists: no value to refuse.
    if let Some((name, value)) = clause(text).filter(|(_, value)| *value != "*")
        && let Some((value_type, _)) = opentide_ecs::field_type(name)
    {
        let wildcard = value.contains('*');
        let refused = if wildcard {
            value_type != opentide_ecs::ValueType::String
        } else {
            opentide_ecs::value_problem(value_type, value).is_some()
        };
        if refused && mismatches.is_empty() {
            return Some(format!(
                "`{value}` on the {value_type:?} field `{name}` is no mismatch"
            ));
        }
        if refused
            && wildcard
            && !mismatches
                .iter()
                .any(|d| d.message.contains("rejects a wildcard"))
        {
            return Some(format!(
                "`{value}` on `{name}` is a mismatch, and not about a wildcard"
            ));
        }
    }
    if let Some(again) = again
        && ecs_codes(found) != ecs_codes(again)
    {
        return Some(format!(
            "a U+2003 before each field's `:` changes the ECS findings from {:?} to {:?}",
            ecs_codes(found),
            ecs_codes(again)
        ));
    }
    None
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

/// The checks of #3604, each on what the analysis answers (passes) and on a crafted wrong
/// answer (fails), one case per side of each condition.
#[cfg(test)]
mod reading {
    use opentide_core::ByteSpan;

    use super::*;

    fn analysis(text: &str) -> (Vec<Diagnostic>, Vec<HighlightToken>) {
        let found = opentide_kuery::analyze(text, |_| false);
        (found.diagnostics, found.tokens)
    }

    fn error(text: &str, start: usize, end: usize, code: &str, message: &str) -> Diagnostic {
        Diagnostic::error(
            code,
            message,
            LineIndex::new(text).range(ByteSpan::new(start, end)),
        )
    }

    /// The seeds of `seeds/kuery` that put these checks on the replay's path pass.
    #[test]
    fn the_seeds_pass() {
        for text in [
            "a: b ",
            "path: \"C:\\new\"",
            "(a: b c (d: e))",
            "(a: b c \"d\": e)",
            "a: b ) c: d",
            "(",
            "event.duration: abc",
            "event.duration: 5",
            "event.duration: 5*",
        ] {
            let (diagnostics, tokens) = analysis(text);
            exercise(text, &diagnostics, &tokens);
        }
    }

    #[test]
    fn and_and_or_follow_a_value_and_a_space_and_never_an_operator() {
        // After a value and a space: offered passes, not offered fails.
        assert_eq!(keyword_fault("a: b ", &["and", "or", "not"]), None);
        assert!(keyword_fault("a: b ", &[]).is_some());
        assert!(keyword_fault("a: (b) ", &[]).is_some(), "after a group");
        assert!(keyword_fault("a: b* ", &[]).is_some(), "after a wildcard");
        // After an operator or an opening bracket: offered fails.
        for before in ["a: ", "a < ", "a >= ", "a <= ", "( ", "a:{ "] {
            assert!(keyword_fault(before, &["and"]).is_some(), "{before:?}");
            assert!(keyword_fault(before, &["or"]).is_some(), "{before:?}");
            assert_eq!(keyword_fault(before, &["not"]), None, "{before:?}");
            assert_eq!(keyword_fault(before, &[]), None, "{before:?}");
        }
        // A lone `=` and an escaped operator end a value: not held to "not offered".
        for before in ["a: b= ", "a\\: ", "a\\( ", "a: b\\< "] {
            assert_eq!(keyword_fault(before, &["and", "or"]), None, "{before:?}");
        }
        // An escaped backslash before the operator leaves it an operator.
        assert!(keyword_fault("a\\\\: ", &["and"]).is_some());
        // Not held: no space yet, a keyword, a quote or an escape before, nothing before.
        for before in ["a: b", "a and ", "a: \"b ", "a\\: b ", "", " "] {
            assert_eq!(keyword_fault(before, &[]), None, "{before:?}");
        }
        // The real completions pass at every offset the check asks.
        for text in ["a: b ", "a: ", "a: (b or c) and d: e "] {
            let (_, tokens) = analysis(text);
            assert_eq!(completion_fault(text, &tokens), None, "{text:?}");
        }
        // One past a token that a space follows is asked: `a: b ` ends at 5.
        let (_, tokens) = analysis("a: b and c");
        assert!(completion_offsets("a: b and c", &tokens).contains(&5));
    }

    #[test]
    fn an_escape_warning_covers_the_escape() {
        let text = "path: \"C:\\new\"";
        let (diagnostics, _) = analysis(text);
        assert_eq!(escape_fault(text, &diagnostics), None);
        assert!(diagnostics.iter().any(|d| d.code == codes::KUERY_ESCAPE));
        let message = "Kibana turns `\\n` inside quotes into a control character";
        let wrong = error(text, 9, 12, codes::KUERY_ESCAPE, message);
        assert!(escape_fault(text, &[wrong]).is_some(), "one byte too many");
        let right = error(text, 9, 11, codes::KUERY_ESCAPE, message);
        assert_eq!(escape_fault(text, &[right]), None);
        // The unquoted `\nOT` warning is another reading, not held.
        let other = error(text, 9, 12, codes::KUERY_ESCAPE, "`\\nOT` is a newline");
        assert_eq!(escape_fault(text, &[other]), None);
    }

    #[test]
    fn an_implicit_and_names_an_unquoted_value() {
        let said = |value: &str| {
            format!(
                "KQL syntax error: KQL has no implicit `and`; `{value}` is read as one value, so the `:` after it is unexpected"
            )
        };
        let at = |value: &str| vec![error("x", 0, 1, codes::KUERY_PARSE_ERROR, &said(value))];
        assert_eq!(implicit_fault(&at("b c")), None);
        assert_eq!(implicit_fault(&at("b\\(c d")), None, "an escaped bracket");
        for value in [
            "b c (d",
            "b c \"d\"",
            "1}or b",
            "b{ c",
            "a) b",
            "a:b c",
            "a<b c",
            "a>b c",
        ] {
            assert!(implicit_fault(&at(value)).is_some(), "{value:?}");
        }
        assert_eq!(implicit_value(&said("b c")), Some("b c"));
        assert_eq!(implicit_value("KQL syntax error near `a`"), None);
        for text in [
            "a: b c: d",
            "(a: b c (d: e))",
            "(a: b c \"d\": e)",
            "(a:1}or b:2)",
        ] {
            assert_eq!(implicit_fault(&analysis(text).0), None, "{text:?}");
        }
    }

    #[test]
    fn the_text_after_a_stray_paren_reads_as_it_does_alone() {
        let text = "a: b ) c: d";
        let (diagnostics, tokens) = analysis(text);
        assert_eq!(recovery_fault(text, &diagnostics, &tokens), None);
        // `c` read as a value, not a field: the recovery stopped reading queries.
        let mut flat = tokens.clone();
        for t in &mut flat {
            if t.span.start == 7 {
                t.capture = "string".to_owned();
            }
        }
        assert!(recovery_fault(text, &diagnostics, &flat).is_some());
        // Not held: a `)` in braces, after a quote, before a keyword, or a missing value.
        for text in [
            "x:{ a ) c: d",
            "a: \"b\" ) c: d",
            "a: b ) and c: d",
            "(a:) and c: d",
        ] {
            let (diagnostics, _) = analysis(text);
            assert_eq!(recovery_fault(text, &diagnostics, &flat), None, "{text:?}");
        }
    }

    #[test]
    fn a_text_an_ending_completes_is_told_what_is_missing() {
        for text in ["(", "a:", "a <", "(a:b", "x:{a:b"] {
            assert_eq!(prefix_fault(text, &analysis(text).0), None, "{text:?}");
        }
        let near = vec![error(
            "(",
            0,
            1,
            codes::KUERY_PARSE_ERROR,
            "KQL syntax error near `(`",
        )];
        assert!(prefix_fault("(", &near).is_some());
        // No ending makes `a ) b` a query: what is wrong is said, and not held.
        let (diagnostics, _) = analysis("a ) b");
        assert_eq!(prefix_fault("a ) b", &diagnostics), None);
    }

    #[test]
    fn a_clause_is_one_plain_field_and_one_plain_value() {
        assert_eq!(
            clause("event.duration: abc"),
            Some(("event.duration", "abc"))
        );
        assert_eq!(clause(" a:5* "), Some(("a", "5*")));
        for text in [
            "a b: c", "a: b c", "a: \"b\"", "a: (b)", "a: and", "a:", ": b", "a < b",
        ] {
            assert_eq!(clause(text), None, "{text:?}");
        }
        assert_eq!(
            padded("a: b and c.d:e").as_deref(),
            Some("a\u{2003}: b and c.d\u{2003}:e")
        );
        assert_eq!(padded("a b"), None);
        assert_eq!(padded("a: \"b\""), None);
    }

    #[test]
    fn the_ecs_findings_are_held_to_the_clause_and_the_text() {
        for text in [
            "event.duration: abc",
            "event.duration: 5",
            "event.duration: 5*",
            "event.duration: *",
            "message: abc*",
            "event.duration > 5",
            "host.name: x and event.duration: abc",
        ] {
            assert_eq!(ecs_fault(text), None, "{text:?}");
        }
        // The real findings of the seeds: a word, and a wildcard, on a number.
        let text = "event.duration: abc";
        let word = opentide_kuery::ecs_diagnostics(text);
        assert_eq!(word.len(), 1, "{word:?}");
        assert_eq!(ecs_answer_fault(text, &word, Some(&word)), None);
        // No mismatch for the word; or one only before the padding.
        assert!(ecs_answer_fault(text, &[], None).is_some_and(|f| f.contains("is no mismatch")));
        assert!(ecs_answer_fault(text, &word, Some(&[])).is_some_and(|f| f.contains("U+2003")));
        // A plain number is refused nothing: no finding, no fault.
        assert_eq!(ecs_answer_fault("event.duration: 5", &[], None), None);
        let text = "event.duration: 5*";
        let wildcard = opentide_kuery::ecs_diagnostics(text);
        assert!(
            wildcard[0].message.contains("rejects a wildcard"),
            "{wildcard:?}"
        );
        assert_eq!(ecs_answer_fault(text, &wildcard, None), None);
        // A mismatch about the value, not the wildcard.
        let mut value = wildcard.clone();
        value[0].message =
            "`event.duration` is a `long` field: Elasticsearch rejects the value `5*`".into();
        assert!(
            ecs_answer_fault(text, &value, None)
                .is_some_and(|f| f.contains("not about a wildcard"))
        );
        // A wildcard mismatch over text with no `*`.
        let mut moved = wildcard.clone();
        moved[0].range = LineIndex::new(text).range(ByteSpan::new(0, 5));
        assert!(ecs_answer_fault(text, &moved, None).is_some_and(|f| f.contains("no `*`")));
        // A string field takes a wildcard.
        assert_eq!(ecs_answer_fault("message: abc*", &[], None), None);
    }
}
