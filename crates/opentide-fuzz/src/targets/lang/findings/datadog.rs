//! Datadog: what a finding covers is tied to the text (#3604).
//!
//! The target's other checks hold for a finding whose range takes the
//! whitespace around a clause, and for a lower-case operator warning on a word
//! that is no operator: the range still lies in the text. These hold each
//! finding to the text it covers, in the direction a working check never
//! breaks, on any input:
//!
//! - `trimmed`: a finding's range neither starts nor ends with whitespace between
//!   tokens (an escaped blank is the token's, as the lexer reads it). The
//!   checks place every finding on a node's range, which starts and ends at a
//!   significant token (the toolkit puts the whitespace before a node in its
//!   parent), or on a token, or on an empty range. A syntax error is the
//!   parser's, placed on what it read, and is left out.
//! - `listed`: `opentide_datadog::findings` under a profile lists what the
//!   analysis under it reports: each finding's code, message, severity and
//!   place, in order.
//! - `lowercase`: a `datadog_lowercase_operator` finding covers `and`, `or` or
//!   `not` in a spelling that is not upper case, the word its message names.

use opentide_analysis::LanguageId;
use opentide_core::{ByteSpan, Diagnostic, LineIndex, codes, text::cut};
use opentide_datadog::{Context, Profile};

use super::super::Setting;
use crate::known;

/// The blanks Datadog's lexer reads as whitespace between tokens.
fn is_blank(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// Whether `start..end` starts or ends with a blank of `text` that is not the
/// end of a token there. A token can end with one: the escaped blank of `first\ `
/// and the last of a phrase that closes nowhere (#4862). A blank between tokens,
/// or one a range cuts a token at, is a fault.
fn takes_blanks(text: &str, lexemes: &[ByteSpan], start: usize, end: usize) -> bool {
    let covered = cut(text, start, end);
    let token = |l: &ByteSpan| !cut(text, l.start, l.end).chars().all(is_blank);
    (covered.starts_with(is_blank) && !lexemes.iter().any(|l| l.start == start && token(l)))
        || (covered.ends_with(is_blank) && !lexemes.iter().any(|l| l.end == end && token(l)))
}

/// The checks of the module's header on the findings of `text` in the default
/// setting (`diagnostics`) and in the drawn one.
pub fn exercise(text: &str, diagnostics: &[Diagnostic], setting: &Setting) {
    let lines = LineIndex::new(text);
    for profile in [Profile::Rule, Profile::Search] {
        if let Some(fault) = listed_fault(text, profile, &lines) {
            known::fail(
                "datadog_listed",
                &format!(
                    "datadog_listed: {profile:?} of `{}`: {fault}",
                    text.escape_debug()
                ),
            );
            return;
        }
    }
    let drawn = opentide_analysis::engines::engine(LanguageId::Datadog)
        .map(|engine| engine.analyze_for(text, &setting.engine()).diagnostics)
        .unwrap_or_default();
    let lexemes = super::super::lexeme_spans(LanguageId::Datadog, text).unwrap_or_default();
    for d in diagnostics.iter().chain(&drawn) {
        let (start, end) = (lines.offset(d.range.start), lines.offset(d.range.end));
        let Some(covered) = text.get(start..end) else {
            continue;
        };
        if let Some(fault) = fault(d, covered, takes_blanks(text, &lexemes, start, end)) {
            known::fail(
                fault.0,
                &format!(
                    "{}: {} at {start}..{end} (`{}`) of `{}`: {}",
                    fault.0,
                    d.code,
                    covered.escape_debug(),
                    text.escape_debug(),
                    fault.1
                ),
            );
            return;
        }
    }
}

/// What `findings` under `profile` says that the analysis under it does not, if
/// it does.
fn listed_fault(text: &str, profile: Profile, lines: &LineIndex) -> Option<String> {
    let listed = opentide_datadog::findings(text, profile);
    let analysed = opentide_datadog::analyze_with(text, &Context { profile }).diagnostics;
    if listed.len() != analysed.len() {
        return Some(format!(
            "{} findings, and the analysis reports {}",
            listed.len(),
            analysed.len()
        ));
    }
    for (finding, d) in listed.iter().zip(&analysed) {
        let start = finding.span.start.min(text.len());
        let end = finding.span.end.min(text.len()).max(start);
        if finding.code != d.code
            || finding.message != d.message
            || finding.severity != d.severity
            || lines.range(ByteSpan::new(start, end)) != d.range
        {
            return Some(format!(
                "the finding {finding:?} is not the analysis's {d:?}"
            ));
        }
    }
    None
}

/// What a finding `d` that covers `covered` says wrong of it, if it does: the
/// check's name and why. `blank_end` is whether it takes whitespace between
/// tokens at an end ([`takes_blanks`]).
fn fault(d: &Diagnostic, covered: &str, blank_end: bool) -> Option<(&'static str, &'static str)> {
    // A syntax error is the parser's, placed on what it read: an unclosed
    // phrase runs to the end of the text, its line break included.
    if d.code != codes::DATADOG_PARSE_ERROR && blank_end {
        return Some(("datadog_trimmed", "the range takes whitespace at an end"));
    }
    if d.code == codes::DATADOG_LOWERCASE_OPERATOR {
        let operator = ["and", "or", "not"]
            .iter()
            .any(|op| covered.eq_ignore_ascii_case(op));
        if !operator || covered == covered.to_ascii_uppercase() {
            return Some((
                "datadog_lowercase",
                "the range is no operator in a case other than upper",
            ));
        }
        if !d
            .message
            .starts_with(&format!("`{covered}` is searched as a word"))
        {
            return Some((
                "datadog_lowercase",
                "the message does not name the word the range covers",
            ));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_core::Range;

    fn finding(code: &str, message: &str) -> Diagnostic {
        Diagnostic::warning(code, message, Range::point(0, 0))
    }

    /// Each check fails on the finding that breaks it and passes the one that
    /// keeps it.
    #[test]
    fn each_check_fails_on_a_finding_that_breaks_it() {
        let other = finding("datadog_mixed_boolean", "x");
        assert_eq!(fault(&other, "a OR b", false), None);
        assert_eq!(fault(&other, "", false), None);
        let syntax = finding(codes::DATADOG_PARSE_ERROR, "x");
        assert_eq!(fault(&syntax, "\"a b\n", true), None);
        assert_eq!(
            fault(&other, "a ", true).map(|f| f.0),
            Some("datadog_trimmed")
        );
        let lower = |word: &str| {
            finding(
                codes::DATADOG_LOWERCASE_OPERATOR,
                &format!("`{word}` is searched as a word, not as an operator"),
            )
        };
        for word in ["and", "Or", "nOT"] {
            assert_eq!(fault(&lower(word), word, false), None, "{word}");
        }
        for (d, covered) in [
            (lower("AND"), "AND"),
            (lower("foo"), "foo"),
            (lower(""), "and"),
            (lower("or"), "and"),
        ] {
            assert_eq!(
                fault(&d, covered, false).map(|f| f.0),
                Some("datadog_lowercase"),
                "{covered:?}: {}",
                d.message
            );
        }
    }

    /// Whitespace between tokens is a fault at an end of a range, and a blank that
    /// is part of a token is not (#4862 to #4867).
    #[test]
    fn a_blank_at_an_end_is_judged_as_the_lexer_reads_it() {
        for (text, start, end, taken) in [
            ("a b", 0, 1, false),
            ("a b", 0, 2, true),
            ("a b", 1, 3, true),
            ("a b", 1, 1, false),
            ("a\nb", 0, 2, true),
            ("\ta", 0, 2, true),
            ("a\\ ", 0, 3, false),
            ("a\\  b", 0, 4, true),
            ("\"a ", 0, 3, false),
            ("\"a b\"", 0, 3, true),
            ("\"a b\"", 2, 4, true),
        ] {
            let lexemes = super::super::super::lexeme_spans(LanguageId::Datadog, text).unwrap();
            assert_eq!(
                takes_blanks(text, &lexemes, start, end),
                taken,
                "{text:?} {start}..{end}"
            );
        }
    }

    /// The listed findings are the analysis's, on a text with findings and on a
    /// broken one.
    #[test]
    fn the_listed_findings_are_the_analysis() {
        for text in ["  @a:1 and @b:2  OR @c:3  ", "@a:(", "", "*:x #t"] {
            let lines = LineIndex::new(text);
            for profile in [Profile::Rule, Profile::Search] {
                assert_eq!(listed_fault(text, profile, &lines), None, "{text:?}");
            }
        }
        assert!(
            !opentide_datadog::findings("@a:1 and @b:2", Profile::Search).is_empty(),
            "a finding to compare"
        );
    }

    /// The real analysis passes them: a lower-case operator between fields and
    /// a finding on a clause with whitespace around it.
    #[test]
    fn the_real_findings_pass() {
        let text = "  @a:1 and @b:2  OR @c:3  ";
        let found = opentide_datadog::analyze(text).diagnostics;
        assert!(
            found
                .iter()
                .any(|d| d.code == codes::DATADOG_LOWERCASE_OPERATOR),
            "{found:?}"
        );
        exercise(
            text,
            &found,
            &Setting {
                platform: "datadog",
                profile: opentide_highlight::Profile::Rule,
                stack: None,
            },
        );
    }
}
