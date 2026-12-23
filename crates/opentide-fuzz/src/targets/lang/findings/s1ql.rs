//! S1QL: what the OCSF hints say of a text is what the engine says of the text they
//! ask for (#4479), and what hover says of the same words.
//!
//! - `value`: an `s1ql_ocsf_value` finding covers one literal, a number with its sign or
//!   a string, and hover on that literal does not call it a value of the attribute.
//!   With its suggestion, which is a number, in the literal's place, the text has no
//!   such finding there and hover names the number.
//! - `field`: an `s1ql_ocsf_field` finding covers one path and suggests another; with
//!   that one in its place the text has no such finding there, and hover names an OCSF
//!   attribute.

use opentide_core::{Diagnostic, LineIndex, Severity, codes};

use crate::known;

/// How many of a text's suggestions are applied: each costs an analysis.
const APPLIED: usize = 4;

/// What hover says of a number of an OCSF enum, and of an OCSF attribute.
const VALUE: &str = "a value of OCSF ";
const ATTRIBUTE: &str = "): OCSF ";

/// The checks of the module's header on the findings of `text`.
pub fn exercise(text: &str, diagnostics: &[Diagnostic]) {
    if let Some((check, why)) = fault(text, diagnostics) {
        known::fail(
            check,
            &format!("{check}: {why} in `{}`", text.escape_debug()),
        );
    }
}

/// What the OCSF findings of `text` say wrong, if they do: the check's name and why.
fn fault(text: &str, diagnostics: &[Diagnostic]) -> Option<(&'static str, String)> {
    let lines = LineIndex::new(text);
    // A text that does not parse may join the suggestion to what follows it.
    let parses = diagnostics.iter().all(|d| d.severity != Severity::Error);
    let mut applied = 0;
    for d in diagnostics {
        let value = d.code == codes::S1QL_OCSF_VALUE;
        if !value && d.code != codes::S1QL_OCSF_FIELD {
            continue;
        }
        let check = if value { "s1ql_value" } else { "s1ql_field" };
        let (start, end) = (lines.offset(d.range.start), lines.offset(d.range.end));
        let covered = text.get(start..end).unwrap_or_default();
        let shaped = if value {
            is_literal(covered)
        } else {
            is_path(covered) && d.suggestion.is_some()
        };
        if !shaped {
            return Some((
                check,
                format!("{} covers `{}`", d.code, covered.escape_debug()),
            ));
        }
        let at = start + covered.len() - unsigned(covered).len();
        if value && hover_says(text, at, VALUE) {
            return Some((
                check,
                format!("`{covered}` is no value of the attribute, and hover calls it one"),
            ));
        }
        let Some(suggestion) = d.suggestion.as_deref().filter(|_| parses) else {
            continue;
        };
        if applied == APPLIED {
            break;
        }
        applied += 1;
        let (Some(before), Some(after)) = (text.get(..start), text.get(end..)) else {
            continue;
        };
        let fixed = [before, suggestion, after].concat();
        if let Some(why) = still(&fixed, start, d, suggestion, value) {
            return Some((check, why));
        }
    }
    None
}

/// What is wrong at `start` of `fixed`, the text with `suggestion` applied for `d`.
fn still(
    fixed: &str,
    start: usize,
    d: &Diagnostic,
    suggestion: &str,
    value: bool,
) -> Option<String> {
    if value && !suggestion.bytes().all(|b| b.is_ascii_digit()) {
        return Some(format!("the suggestion `{suggestion}` is no number"));
    }
    let lines = LineIndex::new(fixed);
    if opentide_s1ql::analyze(fixed)
        .diagnostics
        .iter()
        .any(|new| new.code == d.code && lines.offset(new.range.start) == start)
    {
        return Some(format!(
            "the suggestion `{suggestion}` has the same finding"
        ));
    }
    let said = if value { VALUE } else { ATTRIBUTE };
    (!hover_says(fixed, start, said))
        .then(|| format!("hover does not know the suggestion `{suggestion}`"))
}

fn hover_says(text: &str, offset: usize, said: &str) -> bool {
    opentide_s1ql::hover(text, offset).is_some_and(|hover| hover.contains(said))
}

/// `covered` without the sign of a number, and what stands between the two: the number
/// it ends with, or all of a string.
fn unsigned(covered: &str) -> &str {
    if !covered.starts_with('-') {
        return covered;
    }
    let number = |c: char| c.is_ascii_alphanumeric() || matches!(c, '.' | '_');
    let before = covered.trim_end_matches(number).len();
    covered.get(before..).unwrap_or_default()
}

/// Whether `covered` is one literal: a string, or a number with its sign.
fn is_literal(covered: &str) -> bool {
    let quote = |c: char| matches!(c, '\'' | '"');
    let raw = covered.trim_start_matches(['r', 'R']);
    let number = unsigned(covered);
    (raw.starts_with(quote) && raw.ends_with(quote) && raw.len() > 1)
        || (number.starts_with(|c: char| c.is_ascii_digit())
            && number
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_')))
}

/// Whether `covered` is one dotted path.
fn is_path(covered: &str) -> bool {
    covered.contains('.')
        && !covered.contains(|c: char| c.is_ascii_whitespace() || "()'\"=,".contains(c))
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_core::ByteSpan;

    const TEXT: &str = "severity_id = 'High' and actor.usr.name = 'x' and class_uid in (3002, -1)";

    fn found(text: &str) -> Vec<Diagnostic> {
        opentide_s1ql::analyze(text).diagnostics
    }

    /// The real answers pass: a caption, a caption of two numbers, a signed number, a
    /// quoted one, a misspelt path, and a list.
    #[test]
    fn the_real_findings_pass() {
        for (text, findings) in [
            (TEXT, 3),
            ("activity_id = 'Create' or severity_id = 4.5", 2),
            ("severity_id = r'High' or severity_id = \"\"\"Low\"\"\"", 2),
            ("severity_id = - 7 or severity_id = '7'", 2),
            ("severity_id = 4 or class_uid = 400000", 0),
        ] {
            let diagnostics = found(text);
            assert_eq!(diagnostics.len(), findings, "{text}: {diagnostics:?}");
            assert_eq!(fault(text, &diagnostics), None, "{text}");
        }
    }

    /// Each check fails on the answer that breaks it.
    #[test]
    fn each_check_fails_on_a_finding_that_breaks_it() {
        let lines = LineIndex::new(TEXT);
        let real = found(TEXT);
        let at = |needle: &str| {
            let start = TEXT.find(needle).expect("in the text");
            lines.range(ByteSpan::new(start, start + needle.len()))
        };
        let with = |code: &str, change: &dyn Fn(&mut Diagnostic)| {
            let mut all = real.clone();
            change(all.iter_mut().find(|d| d.code == code).expect("found"));
            fault(TEXT, &all)
        };
        let value = codes::S1QL_OCSF_VALUE;
        let field = codes::S1QL_OCSF_FIELD;
        for (code, check, why, change) in [
            (value, "s1ql_value", "covers `\\'High\\' `", {
                let range = at("'High' ");
                Box::new(move |d: &mut Diagnostic| d.range = range) as Box<dyn Fn(&mut Diagnostic)>
            }),
            (value, "s1ql_value", "hover calls it one", {
                let range = at("3002");
                Box::new(move |d: &mut Diagnostic| d.range = range)
            }),
            (
                value,
                "s1ql_value",
                "is no number",
                Box::new(|d| d.suggestion = Some("'Low'".to_owned())),
            ),
            (
                value,
                "s1ql_value",
                "has the same finding",
                Box::new(|d| d.suggestion = Some("7".to_owned())),
            ),
            (field, "s1ql_field", "covers `usr`", {
                let range = at("usr");
                Box::new(move |d: &mut Diagnostic| d.range = range)
            }),
            (
                field,
                "s1ql_field",
                "covers `actor.usr.name`",
                Box::new(|d| d.suggestion = None),
            ),
            (
                field,
                "s1ql_field",
                "has the same finding",
                Box::new(|d| d.suggestion = Some("actor.usr.name".to_owned())),
            ),
            (
                field,
                "s1ql_field",
                "hover does not know",
                Box::new(|d| d.suggestion = Some("nothing.at.all".to_owned())),
            ),
        ] {
            let fault = with(code, &*change).expect(why);
            assert_eq!(fault.0, check, "{why}");
            assert!(fault.1.contains(why), "{why}: {}", fault.1);
        }
    }

    #[test]
    fn a_literal_is_a_string_or_a_signed_number() {
        for literal in [
            "4",
            "-4",
            "- 4",
            "4.5",
            "7_0",
            "'a b'",
            "r'x'",
            "\"\"\"x\"\"\"",
            "''",
        ] {
            assert!(is_literal(literal), "{literal}");
        }
        for other in [
            "",
            "-",
            "'",
            "a",
            "4 ",
            "'x' ",
            "(4)",
            "4, 5",
            "severity_id",
        ] {
            assert!(!is_literal(other), "{other}");
        }
    }
}
