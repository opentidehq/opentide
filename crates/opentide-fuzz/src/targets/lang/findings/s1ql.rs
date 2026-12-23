//! S1QL: what the OCSF hints say of a text is what the engine says of the text they
//! ask for (#4479), and what hover says of the same words.
//!
//! - `value`: an `s1ql_ocsf_value` finding covers one literal, a number with its sign or
//!   a string, and hover on that literal does not call it a value of the attribute.
//!   With its suggestion, which is a number, in the literal's place, the text has no
//!   such finding there and hover names the number.
//! - `field`: an `s1ql_ocsf_field` finding covers one path and suggests another; with
//!   that one in its place the text has no such finding there, and hover names an OCSF
//!   attribute (but where the root is what changed: it may now be SentinelOne's own).
//!
//! A text is read as a rule body and as a hunt. A suggestion is applied where the text has
//! no error, and the first few findings are asked about: each costs a read of the text.

use opentide_core::{Diagnostic, LineIndex, Severity, codes};
use opentide_s1ql::Context;

use crate::known;

/// How many of a text's findings are asked about, and the longest text: each costs a hover
/// and an analysis.
const ASKED: usize = 8;
const MAX_INPUT: usize = 16 * 1024;

/// What hover says of a number of an OCSF enum, and of an OCSF attribute.
const VALUE: &str = "a value of OCSF ";
const ATTRIBUTE: &str = "): OCSF ";

/// The checks of the module's header on `text`.
pub fn exercise(text: &str) {
    if text.len() > MAX_INPUT {
        return;
    }
    for search in [false, true] {
        let ctx = Context {
            search,
            ..Context::default()
        };
        let diagnostics = opentide_s1ql::analyze_with(text, &ctx).diagnostics;
        if let Some((check, why)) = fault(text, &diagnostics, ctx) {
            known::fail(
                check,
                &format!(
                    "{check}: {why} in `{}` (hunt: {search})",
                    text.escape_debug()
                ),
            );
            return;
        }
    }
}

/// What the OCSF findings of `text` say wrong, if they do: the check's name and why.
fn fault(text: &str, diagnostics: &[Diagnostic], ctx: Context) -> Option<(&'static str, String)> {
    let lines = LineIndex::new(text);
    let parses = diagnostics.iter().all(|d| d.severity != Severity::Error);
    diagnostics
        .iter()
        .filter(|d| d.code == codes::S1QL_OCSF_VALUE || d.code == codes::S1QL_OCSF_FIELD)
        .take(ASKED)
        .find_map(|d| {
            let value = d.code == codes::S1QL_OCSF_VALUE;
            let check = if value { "s1ql_value" } else { "s1ql_field" };
            let (start, end) = (lines.offset(d.range.start), lines.offset(d.range.end));
            let covered = text.get(start..end).unwrap_or_default();
            covers(d, value, covered)
                .or_else(|| {
                    let at = start + covered.len() - unsigned(covered).len();
                    (value && hover_says(text, at, VALUE, ctx)).then(|| {
                        format!("`{covered}` is no value of the attribute, and hover calls it one")
                    })
                })
                .or_else(|| {
                    let suggestion = d.suggestion.as_deref().filter(|_| parses)?;
                    still(text, start..end, d, suggestion, ctx)
                })
                .map(|why| (check, why))
        })
}

/// What is wrong of the text `d` covers, if something is.
fn covers(d: &Diagnostic, value: bool, covered: &str) -> Option<String> {
    let shaped = if value {
        is_literal(covered)
    } else {
        is_path(covered) && d.suggestion.is_some()
    };
    (!shaped).then(|| format!("{} covers `{}`", d.code, covered.escape_debug()))
}

/// What is wrong with `text` once `suggestion` stands at `range` for `d`, if something is.
fn still(
    text: &str,
    range: std::ops::Range<usize>,
    d: &Diagnostic,
    suggestion: &str,
    ctx: Context,
) -> Option<String> {
    let value = d.code == codes::S1QL_OCSF_VALUE;
    if value && !suggestion.bytes().all(|b| b.is_ascii_digit()) {
        return Some(format!("the suggestion `{suggestion}` is no number"));
    }
    // A string ends itself and a number does not: `in'High'and` would be `in4and`.
    let before = text.get(..range.start)?;
    let fixed = [before, " ", suggestion, " ", text.get(range.end..)?].concat();
    let start = before.len() + 1;
    let lines = LineIndex::new(&fixed);
    if opentide_s1ql::analyze_with(&fixed, &ctx)
        .diagnostics
        .iter()
        .any(|new| new.code == d.code && lines.offset(new.range.start) == start)
    {
        return Some(format!(
            "the suggestion `{suggestion}` has the same finding"
        ));
    }
    let root = |path: &str| path.split('.').next().map(str::to_owned);
    let said = if value {
        VALUE
    } else if root(suggestion) == text.get(range).and_then(root) {
        ATTRIBUTE
    } else {
        return None;
    };
    (!hover_says(&fixed, start, said, ctx))
        .then(|| format!("hover does not know the suggestion `{suggestion}`"))
}

fn hover_says(text: &str, offset: usize, said: &str, ctx: Context) -> bool {
    opentide_s1ql::assist::hover_with(text, offset, &ctx).is_some_and(|hover| hover.contains(said))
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

    const RULE: Context = Context {
        search: false,
        sub_query: false,
    };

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
            // A suggestion beside another word, a list with an error, and a root of SentinelOne's.
            ("severity_id = 'High'and a = 1", 1),
            ("severity_id in'High'", 1),
            ("(severity_id = 'High') * 2 > 1", 1),
            ("(severity_id not in ('High', 7))", 3),
            ("modul.file.name = 'x' or ur.path = 'y'", 2),
        ] {
            let diagnostics = found(text);
            assert_eq!(diagnostics.len(), findings, "{text}: {diagnostics:?}");
            assert_eq!(fault(text, &diagnostics, RULE), None, "{text}");
        }
    }

    /// A hunt's findings are held too, and a list of thousands of values asks a few.
    #[test]
    fn a_hunt_is_held_and_a_long_list_is_not_read_for_each_value() {
        let ctx = Context {
            search: true,
            ..Context::default()
        };
        let text = "severity_id = 'Low' | filter class_uid = 9999 | limit 1";
        let real = opentide_s1ql::analyze_with(text, &ctx).diagnostics;
        assert_eq!(real.len(), 2, "{real:?}");
        assert_eq!(fault(text, &real, ctx), None);
        let mut wrong = real;
        wrong[0].suggestion = Some("7".to_owned());
        assert!(fault(text, &wrong, ctx).is_some());
        exercise(&format!("class_uid in ({}7)", "7,".repeat(8_000)));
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
            fault(TEXT, &all, RULE)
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
                Box::new(|d| d.suggestion = Some("actor.nothing".to_owned())),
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
