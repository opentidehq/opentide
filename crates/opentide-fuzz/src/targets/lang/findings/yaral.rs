//! YARA-L: what a finding covers is tied to the text (#3604).
//!
//! - `escape`: a `yaral_string_escape` finding covers a `\` and the one
//!   character after it, which is none of the escapes a double-quoted string
//!   takes (`\\`, `\"`, `\n`, `\r`, `\t`), and its message names those two.

use opentide_core::{Diagnostic, LineIndex, codes};

use crate::known;

/// The checks of the module's header on the findings of `text`.
pub fn exercise(text: &str, diagnostics: &[Diagnostic]) {
    let lines = LineIndex::new(text);
    for d in diagnostics {
        if d.code != codes::YARAL_STRING_ESCAPE {
            continue;
        }
        let (start, end) = (lines.offset(d.range.start), lines.offset(d.range.end));
        let Some(covered) = text.get(start..end) else {
            continue;
        };
        if let Some(fault) = escape_fault(covered, &d.message) {
            known::fail(
                "yaral_escape",
                &format!(
                    "yaral_escape: {start}..{end} (`{}`) of `{}`: {fault}",
                    covered.escape_debug(),
                    text.escape_debug()
                ),
            );
            return;
        }
    }
}

/// What an escape finding over `covered` with `message` says wrong, if it does.
fn escape_fault(covered: &str, message: &str) -> Option<&'static str> {
    let mut chars = covered.chars();
    let (Some('\\'), Some(next), None) = (chars.next(), chars.next(), chars.next()) else {
        return Some("the range is not a `\\` and one character");
    };
    if matches!(next, '\\' | '"' | 'n' | 'r' | 't') {
        return Some("the range is an escape a string takes");
    }
    if !message.starts_with(&format!("`{covered}` is not an escape")) {
        return Some("the message does not name what the range covers");
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The check fails on each kind of wrong finding and passes the right one.
    #[test]
    fn an_escape_finding_covers_a_backslash_and_the_character_it_does_not_escape() {
        let says = |c: &str| format!("`{c}` is not an escape: a double-quoted string takes …");
        assert_eq!(escape_fault("\\q", &says("\\q")), None);
        assert_eq!(escape_fault("\\é", &says("\\é")), None);
        for (covered, message) in [
            ("", says("")),
            ("\\", says("\\")),
            ("\\qx", says("\\qx")),
            ("q\\", says("q\\")),
            ("\\n", says("\\n")),
            ("\\q", says("\\w")),
        ] {
            assert!(
                escape_fault(covered, &message).is_some(),
                "{covered:?}: {message}"
            );
        }
    }

    /// The real analysis passes, on an ASCII and a multi-byte character.
    #[test]
    fn the_real_findings_pass() {
        let text = "rule r {\n  meta:\n    author = \"a\"\n  events:\n    $e.metadata.event_type = \"USER_LOGIN\"\n    $e.principal.hostname = \"a\\qb\\éc\"\n  condition:\n    $e\n}\n";
        let found = opentide_yaral::analyze(text).diagnostics;
        assert_eq!(
            found
                .iter()
                .filter(|d| d.code == codes::YARAL_STRING_ESCAPE)
                .count(),
            2,
            "{found:?}"
        );
        exercise(text, &found);
    }
}
