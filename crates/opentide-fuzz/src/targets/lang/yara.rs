//! YARA (`yara`): the editing requests tied to each other, so a request that
//! answers nothing, or answers for the wrong places, fails the replay (#3602).
//!
//! The target's other checks hold each answer to the text alone (spans in it,
//! edits inside the spans they name), and a `rename` that edits nothing or a
//! `hover` that never answers passes them. These tie the requests together, at
//! each name the text writes, in the direction a working engine never breaks:
//!
//! - `yara_rename`: a rename the engine makes edits exactly the places
//!   `references` names, the definition included, each past its sigil (`$`,
//!   `#`, `@`, `!`), but for a wildcard (`$a*`), which a rename keeps; and each
//!   edit writes the new name. A rename that is refused says why (its message
//!   is what an editor shows).
//! - `yara_hover`: a name `definition` resolves (a string or a rule) has a
//!   hover, and the hover names it.

use opentide_analysis::HighlightToken;
use opentide_yara::assist::{self, Span};

use crate::known;

/// How many names of a text the checks are asked at: the first ones, each a
/// parse of the text for every request.
const NAMES: usize = 24;

/// The new name a rename is asked for: a string identifier no file the targets
/// read defines.
const NEW_NAME: &str = "renamed_by_fuzz";

/// The checks of the module's header, at the first [`NAMES`] names of `text`
/// (the tokens that start with a letter, `_` or a sigil).
pub fn exercise(text: &str, tokens: &[HighlightToken]) {
    for offset in name_offsets(text, tokens) {
        let renamed = assist::rename(text, offset, NEW_NAME);
        let fault = match &renamed {
            Ok(edits) => rename_fault(text, edits, &assist::references(text, offset, true)),
            Err(why) => refusal_fault(&why.to_string()),
        };
        if let Some(fault) = fault {
            known::fail(
                "yara_rename",
                &format!(
                    "yara_rename: at {offset}: {fault}: `{}`",
                    text.escape_debug()
                ),
            );
            return;
        }
        // A hover inside a character answers nothing, by design.
        let defined = text
            .is_char_boundary(offset)
            .then(|| assist::definition(text, offset))
            .flatten()
            .and_then(|(start, end)| text.get(start..end));
        if let Some(defined) = defined
            && let Some(fault) = hover_fault(defined, assist::hover(text, offset).as_deref())
        {
            known::fail(
                "yara_hover",
                &format!(
                    "yara_hover: at {offset}: {fault}: `{}`",
                    text.escape_debug()
                ),
            );
            return;
        }
    }
}

/// An offset inside each of the first [`NAMES`] tokens that may be a name: one
/// byte past its start, where a sigil's name or a word's second byte is (the
/// end of a one-byte word: still the word).
fn name_offsets(text: &str, tokens: &[HighlightToken]) -> Vec<usize> {
    tokens
        .iter()
        .filter(|t| {
            text.get(t.span.start..t.span.end)
                .and_then(|s| s.chars().next())
                .is_some_and(|c| {
                    c.is_ascii_alphabetic() || matches!(c, '_' | '$' | '#' | '@' | '!')
                })
        })
        .take(NAMES)
        .map(|t| t.span.start + 1)
        .collect()
}

/// What is wrong with a refused rename's message: it says nothing.
fn refusal_fault(message: &str) -> Option<String> {
    message
        .is_empty()
        .then(|| "a refused rename says nothing".to_owned())
}

/// What is wrong with the `edits` of a rename to [`NEW_NAME`], against the
/// `references` (definition included) of the name renamed.
fn rename_fault(text: &str, edits: &[(Span, String)], references: &[Span]) -> Option<String> {
    let mut want: Vec<Span> = references
        .iter()
        .filter(|&&(start, end)| !text.get(start..end).is_some_and(|s| s.ends_with('*')))
        .map(|&(start, end)| (start + 1, end))
        .collect();
    want.sort_unstable();
    let mut got: Vec<Span> = edits.iter().map(|(span, _)| *span).collect();
    got.sort_unstable();
    if got != want {
        return Some(format!(
            "the rename edits {got:?}, the references past their sigils are {want:?}"
        ));
    }
    edits
        .iter()
        .find(|(_, with)| with != NEW_NAME)
        .map(|(span, with)| format!("the edit at {span:?} writes {with:?}, not {NEW_NAME:?}"))
}

/// What is wrong with the `hover` of a name whose definition is the text
/// `defined` (`$a`, or a rule's name).
fn hover_fault(defined: &str, hover: Option<&str>) -> Option<String> {
    let name = defined.trim_start_matches(['$', '#', '@', '!']);
    if name.is_empty() {
        return None;
    }
    match hover {
        None => Some(format!("`{defined}` has a definition and no hover")),
        Some(hover) if !hover.contains(name) => Some(format!(
            "the hover of `{defined}` does not name it: {hover:?}"
        )),
        Some(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const RULE: &str = "rule a { strings: $x = \"abc\" $y = \"def\" condition: $x and #x > 1 and any of ($y*) }\nrule b { condition: a }";

    /// The real requests agree at every name of a file with strings, counts,
    /// a wildcard and a rule reference.
    #[test]
    fn the_engine_s_requests_agree_with_each_other() {
        let tokens = opentide_analysis::highlight(opentide_analysis::LanguageId::Yara, RULE).tokens;
        let offsets = name_offsets(RULE, &tokens);
        assert!(offsets.len() >= 8, "{offsets:?}");
        let mut renamed = 0;
        for offset in offsets {
            if let Ok(edits) = assist::rename(RULE, offset, NEW_NAME) {
                renamed += 1;
                assert_eq!(
                    rename_fault(RULE, &edits, &assist::references(RULE, offset, true)),
                    None,
                    "at {offset}"
                );
            }
        }
        assert!(renamed >= 3, "{renamed}");
        exercise(RULE, &tokens);
    }

    /// The rename check fails on edits that leave a reference out, edit one
    /// it does not name, edit nothing, or write another name; a wildcard and
    /// a sigil are left alone.
    #[test]
    fn a_rename_that_is_not_its_references_is_reported() {
        let text = RULE;
        let (x, count) = (text.find("$x").unwrap(), text.find("#x").unwrap());
        let refs = [(x, x + 2), (count, count + 2)];
        let edit = |s: usize, e: usize| ((s, e), NEW_NAME.to_owned());
        let right = [edit(count + 1, count + 2), edit(x + 1, x + 2)];
        assert_eq!(rename_fault(text, &right, &refs), None);
        assert!(
            rename_fault(text, &right[1..], &refs).is_some(),
            "one left out"
        );
        assert!(rename_fault(text, &[], &refs).is_some(), "nothing edited");
        assert!(
            rename_fault(text, &[edit(x, x + 2), edit(count, count + 2)], &refs).is_some(),
            "the sigils edited"
        );
        let more = [right[0].clone(), right[1].clone(), edit(30, 31)];
        assert!(rename_fault(text, &more, &refs).is_some(), "one more");
        let other = [
            right[1].clone(),
            ((count + 1, count + 2), "other".to_owned()),
        ];
        assert!(rename_fault(text, &other, &refs).unwrap().contains("other"));
        // A wildcard reference is no edit.
        let wildcard = text.find("$y*").unwrap();
        let with_wildcard = [refs[0], refs[1], (wildcard, wildcard + 3)];
        assert_eq!(rename_fault(text, &right, &with_wildcard), None);
        assert_eq!(
            refusal_fault(""),
            Some("a refused rename says nothing".to_owned())
        );
        assert_eq!(refusal_fault("why"), None);
    }

    /// The hover check fails on no hover and on one that does not name the
    /// definition, sigil or not.
    #[test]
    fn a_hover_that_does_not_name_its_definition_is_reported() {
        assert_eq!(hover_fault("$x", Some("the string `$x` in rule `a`")), None);
        assert_eq!(hover_fault("a", Some("rule a")), None);
        assert!(hover_fault("$x", None).is_some());
        assert!(hover_fault("$x", Some("the string `$y`")).is_some());
        assert!(hover_fault("a", Some("")).is_some());
        // An anonymous string has no name to show.
        assert_eq!(hover_fault("$", None), None);
    }
}
