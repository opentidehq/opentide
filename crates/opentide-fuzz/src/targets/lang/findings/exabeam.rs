//! Exabeam: what hover answers is tied to the text (#3604).
//!
//! - `highlight`: the engine's `highlight` gives the tokens its analysis gives
//!   (`highlight_is_the_analysis_tokens`, `opentide-analysis`), on any text.
//! - `hover`: at the ends of the text and of each token (up to 32), an answer
//!   is one of hover's forms, and the forms that name a word name one the text
//!   has (any case): a keyword (`` `WHERE`: ``), a function's signature (ending
//!   `` · `RGX` ``), a quoted value's entry (`**name** (`subject`)`). A field's
//!   or a prefix's entry is a code block (` ```exabeam `), whose name may be
//!   the field an alias stands for, so only its form is held.

use opentide_analysis::HighlightToken;

use super::hover_offsets;
use crate::known;

/// The checks of the module's header on `text` and its analysis's `tokens`.
pub fn exercise(text: &str, tokens: &[HighlightToken]) {
    let Some(engine) = opentide_analysis::engines::engine(opentide_analysis::LanguageId::Exabeam)
    else {
        return;
    };
    let setting = opentide_highlight::Setting::default();
    let highlighted = engine.highlight(text);
    let analysed = engine.analyze(text).tokens;
    if highlighted != analysed {
        known::fail(
            "exabeam_highlight",
            &format!(
                "exabeam_highlight: highlight gives {} tokens and the analysis {} of `{}`",
                highlighted.len(),
                analysed.len(),
                text.escape_debug()
            ),
        );
        return;
    }
    for offset in hover_offsets(text, tokens) {
        let answer = engine.hover(text, offset, &setting);
        if let Some(fault) = hover_fault(text, answer.as_deref()) {
            known::fail(
                "exabeam_hover",
                &format!(
                    "exabeam_hover: at byte {offset} of `{}`: {fault}",
                    text.escape_debug()
                ),
            );
            return;
        }
    }
}

/// The word an answer is about, by its form; `None` for a code block, whose
/// name may be another's, and `Err` for an answer of no form hover writes.
fn named(answer: &str) -> Result<Option<&str>, ()> {
    if answer.starts_with("```exabeam\n") {
        // A function's signature names it at its end; a field's or a prefix's
        // block does not.
        return Ok(answer
            .rsplit_once(" · `")
            .and_then(|(_, name)| name.strip_suffix('`')));
    }
    if let Some(rest) = answer.strip_prefix("**") {
        let (word, kind) = rest.split_once("** (`").ok_or(())?;
        let kind = kind.split_once("`)").ok_or(())?.0;
        return ["activity_type", "subject", "outcome"]
            .contains(&kind)
            .then_some(Some(word))
            .ok_or(());
    }
    let rest = answer.strip_prefix('`').ok_or(())?;
    let (word, _) = rest.split_once("`: ").ok_or(())?;
    Ok(Some(word))
}

/// What an answer of hover says wrong, if it does.
fn hover_fault(text: &str, answer: Option<&str>) -> Option<String> {
    let answer = answer?;
    match named(answer) {
        Err(()) => Some(format!(
            "the answer `{}` is of no form hover writes",
            answer.escape_debug()
        )),
        Ok(Some(word)) if !text.to_lowercase().contains(&word.to_lowercase()) => {
            Some(format!("the text has no `{word}` to explain"))
        }
        Ok(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The check fails on each kind of wrong answer and passes the right ones.
    #[test]
    fn hover_is_one_of_its_forms_about_a_word_the_text_has() {
        let text = "SELECT user WHERE subject:\"Email\" AND rgx(\"a\")";
        for answer in [
            "`SELECT`: Search only.",
            "```exabeam\nRGX(\"pattern\")\n```\n\nMatches.\n\n[Guide](x) · `RGX`",
            "```exabeam\nuser\n```\n_string_ · Exabeam Common Information Model\n\nThe user.",
            "**email** (`subject`)\n\nMail.",
        ] {
            assert_eq!(hover_fault(text, Some(answer)), None, "{answer:?}");
        }
        assert_eq!(hover_fault(text, None), None);
        for answer in [
            "xyzzy",
            "`LIMIT`: Search only.",
            "```exabeam\nWLD(\"p\")\n```\n\nMatches.\n\n[Guide](x) · `WLD`",
            "**web** (`subject`)",
            "**email** (`vendor`)",
            "**email",
        ] {
            assert!(hover_fault(text, Some(answer)).is_some(), "{answer:?}");
        }
    }

    /// The real hover passes: on a keyword, a field, a function and a value.
    #[test]
    fn the_real_hovers_pass() {
        let text = "SELECT user WHERE activity_type:\"app-login\" AND RGX(user, \"a\")";
        let tokens =
            opentide_analysis::highlight(opentide_analysis::LanguageId::Exabeam, text).tokens;
        assert!(
            opentide_exabeam::hover(text, 1).is_some_and(|a| a.starts_with("`SELECT`")),
            "hover on SELECT"
        );
        exercise(text, &tokens);
    }
}
