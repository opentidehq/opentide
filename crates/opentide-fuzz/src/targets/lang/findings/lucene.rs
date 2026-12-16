//! Lucene: what hover answers is tied to the text (#3604).
//!
//! - `hover`: at the ends of the text and of each token (up to 32), an answer
//!   of the Elastic dialect is the boost's or the fuzzy operator's text, or an
//!   operator's (`**`AND`** (Lucene)`, a link to the docs) for an operator
//!   the query has. The crate's table is not read: an answer that names an
//!   operator the text does not have is a hover that read the wrong entry.

use opentide_analysis::HighlightToken;

use super::hover_offsets;
use crate::known;

/// The heads of the two answers that are about a token's kind, not its text.
const KINDS: [&str; 2] = ["**`^`** boost\n\n", "**`~`** fuzzy or proximity\n\n"];

/// The checks of the module's header on `text` and its analysis's `tokens`.
pub fn exercise(text: &str, tokens: &[HighlightToken]) {
    let Some(engine) = opentide_analysis::engines::engine(opentide_analysis::LanguageId::Lucene)
    else {
        return;
    };
    let elastic = opentide_highlight::Setting::default();
    for offset in hover_offsets(text, tokens) {
        let answer = engine.hover(text, offset, &elastic);
        if let Some(fault) = hover_fault(text, answer.as_deref()) {
            known::fail(
                "lucene_hover",
                &format!(
                    "lucene_hover: at byte {offset} of `{}`: {fault}",
                    text.escape_debug()
                ),
            );
            return;
        }
    }
}

/// What an answer of hover says wrong, if it does.
fn hover_fault(text: &str, answer: Option<&str>) -> Option<String> {
    let answer = answer?;
    if KINDS.iter().any(|head| answer.starts_with(head)) {
        return None;
    }
    let Some((word, tail)) = answer
        .strip_prefix("**`")
        .and_then(|rest| rest.split_once("`** (Lucene)\n\n"))
    else {
        return Some(format!(
            "the answer `{}` is not an operator's text",
            answer.escape_debug()
        ));
    };
    if !tail.contains("[Elastic docs](") {
        return Some(format!("the answer for `{word}` has no link to the docs"));
    }
    if !text.contains(word) {
        return Some(format!("the text has no `{word}` to explain"));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    const DOCS: &str = "\n\n[Elastic docs](https://example.org)";

    /// The check fails on each kind of wrong answer and passes the right ones.
    #[test]
    fn hover_is_an_operators_text_for_an_operator_the_query_has() {
        let and = format!("**`AND`** (Lucene)\n\nBoth.{DOCS}");
        assert_eq!(hover_fault("a AND b", Some(&and)), None);
        assert_eq!(hover_fault("a AND b", None), None);
        assert_eq!(hover_fault("a^2", Some("**`^`** boost\n\nRaises.")), None);
        assert_eq!(
            hover_fault("a~", Some("**`~`** fuzzy or proximity\n\nAfter.")),
            None
        );
        for (text, answer) in [
            ("a b", and.as_str()),
            ("a AND b", "xyzzy"),
            ("a AND b", "**`AND`** (Lucene)\n\nBoth."),
            ("a AND b", "**`AND`** (KQL)\n\nBoth."),
        ] {
            assert!(
                hover_fault(text, Some(answer)).is_some(),
                "{text:?}: {answer:?}"
            );
        }
    }

    /// The real hover passes: on an operator, a term and the text's ends.
    #[test]
    fn the_real_hovers_pass() {
        let text = "title:foo AND -bar^2 OR baz~1";
        let tokens =
            opentide_analysis::highlight(opentide_analysis::LanguageId::Lucene, text).tokens;
        assert!(
            opentide_lucene::hover(text, 10).is_some_and(|a| a.starts_with("**`AND`**")),
            "hover on AND"
        );
        exercise(text, &tokens);
    }
}
