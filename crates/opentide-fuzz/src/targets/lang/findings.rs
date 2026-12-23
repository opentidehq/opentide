//! What a language's answers say, tied to the text they are about (#3604).
//!
//! A language target's shared checks hold the shape of an answer (its ranges in
//! the text, its tokens tiling it, its tree being the text), and that shape
//! holds for a finding placed on the whitespace beside a clause, or a hover
//! about a word the text does not have. Each module here holds one language's
//! findings and answers to the text they cover, in the direction a working
//! engine never breaks, on any input; each check has a test that feeds it a
//! broken answer. Kibana KQL's own are `super::kuery`'s. YARA's also tie its
//! editing requests to each other and to `yara-x-parser`'s tree (#3602), and
//! CQL's its event warnings to the catalog and its function names to the lexer
//! (#3603), and Falco's fields to its tokens and its list expansion to the
//! parse of the expanded text (#4167), and S1QL's OCSF hints to what their
//! suggestions read as (#4479). S1QL's and Sigma's trees are held to their grammars
//! (`shape`).

use opentide_analysis::{AnalyzeResponse, HighlightToken, LanguageId};

use super::{Setting, extra_max_input};
use crate::known;

mod cql;
mod datadog;
mod embedded;
mod eql;
mod esql;
mod exabeam;
mod falco;
mod kql;
mod lucene;
mod s1ql;
mod shape;
mod spl;
mod yara;
mod yaral;

/// The checks of `language`'s module on the analysis of `text` in the default
/// setting (`response`), and on what the drawn `setting` answers.
pub fn exercise(language: LanguageId, text: &str, response: &AnalyzeResponse, setting: &Setting) {
    match language {
        LanguageId::Cql => cql::exercise(text, &response.diagnostics, &response.tokens),
        LanguageId::Datadog => datadog::exercise(text, &response.diagnostics, setting),
        LanguageId::Eql => eql::exercise(text, &response.diagnostics, &response.tokens),
        LanguageId::Esql => esql::exercise(text, &response.diagnostics, &response.tokens),
        LanguageId::Kql => kql::exercise(text, &response.diagnostics, &response.tokens),
        LanguageId::Spl => spl::exercise(text, &response.diagnostics, &response.tokens),
        LanguageId::S1ql => {
            s1ql::exercise(text, &response.diagnostics);
            hold_shape("s1ql_shape", text, shape::s1ql);
        }
        LanguageId::Sigma => hold_shape("sigma_shape", text, shape::sigma),
        LanguageId::Lucene => lucene::exercise(text, &response.tokens),
        LanguageId::Exabeam => exabeam::exercise(text, &response.tokens),
        LanguageId::Falco => falco::exercise(text, &response.tokens),
        LanguageId::Yaral => yaral::exercise(text, &response.diagnostics),
        // Each name of a larger text costs a parse a request: such a text is a
        // corpus file the sampled lines hold.
        LanguageId::Yara if text.len() <= extra_max_input(LanguageId::Yara) => {
            yara::exercise(text, &response.diagnostics, &response.tokens);
        }
        _ => {}
    }
}

/// Fails the input when `fault` finds something in `text`, one within `shape`'s bound.
fn hold_shape(check: &'static str, text: &str, fault: fn(&str) -> Option<String>) {
    if text.len() > shape::MAX_INPUT {
        return;
    }
    if let Some(why) = fault(text) {
        known::fail(
            check,
            &format!("{check}: {why} in `{}`", text.escape_debug()),
        );
    }
}

/// The offsets hover is asked at: the text's start and end, and each token's
/// start and end, up to 32 tokens.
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

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_core::{ByteSpan, Position, Range};

    fn token(start: usize, end: usize) -> HighlightToken {
        let at = |c: usize| Position {
            line: 0,
            character: u32::try_from(c).unwrap_or(0),
        };
        HighlightToken {
            span: ByteSpan::new(start, end),
            range: Range {
                start: at(start),
                end: at(end),
            },
            capture: "keyword".to_string(),
            token_type: 0,
        }
    }

    /// Hover is asked at the text's ends and at each token's, once each, and
    /// at no more than 32 tokens'.
    #[test]
    fn hover_is_asked_at_the_ends_of_the_text_and_of_each_token() {
        assert_eq!(
            hover_offsets("abcdefgh", &[token(2, 4), token(4, 7)]),
            [0, 2, 4, 7, 8]
        );
        assert_eq!(hover_offsets("", &[]), [0]);
        let many: Vec<HighlightToken> = (0..40).map(|i| token(2 * i, 2 * i + 1)).collect();
        let text = "x".repeat(100);
        let at = hover_offsets(&text, &many);
        assert_eq!(at.len(), 2 + 64 - 1, "{at:?}");
        assert_eq!(at.last(), Some(&100));
        assert!(!at.contains(&64), "the 33rd token is not asked: {at:?}");
    }
}
