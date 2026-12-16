//! The checks of what each language's analysis says, held to the text where the
//! language decides it (#3604): one module a language, each module's header its
//! checks and the bug each catches. Kibana KQL's are `kuery.rs`, which predates
//! this hook.

use opentide_analysis::{HighlightToken, LanguageId};
use opentide_core::Diagnostic;

use super::{eql, esql, kql};

/// The checks of `language`'s module on the analysis of `text`.
pub fn exercise(
    language: LanguageId,
    text: &str,
    diagnostics: &[Diagnostic],
    tokens: &[HighlightToken],
) {
    match language {
        LanguageId::Eql => eql::exercise(text, diagnostics, tokens),
        LanguageId::Esql => esql::exercise(text, diagnostics, tokens),
        LanguageId::Kql => kql::exercise(text, diagnostics, tokens),
        _ => {}
    }
}
