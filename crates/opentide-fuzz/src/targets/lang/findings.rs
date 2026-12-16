//! What a language's answers say, tied to the text they are about (#3604).
//!
//! A language target's shared checks hold the shape of an answer (its ranges in
//! the text, its tokens tiling it, its tree being the text), and that shape
//! holds for a finding placed on the whitespace beside a clause, or a warning
//! about a word the text does not have there. Each module here holds one
//! language's findings and answers to the text they cover, in the direction a
//! working engine never breaks, on any input; each check has a test that feeds
//! it a broken answer. Kibana KQL's own are `super::kuery`'s.

use opentide_analysis::{AnalyzeResponse, LanguageId};

use super::Setting;

mod datadog;
mod eql;
mod esql;
mod kql;

/// The checks of `language`'s module on the analysis of `text` in the default
/// setting (`response`), and on what the drawn `setting` answers.
pub fn exercise(language: LanguageId, text: &str, response: &AnalyzeResponse, setting: &Setting) {
    match language {
        LanguageId::Datadog => datadog::exercise(text, &response.diagnostics, setting),
        LanguageId::Eql => eql::exercise(text, &response.diagnostics, &response.tokens),
        LanguageId::Esql => esql::exercise(text, &response.diagnostics, &response.tokens),
        LanguageId::Kql => kql::exercise(text, &response.diagnostics, &response.tokens),
        _ => {}
    }
}
