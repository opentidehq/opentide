//! What a language's answers say, tied to the text they are about (#3604).
//!
//! A language target's shared checks hold the shape of an answer (its ranges in
//! the text, its tokens tiling it, its tree being the text), and that shape
//! holds for a finding placed on the whitespace beside a clause, or a warning
//! about a word the text does not have there. Each module here holds one
//! language's findings and answers to the text they cover, in the direction a
//! working engine never breaks, on any input; each check has a test that feeds
//! it a broken answer. Kibana KQL's own are `super::kuery`'s. YARA's also tie
//! its editing requests to each other and to `yara-x-parser`'s tree (#3602),
//! CQL's its event warnings to the catalog and its function names to the lexer
//! (#3603).

use opentide_analysis::{AnalyzeResponse, LanguageId};

use super::{EXTRA_MAX_INPUT, Setting};

mod cql;
mod datadog;
mod yara;

/// The checks of `language`'s module on the analysis of `text` in the default
/// setting (`response`), and on what the drawn `setting` answers.
pub fn exercise(language: LanguageId, text: &str, response: &AnalyzeResponse, setting: &Setting) {
    if language == LanguageId::Datadog {
        datadog::exercise(text, &response.diagnostics, setting);
    }
    if language == LanguageId::Cql {
        cql::exercise(text, &response.diagnostics, &response.tokens);
    }
    // Each name of a larger text costs a parse a request: such a text is a
    // corpus file the sampled lines hold.
    if language == LanguageId::Yara && text.len() <= EXTRA_MAX_INPUT {
        yara::exercise(text, &response.diagnostics, &response.tokens);
    }
}
