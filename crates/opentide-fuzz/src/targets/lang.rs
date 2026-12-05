//! The query languages: `analyze()` and the editor requests on a query text
//! (#182), one target for each language.

use arbitrary::Unstructured;
use opentide_analysis::{AnalyzeRequest, LanguageId, MemoryWorkspace};

use crate::Target;
use crate::input::text;

/// What a file's path is called in the in-memory workspace a target builds.
const QUERY_PATH: &str = "/w/fuzz.query";

/// The path of a Tide object file in that workspace.
const TIDE_PATH: &str = "/w/objects/rules/fuzz.yaml";

/// Everything an editor asks of a document: analysis, hover, completion and
/// signature help at a few offsets, and for Tide its index, outline, links,
/// lens and inlay hints. A panic or a run past the fuzzer's `-timeout` is
/// the failure, and so is a parse whose events took a repair
/// (`opentide_parse::repairs`): a grammar's bug, which `build` survives,
/// and so is a scalar map or an assembled injection that took one
/// (`opentide_analysis::tide::repairs`): a decoder's bug.
pub fn exercise(language: LanguageId, text: &str) {
    let path = match language {
        LanguageId::TideYaml => TIDE_PATH,
        _ => QUERY_PATH,
    };
    let host = MemoryWorkspace {
        files: vec![(path.to_string(), text.to_string())],
    };
    let repairs = opentide_parse::repairs();
    let mended = opentide_analysis::tide::repairs();
    let response = opentide_analysis::analyze(
        &host,
        AnalyzeRequest {
            uri: path.to_string(),
            language,
            text: text.to_string(),
        },
    );
    // Every range the client gets must lie in the text.
    let lines = u32::try_from(text.split('\n').count()).unwrap_or(u32::MAX);
    for d in &response.diagnostics {
        assert!(d.range.start.line < lines.max(1), "{d:?}");
    }
    for offset in [0, text.len() / 3, text.len() / 2, text.len()] {
        let offset = text.floor_char_boundary(offset);
        let _ = opentide_analysis::hover(&host, language, text, offset);
        let _ = opentide_analysis::completions(&host, language, text, offset);
        let _ = opentide_analysis::signature_help(&host, language, text, offset);
    }
    if language == LanguageId::TideYaml {
        let index: Vec<_> = opentide_analysis::tide::index_object(path, text)
            .into_iter()
            .collect();
        let _ = opentide_analysis::tide::outline(text);
        let _ = opentide_analysis::tide::document_links(text, &index);
        let _ = opentide_analysis::tide::reference_lens(text, &index);
        let _ = opentide_analysis::tide::inlay_hints(text, &index);
    }
    assert_eq!(
        opentide_parse::repairs(),
        repairs,
        "{language:?}: a parse took a repair"
    );
    assert_eq!(
        opentide_analysis::tide::repairs(),
        mended,
        "{language:?}: a scalar map took a repair"
    );
}

/// One target for a language: the input's text, up to its first invalid byte.
macro_rules! language {
    ($($function:ident: $name:literal => $language:ident,)*) => {
        $(
            fn $function(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
                exercise(LanguageId::$language, text(u));
                Ok(())
            }
        )*

        /// The language targets, in the order cargo-fuzz's binaries had.
        pub const TARGETS: &[Target] = &[
            $(Target { name: $name, format: 1, run: $function },)*
        ];
    };
}

language! {
    kql: "kql" => Kql,
    spl: "spl" => Spl,
    esql: "esql" => Esql,
    eql: "eql" => Eql,
    kuery: "kuery" => Kuery,
    lucene: "lucene" => Lucene,
    falco: "falco" => Falco,
    cql: "cql" => Cql,
    datadog: "datadog" => Datadog,
    exabeam: "exabeam" => Exabeam,
    yara: "yara" => Yara,
    yaral: "yaral" => Yaral,
}
