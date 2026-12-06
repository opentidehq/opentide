//! The query languages: `analyze()` and the editor requests on a query text
//! (#182), one target for each language.

use arbitrary::Unstructured;
use opentide_analysis::{AnalyzeRequest, LanguageId, MemoryWorkspace};

use opentide_core::{ByteSpan, Range, scans_from_the_start};

use crate::Target;
use crate::input::text;
use crate::oracles::{self, Cover, budgets};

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
    let work = Work::read(language);
    let response = ask(&host, path, language, text);
    // What a client is given is right, not only present: every range ends in
    // the text on a character (UTF-8 and UTF-16), the tokens tile it, the
    // tree is the text.
    let ranges: Vec<Range> = response
        .diagnostics
        .iter()
        .map(|d| d.range)
        .chain(response.tokens.iter().map(|t| t.range))
        .collect();
    oracles::ranges_valid(text, &ranges);
    let spans: Vec<ByteSpan> = response.tokens.iter().map(|t| t.span).collect();
    oracles::spans_valid(text, &spans);
    oracles::tokens_tile(text, &spans, Cover::Sparse);
    // A lexer covers every byte: the languages whose crate gives its lexemes
    // are held to it (`Cover::Whole`).
    if let Some(lexemes) = lexeme_spans(language, text) {
        oracles::tokens_tile(text, &lexemes, Cover::Whole);
    }
    if let Some(tree) = tree_text(language, text) {
        oracles::lossless(text, &tree);
    }
    // The work is read before the answer is asked for a second time, so that
    // an input run twice carries no more counts than the others.
    work.check(language, text.len());
    // A token's range is its span's place in the text. (After the work is
    // checked: building the line table counts as a table built, and a scan per
    // token would be quadratic.)
    let lines = opentide_core::LineIndex::new(text);
    for token in &response.tokens {
        assert_eq!(
            token.range,
            lines.range(token.span),
            "{language:?}: a token's range is not its span's: {token:?}"
        );
    }
    // The same text, the same findings: asked a second time on one input in
    // sixteen, from a host with no state of the first answer's.
    oracles::deterministic(text.as_bytes(), || answer(&host, path, language, text));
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

/// Every request an editor makes of `text`, as the targets make them: the
/// analysis, then hover, completion and signature help at four offsets. What
/// the work budgets (`oracles::budgets`) are measured over.
fn ask(
    host: &MemoryWorkspace,
    path: &str,
    language: LanguageId,
    text: &str,
) -> opentide_analysis::AnalyzeResponse {
    let response = opentide_analysis::analyze(
        host,
        AnalyzeRequest {
            uri: path.to_string(),
            language,
            text: text.to_string(),
        },
    );
    for offset in [0, text.len() / 3, text.len() / 2, text.len()] {
        let offset = text.floor_char_boundary(offset);
        let _ = opentide_analysis::hover(host, language, text, offset);
        let _ = opentide_analysis::completions(host, language, text, offset);
        let _ = opentide_analysis::signature_help(host, language, text, offset);
    }
    response
}

/// The work counter `budgets` holds `language` to, grown over the requests of
/// one input (`ask`, as [`exercise`] makes them): EQL's analysis steps, SPL's
/// nested scans (debug builds), `None` for a language with no such budget.
/// What `tests/budgets.rs` sweeps to measure the budgets.
#[must_use]
pub fn measured_work(language: LanguageId, text: &str) -> Option<u64> {
    let host = MemoryWorkspace {
        files: vec![(QUERY_PATH.to_string(), text.to_string())],
    };
    let before = Work::read(language);
    let _ = ask(&host, QUERY_PATH, language, text);
    let now = Work::read(language);
    match language {
        LanguageId::Eql => Some(now.steps.saturating_sub(before.steps) as u64),
        #[cfg(debug_assertions)]
        LanguageId::Spl => Some(now.nested.saturating_sub(before.nested) as u64),
        _ => None,
    }
}

/// What the analysis of `text` answers, as a value two runs can be compared
/// by: each finding's code, range and message, and each token's span and capture.
type Answer = (Vec<(String, Range, String)>, Vec<(ByteSpan, String)>);

fn answer(host: &MemoryWorkspace, path: &str, language: LanguageId, text: &str) -> Answer {
    let response = opentide_analysis::analyze(
        host,
        AnalyzeRequest {
            uri: path.to_string(),
            language,
            text: text.to_string(),
        },
    );
    (
        response
            .diagnostics
            .into_iter()
            .map(|d| (d.code, d.range, d.message))
            .collect(),
        response
            .tokens
            .into_iter()
            .map(|t| (t.span, t.capture))
            .collect(),
    )
}

/// The lossless tree of `text` printed as text, for the languages whose crate
/// gives its tree (the others' `debug_parse` prints kinds, not text).
fn tree_text(language: LanguageId, text: &str) -> Option<String> {
    Some(match language {
        LanguageId::Kql => opentide_kql::inspect::tree(text).to_string(),
        LanguageId::Esql => opentide_esql::syntax_tree(text).to_string(),
        LanguageId::Yaral => opentide_yaral::parse_facts::tree(text).to_string(),
        LanguageId::Datadog => opentide_datadog::debug_syntax(text).0.to_string(),
        LanguageId::Cql => opentide_cql::parser::parse(text).0.to_string(),
        LanguageId::Eql => {
            opentide_eql::syntax::SyntaxNode::new_root(opentide_eql::parser::parse(text).green)
                .to_string()
        }
        LanguageId::Kuery => opentide_kuery::debug_roundtrip(text).0,
        LanguageId::Lucene => opentide_lucene::debug_roundtrip(text).0,
        LanguageId::Falco => opentide_falco::debug_roundtrip(text).0,
        LanguageId::Exabeam => opentide_exabeam::debug_roundtrip(text).0,
        LanguageId::Yara => yara_token_spans_text(text),
        LanguageId::Spl => opentide_spl::syntax::parse(text).0.to_string(),
        _ => return None,
    })
}

/// The lexemes of `text`, trivia included, for the languages whose lexer
/// promises to tile the whole text (whitespace and comments are tokens, and
/// there is no gap), as its own corpus test holds it to (`lexer_corpus.rs`).
///
/// Every language has an arm or a reason:
///
/// - KQL, YARA-L: the lexemes, `lex_spans`.
/// - SPL, ES|QL, EQL, CQL: the lexemes of `lex`.
/// - Kibana KQL, Lucene (one lexer for every dialect: the dialect is the
///   parser's), Falco, Exabeam, Datadog: `debug_lex`, the lexemes the parser
///   reads.
/// - YARA: the CST's tokens (`yara-x-parser`); its own lexer is not public,
///   and the CST keeps whitespace and comments as tokens.
///
/// No language is left out: each lexer's tests say it tiles (an unknown byte
/// is an error lexeme, not a gap). A language without a lexer of its own
/// would be `None` here, with its reason.
fn lexeme_spans(language: LanguageId, text: &str) -> Option<Vec<ByteSpan>> {
    fn of(lexemes: &[opentide_parse::Lexeme]) -> Vec<ByteSpan> {
        lexemes
            .iter()
            .map(|l| {
                let range = std::ops::Range::<usize>::from(l.range);
                ByteSpan {
                    start: range.start,
                    end: range.end,
                }
            })
            .collect()
    }
    fn ranges<T>(lexemes: Vec<(T, std::ops::Range<usize>)>) -> Vec<ByteSpan> {
        lexemes
            .into_iter()
            .map(|(_, r)| ByteSpan {
                start: r.start,
                end: r.end,
            })
            .collect()
    }
    Some(match language {
        LanguageId::Kql => {
            return Some(
                opentide_kql::inspect::lex_spans(text)
                    .into_iter()
                    .map(|(start, end, _)| ByteSpan { start, end })
                    .collect(),
            );
        }
        LanguageId::Yaral => {
            return Some(
                opentide_yaral::parse_facts::lex_spans(text)
                    .into_iter()
                    .map(|(start, end, _)| ByteSpan { start, end })
                    .collect(),
            );
        }
        LanguageId::Spl => of(&opentide_spl::syntax::lex(text)),
        LanguageId::Esql => of(&opentide_esql::lexer::lex(text)),
        LanguageId::Eql => of(&opentide_eql::lexer::lex(text)),
        LanguageId::Cql => of(&opentide_cql::lexer::lex(text)),
        LanguageId::Kuery => ranges(opentide_kuery::debug_lex(text)),
        LanguageId::Lucene => ranges(opentide_lucene::debug_lex(text)),
        LanguageId::Falco => ranges(opentide_falco::debug_lex(text)),
        LanguageId::Exabeam => ranges(opentide_exabeam::debug_lex(text)),
        LanguageId::Datadog => ranges(opentide_datadog::debug_lex(text)),
        LanguageId::Yara => yara_token_spans(text),
        _ => return None,
    })
}

/// YARA's CST token spans, in order.
fn yara_token_spans(text: &str) -> Vec<ByteSpan> {
    use yara_x_parser::cst::{CST, Event};
    CST::from(text)
        .iter()
        .filter_map(|event| match event {
            Event::Token { span, .. } => Some(ByteSpan {
                start: span.start(),
                end: span.end(),
            }),
            _ => None,
        })
        .collect()
}

/// YARA's CST token spans laid end to end, copied from the source. This is a
/// tiling check, not the tree's own text (the CST gives token events with spans,
/// not a printable tree): a gap or an overlap in the spans shows as a
/// difference from the source.
fn yara_token_spans_text(text: &str) -> String {
    use yara_x_parser::cst::{CST, Event};
    let mut out = String::with_capacity(text.len());
    for event in CST::from(text).iter() {
        if let Event::Token { span, .. } = event {
            out.push_str(text.get(span.start()..span.end()).unwrap_or("\u{fffd}"));
        }
    }
    out
}

/// The work counters a language's engine keeps, read before and after one
/// input, so that the work it took is compared to the input's size
/// ([`oracles::linear_work`]). The counters are thread-local: this is read on
/// the thread that does the work.
struct Work {
    scans: usize,
    parses: u64,
    steps: usize,
    nested: usize,
}

impl Work {
    fn read(language: LanguageId) -> Self {
        let mut work = Self {
            scans: scans_from_the_start(),
            parses: 0,
            steps: 0,
            nested: 0,
        };
        match language {
            LanguageId::Kql => work.parses = opentide_kql::inspect::parse_count(),
            LanguageId::Esql => work.parses = opentide_esql::parse_count() as u64,
            LanguageId::Eql => work.steps = opentide_eql::steps(),
            #[cfg(debug_assertions)]
            LanguageId::Spl => work.nested = opentide_spl::nested_scans(),
            _ => {}
        }
        work
    }

    /// Holds what the input took since [`Work::read`] to the language's budget.
    fn check(&self, language: LanguageId, n: usize) {
        let now = Self::read(language);
        let grew = |after: u64, before: u64| after.saturating_sub(before);
        oracles::linear_work(
            "scans of the text from its start",
            n,
            grew(now.scans as u64, self.scans as u64),
            budgets::SCANS,
        );
        match language {
            LanguageId::Kql => oracles::linear_work(
                "KQL parses",
                n,
                grew(now.parses, self.parses),
                budgets::KQL_PARSES,
            ),
            LanguageId::Esql => oracles::linear_work(
                "ES|QL parses",
                n,
                grew(now.parses, self.parses),
                budgets::ESQL_PARSES,
            ),
            LanguageId::Eql => oracles::linear_work(
                "EQL analysis steps",
                n,
                grew(now.steps as u64, self.steps as u64),
                budgets::EQL_STEPS,
            ),
            LanguageId::Spl if cfg!(debug_assertions) => oracles::linear_work(
                "SPL nested scans",
                n,
                grew(now.nested as u64, self.nested as u64),
                budgets::SPL_NESTED,
            ),
            _ => {}
        }
    }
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

#[cfg(test)]
mod tests {
    use super::*;

    /// SPL's tree text is the input, for a query with comments, macros and
    /// subsearches (#2791).
    #[test]
    fn spl_tree_text_is_the_input() {
        let queries = [
            "index=main ```note: a comment``` | stats count by host",
            "index=main `my_macro(1, \"a\")` | head 5",
            "index=main [ search index=other | fields user | head 3 ] | table user",
            "```c``` `m` [ search a=1 [ search b=2 ] ] | eval x=if(a>1, \"é\", `n`)",
            "index=a | stats count by ``` unclosed",
            "",
        ];
        for query in queries {
            let tree = tree_text(LanguageId::Spl, query).expect("SPL has a tree text");
            assert_eq!(tree, query);
        }
    }
}
