//! I/O-free YARA engine (yara-1.0, #165).
//!
//! The language is YARA-X 1.x (#1225): what it refuses is an error. The
//! verdict parser is VirusTotal's `yara-x-parser` (lossless, with error
//! recovery), and `.yar` files are formatted with `yara-x-fmt`. The `yara-x`
//! compiler crate is not a dependency: it is an oracle only
//! (`scripts/engine/oracles`).
//!
//! A signature goes through:
//!
//! 1. the platform profile's text checks (`bitdefender_yara_ascii`,
//!    `bitdefender_yara_size`);
//! 2. `yara-x-parser`: its errors, classified (`errors.rs`:
//!    `yara_parse_error`, `yara_hex_string`, `yara_number_out_of_range`, ...);
//! 3. `check::Checker`: the symbol table, types and every other code of
//!    the spec, on each rule that parsed, and the profile's portability
//!    check (`yara_x_only_syntax`).
//!
//! `docs/engine/YARA.md` maps each code to its source and its test.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![expect(
    missing_docs,
    reason = "imported from language-server with public items undocumented: crates/AGENTS.md, Lints"
)]

pub mod assist;
mod atoms;
pub mod catalog;
mod catalog_model;

pub use catalog_model::YaraXSyntax;
mod check;
mod cst;
// `assist`'s path before ADR 0017's layout (#2239), kept for its callers.
pub use assist as editor;
mod errors;
mod highlight;
pub mod regexp;

/// The parser's parenthesis pairs of `source`, for the range tests.
#[doc(hidden)]
pub fn paren_pairs(source: &str) -> Vec<(usize, usize)> {
    cst::paren_pairs(source)
}

use opentide_core::platform::PlatformId;
use opentide_core::{Diagnostic, LineIndex, Range, Severity, codes};
use opentide_highlight::{HighlightSpec, HighlightToken, tokens_from_spans};
use yara_x_parser::Parser;
use yara_x_parser::ast::AST;

/// The product a YARA rule runs on (ADR 0015 §1: a dialect, chosen by
/// platform). yara-1.0's heading "Platform profiles" becomes "dialects" in
/// the specification's next revision (ADR 0015 §7, step 2).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Dialect {
    Harfanglab,
    Bitdefender,
}

impl Dialect {
    pub fn key(self) -> &'static str {
        match self {
            Dialect::Harfanglab => PlatformId::Harfanglab.as_str(),
            Dialect::Bitdefender => PlatformId::Bitdefender.as_str(),
        }
    }

    pub fn display(self) -> &'static str {
        match self {
            Dialect::Harfanglab => "HarfangLab",
            Dialect::Bitdefender => "Bitdefender",
        }
    }

    /// The dialect of a Tide platform block, by its key under `configurations`.
    pub fn for_platform(platform: &str) -> Option<Self> {
        match PlatformId::parse(platform)? {
            PlatformId::Harfanglab => Some(Dialect::Harfanglab),
            PlatformId::Bitdefender => Some(Dialect::Bitdefender),
            PlatformId::Sentinel
            | PlatformId::MicrosoftDefender
            | PlatformId::Splunk
            | PlatformId::SentinelOne
            | PlatformId::Crowdstrike
            | PlatformId::CarbonBlackCloud
            | PlatformId::Elastic
            | PlatformId::Sysdig
            | PlatformId::Graylog
            | PlatformId::Exabeam
            | PlatformId::GoogleSecops
            | PlatformId::Datadog
            | PlatformId::Rapid7 => None,
        }
    }
}

/// Where the signature runs. A raw `.yar` file has no profile: YARA-X
/// syntax allowed, no module set to confirm, no recommended meta.
#[derive(Debug, Clone, Default)]
pub struct Context {
    pub profile: Option<Dialect>,
    pub yara_x_syntax: YaraXSyntax,
}

impl Context {
    /// The dialect's context, with its `yara_x_syntax` setting.
    pub fn for_profile(profile: Dialect) -> Self {
        let data = &catalog::Catalog::cached().profiles[profile.key()];
        Self {
            profile: Some(profile),
            yara_x_syntax: data.yara_x_syntax,
        }
    }
}

/// The codes the engine only ever reports as warnings, whatever the profile:
/// the rule compiles, so the platform takes it. The checker reports them
/// through its one warning path (`Checker::warn`), which takes no other
/// code, and [`diagnostics`] never returns one as an error; every other code
/// is an error.
pub const WARNING_CODES: [&str; 7] = [
    codes::HARFANGLAB_YARA_CONTEXT,
    codes::YARA_ENGINE_VERSION,
    codes::YARA_ENTRYPOINT_DEPRECATED,
    codes::YARA_META_MISSING,
    codes::YARA_MODULE_UNCONFIRMED,
    codes::YARA_SLOW_PATTERN,
    codes::YARA_SUSPICIOUS_EXPRESSION,
];

/// Whether the engine only ever reports `code` as a warning
/// ([`WARNING_CODES`]): `opentide validate` does not fail on it.
pub fn always_warning(code: &str) -> bool {
    WARNING_CODES.contains(&code)
}

/// A finding in byte offsets, before ranges.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct Finding {
    pub code: &'static str,
    pub severity: Severity,
    pub message: String,
    pub start: usize,
    pub end: usize,
}

impl Finding {
    pub fn new(
        code: &'static str,
        severity: Severity,
        message: String,
        start: usize,
        end: usize,
    ) -> Self {
        Self {
            code,
            severity,
            message,
            start,
            end,
        }
    }
}

pub use opentide_highlight::AnalyzeResult;

#[cfg(debug_assertions)]
thread_local! {
    /// How many ASTs this thread built: an analysis builds one (ADR 0014,
    /// rule 7).
    static ASTS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many ASTs this thread has built ([`analyze_document`] builds one).
/// Debug builds only, for the work-count tests; not API.
#[doc(hidden)]
#[cfg(debug_assertions)]
pub fn asts_built() -> usize {
    ASTS.get()
}

/// `source`'s AST, by `yara-x-parser`: every AST the crate builds is built
/// here or in [`ast_of_tree`], so [`asts_built`] counts them all.
pub(crate) fn ast(source: &str) -> AST<'_> {
    #[cfg(debug_assertions)]
    ASTS.set(ASTS.get() + 1);
    AST::from(Parser::new(source.as_bytes()))
}

/// [`ast`] from the tree the editor features share (`cst.rs`), which is
/// parsed once for one text. For its rules: the tree gives the syntax errors
/// after its last node, so do not rely on their order.
pub(crate) fn ast_of_tree(source: &str) -> AST<'_> {
    #[cfg(debug_assertions)]
    ASTS.set(ASTS.get() + 1);
    AST::new(source.as_bytes(), cst::parsed(source).iter())
}

/// [`analyze`] and the document's outline ([`assist::symbols`]) from one
/// parse: what an editor asks of a `.yar` file at each change.
pub fn analyze_document(source: &str) -> (AnalyzeResult, Vec<assist::Symbol>) {
    let ast = ast(source);
    let result = AnalyzeResult {
        diagnostics: diagnostics_of(source, &Context::default(), &ast),
        tokens: highlight(source),
    };
    (result, assist::symbols_of(source, &ast))
}

/// Analyze a YARA signature on its own (a raw `.yar` file).
pub fn analyze(source: &str) -> AnalyzeResult {
    analyze_with(source, &Context::default())
}

/// The YARA [`QueryEngine`](opentide_highlight::QueryEngine) (#1953):
/// [`analyze`] behind the shared interface.
#[derive(Debug, Clone, Copy, Default)]
pub struct Engine;

impl opentide_highlight::QueryEngine for Engine {
    fn language(&self) -> opentide_core::LanguageId {
        opentide_core::LanguageId::Yara
    }

    fn analyze_for(
        &self,
        source: &str,
        setting: &opentide_highlight::Setting<'_>,
    ) -> AnalyzeResult {
        let ctx = Dialect::for_platform(setting.platform)
            .map(Context::for_profile)
            .unwrap_or_default();
        analyze_with(source, &ctx)
    }

    fn highlight(&self, source: &str) -> Vec<HighlightToken> {
        highlight(source)
    }

    fn hover(
        &self,
        source: &str,
        offset: usize,
        _setting: &opentide_highlight::Setting<'_>,
    ) -> Option<String> {
        assist::hover(source, offset)
    }

    fn completions(
        &self,
        source: &str,
        offset: usize,
        setting: &opentide_highlight::Setting<'_>,
    ) -> Vec<opentide_core::CompletionItem> {
        assist::completions_for(source, offset, Dialect::for_platform(setting.platform))
    }

    fn signature_help(
        &self,
        source: &str,
        offset: usize,
        _setting: &opentide_highlight::Setting<'_>,
    ) -> Option<opentide_core::SignatureHelp> {
        assist::signature_help(source, offset)
    }
}

/// Analyze a YARA signature where `ctx` says it runs.
pub fn analyze_with(source: &str, ctx: &Context) -> AnalyzeResult {
    AnalyzeResult {
        diagnostics: diagnostics(source, ctx),
        tokens: highlight(source),
    }
}

/// Every diagnostic of a signature, in source order.
pub fn diagnostics(source: &str, ctx: &Context) -> Vec<Diagnostic> {
    diagnostics_of(source, ctx, &ast(source))
}

/// [`diagnostics`] on `source`'s AST.
fn diagnostics_of(source: &str, ctx: &Context, ast: &AST<'_>) -> Vec<Diagnostic> {
    let mut findings = profile_findings(source, ctx);
    let errors: Vec<(usize, usize)> = ast
        .errors()
        .iter()
        .map(|e| {
            let s = errors::span(e);
            (s.start(), s.end())
        })
        .collect();
    // An error past the last token (at the end of the text) is reported
    // right after that token, not past the blanks and comments after it.
    let last = if ast.errors().is_empty() {
        0
    } else {
        cst::significant_end(source)
    };
    // Read only for a text with errors: `significant_end` collected them.
    let tokens = (!ast.errors().is_empty()).then(|| cst::parsed_leaves(source));
    let tokens = tokens.as_deref().unwrap_or_default();
    findings.extend(ast.errors().iter().map(|e| {
        let mut finding = errors::classify(e, tokens);
        if finding.start > last {
            (finding.start, finding.end) = (last, last);
        }
        finding
    }));
    // A rule runs from the previous rule's name to the next rule's: a parse
    // error there stops the compiler before the semantic checks. (No error
    // starts at a rule's name, where the parser read one, and the rules come
    // in the order of their names.)
    let starts: Vec<usize> = ast
        .rules()
        .map(|r| {
            use yara_x_parser::ast::WithSpan;
            r.identifier.span().start()
        })
        .collect();
    let broken = |at: (usize, usize)| {
        let i = starts.iter().position(|&s| s == at.0);
        let end = i
            .and_then(|i| starts.get(i + 1))
            .copied()
            .unwrap_or(usize::MAX);
        let begin = i
            .and_then(|i| i.checked_sub(1))
            .and_then(|p| starts.get(p))
            .copied()
            .unwrap_or(0);
        errors.iter().any(|&(s, _)| s >= begin && s < end)
    };
    // The checker reads text (alphabets, jump bounds) from the source itself.
    let mut checker = check::Checker::new(source, ctx);
    checker.signature(ast, errors.is_empty(), &broken);
    findings.extend(checker.findings);
    findings.sort_by_key(|f| (f.start, f.end));
    findings.dedup();
    debug_assert!(
        findings
            .iter()
            .all(|f| f.severity == Severity::Warning || !always_warning(f.code)),
        "a warning-only code reported as an error: {findings:?}"
    );
    let lines = LineIndex::new(source);
    findings
        .into_iter()
        .map(|f| Diagnostic {
            code: f.code.to_string(),
            severity: f.severity,
            message: f.message,
            range: Range::new(lines.position(f.start), lines.position(f.end.max(f.start))),
            field_path: None,
            suggestion: None,
            object_uuid: None,
            object_type: None,
            undeclared: None,
        })
        .collect()
}

/// `bitdefender_yara_ascii` and `bitdefender_yara_size` (bitdefender-1.0).
fn profile_findings(source: &str, ctx: &Context) -> Vec<Finding> {
    let mut out = Vec::new();
    let Some(profile) = ctx.profile else {
        return out;
    };
    let data = &catalog::Catalog::cached().profiles[profile.key()];
    if data.ascii_only
        && let Some((i, c)) = source.char_indices().find(|(_, c)| !c.is_ascii())
    {
        out.push(Finding::new(
            codes::BITDEFENDER_YARA_ASCII,
            Severity::Error,
            format!(
                "{} takes ASCII only; `{c}` (U+{:04X}) is not",
                profile.display(),
                c as u32
            ),
            i,
            i + c.len_utf8(),
        ));
    }
    if let Some(max) = data.max_characters {
        let count = source.chars().count();
        if count > max {
            let at = source
                .char_indices()
                .nth(max)
                .map_or(source.len(), |(i, _)| i);
            out.push(Finding::new(
                codes::BITDEFENDER_YARA_SIZE,
                Severity::Error,
                format!(
                    "{} takes at most {max} characters; this signature has {count}",
                    profile.display()
                ),
                at,
                source.len(),
            ));
        }
    }
    out
}

/// Semantic tokens from `yara-x-parser`'s CST: every token's capture is
/// decided by its kind and the node around it (`highlight.rs`).
pub fn highlight(source: &str) -> Vec<HighlightToken> {
    let Ok(spec) = HighlightSpec::shared() else {
        return Vec::new();
    };
    tokens_from_spans(spec, source, &highlight::highlight_spans(source)).unwrap_or_default()
}

/// Format a YARA signature with `yara-x-fmt`'s defaults. `None` when the text
/// has a syntax error, one the analysis reports as `yara_parse_error` (the
/// parser's, or an empty text string), so an editor never rewrites a broken
/// buffer.
pub fn format(source: &str) -> Option<String> {
    if errors::has_syntax_errors(&ast(source)) {
        return None;
    }
    let mut out = Vec::with_capacity(source.len());
    yara_x_fmt::Formatter::new()
        .format(source.as_bytes(), &mut out)
        .ok()?;
    String::from_utf8(out).ok()
}

/// Whether `source` parses without an error: the parse alone, with no
/// analysis, for the throughput benchmark (`cargo bench --bench throughput`, ADR
/// 0014). Not part of the API.
///
/// The parser's own errors: the AST's builder adds a few (an integer out of
/// range, an invalid escape, too deep a nesting), so a text can parse here
/// and still be refused by [`debug_kinds`] and [`analyze`].
#[doc(hidden)]
#[must_use]
pub fn parses(source: &str) -> bool {
    // yara-x-parser's events, drained: one parse, with no tree built.
    // (Counted, not `all`: a parse that stops at its first error is not the
    // whole parse.)
    Parser::new(source.as_bytes())
        .filter(|event| matches!(event, yara_x_parser::cst::Event::Error { .. }))
        .count()
        == 0
}

/// `yara-x-parser`'s CST of `source` as indented text, with its syntax
/// errors, for the tree snapshots (`tests/trees.rs`). Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_parse(source: &str) -> String {
    format!("{:?}", yara_x_parser::cst::CST::from(source))
}

/// Whether YARA-X rejects `source` (the errors the analysis reports), and the
/// `Debug` names of the kinds of `yara-x-parser`'s CST in preorder: a node by
/// its own name, a token as `PARENT/TOKEN` (the CST's expressions are generic
/// nodes, told apart by their tokens and where they stand). What the corpus
/// gate of `opentide-analysis` reads. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_kinds(source: &str) -> (bool, Vec<String>) {
    use yara_x_parser::cst::{CST, Event, SyntaxKind};
    let rejected = !ast(source).errors().is_empty();
    let mut open = Vec::new();
    let mut kinds = Vec::new();
    for event in CST::from(source).iter() {
        match event {
            Event::Begin { kind, .. } => {
                kinds.push(format!("{kind:?}"));
                open.push(kind);
            }
            Event::End { .. } => {
                open.pop();
            }
            Event::Token { kind, span } => {
                // A negated hex byte (`~5A`) is one HEX_BYTE token.
                let negated = kind == SyntaxKind::HEX_BYTE
                    && source.as_bytes().get(span.start()) == Some(&b'~');
                let name = if negated {
                    "HEX_BYTE_NOT".to_owned()
                } else {
                    format!("{kind:?}")
                };
                match open.last() {
                    Some(parent) => kinds.push(format!("{parent:?}/{name}")),
                    None => kinds.push(name),
                }
            }
            Event::Error { .. } => {}
        }
    }
    (rejected, kinds)
}

/// The `Debug` names of the node kinds of `yara-x-parser`'s CST, the error
/// node left out: the productions the corpus gate of `opentide-analysis` asks
/// a fixture of. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_node_kinds() -> Vec<String> {
    use yara_x_parser::cst::SyntaxKind as K;
    [
        K::SOURCE_FILE,
        K::IMPORT_STMT,
        K::INCLUDE_STMT,
        K::RULE_DECL,
        K::RULE_MODS,
        K::RULE_TAGS,
        K::META_BLK,
        K::META_DEF,
        K::PATTERNS_BLK,
        K::PATTERN_DEF,
        K::PATTERN_MODS,
        K::PATTERN_MOD,
        K::HEX_PATTERN,
        K::HEX_SUB_PATTERN,
        K::HEX_ALTERNATIVE,
        K::HEX_JUMP,
        K::CONDITION_BLK,
        K::BOOLEAN_EXPR,
        K::BOOLEAN_TERM,
        K::EXPR,
        K::TERM,
        K::PRIMARY_EXPR,
        K::FUNC_CALL,
        K::RANGE,
        K::FOR_EXPR,
        K::OF_EXPR,
        K::WITH_EXPR,
        K::WITH_DECLS,
        K::WITH_DECL,
        K::ITERABLE,
        K::QUANTIFIER,
        K::EXPR_TUPLE,
        K::BOOLEAN_EXPR_TUPLE,
        K::PATTERN_IDENT_TUPLE,
    ]
    .iter()
    .map(|k| format!("{k:?}"))
    .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The engine completes under the profile its platform names (#4315).
    #[test]
    fn the_engine_completes_under_the_platform_s_profile() {
        use opentide_highlight::{QueryEngine, Setting};
        let src = "import \"pe\"\nrule a { condition: pe.";
        let offers = |platform: &str| {
            let setting = Setting {
                platform,
                ..Setting::default()
            };
            Engine
                .completions(src, src.len(), &setting)
                .into_iter()
                .any(|c| c.label == "is_signed")
        };
        assert!(!offers("harfanglab"));
        assert!(offers("bitdefender"));
        assert!(offers(""));
    }

    fn codes_of(source: &str) -> Vec<String> {
        analyze(source)
            .diagnostics
            .into_iter()
            .map(|d| d.code)
            .collect()
    }

    #[test]
    fn a_syntax_error_skips_the_checks_of_the_rules_on_either_side_of_it_only() {
        // `$x` is never used: `yara_unreferenced_string`, unless the rule's
        // checks are skipped.
        let rule =
            |name: &str| format!("rule {name} {{ strings: $x = \"abc\" condition: true }}\n");
        let unreferenced = |source: &str| {
            codes_of(source)
                .iter()
                .filter(|c| *c == codes::YARA_UNREFERENCED_STRING)
                .count()
        };
        assert_eq!(unreferenced(&format!("{}{}", rule("a"), rule("b"))), 2);
        // Between `a` and `b`: both skipped; `c`, past `b`'s name, is checked.
        assert_eq!(
            unreferenced(&format!("{}@@@\n{}{}", rule("a"), rule("b"), rule("c"))),
            1
        );
        // Before the first rule: only it is skipped.
        assert_eq!(unreferenced(&format!("@@@\n{}{}", rule("a"), rule("b"))), 1);
    }

    #[test]
    fn spec_example_parses() {
        let source = r#"import "pe"

private rule MZ_Header {
  condition:
    uint16(0) == 0x5A4D
}

rule Loader_Stage1 : loader {
  meta:
    description = "Stage-1 loader with an encrypted config blob"
    context = "file,memory"
  strings:
    $cfg = { 43 46 47 21 [4-16] 00 01 }
    $mutex = "Global\\qx-7731" ascii wide
  condition:
    MZ_Header and pe.number_of_sections > 3 and all of them
}
"#;
        assert!(codes_of(source).is_empty(), "{:?}", codes_of(source));
    }

    #[test]
    fn a_rule_without_strings_is_valid() {
        assert!(codes_of("rule a { condition: filesize < 10KB }").is_empty());
    }

    #[test]
    fn syntax_error_is_placed() {
        let source = "rule a {\n  condition:\n    true and\n}\n";
        let result = analyze(source);
        assert_eq!(result.diagnostics.len(), 1, "{:?}", result.diagnostics);
        let d = &result.diagnostics[0];
        assert_eq!(d.code, codes::YARA_PARSE_ERROR);
        assert_eq!(d.range.start.line, 3);
    }

    #[test]
    fn integer_overflow_is_out_of_range() {
        let codes = codes_of("rule a { condition: filesize == 99999999999999999999 }");
        assert_eq!(codes, [codes::YARA_NUMBER_OUT_OF_RANGE]);
    }

    #[test]
    fn highlight_colours_rules_strings_and_modules() {
        let source = "import \"pe\"\nrule r : t {\n  strings:\n    $a = \"x\" wide\n  condition:\n    $a and pe.is_dll()\n}\n";
        let tokens = analyze(source).tokens;
        let at = |text: &str| {
            let start = source.find(text).unwrap();
            tokens
                .iter()
                .find(|t| t.span.start == start)
                .map(|t| t.capture.clone())
        };
        assert_eq!(at("rule").as_deref(), Some("keyword"));
        assert_eq!(at("r :").as_deref(), Some("type"));
        assert_eq!(at("$a =").as_deref(), Some("variable"));
        assert_eq!(at("wide").as_deref(), Some("keyword"));
        assert_eq!(at("pe.").as_deref(), Some("type"));
        assert_eq!(at("is_dll").as_deref(), Some("function"));
    }

    /// `format` refuses what the analysis reports as `yara_parse_error`: the
    /// parser's errors and the checker's one, an empty text string (#2961).
    fn assert_format_refused(source: &str) {
        assert!(
            codes_of(source)
                .iter()
                .any(|c| c == codes::YARA_PARSE_ERROR),
            "{source:?} is not a parse error: {:?}",
            codes_of(source)
        );
        assert_eq!(format(source), None, "{source:?}");
    }

    #[test]
    fn format_refuses_an_empty_text_string() {
        assert_format_refused("rule a {\n  strings:\n    $a = \"\"\n  condition:\n    $a\n}\n");
    }

    #[test]
    fn format_refuses_an_empty_text_string_with_modifiers() {
        assert_format_refused("rule a { strings: $a = \"\" wide nocase condition: $a }");
    }

    #[test]
    fn format_refuses_an_empty_triple_quoted_string() {
        assert_format_refused("rule a { strings: $a = \"\"\"\"\"\" condition: $a }");
    }

    #[test]
    fn format_refuses_an_empty_text_string_in_a_later_rule() {
        assert_format_refused(
            "rule a { strings: $a = \"x\" condition: $a }\nrule b { strings: $a = \"x\" $b = \"\" condition: any of them }",
        );
    }

    #[test]
    fn format_refuses_the_parsers_errors() {
        assert_format_refused("rule a {\n  condition:\n    true and\n}\n");
    }

    #[test]
    fn format_rewrites_a_signature_with_non_empty_strings() {
        let formatted =
            format("rule a{strings:$a=\" \" $b=\"x\" condition:any of them}").expect("formats");
        assert_eq!(
            formatted,
            "rule a {\n  strings:\n    $a = \" \"\n    $b = \"x\"\n\n  condition:\n    any of them\n}\n"
        );
    }

    #[test]
    fn format_rewrites_a_valid_signature() {
        let formatted = format("rule a{condition:true}").expect("formats");
        assert_eq!(formatted, "rule a {\n  condition:\n    true\n}\n");
    }

    #[test]
    fn format_refuses_a_broken_signature() {
        assert_eq!(format("rule a { condition: }"), None);
    }

    /// An editor's analysis builds one AST for the diagnostics and the
    /// outline, which built one each (ADR 0014, rule 7); both are what the
    /// two calls give apart. The corpus is compared in
    /// `tests/document.rs`.
    #[test]
    fn a_document_is_parsed_once_for_its_diagnostics_and_outline() {
        for source in [
            "rule a { strings: $s = \"x\" condition: $s }",
            "import \"pe\"\nrule a : t { meta: k = 1 strings: $h = { 4D 5A } condition: $h at 0 and pe.number_of_sections > 1 }\nrule b { condition: a }",
            "rule broken { condition: ( }",
            "",
        ] {
            // The count is debug-only (`ASTS`), so a release test run checks the answers alone
            // (#3227).
            #[cfg(debug_assertions)]
            let before = ASTS.get();
            let (result, symbols) = analyze_document(source);
            #[cfg(debug_assertions)]
            assert_eq!(ASTS.get() - before, 1, "{source}");
            assert_eq!(result.diagnostics, analyze(source).diagnostics);
            assert_eq!(result.tokens, analyze(source).tokens);
            assert_eq!(symbols, assist::symbols(source), "{source}");
        }
    }

    /// Rules with multi-byte text, and the same rules with `é` or `😀`
    /// written at every character: every error the parser gives, and every
    /// editor feature at every offset, reads the text whole.
    const MULTI_BYTE: &[&str] = &[
        "import \"pe\"\nrule é { strings: $é = \"😀\" condition: $é and pe.sections[0].name == \"é\" }",
        "rule a { strings: $h = { 01 [1-é] 02 } condition: $h }",
        "rule a { strings: $h = { é 01 } $s = \"x\" xor(1-😀) condition: any of (é*) }",
        "rule a { condition: uint16(é) == 0x5A4D and any of (b, é😀*) }",
        "rule a { strings: $s = \"x\" xor(é condition: $s }",
        "rule a : é😀 { meta: d = \"é😀\" condition: true }",
        "rule a { condition: 99999999999999999999😀 }",
        "rule a { strings: $h = { 01 [99999999999é] 02 } condition: $h }",
    ];

    #[test]
    fn multi_byte_text_is_read_whole_everywhere() {
        let mut sources: Vec<String> = MULTI_BYTE.iter().map(|s| (*s).to_owned()).collect();
        for base in MULTI_BYTE.iter().take(4) {
            for (at, _) in base.char_indices() {
                for wide in ["é", "😀"] {
                    let mut text = (*base).to_owned();
                    text.insert_str(at, wide);
                    sources.push(text);
                }
            }
        }
        for source in &sources {
            let result = analyze(source);
            for diagnostic in &result.diagnostics {
                let start = opentide_core::position_to_offset(source, diagnostic.range.start);
                let end = opentide_core::position_to_offset(source, diagnostic.range.end);
                assert!(source.get(start..end).is_some(), "{source}");
            }
            let _ = assist::symbols(source);
            let _ = assist::folding(source);
        }
        // Every byte offset: an offset inside a character answers nothing.
        for source in MULTI_BYTE {
            for offset in 0..=source.len() + 1 {
                let _ = assist::hover(source, offset);
                let _ = assist::completions(source, offset);
                let _ = assist::signature_help(source, offset);
                let _ = assist::definition(source, offset);
                let _ = assist::references(source, offset, true);
            }
        }
    }
}
