//! The query languages: `analyze()` and the editor requests on a query text
//! (#182), one target for each language.

use arbitrary::Unstructured;
use opentide_analysis::{AnalyzeRequest, LanguageId, MemoryWorkspace};

use opentide_core::{ByteSpan, Range, scans_from_the_start};
use opentide_highlight::Profile;

use crate::Target;
use crate::input;
use crate::oracles::{self, Cover, budgets};

pub mod answer;
mod clean;
mod findings;
mod gate;
mod kuery;
mod metamorphic;
mod query_at;
mod requests;
pub mod server;
pub use requests::offsets;

/// Past this many bytes of text a language target keeps to what it asked before
/// the editor requests were added (the analysis, four offsets, the work
/// budgets): the corpora hold files of hundreds of kilobytes (Datadog's
/// published rules are 789 KB), and a replay holds each input to 30 s on a
/// slow runner. The extra requests, the whole-document ones, the language
/// server's session and the rewrites cost far more than the analysis: such a
/// text gets them on a sample of its lines (`SAMPLED_LINES`).
pub const EXTRA_MAX_INPUT: usize = 64 * 1024;

/// [`EXTRA_MAX_INPUT`] for a YARA rule. The extras ask about 130 requests of a
/// text and each one parses the whole of it, with `yara-x-parser`, at about
/// 0.3 us a byte on a release build (a hex string costs the most): a 12 KB rule
/// took 0.5 s there and ran past the engine's 2 s of CPU time once on a slow,
/// instrumented runner (#4058), though the parse is linear in the text. So a
/// YARA text gets the extras up to 6 KiB (about 0.25 s on a release build) and
/// the sampled lines above it.
pub const EXTRA_MAX_INPUT_YARA: usize = 6 * 1024;

/// The text length up to which `language`'s text gets the extras (twelve
/// offsets, the whole-document requests, the session, the rewrites and the
/// language's own checks) rather than sampled lines.
#[must_use]
pub fn extra_max_input(language: LanguageId) -> usize {
    match language {
        LanguageId::Yara => EXTRA_MAX_INPUT_YARA,
        _ => EXTRA_MAX_INPUT,
    }
}

/// The most text a language target reads. Its work is linear in the text, with
/// about ten analyses of the whole of it (the analysis, the drawn setting, and
/// the offsets' requests): Datadog's published rules, `published.jsonl`, 789
/// KB, take 0.2 s on a release build and ran past the engine's 2 s timeout once
/// on a slow, instrumented runner (#3087), though it is no slower a byte than a
/// small query. A longer text is cut to its first whole lines (to the last
/// character that fits when it has no line break): the corpus file that big is
/// a list of queries, each of which the sampled lines and the corpora's own
/// tests still hold.
pub const MAX_TEXT: usize = 256 * 1024;

/// `text`, or its first lines up to [`MAX_TEXT`] bytes when it is longer: up to
/// and including its last line break that fits, else its longest prefix of whole
/// characters that fits.
#[must_use]
pub fn capped(text: &str) -> &str {
    if text.len() <= MAX_TEXT {
        return text;
    }
    let fits = (0..=MAX_TEXT)
        .rev()
        .find(|&at| text.is_char_boundary(at))
        .unwrap_or(0);
    let head = text.get(..fits).unwrap_or_default();
    let end = head.rfind('\n').map_or(fits, |at| at + 1);
    text.get(..end).unwrap_or_default()
}

/// A language target's text: what [`input::text`] reads, within [`MAX_TEXT`].
fn text<'a>(u: &mut Unstructured<'a>) -> &'a str {
    capped(input::text(u))
}

/// How many lines of a text over [`extra_max_input`] get the extras
/// themselves: a corpus file that big is a list of queries (Datadog's published
/// rules, `published.jsonl`, 789 KB: the one file of the saved inputs that is),
/// and each line is one.
const SAMPLED_LINES: usize = 32;

/// The bytes at the front of a language target's input that pick its
/// [`Setting`]: the platform (its dialect), the profile and the ES|QL stack,
/// one byte each. A missing byte is 0, and 0 is each choice's default.
pub const SETTING_BYTES: usize = 3;

/// The bytes that pick the default setting: what a saved input of format 1
/// (text only) is given in front, so it runs as it always did.
pub const DEFAULT_SETTING: [u8; SETTING_BYTES] = [0; SETTING_BYTES];

/// What a generating target (`kql`, `spl`, `kuery`, `lucene`, `datadog`: format 3) reads first, the mode
/// byte (`0`, or none: the rest is text; any other: [`generated`], 3 in 4 of
/// the bytes) and then the setting. The default of both.
pub const DEFAULT_GENERATED: [u8; 1 + SETTING_BYTES] = [0; 1 + SETTING_BYTES];

/// The saved inputs of the corpora in `crates/testdata` are text, as they
/// were before the setting and the mode: `saved::inputs` puts the default of
/// both in front of them. A target of another area has no setting.
#[must_use]
pub fn corpus_prefix(target: &str) -> &'static [u8] {
    match TARGETS.iter().find(|t| t.name == target) {
        Some(t) => prefix_of(t.name, t.format),
        None => &[],
    }
}

/// The prefix of a language target of `format`: `query_at` reads no setting,
/// a generating target (format 3) reads the mode byte and the setting, one of
/// format 1 or 2 reads the setting alone.
fn prefix_of(name: &str, format: u32) -> &'static [u8] {
    match name {
        "query_at" => &[],
        _ if format >= 3 => &DEFAULT_GENERATED,
        _ => &DEFAULT_SETTING,
    }
}

/// Whether a generating target reads a drawn query from the rest of its input,
/// and not text: the first byte says, and 3 values in 4 say yes (`0`, and no
/// byte, are text, so a saved input of format 2 is the same bytes after a `0`).
pub fn generated(u: &mut Unstructured<'_>) -> bool {
    u.arbitrary::<u8>().is_ok_and(|byte| byte % 4 != 0)
}

/// What a language target draws before the query: the dialect or profile the
/// query is read in. Drawn from the front of the input ([`draw`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Setting {
    /// The platform, as a `configurations` key, or `""`: it names the dialect
    /// (Defender or Sentinel KQL, Carbon Black or Graylog Lucene, HarfangLab
    /// or Bitdefender YARA).
    pub platform: &'static str,
    /// Where the text sits: a file, a search, or a rule block's query (CQL
    /// correlation, Exabeam and Datadog rule, YARA-L sections).
    pub profile: Profile,
    /// The Elastic stack an ES|QL query runs on; `"nine"` is one that does not
    /// parse and checks every stack.
    pub stack: Option<&'static str>,
}

impl Setting {
    /// The setting the engines call theirs.
    pub fn engine(&self) -> opentide_highlight::Setting<'_> {
        opentide_highlight::Setting {
            platform: self.platform,
            profile: self.profile,
            stack: self.stack,
        }
    }
}

/// The platforms a language's queries run on, whose dialect or checks differ:
/// the first is none. Every language has at least that one.
#[must_use]
pub fn platforms(language: LanguageId) -> &'static [&'static str] {
    match language {
        LanguageId::Kql => &["", "sentinel", "microsoft_defender"],
        LanguageId::Lucene => &["", "elastic", "carbon_black_cloud", "graylog"],
        LanguageId::Yara => &["", "harfanglab", "bitdefender"],
        LanguageId::Spl => &["", "splunk"],
        LanguageId::Esql | LanguageId::Eql | LanguageId::Kuery => &["", "elastic"],
        LanguageId::Cql => &["", "crowdstrike"],
        LanguageId::Exabeam => &["", "exabeam"],
        LanguageId::Datadog => &["", "datadog"],
        LanguageId::S1ql => &["", "sentinel_one"],
        LanguageId::Yaral => &["", "google_secops"],
        LanguageId::Falco => &["", "sysdig"],
        LanguageId::Sigma => &["", "harfanglab"],
        _ => &[""],
    }
}

/// The stacks a target draws from; the first is none.
pub const STACKS: [Option<&str>; 6] = [
    None,
    Some("8.19"),
    Some("9.1"),
    Some("9.5"),
    Some("serverless"),
    Some("nine"),
];

const PROFILES: [Profile; 3] = [Profile::File, Profile::Search, Profile::Rule];

/// Reads the setting from the front of the input: [`SETTING_BYTES`] bytes,
/// each taken modulo the number of its choices.
pub fn draw(u: &mut Unstructured<'_>, language: LanguageId) -> Setting {
    let mut byte = || {
        u.bytes(1)
            .ok()
            .and_then(<[u8]>::first)
            .copied()
            .unwrap_or(0)
    };
    let all = platforms(language);
    let platform = all.get(byte() as usize % all.len().max(1)).copied();
    let profile = PROFILES.get(byte() as usize % PROFILES.len()).copied();
    let stack = STACKS.get(byte() as usize % STACKS.len()).copied();
    Setting {
        platform: platform.unwrap_or(""),
        profile: profile.unwrap_or_default(),
        stack: stack.flatten(),
    }
}

/// What a file's path is called in the in-memory workspace a target builds.
const QUERY_PATH: &str = "/w/fuzz.query";

/// The path of a Tide object file in that workspace.
const TIDE_PATH: &str = "/w/objects/rules/fuzz.yaml";

/// Everything an editor asks of a document, for the text alone: [`exercise_with`]
/// under the default setting. Tide YAML takes this one.
pub fn exercise(language: LanguageId, text: &str) {
    let default = Setting {
        platform: "",
        profile: Profile::File,
        stack: None,
    };
    exercise_with(language, text, &default);
}

/// Where `language`'s document sits in the in-memory workspace: a Tide object
/// under `objects/rules/`, any query as a file of its own.
pub(crate) fn workspace_path(language: LanguageId) -> &'static str {
    match language {
        LanguageId::TideYaml => TIDE_PATH,
        _ => QUERY_PATH,
    }
}

/// Everything an editor asks of a document: analysis, hover, completion and
/// signature help at offsets drawn from the text, semantic tokens, and each
/// language's own requests (the `requests` module); for Tide its index, outline, links,
/// lens and inlay hints. A panic or a run past the fuzzer's `-timeout` is
/// the failure, and so is a parse whose events took a repair
/// (`opentide_parse::repairs`): a grammar's bug, which `build` survives,
/// and so is a scalar map or an assembled injection that took one
/// (`opentide_analysis::tide::repairs`): a decoder's bug.
///
/// `setting` is what the query is read as: the engines take it for the
/// analysis, hover, completion and signature help, so the Defender or the Graylog
/// dialect, the rule profile and an ES|QL stack are all reached.
pub fn exercise_with(language: LanguageId, text: &str, setting: &Setting) {
    exercise_at(language, text, setting, Effort::Full);
}

/// How much of the editor a document is asked: all of it, or what a fuzzer can
/// afford on every input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effort {
    /// Twelve offsets and a language server session for every input.
    Full,
    /// Four offsets, and the twelve and the session for one input in sixteen
    /// ([`oracles::sampled`]): a generated query is one of many a second, and a
    /// session costs more than every other check together.
    Light,
}

/// Whether a text gets the twelve offsets and the session: every text at the
/// full effort, one in [`oracles::SAMPLE`] at the light one.
fn is_thorough(effort: Effort, text: &str) -> bool {
    effort == Effort::Full || oracles::sampled(text.as_bytes())
}

/// How many offsets the positional requests are asked at: twelve for a thorough
/// run on a text of at most [`extra_max_input`] bytes, four otherwise.
fn offsets_asked(language: LanguageId, len: usize, thorough: bool) -> usize {
    if len <= extra_max_input(language) && thorough {
        12
    } else {
        4
    }
}

/// What [`exercise_at`] asked of a text beyond the analysis, for the tests that
/// each extra is asked where it is meant to be and left out where it is not.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "a record of which independent extras ran, compared whole by the tests"
)]
pub struct Asked {
    /// How many offsets the positional requests were asked at.
    pub offsets: usize,
    /// Kibana KQL's own checks ran.
    pub kuery: bool,
    /// The lines of a text over [`extra_max_input`] the extras were asked of.
    pub lines: usize,
    /// The whole-document requests ran.
    pub whole: bool,
    /// The language server's session ran.
    pub session: bool,
    /// Tide's index, outline, links, lens and inlay hints ran.
    pub tide: bool,
    /// The metamorphic rewrites ran.
    pub rewrites: bool,
}

/// [`exercise_with`] at an [`Effort`].
pub fn exercise_at(language: LanguageId, text: &str, setting: &Setting, effort: Effort) -> Asked {
    let mut asked = Asked::default();
    let thorough = is_thorough(effort, text);
    let path = workspace_path(language);
    let host = MemoryWorkspace {
        files: vec![(path.to_string(), text.to_string())],
    };
    let repairs = opentide_parse::repairs();
    let mended = opentide_analysis::tide::repairs();
    let work = Work::read(language);
    let response = opentide_analysis::analyze(
        &host,
        AnalyzeRequest {
            uri: path.to_string(),
            language,
            text: text.to_string(),
        },
    );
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
    // S1QL's parser reads the profile: a hunt's tree is another one of the same text.
    if language == LanguageId::S1ql {
        oracles::lossless(text, &opentide_s1ql::debug_roundtrip_as(text, true).0);
    }
    // The work of the analysis in the default dialect, which the document API
    // reads.
    work.check(language, text.len());
    // The backtest's reading of the same text (#3642): no text panics it, in any language.
    let _ = opentide_analysis::backtest::classify(language, text);
    let _ = opentide_analysis::backtest::time_relative(language, text);
    // The same text read as the drawn setting says: the findings and tokens
    // are as right as the default's.
    let work = Work::read(language);
    read_as(language, text, setting);
    work.check(language, text.len());
    let count = offsets_asked(language, text.len(), thorough);
    asked.offsets = count;
    positional_windows(&host, language, text, setting, &response.tokens, count);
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
    if language == LanguageId::Kuery {
        kuery::exercise(text, &response.diagnostics, &response.tokens);
        asked.kuery = true;
    }
    findings::exercise(language, text, &response, setting);
    // The same text, the same findings: asked a second time on one input in
    // sixteen, from a host with no state of the first answer's.
    oracles::deterministic(text.as_bytes(), || answer(&host, path, language, text));
    let small = text.len() <= extra_max_input(language);
    if !small {
        asked.lines = sampled_lines(language, text, setting);
    }
    if small {
        let work = Work::read(language);
        requests::whole(language, text);
        work.check(language, text.len());
        asked.whole = true;
    }
    // The host's own dispatch, over a session: after the work is checked, as
    // the host converts the client's positions by a scan of the text.
    if small && thorough && language != LanguageId::TideYaml {
        let offsets = offsets(text, &response.tokens, 3);
        server::drive(language, text, &offsets);
        asked.session = true;
    }
    if language == LanguageId::TideYaml {
        let index: Vec<_> = opentide_analysis::tide::index_object(path, text)
            .into_iter()
            .collect();
        let _ = opentide_analysis::tide::outline(text);
        let _ = opentide_analysis::tide::document_links(text, &index);
        let _ = opentide_analysis::tide::reference_lens(text, &index);
        let _ = opentide_analysis::tide::inlay_hints(text, &index);
        asked.tide = true;
    }
    if small {
        metamorphic::exercise(language, text, setting, metamorphic::rewrites);
        asked.rewrites = true;
        gate::exercise(language, text);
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
    asked
}

/// The extras on lines drawn from a text over [`extra_max_input`], by a hash of
/// its bytes: the same text, the same lines. Returns how many it asked: a line
/// of more than [`extra_max_input`] bytes is left out, as the text is.
fn sampled_lines(language: LanguageId, text: &str, setting: &Setting) -> usize {
    let lines: Vec<&str> = text.lines().collect();
    let mut asked = 0;
    for at in drawn_lines(text, lines.len()) {
        if let Some(line) = lines
            .get(at)
            .filter(|l| l.len() <= extra_max_input(language))
        {
            exercise_with(language, line, setting);
            asked += 1;
        }
    }
    asked
}

/// The indices of the lines (of `count`) that [`sampled_lines`] takes, drawn by a
/// xorshift64 seeded from a hash of `text`: a function of the text alone, so a
/// saved input keeps exercising the same lines.
fn drawn_lines(text: &str, count: usize) -> Vec<usize> {
    let mut state = oracles::fingerprint(text.as_bytes()) | 1;
    (0..SAMPLED_LINES.min(count))
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            usize::try_from(state % count as u64).unwrap_or(0)
        })
        .collect()
}

/// `count` offsets drawn from the text, in windows of two: each window asks the
/// document API (the default dialect) and then the engine (the drawn setting),
/// and holds each to the work budget of one analysis and twelve requests.
fn positional_windows(
    host: &MemoryWorkspace,
    language: LanguageId,
    text: &str,
    setting: &Setting,
    tokens: &[opentide_analysis::HighlightToken],
    count: usize,
) {
    for window in offsets(text, tokens, count).chunks(2) {
        let work = Work::read(language);
        for &offset in window {
            requests::positional_document(host, language, text, offset);
        }
        work.check(language, text.len());
        let work = Work::read(language);
        for &offset in window {
            requests::positional_engine(language, text, offset, setting);
        }
        work.check(language, text.len());
    }
}

/// The text read as the drawn setting says: the findings and tokens are as
/// right as the default's.
fn read_as(language: LanguageId, text: &str, setting: &Setting) {
    if let Some(engine) = opentide_analysis::engines::engine(language) {
        let found = engine.analyze_for(text, &setting.engine());
        let ranges: Vec<Range> = found
            .diagnostics
            .iter()
            .map(|d| d.range)
            .chain(found.tokens.iter().map(|t| t.range))
            .collect();
        oracles::ranges_valid(text, &ranges);
        let spans: Vec<ByteSpan> = found.tokens.iter().map(|t| t.span).collect();
        oracles::spans_valid(text, &spans);
        oracles::tokens_tile(text, &spans, Cover::Sparse);
    }
}

/// The work counter `budgets` holds `language` to, read now: EQL's analysis steps, SPL's
/// nested scans (debug builds), `None` for a language with no such budget.
fn counted(language: LanguageId) -> Option<u64> {
    let work = Work::read(language);
    match language {
        LanguageId::Eql => Some(work.steps as u64),
        #[cfg(debug_assertions)]
        LanguageId::Spl => Some(work.nested as u64),
        _ => None,
    }
}

/// The most work of the phases [`exercise_with`] holds to the budget that matter, for the
/// counter `budgets` has for `language` (`None` for a language with none): the analysis, the
/// positional requests at the two offsets inside the text that the target always asks
/// (`len / 3` and `len / 2`) through the document API, and the whole-document requests.
/// What `tests/budgets.rs` sweeps to measure and hold the budgets.
///
/// Measured against the target's twelve offsets and both the document API and the engine
/// (4 KiB texts of the shapes that cost most): the engine's requests take exactly the
/// document API's work, the offsets drawn from the tokens take within 15% of these two, and the
/// first two offsets (`0` and the end) take less. A request re-parses the text, so the full set
/// costs 70 analyses and this one 10.
#[must_use]
pub fn measured_work(language: LanguageId, text: &str) -> Option<u64> {
    counted(language)?;
    let host = MemoryWorkspace {
        files: vec![(QUERY_PATH.to_string(), text.to_string())],
    };
    let mut worst = 0u64;
    let mut phase = |f: &mut dyn FnMut()| {
        let before = counted(language).unwrap_or(0);
        f();
        worst = worst.max(counted(language).unwrap_or(0).saturating_sub(before));
    };
    let mut response = None;
    phase(&mut || {
        response = Some(opentide_analysis::analyze(
            &host,
            AnalyzeRequest {
                uri: QUERY_PATH.to_string(),
                language,
                text: text.to_string(),
            },
        ));
    });
    let tokens = response.map(|r| r.tokens).unwrap_or_default();
    let offsets = requests::offsets(text, &tokens, 4);
    phase(&mut || {
        for &offset in offsets.iter().skip(2) {
            requests::positional_document(&host, language, text, offset);
        }
    });
    if text.len() <= extra_max_input(language) {
        phase(&mut || requests::whole(language, text));
    }
    Some(worst)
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
        LanguageId::S1ql => opentide_s1ql::debug_roundtrip(text).0,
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
        LanguageId::Sigma => opentide_sigma::debug_roundtrip(text).0,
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
/// - Sigma: `debug_lex`, the lexemes of the YAML subset.
/// - Kibana KQL, Lucene (one lexer for every dialect: the dialect is the
///   parser's), Falco, Exabeam, Datadog, S1QL: `debug_lex`, the lexemes the parser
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
        LanguageId::S1ql => ranges(opentide_s1ql::debug_lex(text)),
        LanguageId::Sigma => ranges(opentide_sigma::debug_lex(text)),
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
pub(crate) struct Work {
    scans: usize,
    parses: u64,
    steps: usize,
    nested: usize,
}

impl Work {
    pub(crate) fn read(language: LanguageId) -> Self {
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
    pub(crate) fn check(&self, language: LanguageId, n: usize) {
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

/// A language target's input, read as the target reads it: the query text and
/// the dialect and profile it is read in ([`Setting`]'s platform and profile).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rendered {
    /// The platform whose dialect the query is read in, or `""`.
    pub platform: &'static str,
    /// Where the text sits: a file, a search or a rule block's query.
    pub profile: Profile,
    /// The query.
    pub text: String,
}

/// A language target's input, read as the target reads it, with all it is read
/// under: what [`answer`](answer::of) asks the engine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reading {
    /// The target's language.
    pub language: LanguageId,
    /// The setting its first bytes draw.
    pub setting: Setting,
    /// The query: the text, or what the generator drew.
    pub text: String,
}

/// The query a saved input of the language target `target` is, read as the
/// target reads it ([`Rendered`]); `None` for a target that is no language (and
/// for `query_at`, whose input is a text and positions). A differential against
/// another parser (the weekly feed of `engine-fuzz-weekly.yml`) needs the text,
/// not the bytes.
#[must_use]
pub fn rendered(target: &str, bytes: &[u8]) -> Option<Rendered> {
    reading(target, bytes).map(|reading| Rendered {
        platform: reading.setting.platform,
        profile: reading.setting.profile,
        text: reading.text,
    })
}

/// The targets of the languages. The ones of `raw` read the setting, then the
/// input's text up to its first invalid byte (format 2: format 1 was the text
/// alone). The ones of `generated` read a mode byte first and then the setting
/// ([`generated`]): the text, or a query the language's generator draws from the
/// rest (format 3).
macro_rules! language {
    (
        raw { $($function:ident: $name:literal => $language:ident,)* }
        generated { $($gfunction:ident: $gname:literal => $glanguage:ident via $generator:expr,)* }
    ) => {
        $(
            fn $function(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
                let setting = draw(u, LanguageId::$language);
                exercise_with(LanguageId::$language, text(u), &setting);
                Ok(())
            }
        )*
        $(
            fn $gfunction(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
                let drawn = generated(u);
                let setting = draw(u, LanguageId::$glanguage);
                if drawn {
                    // What the generator reads, for `clean::exercise` to draw again.
                    let bytes = u.peek_bytes(u.len()).unwrap_or_default();
                    let query = ($generator)(u, &setting);
                    exercise_at(LanguageId::$glanguage, &query, &setting, Effort::Light);
                    clean::exercise(LanguageId::$glanguage, &setting, bytes, &query);
                } else {
                    exercise_with(LanguageId::$glanguage, text(u), &setting);
                }
                Ok(())
            }
        )*

        /// A saved input of the language target `target`, read as the target
        /// reads it ([`Reading`]); `None` for a target that is no language (and
        /// for `query_at`, whose input is a text and positions).
        #[must_use]
        pub fn reading(target: &str, bytes: &[u8]) -> Option<Reading> {
            let mut u = Unstructured::new(bytes);
            let u = &mut u;
            match target {
                $($name => {
                    let setting = draw(u, LanguageId::$language);
                    Some(Reading {
                        language: LanguageId::$language,
                        setting,
                        text: text(u).to_owned(),
                    })
                })*
                $($gname => {
                    let drawn = generated(u);
                    let setting = draw(u, LanguageId::$glanguage);
                    let query = if drawn {
                        ($generator)(u, &setting)
                    } else {
                        text(u).to_owned()
                    };
                    Some(Reading {
                        language: LanguageId::$glanguage,
                        setting,
                        text: query,
                    })
                })*
                _ => None,
            }
        }

        /// The language targets, in the order the first fuzz binaries had, and
        /// `query_at`.
        pub const TARGETS: &[Target] = &[
            $(Target { name: $gname, format: 3, run: $gfunction },)*
            $(Target { name: $name, format: 2, run: $function },)*
            Target { name: "query_at", format: 1, run: query_at::run },
        ];
    };
}

language! {
    raw {
        s1ql: "s1ql" => S1ql,
        sigma: "sigma" => Sigma,
    }
    generated {
        kql: "kql" => Kql via |u: &mut Unstructured<'_>, _: &Setting| crate::generate::query::kql::query(u),
        spl: "spl" => Spl via |u: &mut Unstructured<'_>, _: &Setting| crate::generate::query::spl::query(u),
        esql: "esql" => Esql via |u: &mut Unstructured<'_>, s: &Setting| crate::generate::query::esql::query(u, s.stack),
        eql: "eql" => Eql via |u: &mut Unstructured<'_>, _: &Setting| crate::generate::query::eql::query(u),
        kuery: "kuery" => Kuery via |u: &mut Unstructured<'_>, _: &Setting| crate::generate::query::kuery::query(u),
        lucene: "lucene" => Lucene via |u: &mut Unstructured<'_>, s: &Setting| crate::generate::query::lucene::query(u, s.platform),
        datadog: "datadog" => Datadog via |u: &mut Unstructured<'_>, _: &Setting| crate::generate::query::datadog::query(u),
        falco: "falco" => Falco via |u: &mut Unstructured<'_>, _: &Setting| crate::generate::query::falco::query(u),
        cql: "cql" => Cql via |u: &mut Unstructured<'_>, _: &Setting| crate::generate::query::cql::query(u),
        exabeam: "exabeam" => Exabeam via |u: &mut Unstructured<'_>, _: &Setting| crate::generate::query::exabeam::query(u),
        yara: "yara" => Yara via |u: &mut Unstructured<'_>, s: &Setting| crate::generate::query::yara::rule_for(u, s.platform),
        yaral: "yaral" => Yaral via |u: &mut Unstructured<'_>, _: &Setting| crate::generate::query::yaral::query(u),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The platforms of a language are the ones its dialect or checks differ on.
    #[test]
    fn a_language_is_asked_on_its_platforms() {
        assert_eq!(platforms(LanguageId::Datadog), ["", "datadog"]);
        assert_eq!(platforms(LanguageId::S1ql), ["", "sentinel_one"]);
        assert_eq!(
            platforms(LanguageId::Yara),
            ["", "harfanglab", "bitdefender"]
        );
        assert_eq!(platforms(LanguageId::Spl), ["", "splunk"]);
        for language in [LanguageId::Esql, LanguageId::Eql, LanguageId::Kuery] {
            assert_eq!(platforms(language), ["", "elastic"], "{language:?}");
        }
        assert_eq!(
            platforms(LanguageId::Lucene),
            ["", "elastic", "carbon_black_cloud", "graylog"]
        );
        assert_eq!(
            platforms(LanguageId::Kql),
            ["", "sentinel", "microsoft_defender"]
        );
        assert_eq!(platforms(LanguageId::Exabeam), ["", "exabeam"]);
        assert_eq!(platforms(LanguageId::Yaral), ["", "google_secops"]);
        assert_eq!(platforms(LanguageId::Falco), ["", "sysdig"]);
        assert_eq!(platforms(LanguageId::Sigma), ["", "harfanglab"]);
        assert_eq!(platforms(LanguageId::Cql), ["", "crowdstrike"]);
        assert_eq!(platforms(LanguageId::TideYaml), [""]);
        for language in LanguageId::QUERY_LANGUAGES {
            assert_eq!(platforms(*language).first(), Some(&""), "{language:?}");
        }
    }

    /// A saved input of a text target renders as the text the target runs, with
    /// the setting its first bytes draw; a generating target's mode byte makes
    /// the query the generator draws, the same for the same bytes.
    #[test]
    fn rendered_is_what_the_target_reads() {
        let plain = rendered("lucene", b"\x00\x01\x00\x00title:foo AND bar").expect("lucene");
        assert_eq!(plain.text, "title:foo AND bar");
        assert_eq!(plain.platform, "elastic");
        assert_eq!(plain.profile, Profile::File);

        let text = rendered("kql", b"\x00\x00\x00\x00T | take 1").expect("kql");
        assert_eq!(text.text, "T | take 1");
        assert_eq!(text.platform, "");

        let bytes: Vec<u8> = [1, 2, 1, 0].iter().chain(&[7u8; 64]).copied().collect();
        let drawn = rendered("kql", &bytes).expect("kql");
        assert_eq!(drawn.platform, "microsoft_defender");
        assert_eq!(drawn.profile, Profile::Search);
        assert!(!drawn.text.is_empty(), "a drawn query has text");
        assert_eq!(rendered("kql", &bytes), Some(drawn.clone()));
        assert_ne!(drawn.text, String::from_utf8_lossy(&bytes[4..]));
    }

    /// #3087: a text within [`MAX_TEXT`] is whole, and a longer one is cut to the
    /// first lines that fit, or to the characters that fit when no line break does.
    #[test]
    fn a_text_over_the_most_is_cut_to_its_first_whole_lines() {
        let line = format!("{}\n", "x".repeat(99));
        let lines = line.repeat(MAX_TEXT / 50);
        let cases: Vec<(&str, String, usize)> = vec![
            // At the most: whole, with or without a line break at its end.
            ("at the most", "a".repeat(MAX_TEXT), MAX_TEXT),
            (
                "at the most, ending a line",
                format!("{}\n", "a".repeat(MAX_TEXT - 1)),
                MAX_TEXT,
            ),
            ("empty", String::new(), 0),
            // Over, with no line break: the characters that fit.
            ("no line break", "a".repeat(MAX_TEXT + 10), MAX_TEXT),
            // A two-byte character that does not fit is left out whole.
            (
                "a character cut",
                format!("{}é{}", "a".repeat(MAX_TEXT - 1), "b"),
                MAX_TEXT - 1,
            ),
            (
                "a character that fits",
                format!("{}é{}", "a".repeat(MAX_TEXT - 2), "b"),
                MAX_TEXT,
            ),
            // Up to and including the last line break that fits.
            ("whole lines", lines, MAX_TEXT / 100 * 100),
            (
                "the last break fits",
                format!("{}\n{}", "a".repeat(MAX_TEXT - 1), "b".repeat(10)),
                MAX_TEXT,
            ),
            (
                "the break is one past",
                format!("{}\nb", "a".repeat(MAX_TEXT)),
                MAX_TEXT,
            ),
            (
                "only a first empty line",
                format!("\n{}", "a".repeat(MAX_TEXT + 5)),
                1,
            ),
        ];
        for (name, text, len) in cases {
            let cut = capped(&text);
            assert_eq!(cut.len(), len, "{name}");
            assert!(text.starts_with(cut), "{name}: a prefix");
        }
    }

    /// #3087: Datadog's published rules, the corpus file that was past the engine's
    /// timeout, are read as their first whole lines, and a language target renders
    /// (and so runs) exactly those.
    #[test]
    fn the_published_datadog_rules_are_read_as_their_first_whole_lines() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../testdata/conformance/external/datadog/published.jsonl");
        let file = std::fs::read_to_string(path).expect("published.jsonl");
        assert!(
            file.len() > 3 * MAX_TEXT / 2,
            "the file is the large one: {}",
            file.len()
        );
        let cut = capped(&file);
        assert!(
            cut.len() <= MAX_TEXT && cut.len() > MAX_TEXT - 4096,
            "{}",
            cut.len()
        );
        assert!(cut.ends_with("}\n") && file.starts_with(cut));
        assert!(cut.lines().all(|l| l.starts_with('{') && l.ends_with('}')));
        let bytes: Vec<u8> = [0u8; 4].iter().copied().chain(file.bytes()).collect();
        let big = rendered("datadog", &bytes).expect("datadog");
        assert_eq!(big.text, cut);
        // The raw text branch of a target that does not generate reads the same cap.
        assert_eq!(
            rendered("datadog", b"\0\0\0\0T:x").expect("datadog").text,
            "T:x"
        );
    }

    /// A target that reads no query has nothing to render.
    #[test]
    fn rendered_is_none_for_a_target_that_is_no_language() {
        assert_eq!(rendered("tide", b"name: x"), None);
        assert_eq!(rendered("query_at", b"a b"), None);
        assert_eq!(rendered("no-such-target", b""), None);
    }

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
    use std::panic::{AssertUnwindSafe, catch_unwind};

    /// Every language whose crate gives a tree and lexemes, each with a query
    /// that has trivia (a comment, white space) and one that has an error
    /// (an unterminated string, multi-byte text).
    const SAMPLES: &[(LanguageId, &str)] = &[
        (LanguageId::Kql, "T | where a == 1 // c\n| take 5"),
        (LanguageId::Spl, "index=main ```c``` | stats count by host"),
        (LanguageId::Esql, "FROM logs-* | WHERE a > 1 | LIMIT 5"),
        (LanguageId::Eql, "process where process.name == \"a\""),
        (LanguageId::Kuery, "a: b and not c"),
        (LanguageId::Lucene, "title:foo AND (bar OR \"b z\")"),
        (
            LanguageId::Falco,
            "evt.type = open and fd.name contains /etc",
        ),
        (
            LanguageId::Cql,
            "#event_simpleName=ProcessRollup2 | count()",
        ),
        (LanguageId::Yara, "rule a { condition: true } // x"),
        (LanguageId::Exabeam, "SELECT user WHERE vendor:\"a\""),
        (
            LanguageId::Yaral,
            "rule r { events: $e.a = \"x\" condition: $e }",
        ),
        (LanguageId::Datadog, "source:okta @usr.name:a*"),
        (
            LanguageId::S1ql,
            "event.type = 'Process Creation' // c\nand src.process.name contains:anycase 'a'",
        ),
        (
            LanguageId::Sigma,
            "title: t # c\nlogsource:\n  product: windows\ndetection:\n  s:\n    Image|endswith: a.exe\n  condition: s\n",
        ),
    ];

    /// The text every language is also asked: an error and wide characters.
    const BROKEN: &str = "é 😀 \"x ( [ \u{a0}\r\n";

    fn analyzed(language: LanguageId, text: &str) {
        let host = MemoryWorkspace { files: Vec::new() };
        let _ = opentide_analysis::analyze(
            &host,
            AnalyzeRequest {
                uri: QUERY_PATH.to_string(),
                language,
                text: text.to_string(),
            },
        );
    }

    /// The target's second answer to a text is its first: `answer` is what the
    /// analysis says, not an empty value two runs always agree on.
    #[test]
    fn answer_is_what_the_analysis_says() {
        let host = MemoryWorkspace { files: Vec::new() };
        let (diagnostics, tokens) = answer(&host, QUERY_PATH, LanguageId::Kql, "T | take 1 |");
        assert!(!tokens.is_empty(), "a query has tokens");
        assert!(
            tokens.iter().any(|(_, capture)| !capture.is_empty()),
            "a token has a capture: {tokens:?}"
        );
        assert!(
            diagnostics
                .iter()
                .any(|(code, _, _)| code == "kql_parse_error"),
            "a pipe with nothing after it is a syntax error: {diagnostics:?}"
        );
        // The same text, the same answer; another text, another.
        assert_eq!(
            answer(&host, QUERY_PATH, LanguageId::Kql, "T | take 1 |"),
            (diagnostics, tokens)
        );
        assert_ne!(
            answer(&host, QUERY_PATH, LanguageId::Kql, "T | take 1"),
            answer(&host, QUERY_PATH, LanguageId::Kql, "T | take 1 |")
        );
    }

    /// The tree of each language is its text: `Some`, the very bytes, for the
    /// fourteen languages that give one (a deleted arm is a `None`), and none for
    /// Tide YAML.
    #[test]
    fn every_query_language_gives_a_tree_that_is_its_text() {
        for (language, text) in SAMPLES {
            for text in [*text, BROKEN, ""] {
                assert_eq!(
                    tree_text(*language, text).as_deref(),
                    Some(text),
                    "{language:?} {text:?}"
                );
            }
        }
        assert_eq!(tree_text(LanguageId::TideYaml, "name: x"), None);
    }

    /// The lexemes of each language tile its whole text: `Some` for the twelve
    /// languages that have a lexer, in order, no gap, none for Tide YAML.
    #[test]
    fn every_query_language_gives_lexemes_that_tile_its_text() {
        for (language, text) in SAMPLES {
            for text in [*text, BROKEN] {
                let spans = lexeme_spans(*language, text)
                    .unwrap_or_else(|| panic!("{language:?} has no lexemes"));
                assert!(!spans.is_empty(), "{language:?} {text:?}: no lexeme");
                oracles::tokens_tile(text, &spans, Cover::Whole);
                assert_eq!(spans.first().map(|s| s.start), Some(0), "{language:?}");
                assert_eq!(
                    spans.last().map(|s| s.end),
                    Some(text.len()),
                    "{language:?}"
                );
            }
        }
        assert_eq!(lexeme_spans(LanguageId::TideYaml, "name: x"), None);
    }

    /// `Work::read` reads each language's counter: it grows when the language
    /// is analyzed, and the languages that have none read zero.
    #[test]
    fn work_reads_the_counter_of_its_language() {
        let before = Work::read(LanguageId::Kql);
        analyzed(LanguageId::Kql, "T | take 1");
        assert!(Work::read(LanguageId::Kql).parses > before.parses);

        let before = Work::read(LanguageId::Esql);
        analyzed(LanguageId::Esql, "FROM a | LIMIT 1");
        assert!(Work::read(LanguageId::Esql).parses > before.parses);

        let before = Work::read(LanguageId::Eql);
        analyzed(LanguageId::Eql, "process where a == 1 and b == 2");
        assert!(Work::read(LanguageId::Eql).steps > before.steps);

        analyzed(LanguageId::Cql, "a=1 | count()");
        let after = Work::read(LanguageId::Cql);
        assert_eq!(
            (after.parses, after.steps, after.nested),
            (0, 0, 0),
            "CQL has no counter of its own"
        );
    }

    /// SPL's counter is the nested scans of an unclosed subsearch (debug builds).
    #[cfg(debug_assertions)]
    #[test]
    fn work_reads_the_nested_scans_of_spl() {
        let before = Work::read(LanguageId::Spl);
        analyzed(LanguageId::Spl, "[[[[ search a");
        assert!(Work::read(LanguageId::Spl).nested > before.nested);
        // Another language does not read it.
        assert_eq!(Work::read(LanguageId::Kql).nested, 0);
    }

    /// Whether `Work::check(language, n)` refuses the work done since `work`.
    fn refuses(work: &Work, language: LanguageId, n: usize) -> bool {
        catch_unwind(AssertUnwindSafe(|| work.check(language, n))).is_err()
    }

    /// The budget of each language holds: more parses (KQL, ES|QL), more steps
    /// (EQL) or more nested scans (SPL) than it allows is refused, and the work of
    /// one analysis is not.
    #[test]
    fn work_over_the_budget_of_a_language_is_refused() {
        let work = Work::read(LanguageId::Kql);
        analyzed(LanguageId::Kql, "T | take 1");
        assert!(!refuses(&work, LanguageId::Kql, 10), "one analysis");
        // A text parsed again is read from a cache: each analysis is of another.
        for n in 0..8 {
            analyzed(LanguageId::Kql, &format!("T | take {n}"));
        }
        assert!(refuses(&work, LanguageId::Kql, 10), "nine analyses of KQL");

        let work = Work::read(LanguageId::Esql);
        analyzed(LanguageId::Esql, "FROM a | LIMIT 1");
        assert!(!refuses(&work, LanguageId::Esql, 10), "one analysis");
        for n in 0..8 {
            analyzed(LanguageId::Esql, &format!("FROM a | LIMIT {n}"));
        }
        assert!(
            refuses(&work, LanguageId::Esql, 10),
            "nine analyses of ES|QL"
        );

        // The steps of a long text, held to the allowance of an empty one.
        let long = format!("process where {}b == 2", "a == 1 and ".repeat(300));
        let work = Work::read(LanguageId::Eql);
        analyzed(LanguageId::Eql, &long);
        assert!(
            !refuses(&work, LanguageId::Eql, long.len()),
            "its own length"
        );
        assert!(refuses(&work, LanguageId::Eql, 0), "EQL steps over 1,000");
    }

    /// SPL's nested scans are held to the budget in a debug build, where they
    /// are counted.
    #[cfg(debug_assertions)]
    #[test]
    fn spl_nested_scans_over_the_budget_are_refused() {
        let text = "[".repeat(64);
        let work = Work::read(LanguageId::Spl);
        analyzed(LanguageId::Spl, &text);
        assert!(
            !refuses(&work, LanguageId::Spl, text.len()),
            "its own length"
        );
        assert!(
            refuses(&work, LanguageId::Spl, 0),
            "SPL nested scans over 16"
        );
    }

    /// The prefix a saved input of each target is given: the generating
    /// targets' mode byte and setting, `query_at`'s nothing, the setting alone
    /// for a target of format 1 or 2, and nothing for a target of another area.
    #[test]
    fn a_saved_input_is_given_the_prefix_of_its_target() {
        for generating in ["kql", "spl", "esql", "eql", "kuery", "lucene", "datadog"] {
            assert_eq!(
                corpus_prefix(generating),
                &DEFAULT_GENERATED[..],
                "{generating}"
            );
        }
        assert_eq!(prefix_of("kql", 3), &DEFAULT_GENERATED[..]);
        assert_eq!(prefix_of("kql", 2), &DEFAULT_SETTING[..]);
        assert_eq!(prefix_of("kql", 1), &DEFAULT_SETTING[..]);
        assert_eq!(prefix_of("query_at", 1), &[] as &[u8]);
        assert_eq!(prefix_of("query_at", 3), &[] as &[u8]);
        assert_eq!(corpus_prefix("query_at"), &[] as &[u8]);
        assert_eq!(corpus_prefix("tide"), &[] as &[u8]);
        assert_eq!(corpus_prefix("no-such-target"), &[] as &[u8]);
        assert_eq!(DEFAULT_GENERATED.len(), 1 + SETTING_BYTES);
    }

    /// A Tide object sits under `objects/rules/`, a query is a file of its own.
    #[test]
    fn a_tide_object_is_asked_of_its_own_path() {
        assert_eq!(workspace_path(LanguageId::TideYaml), TIDE_PATH);
        for (language, _) in SAMPLES {
            assert_eq!(workspace_path(*language), QUERY_PATH, "{language:?}");
        }
    }

    /// The parses of KQL on this thread.
    fn kql_parses() -> u64 {
        opentide_kql::inspect::parse_count()
    }

    /// `exercise` asks the editor requests of the text: the parse counter grows.
    #[test]
    fn exercise_asks_the_editor_of_the_text() {
        let before = kql_parses();
        exercise(LanguageId::Kql, "T | take 1");
        assert!(kql_parses() > before);
        let before = kql_parses();
        exercise_with(
            LanguageId::Kql,
            "T | take 2",
            &Setting {
                platform: "",
                profile: Profile::File,
                stack: None,
            },
        );
        assert!(kql_parses() > before);
    }

    /// A text that [`oracles::sampled`] leaves, and one it picks.
    fn texts(picked: bool) -> String {
        (0..4096)
            .map(|n| format!("T | take {n}"))
            .find(|text| oracles::sampled(text.as_bytes()) == picked)
            .expect("a text")
    }

    /// The full effort is thorough for every text, the light one for the texts
    /// the sample picks.
    #[test]
    fn the_full_effort_is_thorough_for_every_text_and_light_for_the_sample() {
        let (left, picked) = (texts(false), texts(true));
        assert!(is_thorough(Effort::Full, &left));
        assert!(is_thorough(Effort::Full, &picked));
        assert!(!is_thorough(Effort::Light, &left));
        assert!(is_thorough(Effort::Light, &picked));
    }

    /// Twelve offsets for a thorough run on a text up to the limit, four for
    /// the rest.
    #[test]
    fn a_thorough_run_of_a_small_text_asks_twelve_offsets() {
        let kql = LanguageId::Kql;
        assert_eq!(offsets_asked(kql, 10, true), 12);
        assert_eq!(offsets_asked(kql, 10, false), 4);
        assert_eq!(offsets_asked(kql, EXTRA_MAX_INPUT, true), 12);
        assert_eq!(offsets_asked(kql, EXTRA_MAX_INPUT + 1, true), 4);
        assert_eq!(offsets_asked(kql, EXTRA_MAX_INPUT + 1, false), 4);
    }

    /// A text over [`EXTRA_MAX_INPUT`] gets the extras on sampled lines only:
    /// the same lines for the same text, drawn from the whole text.
    #[test]
    fn the_sampled_lines_of_a_text_are_a_function_of_the_text() {
        let text = "T | take 1\n".repeat(200);
        let lines = drawn_lines(&text, 200);
        assert_eq!(lines.len(), SAMPLED_LINES);
        assert_eq!(lines, drawn_lines(&text, 200));
        assert!(lines.iter().all(|&at| at < 200));
        // Pinned: a saved input keeps exercising these lines.
        assert_eq!(
            lines,
            &[
                40, 186, 191, 42, 148, 12, 49, 177, 137, 111, 17, 129, 188, 139, 26, 174, 155, 102,
                57, 197, 75, 195, 31, 7, 146, 138, 132, 11, 23, 132, 127, 131
            ][..],
            "the xorshift or the seed changed: saved inputs run other lines"
        );
        assert_ne!(lines, drawn_lines("another text\n", 200));
        assert!(drawn_lines(&text, 0).is_empty());
        assert_eq!(drawn_lines(&text, 3).len(), 3);
        assert!(drawn_lines(&text, 3).iter().all(|&at| at < 3));
    }
    fn default_setting() -> Setting {
        Setting {
            platform: "",
            profile: Profile::File,
            stack: None,
        }
    }

    /// The extras a small text is asked, by what it is: a session and the whole
    /// document for a query, Kibana's checks for Kibana KQL, Tide's requests for a
    /// Tide object and no session for it.
    #[test]
    fn a_small_text_is_asked_the_extras_of_its_language() {
        let kql = exercise_at(
            LanguageId::Kql,
            "T | take 1",
            &default_setting(),
            Effort::Full,
        );
        assert_eq!(
            kql,
            Asked {
                offsets: 12,
                whole: true,
                session: true,
                rewrites: true,
                ..Asked::default()
            }
        );
        let kuery = exercise_at(LanguageId::Kuery, "a: b", &default_setting(), Effort::Full);
        assert_eq!(
            kuery,
            Asked {
                offsets: 12,
                kuery: true,
                whole: true,
                session: true,
                rewrites: true,
                ..Asked::default()
            }
        );
        let tide = exercise_at(
            LanguageId::TideYaml,
            "name: x\n",
            &default_setting(),
            Effort::Full,
        );
        assert_eq!(
            tide,
            Asked {
                offsets: 12,
                whole: true,
                tide: true,
                rewrites: true,
                ..Asked::default()
            }
        );
    }

    /// A light run of a text the sample leaves asks four offsets and no session,
    /// and the rest; one the sample picks asks all.
    #[test]
    fn a_light_run_asks_the_session_of_the_sample_only() {
        let setting = default_setting();
        let light = exercise_at(LanguageId::Kql, &texts(false), &setting, Effort::Light);
        assert_eq!(
            light,
            Asked {
                offsets: 4,
                whole: true,
                rewrites: true,
                ..Asked::default()
            }
        );
        let picked = exercise_at(LanguageId::Kql, &texts(true), &setting, Effort::Light);
        assert_eq!((picked.offsets, picked.session), (12, true));
    }

    /// A text over the limit is asked four offsets and sampled lines, no
    /// whole-document request, no session and no rewrite.
    #[test]
    fn a_text_over_the_limit_is_asked_sampled_lines_only() {
        let text = "a: b\n".repeat(EXTRA_MAX_INPUT / 5 + 1);
        assert!(text.len() > EXTRA_MAX_INPUT);
        let asked = exercise_at(LanguageId::Kuery, &text, &default_setting(), Effort::Full);
        assert_eq!(
            asked,
            Asked {
                offsets: 4,
                kuery: true,
                lines: SAMPLED_LINES,
                ..Asked::default()
            }
        );
    }

    /// A line over the limit is left out of the sample, a short one is asked.
    #[test]
    fn a_line_over_the_limit_is_not_sampled() {
        let setting = default_setting();
        let short = "a: b\n".repeat(5);
        assert_eq!(sampled_lines(LanguageId::Kuery, &short, &setting), 5);
        let long = "a".repeat(EXTRA_MAX_INPUT + 1);
        assert_eq!(sampled_lines(LanguageId::Kuery, &long, &setting), 0);
        let at_limit = "a".repeat(EXTRA_MAX_INPUT);
        assert_eq!(sampled_lines(LanguageId::Kuery, &at_limit, &setting), 1);
    }

    /// #4058: a YARA rule of 12 KB, mostly hex strings, took 130 parses of
    /// itself (twelve offsets, the whole-document requests, the session, the
    /// rewrites, the name checks) and 0.5 s of a release build, past the engine's
    /// 2 s once on an instrumented runner. A YARA text over its own, lower limit
    /// is asked four offsets and sampled lines only, as the rule that ran past
    /// the timeout is.
    #[test]
    fn a_yara_rule_over_its_limit_is_asked_sampled_lines_only() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("regressions/yara/yara-rule-over-6-kib-takes-the-extras");
        let bytes = std::fs::read(path).expect("the saved input");
        let reading = reading("yara", &bytes).expect("yara");
        assert_eq!(reading.language, LanguageId::Yara);
        assert!(
            reading.text.len() > extra_max_input(LanguageId::Yara)
                && reading.text.len() <= EXTRA_MAX_INPUT,
            "the rule is between the two limits: {}",
            reading.text.len()
        );
        let asked = exercise_at(
            LanguageId::Yara,
            &reading.text,
            &reading.setting,
            Effort::Full,
        );
        assert_eq!(
            asked,
            Asked {
                offsets: 4,
                lines: SAMPLED_LINES,
                ..Asked::default()
            }
        );
    }

    /// A YARA text up to its limit still gets every extra, and the limit is the
    /// text's length in bytes.
    #[test]
    fn a_yara_rule_up_to_its_limit_gets_the_extras() {
        let rule = "rule r { strings: $a = { 17 8D ?? ?? 13 } condition: $a }\n";
        let limit = extra_max_input(LanguageId::Yara);
        let fits = rule.repeat(limit / rule.len());
        assert!(fits.len() <= limit && fits.len() + rule.len() > limit);
        let asked = exercise_at(LanguageId::Yara, &fits, &default_setting(), Effort::Full);
        assert_eq!(
            (
                asked.offsets,
                asked.whole,
                asked.session,
                asked.rewrites,
                asked.lines
            ),
            (12, true, true, true, 0)
        );
        let over = format!("{fits}{rule}");
        assert!(over.len() > limit);
        let asked = exercise_at(LanguageId::Yara, &over, &default_setting(), Effort::Full);
        assert_eq!(
            asked,
            Asked {
                offsets: 4,
                lines: SAMPLED_LINES,
                ..Asked::default()
            }
        );
        // The other languages keep the limit they had.
        assert_eq!(extra_max_input(LanguageId::Kql), EXTRA_MAX_INPUT);
        assert_eq!(extra_max_input(LanguageId::Yaral), EXTRA_MAX_INPUT);
    }
}
