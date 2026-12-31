//! Rewrites that must not change what is wrong with a query (#2768): comments,
//! line ends and blanks between tokens, a renamed `let`, added parentheses.
//! The findings of the rewritten query are the findings of the query, by code
//! and by place (moved by the bytes put in before it), for every query
//! language. Only a query that parses is rewritten: what an engine recovers to
//! is its own.
//!
//! What it finds is a second reading of the text beside the lexer's: a scan
//! that takes a quote in a comment for a string, or that ends a line at `\n`
//! alone. So the gaps between tokens are the lexer's own.
//!
//! A failure's code is the rewrite's name and the finding's code
//! (`crlf/kql_unknown_column`), so a `[[class]]` row of `known.toml` tolerates
//! that finding under that rewrite and no other.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use opentide_analysis::LanguageId;
use opentide_core::{ByteSpan, Diagnostic, LineIndex, text::cut};

use super::Setting;
use crate::known;

/// `cut` bytes at `at` replaced by `put`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edit {
    at: usize,
    cut: usize,
    put: String,
}

impl Edit {
    fn insert(at: usize, put: impl Into<String>) -> Self {
        let (cut, put) = (0, put.into());
        Self { at, cut, put }
    }
}

/// A text with [`Edit`]s made, which knows where each byte of the text went.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rewrite {
    /// What was done, and the first half of a failure's code.
    name: &'static str,
    text: String,
    /// For each edit: where it starts and ends in the text as it was, and
    /// where it ends now.
    moved: Vec<(usize, usize, usize)>,
}

impl Rewrite {
    /// `edits`, in the order of the text and apart from each other, made in it.
    fn new(name: &'static str, text: &str, edits: Vec<Edit>) -> Self {
        let mut out = String::with_capacity(text.len() * 2);
        let mut from = 0;
        let mut moved = Vec::with_capacity(edits.len());
        for edit in edits {
            out.push_str(cut(text, from, edit.at));
            out.push_str(&edit.put);
            from = edit.at + edit.cut;
            moved.push((edit.at, from, out.len()));
        }
        out.push_str(cut(text, from, text.len()));
        Self {
            name,
            text: out,
            moved,
        }
    }

    /// Where the offset `at` of the text may be now, the first and the last
    /// place: either side of what was put in just there.
    fn place(&self, at: usize) -> (usize, usize) {
        let after = |edits: usize| match edits.checked_sub(1).and_then(|i| self.moved.get(i)) {
            Some((_, was, now)) => now + at.saturating_sub(*was),
            None => at,
        };
        (
            after(self.moved.partition_point(|(start, ..)| *start < at)),
            after(self.moved.partition_point(|(_, end, _)| *end <= at)),
        )
    }
}

/// The rewrites of a text that apply ([`rewrites`] is the fuzz target's; a test
/// feeds a broken one to see the check fail).
pub type Rewriter = fn(LanguageId, &str, &[ByteSpan]) -> Vec<Rewrite>;

/// Holds each rewrite of `text` (as `rewrite` gives them) to the findings of `text`.
pub fn exercise(language: LanguageId, text: &str, setting: &Setting, rewrite: Rewriter) {
    let (tolerated, new): (Vec<_>, Vec<_>) = differences(language, text, setting, rewrite)
        .into_iter()
        .partition(|(code, _)| known::tolerated_here(code));
    for (code, message) in &tolerated {
        known::fail(code, message);
    }
    let new: Vec<String> = new
        .iter()
        .map(|(code, message)| format!("[{code}] {message}"))
        .collect();
    assert!(new.is_empty(), "{}", new.join("\n"));
}

/// What the rewrites of `text` change: the failure's code and its message.
fn differences(
    language: LanguageId,
    text: &str,
    setting: &Setting,
    rewrite: Rewriter,
) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let Some(engine) = opentide_analysis::engines::engine(language) else {
        return out;
    };
    let found = engine.analyze_for(text, &setting.engine()).diagnostics;
    if found.iter().any(|d| is_syntax_error(&d.code)) || !parses(language, text) {
        return out;
    }
    let found = places(text, &found);
    let lexemes = super::lexeme_spans(language, text).unwrap_or_default();
    for rewrite in rewrite(language, text, &lexemes) {
        let after = engine.analyze_for(&rewrite.text, &setting.engine());
        let after = places(&rewrite.text, &after.diagnostics);
        let mut changed = changed(&found, &after, &rewrite);
        // The parenthesis that is one too deep is another one with one more.
        if rewrite.name == "parentheses" {
            changed.retain(|(code, _)| !code.ends_with("_expression_depth"));
        }
        // Where the rewritten query does not parse, the rest follows from that.
        if let Some(refused) = changed.iter().position(|(c, _)| is_syntax_error(c)) {
            changed = vec![changed.swap_remove(refused)];
        }
        for (code, what) in changed {
            out.push((
                format!("{}/{code}", rewrite.name),
                format!(
                    "{language:?} finds something else in the rewritten query: {what}\n  \
                     query: {}\n  rewritten: {}",
                    text.escape_debug(),
                    rewrite.text.escape_debug()
                ),
            ));
        }
    }
    out
}

/// Whether `text` parses, where a finding's code does not say it: a syntax error
/// in a YARA hex string is a `yara_hex_string`, as a jump that skips nothing is
/// (#4873).
fn parses(language: LanguageId, text: &str) -> bool {
    language != LanguageId::Yara || opentide_yara::parses(text)
}

fn is_syntax_error(code: &str) -> bool {
    code.ends_with("_parse_error")
}

/// The code of each finding and the bytes it covers, in the order of the text.
type Places = BTreeMap<String, VecDeque<(usize, usize)>>;

fn places(text: &str, found: &[Diagnostic]) -> Places {
    let lines = LineIndex::new(text);
    let mut out = Places::new();
    for d in found {
        let place = (lines.offset(d.range.start), lines.offset(d.range.end));
        out.entry(d.code.clone()).or_default().push_back(place);
    }
    for places in out.values_mut() {
        places.make_contiguous().sort_unstable();
    }
    out
}

/// Each code whose findings are not the same after the rewrite as before it,
/// with the first that differs.
fn changed(before: &Places, after: &Places, rewrite: &Rewrite) -> Vec<(String, String)> {
    let none = VecDeque::new();
    let codes: BTreeSet<&String> = before.keys().chain(after.keys()).collect();
    let mut out = Vec::new();
    for code in codes {
        let mut left = after.get(code).unwrap_or(&none).clone();
        let gone = before
            .get(code)
            .unwrap_or(&none)
            .iter()
            .find(|(start, end)| {
                let (start, end) = (rewrite.place(*start), rewrite.place(*end));
                let same = left.iter().position(|(s, e)| {
                    (start.0..=start.1).contains(s) && (end.0..=end.1).contains(e)
                });
                same.and_then(|at| left.remove(at)).is_none()
            });
        let what = match (gone, left.front()) {
            (Some((start, end)), _) => {
                let (from, to) = (rewrite.place(*start).1, rewrite.place(*end).0);
                format!("{code} at {start}..{end}, now {from}..{to}, is not in {left:?}")
            }
            (None, Some((start, end))) => format!("{code} is new at {start}..{end}"),
            (None, None) => continue,
        };
        out.push((code.clone(), what));
    }
    out
}

/// How a language writes a comment, read off each lexer.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Comments {
    /// What starts a comment that ends with its line.
    line: Option<&'static str>,
    /// What brackets one.
    block: Option<(&'static str, &'static str)>,
    /// Whether a `\r` that no `\n` follows ends its line, too.
    lone_cr: bool,
}

fn comments(language: LanguageId) -> Comments {
    let slashes = Comments {
        line: Some("//"),
        block: Some(("/*", "*/")),
        lone_cr: true,
    };
    match language {
        LanguageId::Esql | LanguageId::Eql | LanguageId::Cql => slashes,
        LanguageId::Yara | LanguageId::Yaral => Comments {
            lone_cr: false,
            ..slashes
        },
        LanguageId::Kql | LanguageId::S1ql => Comments {
            block: None,
            lone_cr: false,
            ..slashes
        },
        LanguageId::Spl => Comments {
            block: Some(("```", "```")),
            ..Comments::default()
        },
        LanguageId::Sigma => Comments {
            line: Some("#"),
            block: None,
            lone_cr: true,
        },
        // Kibana KQL, Lucene, Datadog, Exabeam and a Falco condition have none.
        _ => Comments::default(),
    }
}

/// What a scan that is not the lexer's trips over: quotes that never close,
/// brackets, and a pipe.
const HOSTILE: &str = "\"('|[";

/// The text of the comments put between tokens: [`HOSTILE`], but where the
/// text has a quote that closes nowhere, which one in a comment would close.
///
/// Such a quote need not be a token of its own: SPL reads `'h` and `h'` as
/// words when no `'` follows.
fn between(comments: &Comments, text: &str, lexemes: &[ByteSpan]) -> &'static str {
    let is_comment = |token: &str| {
        let block = comments.block.map(|(open, _)| open);
        [comments.line, block]
            .into_iter()
            .flatten()
            .any(|mark| token.starts_with(mark))
    };
    let open = |l: &ByteSpan| {
        let token = cut(text, l.start, l.end);
        let closed =
            |quote: char| token.len() > 1 && token.starts_with(quote) && token.ends_with(quote);
        token.contains(['"', '\'']) && !closed('"') && !closed('\'') && !is_comment(token)
    };
    if lexemes.iter().any(open) {
        "note"
    } else {
        HOSTILE
    }
}

/// Whether a backtick of the SPL `text` opens no comment and no macro: a lone one, or
/// one in the raw text of a `TERM(`. A macro call runs from a backtick to the next one,
/// so the first backtick of a comment put after it closes it: in `` TERM(`c ``` x ``` ``
/// the call is `` `c ` `` and no comment is left (#5773).
fn stray_backtick(text: &str, lexemes: &[ByteSpan]) -> bool {
    lexemes.iter().any(|l| {
        let token = cut(text, l.start, l.end);
        let paired = token.len() > 1 && token.starts_with('`') && token.ends_with('`');
        token.contains('`') && !paired && !token.starts_with(['"', '\''])
    })
}

/// Whether `open`, which starts a comment that `close` ends, stands in `text`
/// outside a comment, a regular expression and a quoted token: one that closes nowhere. It can start inside a token, as in
/// ES|QL's `*/*`.
fn opens_nothing(text: &str, lexemes: &[ByteSpan], (open, close): (&str, &str)) -> bool {
    text.match_indices(open).any(|(at, _)| {
        let next = lexemes.partition_point(|l| l.start <= at);
        let token = next
            .checked_sub(1)
            .and_then(|i| lexemes.get(i))
            .map_or("", |l| cut(text, l.start, l.end));
        // The two marks of a comment are apart: `/*/` closes nothing.
        let comment = token.starts_with("//")
            || token.len() >= open.len() + close.len()
                && token.starts_with(open)
                && token.ends_with(close);
        // What starts with the mark is no regular expression: `/*/` is raw text of an
        // unknown ES|QL command, and a close put in would make it a comment (#5590).
        let regex = token.len() > 1
            && token.starts_with('/')
            && token.ends_with('/')
            && !token.starts_with(open);
        // A regular expression can be more than one token (CQL's): its slash is
        // escaped.
        let escaped = cut(text, 0, at).ends_with('\\');
        !comment && !regex && !escaped && !token.starts_with(['"', '\'', '`'])
    })
}

/// Whether a later close would move the end of a comment of the EQL or ES|QL
/// `text`: Elasticsearch nests comments, and takes a `/*` inside one as a
/// nested opener only while enough `*/` follow to close both. So `/* a /* b */`
/// is a comment that holds a `/*`, and with a `*/` put after it, one that goes
/// on to there (#5052). The closes put in here are one for each `/*` of the
/// text, on a line of their own: no comment can take more (#5655).
fn runs_on(language: LanguageId, text: &str, lexemes: &[ByteSpan]) -> bool {
    let openers = text.as_bytes().windows(2).filter(|w| w == b"/*").count();
    if openers == 0 {
        return false;
    }
    let more = format!("{text}\n{}", " */".repeat(openers));
    let comments = |text: &str, lexemes: &[ByteSpan], until: usize| -> Vec<ByteSpan> {
        lexemes
            .iter()
            .filter(|l| l.start < until && cut(text, l.start, l.end).starts_with("/*"))
            .copied()
            .collect()
    };
    super::lexeme_spans(language, &more).is_none_or(|read| {
        comments(text, lexemes, text.len()) != comments(&more, &read, text.len())
    })
}

/// The rewrites of `text` that apply.
pub(super) fn rewrites(language: LanguageId, text: &str, lexemes: &[ByteSpan]) -> Vec<Rewrite> {
    let mut out = Vec::new();
    let mut add = |name, edits: Vec<Edit>| {
        if !edits.is_empty() {
            out.push(Rewrite::new(name, text, edits));
        }
    };
    let comments = comments(language);
    let gaps = gaps(language, text, lexemes);
    let body = between(&comments, text, lexemes);
    // A byte order mark is one at the start of the text only.
    let start = text.len() - text.trim_start_matches('\u{feff}').len();
    if let Some(mark) = comments.line {
        add(
            "comment_first",
            vec![Edit::insert(start, format!("{mark} note\n"))],
        );
        // A backslash that ends the text would escape the line end put in: S1QL
        // reads `no\` as a name, and takes the character after one into it.
        let escapes = text.ends_with('\\');
        if !escapes && (language != LanguageId::Sigma || !is_a_block_scalar(text, lexemes)) {
            add(
                "comment_last",
                vec![Edit::insert(text.len(), format!("\n{mark} note"))],
            );
        }
        let edits = match language {
            LanguageId::Sigma => ends_of_yaml_lines(text, lexemes)
                .map(|at| Edit::insert(at, format!(" # {body}")))
                .collect(),
            _ => gaps
                .iter()
                .map(|gap| Edit::insert(gap.end, format!("{mark} {body}\n")))
                .collect(),
        };
        add("line_comments", edits);
    }
    // The close of a comment put in would close an opening mark before it, which
    // the lexer reads as text while nothing closes it (`*/*`, #4868).
    let nests = matches!(language, LanguageId::Eql | LanguageId::Esql);
    if let Some((open, close)) = comments.block.filter(|marks| {
        !(opens_nothing(text, lexemes, *marks)
            || nests && runs_on(language, text, lexemes)
            || language == LanguageId::Spl && stray_backtick(text, lexemes))
    }) {
        let edits = gaps
            .iter()
            .map(|gap| Edit::insert(gap.end, format!("{open} {body} {close} ")));
        add("block_comments", edits.collect());
    }
    if !text.contains('\r') {
        let ends = line_ends(language, text, &gaps);
        let crlf = ends.iter().map(|&at| Edit::insert(at, "\r"));
        add("crlf", crlf.collect());
        // A `//` comment that only `\n` ends would run on into the next line.
        let in_comment = |at: usize| {
            lexemes
                .binary_search_by_key(&at, |l| l.end)
                .is_ok_and(|l| cut(text, lexemes[l].start, at).starts_with("//"))
        };
        let cr = ends
            .iter()
            .filter(|&&at| comments.lone_cr || !in_comment(at))
            .map(|&at| Edit {
                at,
                cut: 1,
                put: "\r".to_owned(),
            });
        // YARA-L ends a line at `\n` alone for a regex too: after a division,
        // one could start and close lines below.
        //
        // S1QL reads a backtick alone when no other follows on its line, and a
        // line ends at `\n` there too (#4870).
        let open_backtick = language == LanguageId::S1ql
            && lexemes.iter().any(|l| cut(text, l.start, l.end) == "`");
        if language != LanguageId::Yaral && !open_backtick {
            add("lone_cr", cr.collect());
        }
    }
    // Sigma's blanks are YAML's indentation.
    if language != LanguageId::Sigma {
        let blanks = gaps
            .iter()
            .flat_map(|gap| {
                cut(text, gap.start, gap.end)
                    .char_indices()
                    .map(|(i, c)| (gap.start + i, c))
            })
            .filter(|(_, c)| matches!(c, ' ' | '\n'))
            .map(|(at, c)| Edit::insert(at, c));
        add("blanks_doubled", blanks.collect());
    }
    if language == LanguageId::Kql {
        add("let_renamed", renamed_let(text).unwrap_or_default());
    }
    add(
        "parentheses",
        parenthesised(language, text).unwrap_or_default(),
    );
    out
}

/// The lexemes that are blanks and line ends and nothing else, and between
/// tokens: the body of a CQL regular expression is text, also when it is blank
/// (`/ /` matches a space), and nothing can be put in it (#5654).
fn gaps(language: LanguageId, text: &str, lexemes: &[ByteSpan]) -> Vec<ByteSpan> {
    let regexes: BTreeSet<usize> = if language == LanguageId::Cql {
        let body = opentide_cql::SyntaxKind::REGEX_PATTERN_TOKEN.raw();
        opentide_cql::lexer::lex(text)
            .iter()
            .filter(|l| l.kind == body)
            .map(|l| usize::from(l.range.start()))
            .collect()
    } else {
        BTreeSet::new()
    };
    let blank = |l: &&ByteSpan| {
        l.start < l.end
            && !regexes.contains(&l.start)
            && cut(text, l.start, l.end)
                .bytes()
                .all(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
    };
    lexemes.iter().filter(blank).copied().collect()
}

/// Where the lines of `text` end, but for a line end inside a token: a string
/// that holds one holds another value with another. YAML reads each line break
/// as `\n`, in a scalar too.
fn line_ends(language: LanguageId, text: &str, gaps: &[ByteSpan]) -> Vec<usize> {
    let whole = [ByteSpan::new(0, text.len())];
    let within = if language == LanguageId::Sigma {
        whole.as_slice()
    } else {
        gaps
    };
    within
        .iter()
        .flat_map(|gap| {
            cut(text, gap.start, gap.end)
                .match_indices('\n')
                .map(|(i, _)| gap.start + i)
        })
        .collect()
}

/// Whether a document of the YAML `text` is a block scalar, which a line at
/// the first column goes on in: its `|` or `>` is after no key and no `-`.
fn is_a_block_scalar(text: &str, lexemes: &[ByteSpan]) -> bool {
    let mut value = false;
    for lexeme in lexemes {
        match cut(text, lexeme.start, lexeme.end).trim() {
            "" => {}
            ":" | "-" => value = true,
            token if token.starts_with(['|', '>']) && !value => return true,
            _ => value = false,
        }
    }
    false
}

/// The ends of the YAML lines a comment can follow: after a key's `:` and
/// after a quoted scalar. A plain scalar may go on on the next line, where a
/// comment would cut it, and in a block scalar a `#` is text.
fn ends_of_yaml_lines(text: &str, lexemes: &[ByteSpan]) -> impl Iterator<Item = usize> {
    lexemes.windows(2).filter_map(|pair| {
        let [last, next] = pair else { return None };
        (cut(text, next.start, next.end).starts_with(['\r', '\n'])
            && cut(text, last.start, last.end).starts_with([':', '"', '\'']))
        .then_some(last.end)
    })
}

/// The text with its one `let name =` renamed everywhere, when that is safe
/// to say: no quote or comment in the text to hide a use of the name in, and
/// the name appears as a whole word only.
fn renamed_let(text: &str) -> Option<Vec<Edit>> {
    if text.contains(['\'', '"', '`', '/', '@']) || text.contains("renamed_") {
        return None;
    }
    let mut names = Vec::new();
    let mut words = text
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .peekable();
    while let Some(word) = words.next() {
        if word == "let"
            && let Some(name) = words.peek().copied()
            && !name.is_empty()
            && name
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
            && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            names.push(name);
        }
    }
    let [name] = names.as_slice() else {
        return None;
    };
    let is_word = |c: char| c.is_alphanumeric() || c == '_';
    let whole = |at: usize| {
        !cut(text, 0, at).ends_with(is_word)
            && !cut(text, at + name.len(), text.len()).starts_with(is_word)
    };
    Some(
        text.match_indices(name)
            .filter(|(at, _)| whole(*at))
            .map(|(at, _)| Edit::insert(at, "renamed_"))
            .collect(),
    )
}

/// Whether the parentheses of `text` close as they open, not counting those inside
/// a string literal (`"("`, with `\"` and `\\` escapes).
fn parentheses_balance(text: &str) -> bool {
    let (mut depth, mut quoted, mut escaped) = (0i64, false, false);
    for c in text.chars() {
        if quoted {
            match c {
                _ if escaped => escaped = false,
                '\\' => escaped = true,
                '"' => quoted = false,
                _ => {}
            }
            continue;
        }
        match c {
            '"' => quoted = true,
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        if depth < 0 {
            return false;
        }
    }
    depth == 0
}

/// Whether the KQL tree of `text` is one query and nothing else: no `let`,
/// `declare` or other statement beside it (a statement is no expression to
/// put in parentheses: `let x = 1` alone is a query, `(let x = 1)` is not).
fn is_one_query(text: &str) -> bool {
    use opentide_kql::SyntaxKind as K;
    let root = opentide_kql::inspect::tree(text);
    let mut nodes = root.children();
    matches!((nodes.next(), nodes.next()), (Some(only), None) if only.kind() == K::QUERY)
}

/// The text with parentheses put round what they leave the meaning of: a
/// whole KQL tabular expression (with no statement before it), a condition
/// after the last `where` of a pipeline, a whole implicit SPL search.
fn parenthesised(language: LanguageId, text: &str) -> Option<Vec<Edit>> {
    let wrapped = |from| vec![Edit::insert(from, "("), Edit::insert(text.len(), "\n)")];
    let trimmed = text.trim();
    if trimmed.is_empty() || text.contains(['/', '`', '\'', '"']) {
        return None;
    }
    match language {
        // A control command (`.show`) is no expression to put in parentheses,
        // nor is a statement: `let x = 1` alone is a query (it needs no `;`
        // after the last statement), and `(let x = 1)` is not one.
        LanguageId::Kql
            if !text.contains(';') && !trimmed.starts_with('.') && is_one_query(text) =>
        {
            Some(wrapped(0))
        }
        // An implicit search starts with a `field=value` term: `tstats` and
        // the other commands do not read in parentheses, and a parenthesis
        // the text leaves open is the engine's to forgive.
        LanguageId::Spl
            if !text.contains(['|', '[', '(', ')'])
                && trimmed
                    .split_whitespace()
                    .next()
                    .is_some_and(|w| w.contains('=')) =>
        {
            Some(wrapped(0))
        }
        LanguageId::Esql | LanguageId::Spl => {
            let lower = text.to_ascii_lowercase();
            let at = lower.rfind("| where ")?;
            let (head, condition) = text.split_at(at + "| where ".len());
            // A `]` is the end of a subsearch the condition is inside of, and a
            // `)` its parentheses had not closed yet (an ES|QL subquery source):
            // the closing parenthesis would land after it. An empty condition has
            // nothing to wrap: `where (\n)` is an empty group, a parse error the
            // query (`spl_empty_command`) is not (#3023).
            (!condition.trim().is_empty()
                && !condition.contains(['|', ']'])
                && parentheses_balance(condition))
            .then(|| wrapped(head.len()))
        }
        LanguageId::Eql if !text.contains('|') => {
            let lower = text.to_ascii_lowercase();
            let at = lower.find(" where ")?;
            let (head, condition) = text.split_at(at + " where ".len());
            (!lower.starts_with("sequence")
                && !lower.starts_with("sample")
                && !lower.contains('[')
                && !condition.trim().is_empty())
            .then(|| wrapped(head.len()))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `text` with the parentheses [`super::parenthesised`] adds.
    fn parenthesised(language: LanguageId, text: &str) -> Option<String> {
        super::parenthesised(language, text).map(|edits| Rewrite::new("", text, edits).text)
    }

    /// `text` with its `let` renamed as [`super::renamed_let`] says.
    fn renamed_let(text: &str) -> Option<String> {
        super::renamed_let(text).map(|edits| Rewrite::new("", text, edits).text)
    }

    /// Each rewrite of `text`: its name and what it wrote.
    fn written(language: LanguageId, text: &str) -> Vec<(&'static str, String)> {
        let lexemes = crate::targets::lang::lexeme_spans(language, text).unwrap_or_default();
        rewrites(language, text, &lexemes)
            .into_iter()
            .map(|r| (r.name, r.text))
            .collect()
    }

    #[test]
    fn a_kql_statement_is_not_wrapped_in_parentheses() {
        // `let r=n` alone is a query, and `(let r=n)` is not one (#2979).
        for text in [
            "let r=n",
            "  LET r = 1",
            "\n\nlet r=n",
            "// c\nlet r=n",
            "set notruncation",
            "declare query_parameters(p:int)",
            "alias database d = cluster('c').database('d')",
            "restrict access to (T)",
        ] {
            assert_eq!(parenthesised(LanguageId::Kql, text), None, "{text}");
        }
        assert_eq!(
            parenthesised(LanguageId::Kql, "letter | take 1").as_deref(),
            Some("(letter | take 1\n)")
        );
    }

    #[test]
    fn a_condition_that_ends_a_subsearch_is_not_wrapped() {
        // Wrapping from the `where` of the subsearch to the end of the text
        // would put the closing parenthesis after the `]`.
        let query = "a=1 | where x=1 | appendcols [search b | where y=2 AND z < 3]";
        assert_eq!(parenthesised(LanguageId::Spl, query), None);
        let plain = "a=1 | where y=2 AND z < 3";
        assert_eq!(
            parenthesised(LanguageId::Spl, plain).as_deref(),
            Some("a=1 | where (y=2 AND z < 3\n)")
        );
    }

    #[test]
    fn an_empty_where_condition_is_not_wrapped() {
        // `nd | where ` is an `spl_empty_command`; `nd | where (\n)` is a parse error (#3023).
        for language in [LanguageId::Spl, LanguageId::Esql] {
            for query in ["nd | where ", "from a | where", "from a | where \n "] {
                assert_eq!(
                    parenthesised(language, query),
                    None,
                    "{language:?} {query:?}"
                );
            }
        }
    }

    #[test]
    fn a_condition_inside_a_parenthesised_source_is_not_wrapped() {
        // The `where` ends a subquery of `from (...)`: wrapping to the end of the
        // text would put the closing parenthesis after the rest of the source list.
        let query = "from (from a | where 0.0), logs-*";
        assert_eq!(parenthesised(LanguageId::Esql, query), None);
        assert_eq!(
            parenthesised(LanguageId::Esql, "from a | where x > 1").as_deref(),
            Some("from a | where (x > 1\n)")
        );
    }

    #[test]
    fn parentheses_in_a_string_literal_are_not_counted() {
        assert!(parentheses_balance("x == \"(\" and (y)"));
        assert!(parentheses_balance("x == \"a\\\"(\""));
        assert!(!parentheses_balance("x == \"(\" and y)"));
        assert!(!parentheses_balance("(x"));
        // A string in the text keeps the rewrite from applying at all, and an
        // open parenthesis before the `where` keeps it from wrapping.
        let query = "from (from a | where x == \"(\"), logs";
        assert_eq!(parenthesised(LanguageId::Esql, query), None);
    }
    /// The `let` of a KQL query is renamed everywhere as a whole word, and only
    /// then: names with an underscore, a digit and a leading underscore too.
    #[test]
    fn the_one_let_of_a_query_is_renamed_as_a_whole_word() {
        let cases = [
            ("let x = 1; print x", "let renamed_x = 1; print renamed_x"),
            (
                "let abc = 1; print abc + abcd",
                "let renamed_abc = 1; print renamed_abc + abcd",
            ),
            (
                "let _y = 2; print _y",
                "let renamed__y = 2; print renamed__y",
            ),
            (
                "let a1_b = 3; print a1_b",
                "let renamed_a1_b = 3; print renamed_a1_b",
            ),
            ("LET z = 1; print z\nlet", "LET z = 1; print z\nlet"),
        ];
        for (text, want) in &cases[..4] {
            assert_eq!(renamed_let(text).as_deref(), Some(*want), "{text}");
        }
        // `LET` is not `let`, and a trailing `let` has no name: nothing to rename.
        assert_eq!(renamed_let(cases[4].0), None);
        // A name that starts with a digit is left alone.
        assert_eq!(renamed_let("let 1x = 1; print 1x"), None);
        // Two lets, or none, are left alone.
        assert_eq!(renamed_let("let a = 1; let b = 2; print a"), None);
        assert_eq!(renamed_let("print 1"), None);
    }

    /// A quote, a comment, an at sign or an earlier rename in the text keeps the
    /// rewrite from applying: a use of the name could hide there.
    #[test]
    fn a_text_that_could_hide_a_use_of_the_name_is_not_renamed() {
        for hiding in ["'", "\"", "`", "/", "@"] {
            let text = format!("let x = 1; print x {hiding}");
            assert_eq!(renamed_let(&text), None, "{hiding}");
        }
        assert_eq!(renamed_let("let x = 1; print x, renamed_"), None);
        // Neither alone is enough to rename: each of the two guards holds on its own.
        assert_eq!(renamed_let("let x = 1; print x // c"), None);
        assert!(renamed_let("let x = 1; print x").is_some());
    }

    /// `rewrites` offers the rename for KQL and for no other language.
    #[test]
    fn a_let_is_renamed_for_kql_only() {
        let renamed = |language| {
            written(language, "let x = 1; print x")
                .iter()
                .any(|(name, _)| *name == "let_renamed")
        };
        assert!(renamed(LanguageId::Kql));
        for language in [LanguageId::Spl, LanguageId::Esql, LanguageId::Eql] {
            assert!(!renamed(language), "{language:?}");
        }
    }

    /// Every rewrite a language has, on a text with a gap of each kind.
    #[test]
    fn each_language_is_rewritten_by_its_own_comments_line_ends_and_blanks() {
        let kql = [
            ("comment_first", "// note\nT\n| take 1 // c\n| take 2"),
            ("comment_last", "T\n| take 1 // c\n| take 2\n// note"),
            (
                "line_comments",
                "T\n// \"('|[\n| // \"('|[\ntake // \"('|[\n1 // \"('|[\n// c\n// \"('|[\n| // \"('|[\ntake // \"('|[\n2",
            ),
            ("crlf", "T\r\n| take 1 // c\r\n| take 2"),
            // KQL reads a comment to `\n`, so its line end stays.
            ("lone_cr", "T\r| take 1 // c\n| take 2"),
            ("blanks_doubled", "T\n\n|  take  1  // c\n\n|  take  2"),
        ];
        assert_eq!(
            written(LanguageId::Kql, "T\n| take 1 // c\n| take 2"),
            kql.map(|(name, text)| (name, text.to_owned()))
        );
        let eql = written(LanguageId::Eql, "a where b // c\nand d");
        assert_eq!(
            eql[3],
            (
                "block_comments",
                "a /* \"('|[ */ where /* \"('|[ */ b /* \"('|[ */ // c\n/* \"('|[ */ and /* \"('|[ */ d".to_owned()
            )
        );
        // EQL's comment ends at a `\r`.
        assert_eq!(eql[5], ("lone_cr", "a where b // c\rand d".to_owned()));
        assert_eq!(
            written(LanguageId::Spl, "a=1 | dedup b"),
            [
                (
                    "block_comments",
                    "a=1 ``` \"('|[ ``` | ``` \"('|[ ``` dedup ``` \"('|[ ``` b".to_owned()
                ),
                ("blanks_doubled", "a=1  |  dedup  b".to_owned()),
            ]
        );
        // Sigma: no comment after a plain scalar, every line end (the block
        // scalar's too), and its indentation stays.
        assert_eq!(
            written(LanguageId::Sigma, "a:\n  b: 'c'\n  d: |\n    e\n  f: g\n"),
            [
                (
                    "comment_first",
                    "# note\na:\n  b: 'c'\n  d: |\n    e\n  f: g\n".to_owned()
                ),
                (
                    "comment_last",
                    "a:\n  b: 'c'\n  d: |\n    e\n  f: g\n\n# note".to_owned()
                ),
                (
                    "line_comments",
                    "a: # \"('|[\n  b: 'c' # \"('|[\n  d: |\n    e\n  f: g\n".to_owned()
                ),
                (
                    "crlf",
                    "a:\r\n  b: 'c'\r\n  d: |\r\n    e\r\n  f: g\r\n".to_owned()
                ),
                (
                    "lone_cr",
                    "a:\r  b: 'c'\r  d: |\r    e\r  f: g\r".to_owned()
                ),
            ]
        );
        let last = |text| {
            written(LanguageId::Sigma, text)
                .iter()
                .any(|(name, _)| *name == "comment_last")
        };
        assert!(last("a: >\n  b") && last("- |\n  b"));
        assert!(!last(">\n") && !last("a: b\n--- |\nc"));
        for language in [
            LanguageId::Kuery,
            LanguageId::Lucene,
            LanguageId::Datadog,
            LanguageId::Exabeam,
            LanguageId::Falco,
        ] {
            assert_eq!(
                written(language, "a\nand b"),
                [
                    ("crlf", "a\r\nand b".to_owned()),
                    ("lone_cr", "a\rand b".to_owned()),
                    ("blanks_doubled", "a\n\nand  b".to_owned()),
                ],
                "{language:?}"
            );
        }
    }

    /// A quote that closes nowhere would close in a comment that holds one.
    #[test]
    fn a_comment_holds_no_quote_after_an_open_one() {
        assert_eq!(
            written(LanguageId::Spl, "x \"b")[0],
            ("block_comments", "x ``` note ``` \"b".to_owned())
        );
        // The quote is part of a word: no other follows it.
        for (text, commented) in [
            ("'h\t", "'h\t``` note ``` "),
            ("~h'\t*", "~h'\t``` note ``` *"),
            ("\"it's\" b", "\"it's\" ``` \"('|[ ``` b"),
        ] {
            assert_eq!(
                written(LanguageId::Spl, text)[0],
                ("block_comments", commented.to_owned())
            );
        }
    }

    /// A lone backtick pairs with the first of a comment put after it, so an SPL text with
    /// one gets no block comment (#5773).
    #[test]
    fn a_text_with_a_stray_backtick_gets_no_block_comment() {
        for text in ["TERM(`c ", "index=a TERM(`venc b) c", "x TERM(a`) y"] {
            let names = names(LanguageId::Spl, text);
            assert!(!names.contains(&"block_comments"), "{text}: {names:?}");
        }
        for text in ["a `m` b", "a \"`\" b", "a ```c``` b"] {
            let names = names(LanguageId::Spl, text);
            assert!(names.contains(&"block_comments"), "{text}: {names:?}");
        }
    }

    #[test]
    fn a_token_is_left_as_it_is() {
        // The string holds a line end and blanks, and the text has a `\r`.
        let text = "a:\"b\n c\"\r\nor d";
        assert_eq!(
            written(LanguageId::Kuery, text),
            [("blanks_doubled", "a:\"b\n c\"\r\n\nor  d".to_owned())]
        );
        let text = "\u{feff}T";
        assert_eq!(
            written(LanguageId::Kql, text)[0],
            ("comment_first", "\u{feff}// note\nT".to_owned())
        );
    }

    #[test]
    fn a_place_moves_with_what_is_put_before_it() {
        let edits = vec![
            Edit::insert(2, "xyz"),
            Edit {
                at: 4,
                cut: 2,
                put: "q".to_owned(),
            },
        ];
        let rewrite = Rewrite::new("moved", "0123456789", edits);
        assert_eq!(rewrite.text, "01xyz23q6789");
        let places = [0, 1, 2, 3, 4, 6, 9].map(|at| rewrite.place(at));
        // What is put in at 2 may be part of the finding or not.
        assert_eq!(
            places,
            [(0, 0), (1, 1), (2, 5), (6, 6), (7, 7), (8, 8), (11, 11)]
        );
    }

    #[test]
    fn a_finding_that_moved_went_or_came_is_a_change() {
        let rewrite = Rewrite::new("moved", "ab cd", vec![Edit::insert(3, "  ")]);
        let at = |places: &[(usize, usize)]| -> Places {
            [("code".to_owned(), places.iter().copied().collect())].into()
        };
        let before = at(&[(0, 2), (3, 5)]);
        let whats = |after: &Places| -> Vec<String> {
            changed(&before, after, &rewrite)
                .into_iter()
                .map(|(code, what)| {
                    assert_eq!(code, "code");
                    what
                })
                .collect()
        };
        // The two blanks at 3 may be the second finding's or not.
        for start in 3..=5 {
            assert_eq!(whats(&at(&[(0, 2), (start, 7)])), Vec::<String>::new());
        }
        assert_eq!(
            whats(&at(&[(0, 2), (3, 5)])),
            ["code at 3..5, now 5..7, is not in [(3, 5)]"]
        );
        assert_eq!(
            whats(&at(&[(0, 2)])),
            ["code at 3..5, now 5..7, is not in []"]
        );
        assert_eq!(
            whats(&at(&[(0, 2), (5, 7), (5, 7)])),
            ["code is new at 5..7"]
        );
        assert_eq!(
            whats(&Places::new()),
            ["code at 0..2, now 0..2, is not in []"]
        );
    }

    #[test]
    fn only_a_kql_text_that_is_one_query_is_one_query() {
        assert!(is_one_query("print 1"));
        assert!(!is_one_query("let x = 1; print x"));
    }

    #[test]
    fn a_kql_query_is_wrapped_whole() {
        assert_eq!(
            parenthesised(LanguageId::Kql, "print 1").as_deref(),
            Some("(print 1\n)")
        );
        assert_eq!(parenthesised(LanguageId::Kql, "print 1; print 2"), None);
        assert_eq!(parenthesised(LanguageId::Kql, ".show tables"), None);
        for text in [
            "",
            "  ",
            "print '1'",
            "print \"1\"",
            "print 1 // c",
            "print `1`",
        ] {
            assert_eq!(parenthesised(LanguageId::Kql, text), None, "{text:?}");
        }
    }

    #[test]
    fn an_implicit_spl_search_is_wrapped_whole() {
        assert_eq!(
            parenthesised(LanguageId::Spl, "a=1 b=2").as_deref(),
            Some("(a=1 b=2\n)")
        );
        for text in ["a=1 | stats count", "a=1 (b=2)", "tstats count", "a=1 [x]"] {
            assert_eq!(parenthesised(LanguageId::Spl, text), None, "{text}");
        }
    }

    #[test]
    fn an_eql_condition_is_wrapped() {
        assert_eq!(
            parenthesised(LanguageId::Eql, "process where x == 1").as_deref(),
            Some("process where (x == 1\n)")
        );
        for text in [
            "process where x == 1 | head 1",
            "sequence by x [process where a]",
            "sample by x [process where a]",
            "process where ",
            "process",
            "any where [x]",
        ] {
            assert_eq!(parenthesised(LanguageId::Eql, text), None, "{text}");
        }
    }

    #[test]
    fn an_esql_condition_with_a_pipe_or_unbalanced_is_not_wrapped() {
        assert_eq!(
            parenthesised(LanguageId::Esql, "FROM a | WHERE x > 1").as_deref(),
            Some("FROM a | WHERE (x > 1\n)")
        );
        assert_eq!(
            parenthesised(LanguageId::Esql, "from a | where x || y"),
            None
        );
        assert_eq!(parenthesised(LanguageId::Esql, "from a | where f(x"), None);
        assert_eq!(parenthesised(LanguageId::Esql, "from a"), None);
        assert_eq!(parenthesised(LanguageId::Cql, "x"), None);
    }

    fn setting() -> Setting {
        Setting {
            platform: "",
            profile: opentide_highlight::Profile::File,
            stack: None,
        }
    }

    /// A rewrite that breaks the query: it adds a dangling pipe.
    fn breaking(_: LanguageId, text: &str, _: &[ByteSpan]) -> Vec<Rewrite> {
        let edits = vec![Edit::insert(text.len(), " |")];
        vec![Rewrite::new("broken", text, edits)]
    }

    #[test]
    #[should_panic(
        expected = "[broken/kql_parse_error] Kql finds something else in the rewritten query: kql_parse_error is new at 8..9\n  query: print 1\n  rewritten: print 1 |"
    )]
    fn a_rewrite_that_changes_the_findings_fails_the_target() {
        exercise(LanguageId::Kql, "print 1", &setting(), breaking);
    }

    /// A rewrite that moves what it does not say it moved.
    fn silent(_: LanguageId, text: &str, _: &[ByteSpan]) -> Vec<Rewrite> {
        vec![Rewrite {
            text: format!("  {text}"),
            ..Rewrite::new("silent", text, Vec::new())
        }]
    }

    #[test]
    #[should_panic(expected = "[silent/kql_unknown_column] ")]
    fn a_finding_at_another_place_fails_the_target() {
        exercise(
            LanguageId::Kql,
            "SecurityEvent | where Acount == 1",
            &setting(),
            silent,
        );
    }

    /// The names of the rewrites of `text`.
    fn names(language: LanguageId, text: &str) -> Vec<&'static str> {
        written(language, text).iter().map(|(n, _)| *n).collect()
    }

    /// #4868: the first comment put in closed the `/*` that nothing closed.
    #[test]
    fn a_text_with_an_open_comment_mark_gets_no_block_comment() {
        // #5590: an unknown command's text holds `/*/`, which is no regular expression.
        for text in ["*/*| M", "FROM a | /* M", "*/*/| 1"] {
            let names = names(LanguageId::Esql, text);
            assert!(!names.contains(&"block_comments"), "{text}: {names:?}");
            assert!(names.contains(&"line_comments"), "{text}: {names:?}");
        }
        for text in [
            "FROM a | LIMIT 1",
            "FROM a /* b */ | LIMIT 1",
            "FROM a // /*\n| M",
        ] {
            let names = names(LanguageId::Esql, text);
            assert!(names.contains(&"block_comments"), "{text}: {names:?}");
        }
        let regex = "a = /x\\/*y/ | count()";
        assert!(names(LanguageId::Cql, regex).contains(&"block_comments"));
    }

    /// #5590: ES|QL nests comments as EQL does, so the close of a comment put in ended the
    /// nested comment before it.
    #[test]
    fn a_nested_esql_comment_that_a_later_close_ends_gets_no_block_comment() {
        for text in [
            "* /* /* /* /* x */ | +IMIT 1",
            "FROM a /* b /* c */ | LIMIT 1",
            "FROM a | /* /* x */ */ LIMIT 1 /* /* y */",
        ] {
            let names = names(LanguageId::Esql, text);
            assert!(!names.contains(&"block_comments"), "{text}: {names:?}");
            assert!(names.contains(&"line_comments"), "{text}: {names:?}");
        }
        for text in [
            "FROM a /* b */ | LIMIT 1",
            "FROM a /* b /* c */ d */ | LIMIT 1",
        ] {
            let names = names(LanguageId::Esql, text);
            assert!(names.contains(&"block_comments"), "{text}: {names:?}");
        }
    }

    /// #5052: the close of a comment put in ended the nested comment before it, as it does in
    /// Elasticsearch.
    #[test]
    fn a_nested_eql_comment_that_a_later_close_ends_gets_no_block_comment() {
        for text in [
            "/*/*/**/*/ ",
            "any where /* a /* b */ true",
            "/* /* a */ /* */ true",
        ] {
            let names = names(LanguageId::Eql, text);
            assert!(!names.contains(&"block_comments"), "{text}: {names:?}");
            assert!(names.contains(&"line_comments"), "{text}: {names:?}");
        }
        for text in ["any where /* a */ true", "any where /* a /* b */ c */ true"] {
            let names = names(LanguageId::Eql, text);
            assert!(names.contains(&"block_comments"), "{text}: {names:?}");
        }
    }

    /// #5654: the blank between the slashes of `/ /` is the regex's body, not
    /// a place for a comment or a second blank.
    #[test]
    fn nothing_is_put_into_a_blank_cql_regex() {
        for (_, written) in written(LanguageId::Cql, "/ /") {
            assert!(written.contains("/ /"), "{written:?}");
        }
        // The blanks beside the regex are still gaps.
        let names = names(LanguageId::Cql, "a = / / | count()");
        assert!(names.contains(&"block_comments"), "{names:?}");
        for (name, written) in written(LanguageId::Cql, "a = / / | count()") {
            assert!(written.contains("/ /"), "{name}: {written:?}");
        }
    }

    /// #5655: `/*/*//**/` takes its first `*/` as the end of its `/*/*/`, the
    /// rest a comment of its own, so the closes that show it goes on have to
    /// come after the whole text, not after the first comment alone.
    #[test]
    fn a_comment_that_only_the_whole_text_shows_to_run_on_gets_no_block_comment() {
        for language in [LanguageId::Eql, LanguageId::Esql] {
            let names = names(language, "/*/*//**/ ");
            assert!(
                !names.contains(&"block_comments"),
                "{language:?}: {names:?}"
            );
            assert!(names.contains(&"line_comments"), "{language:?}: {names:?}");
        }
    }

    /// #4870, #4871, #4872: without the `\n`, a backtick alone finds another.
    #[test]
    fn a_text_with_a_lone_backtick_keeps_its_line_ends() {
        assert!(!names(LanguageId::S1ql, "`\n|`").contains(&"lone_cr"));
        assert!(names(LanguageId::S1ql, "`a`\n| b").contains(&"lone_cr"));
        assert!(names(LanguageId::S1ql, "`\n|`").contains(&"crlf"));
    }

    /// The fuzz run on #4926: the line end before the comment became part of the name.
    #[test]
    fn a_text_that_ends_with_a_backslash_gets_no_comment_after_it() {
        assert!(!names(LanguageId::S1ql, "a | no\\").contains(&"comment_last"));
        assert!(names(LanguageId::S1ql, "a | no").contains(&"comment_last"));
        assert!(names(LanguageId::S1ql, "a | no\\").contains(&"comment_first"));
    }

    /// #4873 to #4877: a hex string that does not parse is a `yara_hex_string`,
    /// and one that parses can be one too.
    #[test]
    fn a_yara_hex_string_that_does_not_parse_is_not_rewritten() {
        let rule = |hex: &str| format!("rule r {{ strings: $a = {hex} condition: $a }}");
        for (hex, rewritten) in [("{ 4D [ 0c }", false), ("{ 4D [0] 5A }", true)] {
            let text = rule(hex);
            let codes: Vec<String> = opentide_yara::analyze(&text)
                .diagnostics
                .iter()
                .map(|d| d.code.clone())
                .collect();
            assert!(codes.contains(&"yara_hex_string".to_owned()), "{codes:?}");
            let differs = differences(LanguageId::Yara, &text, &setting(), breaking);
            assert_eq!(!differs.is_empty(), rewritten, "{text}: {differs:?}");
        }
    }

    #[test]
    fn a_query_that_does_not_parse_is_not_rewritten() {
        // What an engine recovers to is its own: a parse error skips the rewrites.
        exercise(LanguageId::Kql, "print 1 |", &setting(), breaking);
    }
}
