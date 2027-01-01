//! SPL: what the analysis and the editor requests say, held to the text where
//! Splunk decides it (#3604). Each check holds of every input; the ones that read
//! a shape read one plain shape that parses:
//!
//! - `findings`: an empty-stage warning covers a `|` that follows a stage; a
//!   leading-`NOT` warning covers `NOT`; a wildcard warning covers a `*`. And in a
//!   text that parses, each top-level `join` or `append` stage is told it
//!   truncates (Splunk's subsearch limit), a trailing `|` is told it is an empty
//!   stage, and a plain base search that starts with `NOT`, or with a leading
//!   wildcard and nothing that narrows it, is told so.
//! - `named`: no CIM field finding covers the name an `as` gives
//!   (`stats count as Processes.proces_name`): a new field is no near miss of the
//!   model's.
//! - `hover`: an answer names something in bold.
//! - `signature`: the signature help of a command, when it has one, carries the
//!   description its hover gives.
//! - `quote`: in a command that takes names, a quote ends a word: a space before
//!   it changes no syntax error.
//! - `search`: a search term of an operator search does not have (`==`, `<>`,
//!   `=>`, `=<`, `!~`), a value and no field (`==1`) is no syntax error: Splunk
//!   accepts it (and it never matches: `spl_search_operator`).
//! - `macro`: a macro alone is the stage, never a search of one term (#4294): the
//!   macro decides what runs.
//! - `mvexpand`: `mvexpand x` and `mvexpand(x)` read alike.
//! - `prefix`: `rename` takes the field tstats's `PREFIX(dst=)` makes: `rename
//!   dst= as d` has the syntax errors of `rename dst as d`.
//! - `unknown`: a command opentide does not know reads its arguments as search
//!   words (`now()` is one): they highlight as after `search`.
//! - `where`: the `where` of `tstats` and `inputlookup` starts a search: what
//!   follows it highlights as after `search`.
//! - `declared`: with sourcetype `fuzz_declared` declared for Splunk
//!   (`visibility.toml`), each plain `sourcetype=X` and `sourcetype IN (X, ...)`
//!   of a plain base search (its first word a `field=value` term) with another
//!   `X` is told it is not declared, and `fuzz_declared` is not; nor is one a
//!   `NOT` takes out, on its term or on a group around it.

use opentide_analysis::HighlightToken;
use opentide_core::datasets::{DeclaredDatasets, scope_thread};
use opentide_core::{Diagnostic, LanguageId, LineIndex, codes};
use opentide_parse::rowan::NodeOrToken;
use opentide_spl::{SyntaxKind, SyntaxNode};

use crate::known;

/// The sourcetype the `declared` check declares.
const DECLARED: &str = "fuzz_declared";

/// The white space the SPL lexer reads as blanks, and only it: a check that trims
/// more (Unicode spaces) would read a word as two.
const BLANKS: [char; 4] = [' ', '\t', '\n', '\r'];

/// The checks of the module's header on the analysis of `text`.
pub fn exercise(text: &str, diagnostics: &[Diagnostic], tokens: &[HighlightToken]) {
    let parses = !syntax_error(diagnostics);
    let faults = [
        ("spl_findings", findings_fault(text, diagnostics, parses)),
        ("spl_named", named_fault(text, diagnostics, parses)),
        ("spl_hover", hover_fault(text, tokens)),
        ("spl_signature", signature_fault(text)),
        ("spl_quote", quote_fault(text)),
        ("spl_search", search_fault(text, diagnostics)),
        ("spl_macro", macro_fault(text)),
        ("spl_mvexpand", mvexpand_fault(text)),
        ("spl_prefix", prefix_fault(text)),
        ("spl_unknown", unknown_fault(text, diagnostics, parses)),
        ("spl_where", where_fault(text)),
        ("spl_declared", declared_fault(text, parses)),
    ];
    for (code, fault) in faults {
        if let Some(fault) = fault {
            known::fail(code, &format!("{code}: {fault}: `{}`", text.escape_debug()));
            return;
        }
    }
}

/// Whether a syntax error is among `diagnostics`.
fn syntax_error(diagnostics: &[Diagnostic]) -> bool {
    diagnostics.iter().any(|d| d.code == codes::SPL_PARSE_ERROR)
}

/// The byte offset a finding starts at.
fn start(text: &str, d: &Diagnostic) -> usize {
    LineIndex::new(text).offset(d.range.start)
}

/// The text a finding covers.
fn covered<'t>(text: &'t str, d: &Diagnostic) -> &'t str {
    let lines = LineIndex::new(text);
    text.get(lines.offset(d.range.start)..lines.offset(d.range.end))
        .unwrap_or_default()
}

/// The top-level stages of `text`: split at `|` outside brackets, when it has no quote,
/// backtick, backslash or comment to read past; `None` otherwise.
fn stages(text: &str) -> Option<Vec<&str>> {
    if text.contains(['"', '\'', '`', '\\']) {
        return None;
    }
    let mut out = Vec::new();
    let (mut depth, mut start) = (0i32, 0usize);
    for (at, c) in text.char_indices() {
        match c {
            '[' | '(' => depth += 1,
            ']' | ')' => depth -= 1,
            '|' if depth == 0 => {
                out.push(text.get(start..at)?.trim_matches(BLANKS));
                start = at + 1;
            }
            _ => {}
        }
    }
    out.push(text.get(start..)?.trim_matches(BLANKS));
    Some(out)
}

/// Whether `text` ends in a `|` or a `[`, which a stage cannot follow as an empty one. One
/// a backslash escapes is part of its word (Splunk's "Backslashes": `\` escapes quotation
/// marks, pipes and itself), so `\||` is the word `\|`, a pipe and an empty stage (#5591).
fn ends_with_an_opener(text: &str) -> bool {
    text.strip_suffix(['|', '[']).is_some_and(|head| {
        let backslashes = head.len() - head.trim_end_matches('\\').len();
        backslashes.is_multiple_of(2)
    })
}

/// `findings`: the module header's first check.
fn findings_fault(text: &str, diagnostics: &[Diagnostic], parses: bool) -> Option<String> {
    let lines = LineIndex::new(text);
    for d in diagnostics {
        let what = covered(text, d);
        if d.code == codes::SPL_EMPTY_STAGE {
            let before = text
                .get(..lines.offset(d.range.start))
                .unwrap_or_default()
                .trim_end();
            if what != "|" || before.is_empty() || ends_with_an_opener(before) {
                return Some(format!(
                    "an empty stage covers `{what}`, after `{}`",
                    before.chars().rev().take(12).collect::<String>()
                ));
            }
        }
        if d.code == codes::SPL_LEADING_NOT && !what.eq_ignore_ascii_case("not") {
            return Some(format!("a leading NOT covers `{what}`"));
        }
        if d.code == codes::SPL_WILDCARD && !what.contains('*') {
            return Some(format!("a wildcard finding covers `{what}`, no `*`"));
        }
    }
    if !parses {
        return None;
    }
    if let Some(fault) = trailing_fault(text, diagnostics) {
        return Some(fault);
    }
    if let Some(fault) = said_fault(text, diagnostics) {
        return Some(fault);
    }
    let told: Vec<&str> = diagnostics
        .iter()
        .filter(|d| d.code == codes::SPL_SUBSEARCH_TRUNCATION)
        .map(|d| covered(text, d))
        .collect();
    for stage in stages(text)?.iter().skip(1) {
        let word = stage.split(BLANKS).next().unwrap_or_default();
        // As the lexer names a command: in lower case.
        if matches!(word, "join" | "append") && !told.contains(&word) {
            return Some(format!("the `{word}` stage is not told it truncates"));
        }
    }
    None
}

/// A text that parses and ends in a `|` (after blanks), with no quote, backtick or
/// backslash that could make the `|` part of a word, is told the stage after it is empty,
/// at that `|`.
fn trailing_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let end = text.trim_end_matches(BLANKS);
    let at = end.strip_suffix('|')?.len();
    if text.contains(['"', '\'', '`', '\\']) {
        return None;
    }
    let told = diagnostics
        .iter()
        .any(|d| d.code == codes::SPL_EMPTY_STAGE && start(text, d) == at);
    (!told).then(|| format!("the trailing `|` at byte {at} is not told it is an empty stage"))
}

/// The positive half of `findings`: a base search that starts with `NOT` is told so, and
/// one that nothing narrows (no `index`, `sourcetype`, `source`, `host`, `TERM()` or
/// macro) and starts with a leading wildcard (`*foo`) is told it scans.
fn said_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let base = text.split('|').next()?.trim_matches(BLANKS);
    let first = base.split(BLANKS).next()?;
    let has = |code: &str| diagnostics.iter().any(|d| d.code == code);
    if first == "NOT" && base.len() > 4 && !has(codes::SPL_LEADING_NOT) {
        return Some("a base search that starts with NOT is not told so".to_owned());
    }
    let lower = base.to_ascii_lowercase();
    let narrowed = ["index", "sourcetype", "source", "host", "term("]
        .iter()
        .any(|w| lower.contains(w))
        || base.contains(['`', '"', '[', '(', '\\']);
    let leading = first.len() > 1
        && first.starts_with('*')
        && first
            .get(1..)
            .is_some_and(|w| w.chars().all(|c| c.is_ascii_alphanumeric()));
    (!narrowed && leading && !has(codes::SPL_WILDCARD)).then(|| {
        format!("the leading wildcard `{first}` of a search nothing narrows is not told it scans")
    })
}

/// `named`: in a text that parses, a CIM field finding does not cover a name right after
/// an `as` (written in lower case, a word of its own).
fn named_fault(text: &str, diagnostics: &[Diagnostic], parses: bool) -> Option<String> {
    if !parses {
        return None;
    }
    diagnostics
        .iter()
        .filter(|d| d.code == codes::SPL_UNKNOWN_DATAMODEL_FIELD)
        .find_map(|d| {
            let before = text.get(..start(text, d))?;
            let spaced = before.trim_end_matches(BLANKS);
            let word = spaced.strip_suffix("as")?;
            let alone = word.is_empty() || word.ends_with(BLANKS);
            (spaced.len() < before.len() && alone).then(|| {
                format!(
                    "`{}`, the name an `as` gives, is told it is no field of the model",
                    covered(text, d)
                )
            })
        })
}

/// `hover`: an answer, at the start of each of the first tokens, names something in bold.
fn hover_fault(text: &str, tokens: &[HighlightToken]) -> Option<String> {
    tokens.iter().take(32).find_map(|t| {
        let answer = opentide_spl::hover(text, t.span.start)?;
        let named = answer
            .strip_prefix("**")
            .and_then(|rest| rest.split_once("**"))
            .is_some_and(|(name, _)| !name.is_empty());
        (!named).then(|| {
            format!(
                "hover at byte {} answers `{}`",
                t.span.start,
                answer.chars().take(40).collect::<String>().escape_debug()
            )
        })
    })
}

/// The description a command's hover gives: its second paragraph, when it is no link.
fn description(hover: &str) -> Option<&str> {
    let paragraph = hover.split("\n\n").nth(1)?.trim();
    (!paragraph.is_empty() && !paragraph.starts_with('[')).then_some(paragraph)
}

/// `signature`: at the first command after a `|`, its signature help's documentation
/// carries the description its hover gives.
fn signature_fault(text: &str) -> Option<String> {
    // The first `| ` the lexer reads as a pipe: one in a string, a comment or an escaped
    // word starts no command, so help there is the outer command's or call's (#5978).
    let lexemes = super::super::lexeme_spans(LanguageId::Spl, text)?;
    let (at, _) = text.match_indices("| ").find(|(pipe, _)| {
        lexemes
            .iter()
            .any(|l| l.start == *pipe && l.end == pipe + 1)
    })?;
    let at = at + 2;
    let rest = text.get(at..)?;
    let word = rest.split(BLANKS).next()?;
    if word.is_empty() || !word.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return None;
    }
    let hover = opentide_spl::hover(text, at)?;
    if !hover.starts_with(&format!("**{word}**")) {
        return None;
    }
    let described = description(&hover)?;
    // A command with no options has no signature help to hold.
    let signature = opentide_spl::signature_help(text, at + word.len())?;
    let documentation = signature
        .signatures
        .into_iter()
        .next()
        .and_then(|s| s.documentation)
        .unwrap_or_default();
    (!documentation.contains(described)).then(|| {
        format!(
            "`{word}`'s signature help says `{}`, not its description `{described}`",
            documentation.escape_debug()
        )
    })
}

/// The commands that take names, whose words stop at a quote.
const NAMES: [&str; 6] = ["fields", "sort", "dedup", "rename", "inputlookup", "table"];

/// The messages of the syntax errors of `text`, sorted.
fn errors(text: &str) -> Vec<String> {
    let mut out: Vec<String> = opentide_spl::analyze(text)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == codes::SPL_PARSE_ERROR)
        .map(|d| d.message)
        .collect();
    out.sort();
    out
}

/// `quote`: the last stage `| <command> ... a'b'` and the same with a space before its
/// quote. The quote is the last stage's, the stage the command decides: a quote before it
/// (`stats count by a'b' | sort x`) is read by another command, so the text has none.
fn quote_fault(text: &str) -> Option<String> {
    let (head, stage) = text.rsplit_once("| ")?;
    let command = stage.split(BLANKS).next()?;
    if !NAMES.contains(&command)
        || text.contains(['"', '`', '[', '\\'])
        || head.contains('\'')
        || stage.contains('|')
        || stage.matches('\'').count() != 2
    {
        return None;
    }
    let quote = text.len() - stage.len() + stage.find('\'')?;
    let before = text.get(..quote)?;
    if !before.ends_with(|c: char| c.is_ascii_alphanumeric()) {
        return None;
    }
    let spaced = format!("{before} {}", text.get(quote..)?);
    let (said, again) = (errors(text), errors(&spaced));
    (said != again)
        .then(|| format!("with a space before the quote the errors are {again:?}, and {said:?}"))
}

/// `search`: `OP value` alone, `OP` one search does not have, is no syntax error.
fn search_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    // The operators search does not have, which Splunk accepts and never matches
    // (`spl_search_operator`), written with no field.
    let value = ["==", "<>", "=>", "=<", "!~"]
        .iter()
        .find_map(|op| text.strip_prefix(op))?;
    let plain = !value.is_empty() && value.chars().all(|c| c.is_ascii_alphanumeric());
    (plain && syntax_error(diagnostics))
        .then(|| "a comparison with no field is a syntax error".to_owned())
}

/// The codes of the analysis of `text`, sorted.
fn sorted_codes(text: &str) -> Vec<String> {
    let mut out: Vec<String> = opentide_spl::analyze(text)
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect();
    out.sort();
    out
}

/// Whether `word` is a plain field name: an ASCII letter or `_`, then letters, digits and
/// `_`.
fn is_field(word: &str) -> bool {
    word.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && word.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// The `macro` check, on the tree of a text that parses.
fn macro_fault(text: &str) -> Option<String> {
    let alone = |search: &SyntaxNode| {
        let mut tokens = search
            .descendants_with_tokens()
            .filter_map(NodeOrToken::into_token)
            .map(|token| token.kind())
            .filter(|kind| !matches!(kind, SyntaxKind::WHITESPACE | SyntaxKind::COMMENT));
        tokens.next() == Some(SyntaxKind::MACRO_TOKEN) && tokens.next().is_none()
    };
    opentide_spl::syntax_tree(text)?
        .descendants()
        .filter(|node| node.kind() == SyntaxKind::BARE_SEARCH)
        .find(alone)
        .map(|search| format!("the macro {} alone reads as a search", search.text()))
}

/// `mvexpand`: `... | mvexpand x` has the findings of `... | mvexpand(x)`.
fn mvexpand_fault(text: &str) -> Option<String> {
    let (head, field) = text.rsplit_once(" | mvexpand ")?;
    // A name of `mvexpand` may start with a digit, as Splunk 10.6.1 takes it.
    if !is_field(field.trim_start_matches(|c: char| c.is_ascii_digit())) {
        return None;
    }
    let called = format!("{head} | mvexpand({field})");
    let (plain, again) = (sorted_codes(text), sorted_codes(&called));
    (plain != again)
        .then(|| format!("`mvexpand({field})` says {again:?}, `mvexpand {field}` {plain:?}"))
}

/// `prefix`: the last stage `| rename <name>= as <name>` has the syntax errors of the same
/// with no `=`.
fn prefix_fault(text: &str) -> Option<String> {
    let bare = prefix_bare(text)?;
    errors_differ(&errors(text), &errors(&bare))
}

/// `text`, ending in `| rename <name>= as <name>`, with no `=`.
fn prefix_bare(text: &str) -> Option<String> {
    let (head, stage) = text.rsplit_once("| rename ")?;
    let (field, new) = stage.split_once("= as ")?;
    let plain = |w: &str| !w.is_empty() && w.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    (plain(field) && plain(new)).then(|| format!("{head}| rename {field} as {new}"))
}

/// The fault of a text whose syntax errors (`said`) are not its plain twin's (`again`).
fn errors_differ(said: &[String], again: &[String]) -> Option<String> {
    (said != again).then(|| format!("the errors are {said:?}, and without the `=` {again:?}"))
}

/// The captures of the tokens of `text` from byte `from` on, each with its start less
/// `from`.
fn captures_after(text: &str, from: usize) -> Vec<(usize, String)> {
    opentide_spl::analyze(text)
        .tokens
        .into_iter()
        .filter(|t| t.span.start >= from)
        .map(|t| (t.span.start - from, t.capture))
        .collect()
}

/// Whether `args`, the end of `text`, has the captures it has in `{head}search {args}`,
/// when that parses: what `unknown` and `where` hold. `args` has no quote, backtick,
/// bracket, pipe or backslash. `only`, when given, keeps the tokens that start at those
/// offsets of `args`, and no other.
fn searched_fault(text: &str, head: &str, args: &str, only: Option<&[usize]>) -> Option<String> {
    if args.is_empty() || args.contains(['"', '\'', '`', '[', ']', '|', '\\']) {
        return None;
    }
    let searched = format!("{head}search {args}");
    if !errors(&searched).is_empty() {
        return None;
    }
    let at = text.len().checked_sub(args.len())?;
    let kept = |captures: Vec<(usize, String)>| -> Vec<(usize, String)> {
        captures
            .into_iter()
            .filter(|(at, _)| only.is_none_or(|only| only.contains(at)))
            .collect()
    };
    let (read, alone) = (
        kept(captures_after(text, at)),
        kept(captures_after(&searched, searched.len() - args.len())),
    );
    (read != alone).then(|| format!("they highlight {read:?}, and after `search` {alone:?}"))
}

/// The search's own forms written as a call, which it reads as no function: `TERM(x)`,
/// `CASE(x)`, `PREFIX(x)`, and the operators (`x IN(a)`).
const SEARCH_FORMS: [&str; 7] = ["TERM", "CASE", "PREFIX", "IN", "NOT", "AND", "OR"];

/// The offsets in `args` of the names of its calls with nothing in them, not even a blank (`now()`), but the
/// search's own forms ([`SEARCH_FORMS`]). A search reads those as one word. `f(x)` is a call to
/// an unknown command, and to a search the word `f` and a group (#5054).
fn calls(args: &str) -> Vec<usize> {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut out = Vec::new();
    for (open, _) in args.match_indices("()") {
        let before = args.get(..open).unwrap_or_default();
        let from = before.trim_end_matches(word).len();
        let name = before.get(from..).unwrap_or_default();
        let search = SEARCH_FORMS.iter().any(|f| name.eq_ignore_ascii_case(f));
        if is_field(name) && !search {
            out.push(from);
        }
    }
    out
}

/// `unknown`: in a text that parses, the last stage `| cmd args` of a command opentide does
/// not know, its arguments with a call (`now()`), highlights the names of its calls as
/// `| search args` does (the lexer's `call_words`): what the search's other words read
/// after an unknown command is not the call's to say.
fn unknown_fault(text: &str, diagnostics: &[Diagnostic], parses: bool) -> Option<String> {
    let (head, stage) = text.rsplit_once(" | ")?;
    let (command, args) = stage.split_once(' ')?;
    let unknown = diagnostics
        .iter()
        .any(|d| d.code == codes::SPL_UNKNOWN_COMMAND && covered(text, d).starts_with(command));
    let called = calls(args);
    if !parses || !unknown || called.is_empty() {
        return None;
    }
    searched_fault(text, &format!("{head} | "), args, Some(&called))
        .map(|fault| format!("`{command}`'s arguments: {fault}"))
}

/// `where`: the last stage `| tstats <aggregate> where args` or `| inputlookup <name>
/// where args`, with no `by` clause, highlights `args` as `| search args` does.
fn where_fault(text: &str) -> Option<String> {
    let (head, stage) = text.rsplit_once("| ")?;
    let mut words = stage.splitn(4, ' ');
    let (command, name, clause, args) =
        (words.next()?, words.next()?, words.next()?, words.next()?);
    let plain = !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    if !matches!(command, "tstats" | "inputlookup")
        || !plain
        || clause != "where"
        || args.split(BLANKS).any(|w| w.eq_ignore_ascii_case("by"))
    {
        return None;
    }
    searched_fault(text, &format!("{head}| "), args, None)
        .map(|fault| format!("after `{command}`'s `where`: {fault}"))
}

/// One sourcetype a base search names: its value, where it starts, and whether a `NOT`
/// takes it out.
#[derive(Debug, PartialEq, Eq)]
struct Named<'t> {
    value: &'t str,
    at: usize,
    negated: bool,
}

/// The words of a plain base search, each with its offset: `(`, `)` and `,` alone, any
/// other run of non-blank bytes one word.
fn words(base: &str) -> Vec<(usize, &str)> {
    let mut out = Vec::new();
    let mut from = None;
    for (at, c) in base.char_indices() {
        let single = matches!(c, '(' | ')' | ',');
        if (single || BLANKS.contains(&c))
            && let Some(start) = from.take()
        {
            out.extend(base.get(start..at).map(|w| (start, w)));
        }
        if single {
            out.extend(base.get(at..=at).map(|w| (at, w)));
        } else if !BLANKS.contains(&c) && from.is_none() {
            from = Some(at);
        }
    }
    if let Some(start) = from {
        out.extend(base.get(start..).map(|w| (start, w)));
    }
    out
}

/// Whether `value` is a plain sourcetype: letters, digits and `_`.
fn plain_value(value: &str) -> bool {
    !value.is_empty() && value.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// The sourcetypes a plain base search reads, by `sourcetype=X` and `sourcetype IN (X,
/// ...)`, `NOT` and groups: `None` for a text of another shape. A plain base search has
/// letters, digits, `_`, `=`, `,`, brackets and blanks, its first word is a `field=value`
/// term (`delta x=1` runs no search), its groups close, and each `NOT` (in upper case,
/// as Splunk's operator is written) is followed by a term or a group.
fn sourcetypes(text: &str) -> Option<Vec<Named<'_>>> {
    let base = text.split('|').next()?;
    let allowed = |c: char| c.is_ascii_alphanumeric() || "_=,()".contains(c) || BLANKS.contains(&c);
    let first = base.split(BLANKS).find(|w| !w.is_empty())?;
    let term = first
        .split_once('=')
        .is_some_and(|(field, value)| plain_value(field) && plain_value(value));
    if !base.chars().all(allowed) || !term {
        return None;
    }
    let words = words(base);
    let mut out = Vec::new();
    // Whether each open group is negated, the query's own first.
    let mut groups = vec![false];
    let mut not = false;
    let mut i = 0;
    while let Some(&(at, word)) = words.get(i) {
        i += 1;
        let negated = not || *groups.last()?;
        match word {
            // `NOT NOT a` and a `NOT` before a `)` or a `,`: shapes the scan and Splunk
            // may read apart.
            "NOT" if not => return None,
            // A `NOT` inside a negated group cancels the group's (`NOT (NOT a)` is `a`):
            // left to Splunk, as `NOT NOT` is.
            "NOT" if negated => return None,
            "NOT" => {
                not = true;
                continue;
            }
            "(" => groups.push(negated),
            ")" if not || groups.len() == 1 => return None,
            ")" => {
                groups.pop();
            }
            "sourcetype" => {
                // `sourcetype IN (a, b)`.
                let open = (words.get(i)?.1, words.get(i + 1)?.1);
                if open != ("IN", "(") {
                    return None;
                }
                i += 2;
                loop {
                    let &(at, value) = words.get(i)?;
                    if !plain_value(value) {
                        return None;
                    }
                    out.push(Named { value, at, negated });
                    i += 2;
                    match words.get(i - 1)?.1 {
                        "," => {}
                        ")" => break,
                        _ => return None,
                    }
                }
            }
            _ => {
                if let Some(value) = word.strip_prefix("sourcetype=") {
                    if !plain_value(value) {
                        return None;
                    }
                    let at = at + "sourcetype=".len();
                    out.push(Named { value, at, negated });
                } else if word.to_ascii_lowercase().contains("sourcetype")
                    || ["not", "in", ","]
                        .iter()
                        .any(|w| word.eq_ignore_ascii_case(w))
                {
                    return None;
                }
            }
        }
        not = false;
    }
    (groups.len() == 1 && !not).then_some(out)
}

/// `declared`: the module header's last check, on a text that parses.
fn declared_fault(text: &str, parses: bool) -> Option<String> {
    if !parses {
        return None;
    }
    let read = sourcetypes(text)?;
    if read.is_empty() {
        return None;
    }
    let found = {
        let _scope = scope_thread(Some(DeclaredDatasets::from_names([(
            "splunk",
            &[DECLARED][..],
        )])));
        opentide_spl::analyze(text).diagnostics
    };
    let told: Vec<usize> = found
        .iter()
        .filter(|d| d.code == codes::SPL_DATASET_NOT_DECLARED)
        .map(|d| start(text, d))
        .collect();
    read.iter().find_map(|named| told_fault(named, &told))
}

/// What is wrong in `told`, the offsets of the not-declared findings, about `named`: a
/// sourcetype other than the declared one, read and not taken out by a `NOT`, is told,
/// and no other is.
fn told_fault(named: &Named<'_>, told: &[usize]) -> Option<String> {
    let Named { value, at, negated } = *named;
    // Sourcetypes are matched ignoring case (`DatasetKind::Sourcetypes`).
    let declared = value.eq_ignore_ascii_case(DECLARED);
    match (told.contains(&at), negated, declared) {
        (true, true, _) => Some(format!(
            "the sourcetype `{value}` a NOT takes out is told it is not declared"
        )),
        (true, false, true) => Some(format!("the declared `{value}` is told it is not declared")),
        (false, false, false) => Some(format!(
            "the sourcetype `{value}` is not told it is not declared"
        )),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use opentide_core::ByteSpan;

    use super::*;

    fn analysis(text: &str) -> (Vec<Diagnostic>, Vec<HighlightToken>) {
        let found = opentide_spl::analyze(text);
        (found.diagnostics, found.tokens)
    }

    fn finding(text: &str, start: usize, end: usize, code: &str) -> Diagnostic {
        Diagnostic::warning(
            code,
            "x",
            LineIndex::new(text).range(ByteSpan::new(start, end)),
        )
    }

    /// The texts of the seeds this module adds to `seeds/spl`.
    const SEEDS: [&str; 26] = [
        "index=a | stats count | ",
        "index=a | join x [search b]",
        "NOT a=1",
        "*foo | head 1",
        "index=a | eval x=len(a)",
        "index=a | stats count",
        "index=a | fields a'b'",
        "index=a | rename a'b' as c",
        "| inputlookup a'b'",
        "==1",
        "index=a | mvexpand b",
        "sourcetype=fuzz_declared sourcetype=b sourcetype IN (c, fuzz_declared) | head 1",
        "index=a | foo now()",
        "| from datamodel",
        "index=a | table a'b'",
        "| tstats count where foo()",
        "| tstats count where TERM(a)",
        "| inputlookup x where foo()",
        "| tstats count from datamodel=Endpoint.Processes by Processes.process_name | stats count as Processes.proces_name",
        "index=a NOT sourcetype=b sourcetype=c",
        "index=a NOT (sourcetype IN (b) sourcetype=c)",
        "| tstats count where index=a by PREFIX(dst=) | rename dst= as dest",
        "index=a | stats count by a'b' | sort x",
        "index=a | mvexpand 1abc",
        "index=a | foo now() TERM(x)",
        "index=a NOT (NOT sourcetype=b)",
    ];

    /// The seed files hold these texts, behind the default mode and setting.
    #[test]
    fn the_seeds_are_the_files_and_pass() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("seeds/spl");
        let files: Vec<Vec<u8>> = std::fs::read_dir(&dir)
            .expect("seeds/spl")
            .map(|e| e.expect("an entry").path())
            .filter(|path| path.is_file())
            .map(|path| std::fs::read(path).expect("a seed"))
            .collect();
        for text in SEEDS {
            let mut bytes = vec![0u8; 4];
            bytes.extend_from_slice(text.as_bytes());
            assert!(files.contains(&bytes), "no seed file holds `{text}`");
            let (diagnostics, tokens) = analysis(text);
            exercise(text, &diagnostics, &tokens);
        }
    }

    /// #5978: a `|` inside a string or a comment starts no command, so the help there is
    /// not for the word after it. The next pipe the lexer reads is held all the same.
    #[test]
    fn signature_help_is_held_only_after_a_pipe() {
        for text in [
            "tTime max(\"| tstats \"",
            "eval x=\"| tstats \"",
            "eval x=1 ``` | tstats ```",
        ] {
            assert_eq!(signature_fault(text), None, "{text}");
        }
    }

    #[test]
    fn a_finding_covers_what_it_is_about() {
        let text = SEEDS[0];
        let (diagnostics, _) = analysis(text);
        assert_eq!(findings_fault(text, &diagnostics, true), None);
        let wrong = finding(text, 10, 15, codes::SPL_EMPTY_STAGE);
        assert!(findings_fault(text, &[wrong], false).is_some());
        let lone = finding("|", 0, 1, codes::SPL_EMPTY_STAGE);
        assert!(
            findings_fault("|", &[lone], false).is_some(),
            "a lone `|` follows no stage"
        );
        let text = SEEDS[2];
        assert_eq!(findings_fault(text, &analysis(text).0, true), None);
        assert!(
            findings_fault(text, &[finding(text, 0, 0, codes::SPL_LEADING_NOT)], true).is_some()
        );
        let text = SEEDS[3];
        assert_eq!(findings_fault(text, &analysis(text).0, true), None);
        assert!(findings_fault(text, &[finding(text, 7, 11, codes::SPL_WILDCARD)], true).is_some());
    }

    #[test]
    fn a_join_stage_is_told_it_truncates() {
        let text = SEEDS[1];
        assert_eq!(findings_fault(text, &analysis(text).0, true), None);
        assert!(findings_fault(text, &[], true).is_some(), "join not told");
        assert_eq!(
            findings_fault(text, &[], false),
            None,
            "a broken text is not held"
        );
        let upper = "index=a | JOIN x [search b]";
        assert_eq!(
            findings_fault(upper, &[], true),
            None,
            "not the lexer's join"
        );
        assert_eq!(
            stages("a | b [c | d] | e"),
            Some(vec!["a", "b [c | d]", "e"])
        );
        assert_eq!(stages("a | b \\| c"), None, "an escape is read past");
    }

    #[test]
    fn a_trailing_pipe_is_told_an_empty_stage() {
        let text = SEEDS[0];
        let at = text.len() - 2;
        assert_eq!(trailing_fault(text, &analysis(text).0), None);
        assert!(trailing_fault(text, &[]).is_some(), "not told");
        let elsewhere = finding(text, 8, 9, codes::SPL_EMPTY_STAGE);
        assert!(
            trailing_fault(text, &[elsewhere]).is_some(),
            "told at another `|`"
        );
        let there = finding(text, at, at + 1, codes::SPL_EMPTY_STAGE);
        assert_eq!(trailing_fault(text, &[there]), None);
        assert_eq!(trailing_fault("index=a | stats count", &[]), None);
        assert_eq!(trailing_fault("index=a \"|", &[]), None, "a quote");
        assert_eq!(trailing_fault("index=a \\|", &[]), None, "an escape");
        assert!(findings_fault(text, &[], true).is_some());
        assert_eq!(findings_fault(text, &[], false), None, "a broken text");
    }

    #[test]
    fn a_leading_not_and_a_leading_wildcard_are_said() {
        assert!(said_fault("NOT a=1", &[]).is_some());
        assert!(said_fault("*foo | head 1", &[]).is_some());
        assert_eq!(said_fault("index=a *foo", &[]), None, "narrowed");
        assert_eq!(said_fault("*foo TERM(a)", &[]), None, "narrowed");
        assert_eq!(said_fault("a=1 NOT b=2", &[]), None);
        assert_eq!(said_fault("not a=1", &[]), None, "not Splunk's NOT");
        assert_eq!(said_fault("NOT\u{a0}a=1", &[]), None, "one word");
        assert_eq!(said_fault("*f-o", &[]), None, "not a plain word");
        assert_eq!(said_fault("NOT a=1", &analysis("NOT a=1").0), None);
        let wild = "*foo | head 1";
        assert_eq!(said_fault(wild, &analysis(wild).0), None);
    }

    #[test]
    fn the_name_an_as_gives_is_no_near_miss() {
        let text = SEEDS[18];
        let (diagnostics, _) = analysis(text);
        assert_eq!(named_fault(text, &diagnostics, true), None);
        let name = text.rfind("Processes.proces_name").expect("the name");
        let wrong = finding(text, name, text.len(), codes::SPL_UNKNOWN_DATAMODEL_FIELD);
        assert!(named_fault(text, std::slice::from_ref(&wrong), true).is_some());
        assert_eq!(named_fault(text, &[wrong], false), None, "a broken text");
        let other = finding(text, name, text.len(), codes::SPL_WILDCARD);
        assert_eq!(named_fault(text, &[other], true), None, "another code");
        let by = text.replace(" as ", " by ");
        // After `by` the name is read, and the near miss told.
        let (said, _) = analysis(&by);
        assert!(
            said.iter()
                .any(|d| d.code == codes::SPL_UNKNOWN_DATAMODEL_FIELD),
            "{said:?}"
        );
        assert_eq!(named_fault(&by, &said, true), None);
        let field = finding(&by, name, by.len(), codes::SPL_UNKNOWN_DATAMODEL_FIELD);
        assert_eq!(named_fault(&by, &[field], true), None, "after `by`");
        let alias = text.replace(" as ", " alias ");
        let at = name + 3;
        let field = finding(&alias, at, alias.len(), codes::SPL_UNKNOWN_DATAMODEL_FIELD);
        assert_eq!(
            named_fault(&alias, &[field], true),
            None,
            "a word ending in as"
        );
        let glued = text.replace(" as Processes", " asProcesses");
        let at = name - 1;
        let field = finding(&glued, at, glued.len(), codes::SPL_UNKNOWN_DATAMODEL_FIELD);
        assert_eq!(
            named_fault(&glued, &[field], true),
            None,
            "no blank after as"
        );
    }

    #[test]
    fn hover_names_something_and_signature_help_describes_the_command() {
        let text = SEEDS[4];
        assert_eq!(hover_fault(text, &analysis(text).1), None);
        assert_eq!(signature_fault(SEEDS[5]), None);
        assert_eq!(
            description("**stats** (x)\n\nAggregate.\n\n[l](u)"),
            Some("Aggregate.")
        );
        assert_eq!(description("**stats** (x)\n\n[l](u)"), None);
    }

    #[test]
    fn a_quote_ends_a_name_and_the_other_shapes_hold() {
        for text in SEEDS[6..9].iter().chain(&[SEEDS[14]]) {
            assert_eq!(quote_fault(text), None, "{text}");
        }
        assert_eq!(
            quote_fault("index=a | eval x='b'"),
            None,
            "eval is not held"
        );
        // A quote of an earlier stage is another command's: the texts pass, and the check
        // holds none of them.
        for text in [
            "index=a | stats count by a'b' | sort x",
            "index=a | stats count as c'd' | table c",
            "index=a | stats count as c'd' | sort c'd'",
        ] {
            assert_eq!(quote_fault(text), None, "{text}");
            let (diagnostics, tokens) = analysis(text);
            exercise(text, &diagnostics, &tokens);
        }
        assert_eq!(
            quote_fault("index=a | fields a'b'| x"),
            None,
            "a `|` in the stage"
        );
        assert_eq!(quote_fault("index=a | fields a'b'c'"), None, "three quotes");
        // The quote held is the last stage's: in a text with a quote nowhere else, a space
        // before it changes no error.
        let later = "index=a | stats count | sort x | fields a'b'";
        assert_eq!(quote_fault(later), None);
        assert_eq!(
            errors(later),
            errors("index=a | stats count | sort x | fields a 'b'")
        );
        assert_eq!(search_fault("==1", &[]), None);
        let error = finding("==1", 0, 2, codes::SPL_PARSE_ERROR);
        assert!(search_fault("==1", std::slice::from_ref(&error)).is_some());
        assert_eq!(search_fault("a==1", &[error]), None);
        assert_eq!(mvexpand_fault(SEEDS[10]), None);
        let digit = "index=a | mvexpand 1abc";
        assert_eq!(mvexpand_fault(digit), None);
        let (diagnostics, tokens) = analysis(digit);
        exercise(digit, &diagnostics, &tokens);
        assert_eq!(errors("index=a | mvexpand(1abc)"), Vec::<String>::new());
        assert_eq!(mvexpand_fault("index=a | mvexpand _b1"), None);
        assert!(is_field("_b1") && is_field("a") && is_field("B_2"));
        assert!(!is_field("1abc") && !is_field("") && !is_field("a-b"));
        assert_eq!(prefix_fault(SEEDS[21]), None);
        assert_eq!(errors(SEEDS[21]), Vec::<String>::new());
        assert_eq!(
            prefix_bare(SEEDS[21]).as_deref(),
            Some("| tstats count where index=a by PREFIX(dst=) | rename dst as dest")
        );
        assert_eq!(
            prefix_bare("| rename dst= as (d)"),
            None,
            "not a plain name"
        );
        assert_eq!(prefix_bare("| rename dst as d"), None, "no `=`");
        let error = vec!["SPL syntax error".to_owned()];
        assert!(errors_differ(&error, &[]).is_some());
        assert_eq!(errors_differ(&error, &error), None);
    }

    #[test]
    fn an_unknown_command_reads_search_words() {
        let text = SEEDS[12];
        let (diagnostics, _) = analysis(text);
        assert_eq!(unknown_fault(text, &diagnostics, true), None);
        assert_eq!(
            unknown_fault("index=a | stats now()", &[], true),
            None,
            "a known command"
        );
        // `eval` reads `now()` as a call, not as a search word.
        let eval = "index=a | eval now()";
        let told = finding(eval, 10, 14, codes::SPL_UNKNOWN_COMMAND);
        assert!(unknown_fault(eval, std::slice::from_ref(&told), true).is_some());
        assert_eq!(unknown_fault(eval, &[told], false), None, "a broken text");
        let nothing = "index=a | eval x";
        let told = finding(nothing, 10, 14, codes::SPL_UNKNOWN_COMMAND);
        assert_eq!(unknown_fault(nothing, &[told], true), None, "no call");
    }

    /// What the search reads otherwise after an unknown command is not held: only the
    /// names of the calls.
    #[test]
    fn an_unknown_command_holds_only_its_calls() {
        for text in [
            "index=a | foo now() TERM(x)",
            "index=a | foo now() CASE(x)",
            "index=a | foo now() PREFIX(x)",
            "index=a | foo now() x IN (a, b)",
            "index=a | foo now() x IN(a, b)",
            "index=a | foo now() x==1",
        ] {
            let (diagnostics, tokens) = analysis(text);
            let parses = !syntax_error(&diagnostics);
            assert_eq!(unknown_fault(text, &diagnostics, parses), None, "{text}");
            exercise(text, &diagnostics, &tokens);
        }
        assert!(syntax_error(&analysis("index=a | foo now() x==1").0));
        assert_eq!(calls("now() x"), [0]);
        assert_eq!(
            calls("a b() d_1 () f(g())"),
            [2, 15],
            "a call holds nothing"
        );
        assert_eq!(calls("b(c) f(g(h))"), Vec::<usize>::new());
        assert_eq!(
            calls("TERM(x) case(x) Prefix(x) x IN(a) NOT(b) AND(c) or(d)"),
            Vec::<usize>::new(),
            "the search's own forms"
        );
        assert_eq!(
            calls("1a() _b()"),
            [5],
            "a name starts with a letter or `_`"
        );
        assert_eq!(calls("x"), Vec::<usize>::new());
        // `stats` reads `foo` as a call and `x` as a field: only `foo` is held.
        assert!(searched_fault("| stats foo() x", "| ", "foo() x", Some(&[0])).is_some());
        assert_eq!(
            searched_fault("| stats a foo()", "| ", "a foo()", Some(&[9])),
            None,
            "no token there"
        );
    }

    #[test]
    fn a_where_of_tstats_and_inputlookup_reads_a_search() {
        for text in &SEEDS[15..18] {
            assert_eq!(where_fault(text), None, "{text}");
        }
        // `stats` reads `foo()` as a call, not as a search word.
        assert!(searched_fault("| stats foo()", "| ", "foo()", None).is_some());
        assert_eq!(
            searched_fault("| stats foo(", "| ", "foo(", None),
            None,
            "`| search foo(` does not parse"
        );
        assert_eq!(
            where_fault("| stats count where foo()"),
            None,
            "another command"
        );
        assert_eq!(
            where_fault("| tstats count where a by b"),
            None,
            "a by clause"
        );
        assert_eq!(
            where_fault("| tstats a-b where a"),
            None,
            "not a plain name"
        );
        assert_eq!(
            where_fault("| tstats count WHERE a"),
            None,
            "not the lexer's where"
        );
        assert_eq!(where_fault("| tstats count where a'b'"), None, "a quote");
    }

    #[test]
    fn the_words_of_a_base_search() {
        assert_eq!(
            words("a=1 (b,c)  NOT"),
            vec![
                (0, "a=1"),
                (4, "("),
                (5, "b"),
                (6, ","),
                (7, "c"),
                (8, ")"),
                (11, "NOT")
            ]
        );
        assert_eq!(words(""), Vec::<(usize, &str)>::new());
    }

    fn named(value: &str, at: usize, negated: bool) -> Named<'_> {
        Named { value, at, negated }
    }

    #[test]
    fn the_sourcetypes_a_base_search_reads() {
        assert_eq!(
            sourcetypes(SEEDS[11]),
            Some(vec![
                named("fuzz_declared", 11, false),
                named("b", 36, false),
                named("c", 53, false),
                named("fuzz_declared", 56, false),
            ])
        );
        assert_eq!(
            sourcetypes(SEEDS[19]),
            Some(vec![named("b", 23, true), named("c", 36, false)])
        );
        assert_eq!(
            sourcetypes(SEEDS[20]),
            Some(vec![named("b", 28, true), named("c", 42, true)])
        );
        assert_eq!(
            sourcetypes("index=a (NOT sourcetype=b) sourcetype=c"),
            Some(vec![named("b", 24, true), named("c", 38, false)])
        );
        assert_eq!(
            sourcetypes("index=a NOT b sourcetype=c"),
            Some(vec![named("c", 25, false)]),
            "NOT takes the next term only"
        );
        assert_eq!(sourcetypes("index=a"), Some(vec![]));
        for (text, why) in [
            ("index=a not sourcetype=b", "not Splunk's NOT"),
            ("index=a NOT NOT sourcetype=b", "NOT NOT"),
            ("index=a NOT (NOT sourcetype=b)", "a NOT in a negated group"),
            (
                "index=a NOT (NOT (sourcetype=b))",
                "a NOT in a negated group",
            ),
            (
                "index=a NOT (a=1 NOT sourcetype=b)",
                "a NOT in a negated group",
            ),
            ("index=a NOT", "NOT at the end"),
            ("index=a (NOT) sourcetype=b", "NOT before a `)`"),
            ("index=a (sourcetype=b", "a group open"),
            ("index=a sourcetype=b)", "a group not open"),
            ("index=a sourcetype IN b", "no list"),
            ("index=a sourcetype in (b)", "not IN as written"),
            ("index=a sourcetype IN (b c)", "no comma"),
            ("index=a sourcetype IN (b,", "a list open"),
            ("index=a sourcetype=b-c", "not a plain value"),
            ("index=a sourcetype IN (b-c)", "not a plain value"),
            ("index=a sourcetype==b", "not `=`"),
            ("index=a SourceType=b", "another spelling"),
            ("index=a sourcetype = b", "a blank before `=`"),
            ("index=a , b", "a comma"),
            ("index=a sourcetype=\"b\"", "a quote"),
            ("delta sourcetype=a", "a command named first"),
            ("a- sourcetype=b", "not a term first"),
        ] {
            assert_eq!(sourcetypes(text), None, "{why}: {text}");
        }
    }

    /// A `\|` or `\[` is part of its word, so the `|` after it follows a stage (#5591).
    #[test]
    fn an_empty_stage_may_follow_an_escaped_pipe() {
        for text in ["\\||", "a \\[|", "\\\\\\||"] {
            let analyzed = opentide_spl::analyze(text);
            assert_eq!(
                findings_fault(text, &analyzed.diagnostics, false),
                None,
                "{text}"
            );
        }
        assert!(ends_with_an_opener("a |"));
        assert!(
            ends_with_an_opener("a \\\\|"),
            "the backslash is the escaped one"
        );
        assert!(ends_with_an_opener("a ["));
        assert!(!ends_with_an_opener("a \\|"));
    }

    #[test]
    fn a_sourcetype_not_declared_is_told_so() {
        for text in [SEEDS[11], SEEDS[19], SEEDS[20]] {
            assert_eq!(declared_fault(text, true), None, "{text}");
        }
        assert_eq!(declared_fault("index=a", true), None, "none read");
        for text in [
            "index=a NOT (NOT sourcetype=b)",
            "index=a NOT (NOT (sourcetype=b))",
        ] {
            assert_eq!(declared_fault(text, true), None, "{text}");
        }
        // A `NOT` in a group no `NOT` takes out is read.
        assert_eq!(
            sourcetypes("index=a (NOT sourcetype=b) (a=1 NOT sourcetype=c)"),
            Some(vec![named("b", 24, true), named("c", 47, true)])
        );
        assert_eq!(declared_fault(SEEDS[19], false), None, "a broken text");
    }

    /// Each half of `declared` fails on the answer it refuses.
    #[test]
    fn a_wrong_declaration_answer_is_refused() {
        let other = named("b", 8, false);
        assert_eq!(told_fault(&other, &[8]), None);
        assert!(told_fault(&other, &[]).is_some(), "another not told");
        assert!(told_fault(&other, &[9]).is_some(), "told elsewhere");
        let negated = named("b", 8, true);
        assert_eq!(told_fault(&negated, &[]), None);
        assert!(told_fault(&negated, &[8]).is_some(), "a negated one told");
        let declared = named(DECLARED, 8, false);
        assert_eq!(told_fault(&declared, &[]), None);
        assert!(told_fault(&declared, &[8]).is_some(), "the declared told");
        let shouted = named("FUZZ_DECLARED", 8, false);
        assert_eq!(told_fault(&shouted, &[]), None, "matched ignoring case");
        let both = named(DECLARED, 8, true);
        assert_eq!(told_fault(&both, &[]), None);
        assert!(told_fault(&both, &[8]).is_some());
    }
}
