//! SPL: what the analysis and the editor requests say, held to the text where
//! Splunk decides it (#3604). Each check holds of every input; the ones that read
//! a shape read one plain shape that parses:
//!
//! - `findings`: an empty-stage warning covers a `|` that follows a stage; a
//!   leading-`NOT` warning covers `NOT`; a wildcard warning covers a `*`; and each
//!   top-level `join` or `append` stage is told it truncates (Splunk's subsearch
//!   limit). And a plain base search that starts with `NOT`, or with a leading
//!   wildcard and nothing that narrows it, is told so.
//! - `hover`: an answer names something in bold.
//! - `signature`: the signature help of a command, when it has one, carries the
//!   description its hover gives.
//! - `quote`: in a command that takes names, a quote ends a word: a space before
//!   it changes no syntax error.
//! - `search`: a search term of an operator search does not have (`==`, `<>`,
//!   `=>`, `=<`, `!~`), a value and no field (`==1`) is no syntax error: Splunk
//!   accepts it (and it never matches: `spl_search_operator`).
//! - `mvexpand`: `mvexpand x` and `mvexpand(x)` read alike.
//! - `unknown`: a command opentide does not know reads its arguments as search
//!   words (`now()` is one): they highlight as after `search`.
//! - `declared`: with sourcetype `fuzz_declared` declared for Splunk
//!   (`visibility.toml`), each plain `sourcetype=X` and `sourcetype IN (X, ...)`
//!   of a plain base search (its first word a `field=value` term) with another
//!   `X` is told it is not declared, and
//!   `fuzz_declared` is not.

use opentide_analysis::HighlightToken;
use opentide_core::datasets::{DeclaredDatasets, scope_thread};
use opentide_core::{Diagnostic, LineIndex, codes};

use crate::known;

/// The sourcetype the `declared` check declares.
const DECLARED: &str = "fuzz_declared";

/// The checks of the module's header on the analysis of `text`.
pub fn exercise(text: &str, diagnostics: &[Diagnostic], tokens: &[HighlightToken]) {
    let parses = !syntax_error(diagnostics);
    let faults = [
        ("spl_findings", findings_fault(text, diagnostics, parses)),
        ("spl_hover", hover_fault(text, tokens)),
        ("spl_signature", signature_fault(text)),
        ("spl_quote", quote_fault(text)),
        ("spl_search", search_fault(text, diagnostics)),
        ("spl_mvexpand", mvexpand_fault(text)),
        ("spl_unknown", unknown_fault(text, diagnostics)),
        ("spl_declared", declared_fault(text)),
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

/// The text a finding covers.
fn covered<'t>(text: &'t str, d: &Diagnostic) -> &'t str {
    let lines = LineIndex::new(text);
    text.get(lines.offset(d.range.start)..lines.offset(d.range.end))
        .unwrap_or_default()
}

/// The top-level stages of `text`: split at `|` outside brackets, when it has no quote,
/// backtick or comment to read past; `None` otherwise.
fn stages(text: &str) -> Option<Vec<&str>> {
    if text.contains(['"', '\'', '`']) {
        return None;
    }
    let mut out = Vec::new();
    let (mut depth, mut start) = (0i32, 0usize);
    for (at, c) in text.char_indices() {
        match c {
            '[' | '(' => depth += 1,
            ']' | ')' => depth -= 1,
            '|' if depth == 0 => {
                out.push(text.get(start..at)?.trim());
                start = at + 1;
            }
            _ => {}
        }
    }
    out.push(text.get(start..)?.trim());
    Some(out)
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
            if what != "|" || before.is_empty() || before.ends_with(['|', '[']) {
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
    if let Some(fault) = said_fault(text, diagnostics) {
        return Some(fault);
    }
    let told: Vec<&str> = diagnostics
        .iter()
        .filter(|d| d.code == codes::SPL_SUBSEARCH_TRUNCATION)
        .map(|d| covered(text, d))
        .collect();
    for stage in stages(text)?.iter().skip(1) {
        let word = stage.split_whitespace().next().unwrap_or_default();
        if matches!(word.to_ascii_lowercase().as_str(), "join" | "append") && !told.contains(&word)
        {
            return Some(format!("the `{word}` stage is not told it truncates"));
        }
    }
    None
}

/// The positive half of `findings`: a base search that starts with `NOT` is told so, and
/// one that nothing narrows (no `index`, `sourcetype`, `source`, `host`, `TERM()` or
/// macro) and starts with a leading wildcard (`*foo`) is told it scans.
fn said_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let base = text.split('|').next()?.trim();
    let first = base.split_whitespace().next()?;
    let has = |code: &str| diagnostics.iter().any(|d| d.code == code);
    if first == "NOT" && base.len() > 4 && !has(codes::SPL_LEADING_NOT) {
        return Some("a base search that starts with NOT is not told so".to_owned());
    }
    let lower = base.to_ascii_lowercase();
    let narrowed = ["index", "sourcetype", "source", "host", "term("]
        .iter()
        .any(|w| lower.contains(w))
        || base.contains(['`', '"', '[', '(']);
    let leading = first.len() > 1
        && first.starts_with('*')
        && first
            .get(1..)
            .is_some_and(|w| w.chars().all(|c| c.is_ascii_alphanumeric()));
    (!narrowed && leading && !has(codes::SPL_WILDCARD)).then(|| {
        format!("the leading wildcard `{first}` of a search nothing narrows is not told it scans")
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
    let at = text.find("| ")? + 2;
    let rest = text.get(at..)?;
    let word = rest.split_whitespace().next()?;
    if !word.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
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

/// `quote`: `<command> ... a'b'` and the same with a space before the quote.
fn quote_fault(text: &str) -> Option<String> {
    let (_, stage) = text.rsplit_once("| ")?;
    let command = stage.split_whitespace().next()?;
    if !NAMES.contains(&command)
        || text.contains(['"', '`', '['])
        || text.matches('\'').count() != 2
    {
        return None;
    }
    let quote = text.find('\'')?;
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

/// `mvexpand`: `... | mvexpand x` has the findings of `... | mvexpand(x)`.
fn mvexpand_fault(text: &str) -> Option<String> {
    let (head, field) = text.rsplit_once(" | mvexpand ")?;
    if !field.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') || field.is_empty() {
        return None;
    }
    let called = format!("{head} | mvexpand({field})");
    let (plain, again) = (sorted_codes(text), sorted_codes(&called));
    (plain != again)
        .then(|| format!("`mvexpand({field})` says {again:?}, `mvexpand {field}` {plain:?}"))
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

/// `unknown`: the last stage `| cmd args` of a command opentide does not know, its
/// arguments with a call (`now()`), highlights its arguments as `| search args` does.
fn unknown_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let (head, stage) = text.rsplit_once(" | ")?;
    let (command, args) = stage.split_once(' ')?;
    let unknown = diagnostics
        .iter()
        .any(|d| d.code == codes::SPL_UNKNOWN_COMMAND && covered(text, d).starts_with(command));
    if !unknown || !args.contains("()") || args.contains(['"', '\'', '`', '[', '|']) {
        return None;
    }
    let searched = format!("{head} | search {args}");
    let at = text.len() - args.len();
    let (read, alone) = (
        captures_after(text, at),
        captures_after(&searched, searched.len() - args.len()),
    );
    (read != alone).then(|| {
        format!("`{command}`'s arguments highlight {read:?}, and after `search` {alone:?}")
    })
}

/// The sourcetypes a plain base search reads, by `sourcetype=X` and `sourcetype IN (X,
/// ...)`, not negated: `None` for a text of another shape.
fn sourcetypes(text: &str) -> Option<Vec<&str>> {
    let base = text.split('|').next()?.trim();
    // A search, not a command named first (`delta x=1` runs no search): its first word
    // is a `field=value` term.
    let search = base
        .split_whitespace()
        .next()
        .is_some_and(|w| w.contains('='));
    if !search
        || base.contains(['"', '\'', '`', '[', '!', '*'])
        || base.to_ascii_lowercase().contains("not")
    {
        return None;
    }
    let mut out = Vec::new();
    let mut rest = base;
    while let Some(at) = rest.find("sourcetype") {
        let after = rest.get(at + "sourcetype".len()..)?;
        if let Some(value) = after.strip_prefix('=') {
            let end = value
                .find(|c: char| c.is_whitespace() || c == ')')
                .unwrap_or(value.len());
            out.push(value.get(..end)?);
        } else if let Some(list) = after.strip_prefix(" IN (") {
            let (items, _) = list.split_once(')')?;
            out.extend(items.split(',').map(str::trim));
        }
        rest = after;
    }
    out.iter()
        .all(|v| !v.is_empty() && v.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
        .then_some(out)
}

/// `declared`: the module header's last check.
fn declared_fault(text: &str) -> Option<String> {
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
    let told: Vec<&str> = found
        .iter()
        .filter(|d| d.code == codes::SPL_DATASET_NOT_DECLARED)
        .map(|d| covered(text, d))
        .collect();
    for value in read {
        let said = told.contains(&value);
        if value == DECLARED && said {
            return Some(format!("the declared `{value}` is told it is not declared"));
        }
        if value != DECLARED && !said {
            return Some(format!(
                "the sourcetype `{value}` is not told it is not declared"
            ));
        }
    }
    None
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
    pub(super) const SEEDS: [&str; 13] = [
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
    ];

    #[test]
    fn the_seeds_pass() {
        for text in SEEDS.iter().chain(&["| from datamodel"]) {
            let (diagnostics, tokens) = analysis(text);
            exercise(text, &diagnostics, &tokens);
        }
    }

    #[test]
    fn a_finding_covers_what_it_is_about() {
        let text = SEEDS[0];
        let (diagnostics, _) = analysis(text);
        assert_eq!(findings_fault(text, &diagnostics, true), None);
        let wrong = finding(text, 10, 15, codes::SPL_EMPTY_STAGE);
        assert!(findings_fault(text, &[wrong], true).is_some());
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
        let text = SEEDS[1];
        assert_eq!(findings_fault(text, &analysis(text).0, true), None);
        assert!(findings_fault(text, &[], true).is_some(), "join not told");
        assert_eq!(
            findings_fault(text, &[], false),
            None,
            "a broken text is not held"
        );
        assert_eq!(
            stages("a | b [c | d] | e"),
            Some(vec!["a", "b [c | d]", "e"])
        );
        // The positive half: NOT and a leading wildcard are said.
        assert!(said_fault("NOT a=1", &[]).is_some());
        assert!(said_fault("*foo | head 1", &[]).is_some());
        assert_eq!(said_fault("index=a *foo", &[]), None, "narrowed");
        assert_eq!(said_fault("a=1 NOT b=2", &[]), None);
        assert_eq!(said_fault("NOT a=1", &analysis("NOT a=1").0), None);
        let wild = "*foo | head 1";
        assert_eq!(said_fault(wild, &analysis(wild).0), None);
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
        for text in &SEEDS[6..9] {
            assert_eq!(quote_fault(text), None, "{text}");
        }
        assert_eq!(
            quote_fault("index=a | eval x='b'"),
            None,
            "eval is not held"
        );
        assert_eq!(search_fault("==1", &[]), None);
        let error = finding("==1", 0, 2, codes::SPL_PARSE_ERROR);
        assert!(search_fault("==1", &[error.clone()]).is_some());
        assert_eq!(search_fault("a==1", &[error]), None);
        assert_eq!(mvexpand_fault(SEEDS[10]), None);
    }

    #[test]
    fn an_unknown_command_reads_search_words() {
        let text = "index=a | foo now()";
        let (diagnostics, _) = analysis(text);
        assert_eq!(unknown_fault(text, &diagnostics), None);
        assert_eq!(
            unknown_fault("index=a | stats now()", &[]),
            None,
            "a known command"
        );
    }

    #[test]
    fn a_sourcetype_not_declared_is_told_so() {
        let text = SEEDS[11];
        assert_eq!(
            sourcetypes(text),
            Some(vec!["fuzz_declared", "b", "c", "fuzz_declared"])
        );
        assert_eq!(declared_fault(text), None);
        assert_eq!(sourcetypes("NOT sourcetype=a"), None);
        assert_eq!(sourcetypes("index=a"), Some(vec![]));
        assert_eq!(
            sourcetypes("delta sourcetype=a"),
            None,
            "a command named first"
        );
    }
}
