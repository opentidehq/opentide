//! ES|QL: what the analysis and the editor requests say, held to the text where
//! Elasticsearch decides it (#3604). Each check holds of every input, and fails on
//! an engine that answers nothing or answers wrong:
//!
//! - `hover`: an answer names, in bold, a word the query has (a command of two
//!   words by its first; a function by its name or the alias written, `to_dbl`
//!   for `TO_DOUBLE`); one about a function is given only at a name a `(`
//!   follows, comments between allowed.
//! - `catalog`: the function (by its name or an alias) the bundled catalog's index
//!   gives a token is the one a scan of the same rows gives, which a catalog of a
//!   caller's own does.
//! - `completion`: after a query that parses (and has no block comment, which
//!   may still be open) and a new `|`, the commands are offered.
//! - `suggestion`: no finding suggests an empty text; an unknown command or
//!   function within one edit of one the completions offer (not the same name in
//!   another case: a command the stack lacks) is given a suggestion.
//! - `like`: in a text with no comment and no `?` parameter, a pattern finding is
//!   about a string after `LIKE` or `RLIKE`, not the operand before; and in one
//!   that also parses and names no unknown command, `x LIKE "<a \ not before *, ?
//!   or \>"` is one (Elasticsearch fails to compile such a pattern on every
//!   release).
//! - `metadata`: `FROM index | WHERE ...`, which aggregates nothing, is told it
//!   lacks `METADATA _id` (the Elastic Security advisory).
//! - `ecs`: `ecs_diagnostics`: `FROM i | WHERE f LIKE "p"` (or `RLIKE`) that
//!   parses, `f` a field ECS maps as no string, is a mismatch.
//! - `columns`: `output_columns` of a query that ends in `KEEP` of plain names is
//!   those names, as written (ES|QL's names are case-sensitive); of `ROW` names
//!   `| ENRICH p ON a WITH` names, each name defined in turn: a name defined again
//!   leaves its place and goes last, as Elasticsearch merges output attributes.
//! - `known`: `output_columns` is known, not given up on, where nothing can make it
//!   unknown: a `FROM` or `TS` that only commands which keep the columns open
//!   (`WHERE`, `LIMIT`, `LOOKUP JOIN`, `FORK`, ...) follow, and then a `KEEP` of
//!   plain names, gives those names; and any known columns, `RENAME`d on their
//!   first (a plain name) to a new one, are the same columns with the new name
//!   in its place.
//! - `depth`: in a text that parses and names no unknown command, a run of more
//!   than 300 `(` nests the expression that deep, and is said to (the parser's
//!   limit, 1,100, is a syntax error).
//! - `embedded`: the query inside `KQL("…")` or `QSTR("…")` has there what it has on
//!   its own (`super::embedded`).

use std::sync::LazyLock;

use opentide_analysis::HighlightToken;
use opentide_core::{CompletionKind, Diagnostic, LineIndex, codes};
use opentide_esql::{Catalog, SyntaxKind};

use crate::known;

/// The checks of the module's header on the analysis of `text`.
pub fn exercise(text: &str, diagnostics: &[Diagnostic], tokens: &[HighlightToken]) {
    let parses = !diagnostics
        .iter()
        .any(|d| d.code == codes::ESQL_PARSE_ERROR);
    let faults = [
        ("esql_hover", hover_fault(text, tokens)),
        ("esql_catalog", catalog_fault(text, tokens)),
        (
            "esql_completion",
            // Past a block comment the new stage may be inside one (Elasticsearch nests them).
            (parses && !text.contains("/*"))
                .then(|| completion_fault(text))
                .flatten(),
        ),
        ("esql_suggestion", suggestion_fault(diagnostics)),
        ("esql_like", like_fault(text, diagnostics, parses)),
        ("esql_metadata", metadata_fault(text, diagnostics)),
        (
            "esql_ecs",
            parses
                .then(|| ecs_fault(text, &opentide_esql::ecs_diagnostics(text)))
                .flatten(),
        ),
        (
            "esql_columns",
            columns_fault(text, opentide_esql::output_columns(text).as_deref()),
        ),
        (
            "esql_known",
            known_fault(text, opentide_esql::output_columns(text).as_deref()),
        ),
        ("esql_depth", depth_fault(text, diagnostics, parses)),
        ("esql_embedded", super::embedded::fault(text, diagnostics)),
    ];
    for (code, fault) in faults {
        if let Some(fault) = fault {
            known::fail(code, &format!("{code}: {fault}: `{}`", text.escape_debug()));
            return;
        }
    }
}

/// Whether `c` may be part of a name.
fn is_name(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '@' | '.')
}

/// What hover's `answer` at `offset` says wrong, if it does.
fn hover_answer_fault(text: &str, offset: usize, answer: &str) -> Option<String> {
    let first = answer.lines().next().unwrap_or_default();
    let named = first
        .strip_prefix("**")
        .and_then(|rest| rest.split_once("**"))
        .map(|(name, _)| name.trim_matches('`'));
    let Some(name) = named.filter(|n| !n.is_empty()) else {
        return Some(format!(
            "the answer `{}` names nothing in bold",
            answer.escape_debug()
        ));
    };
    // A command of two words (`LOOKUP JOIN`) is named by its first.
    let word = name.split_whitespace().next().unwrap_or(name);
    let rest = text.get(offset..).unwrap_or_default();
    let end = rest.find(|c: char| !is_name(c)).unwrap_or(rest.len());
    let at = rest.get(..end).unwrap_or_default();
    // A function is named by its row: `to_dbl` is `TO_DOUBLE`'s alias.
    let alias = opentide_esql::Catalog::cached()
        .function(at)
        .is_some_and(|f| f.name.eq_ignore_ascii_case(word));
    if !alias
        && !text
            .to_ascii_lowercase()
            .contains(&word.to_ascii_lowercase())
    {
        return Some(format!(
            "the answer names `{name}`, which the query does not have"
        ));
    }
    if first.ends_with("function)") {
        let next = rest.get(end..).and_then(past_trivia);
        if next.is_some_and(|next| !next.starts_with('(')) {
            return Some(format!(
                "a function's answer at byte {offset}, where no `(` follows"
            ));
        }
    }
    None
}

/// `text` past its leading white space and comments (`// ...` to the line's end, and
/// `/* ... */`, which nest); `None` when a block comment does not close.
fn past_trivia(mut text: &str) -> Option<&str> {
    loop {
        text = text.trim_start();
        if let Some(rest) = text.strip_prefix("//") {
            text = rest
                .find('\n')
                .map_or("", |n| rest.get(n..).unwrap_or_default());
        } else if let Some(mut rest) = text.strip_prefix("/*") {
            let mut depth = 1usize;
            while depth > 0 {
                let open = rest.find("/*");
                let close = rest.find("*/")?;
                if open.is_some_and(|o| o < close) {
                    depth += 1;
                    rest = rest.get(open? + 2..)?;
                } else {
                    depth -= 1;
                    rest = rest.get(close + 2..)?;
                }
            }
            text = rest;
        } else {
            return Some(text);
        }
    }
}

/// `hover`: [`hover_answer_fault`] at the start of each of the first tokens.
fn hover_fault(text: &str, tokens: &[HighlightToken]) -> Option<String> {
    tokens.iter().take(32).find_map(|t| {
        let answer = opentide_esql::hover(text, t.span.start)?;
        hover_answer_fault(text, t.span.start, &answer)
    })
}

/// `catalog`: the index and the scan give each of the first tokens the same function.
fn catalog_fault(text: &str, tokens: &[HighlightToken]) -> Option<String> {
    /// The bundled functions in a catalog that is not the bundled one, which scans them.
    static OWN: LazyLock<Catalog> = LazyLock::new(|| Catalog {
        commands: Vec::new(),
        functions: Catalog::cached().functions.clone(),
        operators: Vec::new(),
        types: Vec::new(),
        branches: Vec::new(),
    });
    tokens.iter().take(32).find_map(|t| {
        let word = text.get(t.span.start..t.span.end)?;
        let name = |catalog: &'static Catalog| catalog.function(word).map(|f| f.name.as_str());
        catalog_disagrees(word, name(Catalog::cached()), name(&OWN))
    })
}

/// What `indexed` and `scanned`, the functions the two lookups give `word`, say wrong, if they do.
fn catalog_disagrees(word: &str, indexed: Option<&str>, scanned: Option<&str>) -> Option<String> {
    (indexed != scanned).then(|| {
        format!("`{word}` is the function {indexed:?} by the index, {scanned:?} by the scan")
    })
}

/// The labels of the completions of `kind` at the end of `text`.
fn labels(text: &str, kind: CompletionKind) -> Vec<String> {
    opentide_esql::completions(text, text.len())
        .into_iter()
        .filter(|c| c.kind == kind)
        .map(|c| c.label)
        .collect()
}

/// `completion`: a new stage after a query that parses is offered commands.
fn completion_fault(text: &str) -> Option<String> {
    labels(&format!("{text}\n| "), CompletionKind::Command)
        .is_empty()
        .then(|| "no command is offered after a new `|`".to_owned())
}

/// The name a finding of an unknown command or function quotes first.
fn quoted(message: &str) -> Option<&str> {
    message
        .split_once('`')?
        .1
        .split_once('`')
        .map(|(name, _)| name)
}

/// `suggestion`: no empty suggestion, and one where the completions have a name one
/// edit away.
fn suggestion_fault(diagnostics: &[Diagnostic]) -> Option<String> {
    if let Some(d) = diagnostics
        .iter()
        .find(|d| d.suggestion.as_deref() == Some(""))
    {
        return Some(format!("`{}` suggests an empty text", d.code));
    }
    for d in diagnostics {
        let names = if d.code == codes::ESQL_UNKNOWN_COMMAND {
            labels("FROM a | ", CompletionKind::Command)
        } else if d.code == codes::ESQL_UNKNOWN_FUNCTION {
            labels("ROW x = ", CompletionKind::Function)
        } else {
            continue;
        };
        let Some(name) = quoted(&d.message) else {
            continue;
        };
        let near = opentide_core::suggest::closest_within(
            &name.to_ascii_lowercase(),
            names.iter().map(String::as_str),
            1,
        );
        // The same name in another case is a command this stack lacks, not a misspelling.
        let fold = opentide_core::suggest::fold;
        let misspelt = near.filter(|n| fold(n) != fold(name));
        if let Some(near) = misspelt.filter(|_| d.suggestion.is_none()) {
            return Some(format!(
                "`{name}` is one edit from `{near}`, and nothing is suggested"
            ));
        }
    }
    None
}

/// The value of an ES|QL string literal `"..."` with no quote inside, its `\\` read as a
/// backslash; `None` for any other text or escape.
fn string_value(literal: &str) -> Option<String> {
    let body = literal.strip_prefix('"')?.strip_suffix('"')?;
    if body.contains('"') {
        return None;
    }
    let mut out = String::new();
    let mut chars = body.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next()? {
                '\\' => out.push('\\'),
                _ => return None,
            }
        } else {
            out.push(c);
        }
    }
    Some(out)
}

/// Whether a `LIKE` pattern has a `\` before anything but `*`, `?` or `\`.
fn bad_like_escape(pattern: &str) -> bool {
    let mut chars = pattern.chars();
    while let Some(c) = chars.next() {
        if c == '\\' && !matches!(chars.next(), Some('*' | '?' | '\\')) {
            return true;
        }
    }
    false
}

/// `like`: in a text with no comment or `?` parameter to read past, each pattern finding
/// follows `LIKE` or `RLIKE`; and in one that also parses and names no unknown command
/// (whose words are no expression), the one literal after `LIKE` in a text with one,
/// whose value escapes something else, is a finding.
fn like_fault(text: &str, diagnostics: &[Diagnostic], parses: bool) -> Option<String> {
    if text.contains("//") || text.contains("/*") || text.contains('?') {
        return None;
    }
    let lines = LineIndex::new(text);
    let patterns: Vec<&Diagnostic> = diagnostics
        .iter()
        .filter(|d| d.code == codes::ESQL_PATTERN)
        .collect();
    for d in &patterns {
        let before = text
            .get(..lines.offset(d.range.start))
            .unwrap_or_default()
            .trim_end()
            .trim_end_matches(['(', ','])
            .trim_end()
            .to_ascii_lowercase();
        // In a list (`LIKE ("a", "b")`) the strings before are patterns too.
        let listed = before.ends_with('"');
        if !(before.ends_with("like") || listed) {
            return Some(format!(
                "a pattern finding after `{}`",
                before
                    .chars()
                    .rev()
                    .take(12)
                    .collect::<String>()
                    .chars()
                    .rev()
                    .collect::<String>()
            ));
        }
    }
    let unknown = diagnostics
        .iter()
        .any(|d| d.code == codes::ESQL_UNKNOWN_COMMAND);
    if !parses || unknown {
        return None;
    }
    let lower = text.to_ascii_lowercase();
    if lower.matches(" like ").count() == 1
        && !lower.contains("rlike")
        && let Some(at) = lower.find(" like ")
    {
        let rest = text.get(at + " like ".len()..).unwrap_or_default();
        let literal = rest.split_whitespace().next().unwrap_or_default();
        if string_value(literal).is_some_and(|v| bad_like_escape(&v)) && patterns.is_empty() {
            return Some(format!(
                "the pattern {literal} escapes what LIKE does not, and is no finding"
            ));
        }
    }
    None
}

/// `metadata`: `FROM <one index> | WHERE <no pipe>` is told it lacks `METADATA _id`.
fn metadata_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let lower = text.trim().to_ascii_lowercase();
    let rest = lower.strip_prefix("from ")?;
    let (index, stage) = rest.split_once(" | where ")?;
    let plain = !index.is_empty()
        && index
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '*' | '_'))
        && !stage.contains(['|', '(', '"', '`', '/']);
    let said = diagnostics
        .iter()
        .any(|d| d.code == codes::ESQL_METADATA_ID);
    (plain && !said)
        .then(|| "a FROM with no METADATA _id and no aggregation is not told so".to_owned())
}

/// `ecs`: `FROM i | WHERE <field> LIKE "p"` (or `RLIKE`), the field one ECS maps as no
/// string, has a mismatch that names it.
fn ecs_fault(text: &str, found: &[Diagnostic]) -> Option<String> {
    // `FROM <index> | WHERE <field> LIKE "<pattern>"` and nothing else: a field of an
    // index (`ROW` reads none, `EVAL` makes new ones), one pattern, not a list.
    let words: Vec<&str> = text.split_whitespace().collect();
    let [from, index, "|", stage, field, op, pattern] = words.as_slice() else {
        return None;
    };
    let op = op.to_ascii_lowercase();
    if !from.eq_ignore_ascii_case("from")
        || !stage.eq_ignore_ascii_case("where")
        || index.contains(['(', ',', '"'])
        || !(op == "like" || op == "rlike")
        || !field.contains('.')
        || !field.chars().all(is_name)
        || !(pattern.len() >= 2 && pattern.starts_with('"') && pattern.ends_with('"'))
    {
        return None;
    }
    {
        let (value_type, _) = opentide_ecs::field_type(field)?;
        let named = found.iter().any(|d| {
            d.code == codes::ECS_TYPE_MISMATCH && d.message.starts_with(&format!("`{field}`"))
        });
        (value_type != opentide_ecs::ValueType::String && !named)
            .then(|| format!("`{field} {op}` on a {value_type:?} field is no mismatch"))
    }
}

/// The plain names of a comma list, when every item is one (no pattern, no quote).
fn plain_names(list: &str) -> Option<Vec<String>> {
    list.split(',')
        .map(|item| {
            let item = item.trim();
            (!item.is_empty()
                && item.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                && item.starts_with(|c: char| c.is_ascii_alphabetic()))
            .then(|| item.to_owned())
        })
        .collect()
}

/// `text` split at the first `keyword`, matched ignoring case as ES|QL's keywords are,
/// both sides as written.
fn split_keyword<'t>(text: &'t str, keyword: &str) -> Option<(&'t str, &'t str)> {
    // ASCII lower case keeps every byte where it was.
    let at = text.to_ascii_lowercase().find(keyword)?;
    Some((text.get(..at)?, text.get(at + keyword.len()..)?))
}

/// Defines `name` in `columns`: a name defined again leaves its place and goes last.
fn define(columns: &mut Vec<String>, name: String) {
    columns.retain(|c| *c != name);
    columns.push(name);
}

/// The columns `ROW a = 1, b = 2 | ENRICH p ON a WITH c, d = e` has: each name of the
/// row, then of the enrich, defined in turn; `None` for a text of another shape.
fn enriched(text: &str) -> Option<Vec<String>> {
    let text = text.trim();
    let (before, rest) = split_keyword(text, "row ")?;
    if !before.is_empty() {
        return None;
    }
    let (row, enrich) = split_keyword(rest, " | enrich ")?;
    let mut columns = Vec::new();
    for item in row.split(',') {
        let (name, value) = item.split_once('=')?;
        let value = value.trim();
        if value.is_empty() || !value.chars().all(|c| c.is_ascii_digit()) {
            return None;
        }
        for name in plain_names(name)? {
            define(&mut columns, name);
        }
    }
    let (_, with) = split_keyword(enrich, " with ")?;
    for item in with.split(',') {
        let name = item.split_once('=').map_or(item, |(new, _)| new);
        for name in plain_names(name)? {
            define(&mut columns, name);
        }
    }
    Some(columns)
}

/// `columns`: what `output_columns` gives for the two shapes of the module's header.
fn columns_fault(text: &str, output: Option<&[String]>) -> Option<String> {
    if let Some(expected) = enriched(text)
        && output != Some(expected.as_slice())
    {
        return Some(format!(
            "the columns are {output:?}, and the row and the enrich give {expected:?}"
        ));
    }
    if text.contains(['"', '`', '(', '/']) {
        return None;
    }
    // The last `| KEEP`, matched ignoring case; the names as written.
    let at = text.to_ascii_lowercase().rfind("| keep ")?;
    let names = plain_names(text.get(at + "| keep ".len()..)?)?;
    let distinct = names
        .iter()
        .enumerate()
        .all(|(i, n)| !names[..i].contains(n));
    (distinct && output.is_some_and(|cols| cols != names.as_slice())).then(|| {
        format!(
            "the columns after `KEEP {}` are {output:?}",
            names.join(", ")
        )
    })
}

/// The kinds of the commands of `text`'s query, when it parses.
fn commands(text: &str) -> Option<Vec<SyntaxKind>> {
    if opentide_esql::debug_kinds(text).0 {
        return None;
    }
    let root = opentide_esql::syntax_tree(text);
    let query = root.children().find(|n| n.kind() == SyntaxKind::QUERY)?;
    Some(query.children().map(|n| n.kind()).collect())
}

/// The commands that leave unknown columns unknown, whatever they say: they filter
/// rows or add columns the query text does not name (`columns.rs`, `apply`).
const OPEN: [SyntaxKind; 20] = [
    SyntaxKind::WHERE_COMMAND,
    SyntaxKind::SORT_COMMAND,
    SyntaxKind::LIMIT_COMMAND,
    SyntaxKind::SAMPLE_COMMAND,
    SyntaxKind::MV_EXPAND_COMMAND,
    SyntaxKind::DEDUP_COMMAND,
    SyntaxKind::FILL_NULL_COMMAND,
    SyntaxKind::JOIN_COMMAND,
    SyntaxKind::FORK_COMMAND,
    SyntaxKind::FUSE_COMMAND,
    SyntaxKind::URI_PARTS_COMMAND,
    SyntaxKind::REGISTERED_DOMAIN_COMMAND,
    SyntaxKind::USER_AGENT_COMMAND,
    SyntaxKind::IP_LOCATION_COMMAND,
    SyntaxKind::METRICS_INFO_COMMAND,
    SyntaxKind::TS_INFO_COMMAND,
    SyntaxKind::TS_COLLAPSE_COMMAND,
    SyntaxKind::MMR_COMMAND,
    SyntaxKind::HIGHLIGHT_COMMAND,
    SyntaxKind::DENSE_VECTOR_COMMAND,
];

/// `known`: columns the engine can know are known (the module's header).
fn known_fault(text: &str, output: Option<&[String]>) -> Option<String> {
    kept_fault(text, output).or_else(|| renamed_fault(text, output))
}

/// `known`, the `KEEP` after open commands.
fn kept_fault(text: &str, output: Option<&[String]>) -> Option<String> {
    if text.contains(['"', '`', '(', '/', '?']) {
        return None;
    }
    let kinds = commands(text)?;
    let (source, rest) = kinds.split_first()?;
    let (last, middle) = rest.split_last()?;
    if !matches!(source, SyntaxKind::FROM_COMMAND | SyntaxKind::TS_COMMAND)
        || *last != SyntaxKind::KEEP_COMMAND
        || !middle.iter().all(|kind| OPEN.contains(kind))
    {
        return None;
    }
    let at = text.to_ascii_lowercase().rfind("| keep ")?;
    let names = plain_names(text.get(at + "| keep ".len()..)?)?;
    let distinct = names
        .iter()
        .enumerate()
        .all(|(i, n)| !names[..i].contains(n));
    (distinct && output != Some(names.as_slice())).then(|| {
        format!(
            "the columns after `{kinds:?}`'s `KEEP {}` are {output:?}",
            names.join(", ")
        )
    })
}

/// `known`, the `RENAME` of the first of known columns.
fn renamed_fault(text: &str, output: Option<&[String]>) -> Option<String> {
    const NEW: &str = "zz_renamed";
    let columns = output?;
    let old = columns.first()?;
    if columns.iter().any(|c| c == NEW) || plain_names(old)? != [old.clone()] {
        return None;
    }
    let derived = format!("{text}\n| RENAME {old} AS {NEW}");
    if commands(&derived)?.last() != Some(&SyntaxKind::RENAME_COMMAND) {
        return None;
    }
    let mut expected = columns.to_vec();
    NEW.clone_into(&mut expected[0]);
    let got = opentide_esql::output_columns(&derived);
    (got.as_deref() != Some(expected.as_slice()))
        .then(|| format!("`RENAME {old} AS {NEW}` of {columns:?} gives {got:?}, not {expected:?}"))
}

/// The longest run of `(` in `text`, white space between them allowed, when it has no
/// string, comment or quoted name to read past.
fn paren_run(text: &str) -> usize {
    if text.contains(['"', '`', '/']) {
        return 0;
    }
    let (mut best, mut run) = (0usize, 0usize);
    for c in text.chars() {
        match c {
            '(' => {
                run += 1;
                best = best.max(run);
            }
            c if c.is_whitespace() => {}
            _ => run = 0,
        }
    }
    best
}

/// `depth`: in a text that parses and names no unknown command (whose words are no
/// expression), more than 300 `(` in a run is a depth finding of at least that depth.
fn depth_fault(text: &str, diagnostics: &[Diagnostic], parses: bool) -> Option<String> {
    let run = paren_run(text);
    let unknown = diagnostics
        .iter()
        .any(|d| d.code == codes::ESQL_UNKNOWN_COMMAND);
    if run <= 300 || !parses || unknown {
        return None;
    }
    let said = diagnostics
        .iter()
        .filter(|d| d.code == codes::ESQL_EXPRESSION_DEPTH)
        .filter_map(|d| {
            d.message
                .split_once("nest ")?
                .1
                .split_once(' ')?
                .0
                .parse::<usize>()
                .ok()
        })
        .max();
    said.is_none_or(|depth| depth < run)
        .then(|| format!("{run} `(` in a run, and the depth said is {said:?}"))
}

#[cfg(test)]
mod tests {
    use opentide_core::ByteSpan;

    use super::*;

    fn analysis(text: &str) -> (Vec<Diagnostic>, Vec<HighlightToken>) {
        let found = opentide_esql::analyze(text);
        (found.diagnostics, found.tokens)
    }

    fn finding(text: &str, start: usize, end: usize, code: &str, message: &str) -> Diagnostic {
        Diagnostic::error(
            code,
            message,
            LineIndex::new(text).range(ByteSpan::new(start, end)),
        )
    }

    /// The texts of the seeds this module adds to `seeds/esql`.
    pub(super) fn seeds() -> Vec<String> {
        let mut seeds: Vec<String> = [
            "ROW abs = 1 | EVAL b = abs(abs)",
            "FROM a | WHERE x == 1 AND y > 2",
            "FROM a | WEHRE x == 1",
            "ROW y = abss(1)",
            "ROW a = \"x\" | WHERE a LIKE \"b\\\\q\"",
            "ROW a = \"x\\\\q\" | WHERE \"x\\\\q\" LIKE \"b\"",
            "FROM logs-* | WHERE x > 1",
            "FROM logs-* | WHERE source.ip LIKE \"10.*\"",
            "FROM a | KEEP x, y",
            "ROW a = 1 | ENRICH p ON a WITH b",
        ]
        .iter()
        .map(|s| (*s).to_owned())
        .collect();
        seeds.push(format!("ROW a = {}1{}", "(".repeat(320), ")".repeat(320)));
        seeds
    }

    #[test]
    fn the_seeds_pass() {
        for text in seeds() {
            let (diagnostics, tokens) = analysis(&text);
            exercise(&text, &diagnostics, &tokens);
        }
    }

    #[test]
    fn the_index_and_the_scan_give_the_same_function() {
        // By its name, by an alias, and none.
        for text in ["ROW a = ABS(1)", "ROW a = to_dbl(1)", "ROW a = abss(1)"] {
            assert_eq!(catalog_fault(text, &analysis(text).1), None, "{text}");
        }
        assert_eq!(catalog_disagrees("abs", Some("abs"), Some("abs")), None);
        assert!(catalog_disagrees("abs", Some("abs"), None).is_some());
        assert!(catalog_disagrees("to_dbl", None, Some("to_double")).is_some());
    }

    #[test]
    fn a_hover_names_a_word_of_the_query_and_a_function_only_at_a_call() {
        let text = "ROW abs = 1 | EVAL b = abs(abs)";
        let function = "**ABS** (scalar function)\n\n```esql\nABS(number)\n```";
        assert_eq!(hover_answer_fault(text, 23, function), None, "at the call");
        assert!(
            hover_answer_fault(text, 4, function).is_some(),
            "at the column"
        );
        assert!(
            hover_answer_fault(text, 27, function).is_some(),
            "at the argument"
        );
        assert!(hover_answer_fault(text, 0, "xyzzy").is_some());
        assert!(hover_answer_fault(text, 0, "**`like`** (operator)").is_some());
        assert_eq!(
            hover_answer_fault("a == b", 2, "**`==`** (operator)\n\nEqual."),
            None
        );
        let lookup = "**LOOKUP JOIN** (processing command)";
        assert_eq!(hover_answer_fault("| lookup x", 2, lookup), None);
        let (_, tokens) = analysis(text);
        assert_eq!(hover_fault(text, &tokens), None);
        // A function by an alias: its row's name.
        let alias = "ROW a = to_dbl(1)";
        let double = "**TO_DOUBLE** (scalar function)";
        assert_eq!(hover_answer_fault(alias, 8, double), None);
        assert!(
            hover_answer_fault(alias, 4, double).is_some(),
            "not at the alias"
        );
        assert_eq!(hover_fault(alias, &analysis(alias).1), None);
        // A comment between the name and its `(`.
        let commented = "ROW a = abs /* c /* d */ */ (1) // e";
        let abs = "**ABS** (scalar function)";
        assert_eq!(hover_answer_fault(commented, 8, abs), None);
        assert_eq!(hover_fault(commented, &analysis(commented).1), None);
        let line = "ROW a = abs // c\n(1)";
        assert_eq!(hover_answer_fault(line, 8, abs), None);
        let after = "ROW a = abs /* c */ + 1";
        assert!(
            hover_answer_fault(after, 8, abs).is_some(),
            "no `(` past the comment"
        );
        assert_eq!(past_trivia(" /* a */ x"), Some("x"));
        assert_eq!(past_trivia("/* a /* b */ c */x"), Some("x"));
        assert_eq!(past_trivia("// a\n x"), Some("x"));
        assert_eq!(past_trivia("// a"), Some(""));
        assert_eq!(past_trivia("/* a /* b */"), None, "open");
    }

    /// The texts the review found failing a correct engine: each passes every check.
    #[test]
    fn valid_texts_fail_no_check() {
        let mut texts: Vec<String> = [
            "FROM a | KEEP X, Y",
            "ROW A = 1 | ENRICH p ON A WITH B",
            "ROW a = 1, b = 2 | ENRICH p ON a WITH a",
            "ROW a = 1, a = 2 | ENRICH p ON a WITH b",
            "ROW a = to_dbl(1)",
            "ROW a = abs /* c */ (1)",
            "ROW a = 1 // x like \"b\\\\q\"",
            "FROM a | no_such_x like \"b\\\\q\"",
            "ROW a = \"x\" | WHERE a LIKE /* c */ \"b\\\\q\"",
            "ROW a = \"x\" | WHERE a LIKE (?p, \"b\\\\q\")",
            "FROM logs-* | WHERE source.ip LIKE \"a\"b\"",
            "FROM | | WHERE source.ip LIKE \"x\"",
        ]
        .iter()
        .map(|t| (*t).to_owned())
        .collect();
        texts.push(format!("ROW a = {}1{}", "(".repeat(1200), ")".repeat(1200)));
        texts.push(format!("FROM a | no_such_x {}", "(".repeat(320)));
        for text in &texts {
            let (diagnostics, tokens) = analysis(text);
            exercise(text, &diagnostics, &tokens);
        }
    }

    #[test]
    fn commands_are_offered_after_a_new_pipe() {
        assert_eq!(completion_fault("FROM a"), None);
        assert_eq!(completion_fault("ROW a = 1 // c"), None);
        assert!(!labels("FROM a | ", CompletionKind::Command).is_empty());
        assert!(labels("FROM a | ", CompletionKind::Plugin).is_empty());
    }

    #[test]
    fn a_name_one_edit_from_a_known_one_is_given_a_suggestion() {
        for text in [
            "FROM a | WEHRE x == 1",
            "ROW y = abss(1)",
            "FROM a | EVAL y = abss(x)",
        ] {
            let (diagnostics, _) = analysis(text);
            assert_eq!(suggestion_fault(&diagnostics), None, "{text}");
            let mut bare = diagnostics.clone();
            for d in &mut bare {
                d.suggestion = None;
            }
            assert!(suggestion_fault(&bare).is_some(), "{text}: {diagnostics:?}");
            let mut empty = diagnostics.clone();
            for d in &mut empty {
                d.suggestion = d.suggestion.as_ref().map(|_| String::new());
            }
            assert!(suggestion_fault(&empty).is_some(), "{text}");
        }
        // Far from every name: nothing to suggest.
        let (diagnostics, _) = analysis("FROM a | QQQQQQQQ x");
        assert_eq!(suggestion_fault(&diagnostics), None);
        assert_eq!(quoted("unknown ES|QL command `WHRE`; x"), Some("WHRE"));
        // The name in another case is no misspelling.
        let message = "unknown ES|QL command `wHeRe`";
        let unknown = finding("x", 0, 1, codes::ESQL_UNKNOWN_COMMAND, message);
        assert_eq!(suggestion_fault(&[unknown]), None);
    }

    #[test]
    fn a_pattern_finding_is_about_the_pattern() {
        let text = "ROW a = \"x\" | WHERE a LIKE \"b\\\\q\"";
        let (diagnostics, _) = analysis(text);
        assert!(diagnostics.iter().any(|d| d.code == codes::ESQL_PATTERN));
        assert_eq!(like_fault(text, &diagnostics, true), None);
        assert!(
            like_fault(text, &[], true).is_some(),
            "a bad escape and no finding"
        );
        assert_eq!(
            like_fault(text, &[], false),
            None,
            "a text that does not parse"
        );
        let unknown = finding(text, 0, 3, codes::ESQL_UNKNOWN_COMMAND, "unknown");
        assert_eq!(
            like_fault(text, &[unknown], true),
            None,
            "an unknown command"
        );
        // A finding over the operand, before the operator.
        let text = "ROW a = \"x\\\\q\" | WHERE \"x\\\\q\" LIKE \"b\"";
        assert_eq!(like_fault(text, &analysis(text).0, true), None);
        let operand = finding(text, 23, 29, codes::ESQL_PATTERN, "LIKE escapes only");
        assert!(like_fault(text, std::slice::from_ref(&operand), true).is_some());
        assert!(
            like_fault(text, &[operand], false).is_some(),
            "held whether or not the text parses"
        );
        // A list's patterns follow each other.
        let text = "ROW a = \"x\" | WHERE a LIKE (\"b\", \"c\\\\q\")";
        assert_eq!(like_fault(text, &analysis(text).0, true), None);
        // What precedes a finding is read past no comment and no parameter.
        let commented = "ROW a = \"x\" | WHERE a LIKE /* c */ \"b\\\\q\"";
        let at = commented.rfind('"').expect("a quote") - 5;
        let after = finding(
            commented,
            at,
            at + 6,
            codes::ESQL_PATTERN,
            "LIKE escapes only",
        );
        assert_eq!(like_fault(commented, &[after], true), None);
        assert_eq!(string_value("\"a\\\\b\"").as_deref(), Some("a\\b"));
        assert_eq!(string_value("\"a\\nb\""), None);
        assert!(bad_like_escape("a\\q") && !bad_like_escape("a\\*\\?\\\\"));
        assert!(bad_like_escape("a\\"));
    }

    #[test]
    fn a_from_with_no_metadata_and_no_aggregation_is_told_so() {
        let text = "FROM logs-* | WHERE x > 1";
        assert_eq!(metadata_fault(text, &analysis(text).0), None);
        assert!(metadata_fault(text, &[]).is_some());
        for other in [
            "FROM a | STATS c = COUNT(*)",
            "FROM a METADATA _id | WHERE x > 1",
            "ROW a = 1",
        ] {
            assert_eq!(metadata_fault(other, &[]), None, "{other}");
        }
    }

    #[test]
    fn like_on_a_field_that_is_no_string_is_a_mismatch() {
        let text = "FROM logs-* | WHERE source.ip LIKE \"10.*\"";
        let found = opentide_esql::ecs_diagnostics(text);
        assert_eq!(ecs_fault(text, &found), None);
        assert!(ecs_fault(text, &[]).is_some());
        assert_eq!(
            ecs_fault("FROM logs-* | WHERE process.name LIKE \"a*\"", &[]),
            None
        );
        assert_eq!(
            ecs_fault("ROW a = source.ip LIKE \"1*\"", &[]),
            None,
            "no index"
        );
        let list = "FROM logs-* | WHERE source.ip LIKE (\"1*\")";
        assert_eq!(ecs_fault(list, &[]), None, "a list");
    }

    /// The known-columns check passes the engine, fails an answer of none, and
    /// leaves what could be unknown alone.
    #[test]
    fn columns_the_engine_can_know_are_known() {
        let cols = |text: &str| opentide_esql::output_columns(text);
        for text in [
            "FROM a | LOOKUP JOIN b ON k | KEEP x, y",
            "FROM a | WHERE x > 1 | LIMIT 3 | KEEP x",
            "ROW a = 1, b = 2",
            "ROW a = 1, b = 2 | RENAME a AS c",
            "ROW a = 1 | RENAME a AS zz_renamed",
        ] {
            assert_eq!(known_fault(text, cols(text).as_deref()), None, "{text}");
        }
        let join = "FROM a | LOOKUP JOIN b ON k | KEEP x, y";
        assert!(known_fault(join, None).is_some(), "joined, then kept");
        let wrong = ["y".to_owned()];
        assert!(known_fault(join, Some(&wrong)).is_some());
        let row = "ROW a = 1, b = 2";
        assert!(known_fault(row, None).is_none(), "no columns, no rename");
        assert!(
            known_fault(row, Some(&["a".to_owned(), "b".to_owned()])).is_none(),
            "the row's columns, renamed by the engine"
        );
        // A rename of the columns is the columns, renamed: the engine passes it.
        let renamed = known_fault(row, cols(row).as_deref());
        assert_eq!(renamed, None);
        // After a command that closes the columns, the check stands aside.
        let stats = "FROM a | STATS c = COUNT(*) | KEEP z";
        assert_eq!(known_fault(stats, None), None);
    }

    #[test]
    fn the_columns_of_a_keep_and_an_enrich() {
        let keep = "FROM a | KEEP x, y";
        assert_eq!(
            columns_fault(keep, opentide_esql::output_columns(keep).as_deref()),
            None
        );
        let one = ["y".to_owned()];
        assert!(columns_fault(keep, Some(&one)).is_some());
        assert_eq!(columns_fault(keep, None), None, "unknown is not wrong");
        let enrich = "ROW a = 1 | ENRICH p ON a WITH b";
        assert_eq!(enriched(enrich), Some(vec!["a".to_owned(), "b".to_owned()]));
        assert_eq!(
            columns_fault(enrich, opentide_esql::output_columns(enrich).as_deref()),
            None
        );
        assert!(columns_fault(enrich, None).is_some());
        let v = |names: &[&str]| Some(names.iter().map(|n| (*n).to_owned()).collect::<Vec<_>>());
        // A name defined again goes last, as the engine's `define` and
        // Elasticsearch's merge of output attributes have it.
        assert_eq!(
            enriched("ROW a = 1, b = 2 | ENRICH p ON a WITH c = d, a"),
            v(&["b", "c", "a"])
        );
        for (text, columns) in [
            ("ROW a = 1, b = 2 | ENRICH p ON a WITH a", v(&["b", "a"])),
            ("ROW a = 1, a = 2 | ENRICH p ON a WITH b", v(&["a", "b"])),
            ("ROW A = 1 | ENRICH p ON A WITH B", v(&["A", "B"])),
            ("row a = 1 | enrich p on a with b", v(&["a", "b"])),
        ] {
            assert_eq!(enriched(text), columns, "{text}");
            assert_eq!(
                opentide_esql::output_columns(text),
                columns,
                "the engine: {text}"
            );
            assert_eq!(
                columns_fault(text, opentide_esql::output_columns(text).as_deref()),
                None,
                "{text}"
            );
        }
        assert_eq!(enriched("FROM a | ROW a = 1 | ENRICH p ON a WITH b"), None);
        // Names as written: ES|QL's are case-sensitive.
        let upper = "FROM a | KEEP X, Y";
        assert_eq!(opentide_esql::output_columns(upper), v(&["X", "Y"]));
        assert_eq!(
            columns_fault(upper, opentide_esql::output_columns(upper).as_deref()),
            None
        );
        let lower = ["x".to_owned(), "y".to_owned()];
        assert!(columns_fault(upper, Some(&lower)).is_some());
        assert_eq!(split_keyword("a | Keep b", "| keep "), Some(("a ", "b")));
        assert_eq!(split_keyword("a", "| keep "), None);
        assert_eq!(enriched("ROW a = \"x\" | ENRICH p ON a WITH b"), None);
        assert_eq!(
            plain_names("a, b"),
            Some(vec!["a".to_owned(), "b".to_owned()])
        );
        assert_eq!(plain_names("a, b*"), None);
    }

    #[test]
    fn a_deep_run_of_parentheses_is_said_to_be_deep() {
        let deep = format!("ROW a = {}1{}", "(".repeat(320), ")".repeat(320));
        assert_eq!(paren_run(&deep), 320);
        assert_eq!(depth_fault(&deep, &analysis(&deep).0, true), None);
        assert!(depth_fault(&deep, &[], true).is_some());
        assert_eq!(
            depth_fault(&deep, &[], false),
            None,
            "a text that does not parse"
        );
        let unknown = finding(&deep, 0, 3, codes::ESQL_UNKNOWN_COMMAND, "unknown");
        assert_eq!(
            depth_fault(&deep, &[unknown], true),
            None,
            "an unknown command"
        );
        let shallow = finding(
            &deep,
            0,
            1,
            codes::ESQL_EXPRESSION_DEPTH,
            "expressions nest 160 deep",
        );
        assert!(depth_fault(&deep, &[shallow], true).is_some());
        assert_eq!(paren_run("f( (a) )"), 2);
        assert_eq!(paren_run("\"((\""), 0);
    }
}
