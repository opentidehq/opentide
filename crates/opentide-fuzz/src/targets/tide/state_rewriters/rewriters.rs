//! `rewriters` (#2776): the functions that take a query and write another.
//!
//! The input is `<mode byte><limit byte><rest>`; the mode (the byte modulo 10)
//! says which function the rest goes through, the limit byte which limit it
//! is given ([`LIMITS`]):
//!
//! | mode | the rest | what runs |
//! |------|----------|-----------|
//! | 0 to 3 | a query | `kql_with_limit`, `cql_with_limit`, `esql_with_limit`, `powerquery_with_limit` |
//! | 4 | a query | `spl_search` |
//! | 5 | a text | `mask_query` |
//! | 6 | a text | `parse_telemetry_query` |
//! | 7 | bytes a generator turns into a query of one dialect | the dialect's limit rewriter |
//! | 8 | bytes a generator turns into exclusions | `compile_kql_query` |
//! | 9 | `query \0 exclusion \0 let name \0 let value` | `compile_kql_query`, with one exclusion that sets one string |
//!
//! What each checks: what a limit rewriter writes parses when the query did, and
//! gets no second limit when it is written again (the limit appears once); a
//! mask is a mask (as long as the text, a byte kept or blanked, and masking
//! more only blanks more); a telemetry query that reads is written again as
//! the query it was read as; a compiled query holds the query, each let once
//! and only the exclusions of its tenant, and parses when the pieces do.

use arbitrary::Unstructured;
use opentide_analysis::LanguageId;
use opentide_connectors::connector::kql_with_limit;
use opentide_connectors::crowdstrike::cql_with_limit;
use opentide_connectors::elastic::{esql_with_limit, mask_query};
use opentide_connectors::harfanglab::{TELEMETRY_SOURCES, parse_telemetry_query};
use opentide_connectors::sentinel_one::powerquery_with_limit;
use opentide_connectors::splunk::spl_search;
use opentide_kql::{Exclusion, LetValue, compile_kql_query};

use crate::input::text;
use crate::known;
use crate::oracles;

/// The limits a rewriter is given: none, one, a few, many, and the largest.
const LIMITS: &[usize] = &[0, 1, 10, 1000, usize::MAX];

/// The most a query of an input may be: more only slows a run.
const MAX_TEXT: usize = 8 * 1024;

/// A limit rewriter: the query, the limit, the rewritten query.
type Rewriter = fn(&str, usize) -> String;

pub(super) fn rewriters(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let mode = u.arbitrary::<u8>()? % 10;
    let limit = LIMITS[usize::from(u.arbitrary::<u8>()?) % LIMITS.len()];
    match mode {
        0 => limited(text(u), limit, kql_with_limit, Some(LanguageId::Kql)),
        1 => limited(text(u), limit, cql_with_limit, Some(LanguageId::Cql)),
        2 => limited(text(u), limit, esql_with_limit, Some(LanguageId::Esql)),
        3 => limited(text(u), limit, powerquery_with_limit, None),
        4 => splunk(text(u)),
        5 => mask(text(u)),
        6 => telemetry(text(u)),
        7 => {
            let (query, rewrite, language) = pipeline(u)?;
            limited(&query, limit, rewrite, language);
        }
        8 => compile(u)?,
        _ => compile_text(text(u)),
    }
    Ok(())
}

// ---- The limit rewriters ----

/// `query` through `rewrite`: the answer parses when the query did, and
/// writing it again adds no limit.
fn limited(query: &str, limit: usize, rewrite: Rewriter, language: Option<LanguageId>) {
    // A text with no code (blank, or only comments) is no query, and one that
    // ends in a pipe is not finished:
    // the CQL engine lets a trailing pipe by, and a limit after it is a
    // second pipe (the audit of `cql_with_limit` is #2813).
    if query.len() > MAX_TEXT
        || mask_query(query, true).trim().is_empty()
        || query.trim_end().ends_with('|')
    {
        return;
    }
    let once = rewrite(query, limit);
    // What the engine reads: its own text, or for a dialect with no engine
    // here one with no string or comment to hide a stage in.
    let balanced = ['\'', '"', '`']
        .iter()
        .all(|quote| query.matches(*quote).count() % 2 == 0)
        && query.matches("/*").count() == query.matches("*/").count();
    let well_formed = match language {
        Some(language) => balanced && oracles::syntax_errors(language, query).is_empty(),
        None => !query.contains(['\'', '"', '`', '/', '#']),
    };
    if let Some(language) = language
        && well_formed
    {
        // A control command (`.show tables`) is #2798: the engine rejects a
        // stage after it. The class is tolerated in random runs; the known
        // input is strict.
        if language == LanguageId::Kql
            && query.trim_start().starts_with('.')
            && !oracles::syntax_errors(language, &once).is_empty()
        {
            known::fail(
                "kql_control_command",
                &format!(
                    "kql_control_command: the engine does not parse the control command with a limit: {:?}",
                    once.escape_debug().to_string()
                ),
            );
            return;
        }
        oracles::reparses(language, &once);
    }
    // The limit appears: the query's own stage, or the one written. (Only
    // for a text the engine reads: what a lexer cannot read has no stages.)
    if well_formed {
        let stage = ["take", "limit", "head", "tail"]
            .iter()
            .any(|word| query.to_lowercase().contains(word));
        assert!(
            stage || once.contains(&limit.saturating_add(1).to_string()),
            "no limit in {once:?} for {query:?}"
        );
    }
    // The limit appears once: a query that has one is not given another. A
    // text that is no query (an unclosed string swallows what follows it)
    // has no stages to read.
    if well_formed {
        oracles::idempotent(|text: &String| rewrite(text, limit), &once);
    }
}

/// `spl_search`: a query that does not start with a command gets `search `;
/// the answer parses when the query did, and is not changed again.
fn splunk(query: &str) {
    if query.len() > MAX_TEXT || query.trim().is_empty() {
        return;
    }
    let once = spl_search(query);
    if oracles::syntax_errors(LanguageId::Spl, query).is_empty() {
        oracles::reparses(LanguageId::Spl, &once);
    }
    oracles::idempotent(|text: &String| spl_search(text), &once);
}

// ---- mask_query ----

/// A mask is as long as the text, keeps a byte or blanks it, never touches a
/// line break, is idempotent, and with `keep_strings` off blanks every byte
/// that it blanks with it on.
fn mask(query: &str) {
    if query.len() > MAX_TEXT {
        return;
    }
    let kept = mask_query(query, true);
    let blanked = mask_query(query, false);
    for (mask, name) in [(&kept, "keep_strings"), (&blanked, "no keep_strings")] {
        assert_eq!(
            mask.len(),
            query.len(),
            "{name}: the mask changed the length"
        );
        for (at, (was, now)) in query.bytes().zip(mask.bytes()).enumerate() {
            assert!(
                now == was || now == b' ',
                "{name}: byte {at} of {query:?} was {was:#x} and is {now:#x}"
            );
            if matches!(was, b'\n' | b'\r') {
                assert_eq!(now, was, "{name}: a line break at byte {at} was touched");
            }
        }
    }
    for (at, (keeps, blanks)) in kept.bytes().zip(blanked.bytes()).enumerate() {
        assert!(
            blanks == keeps || blanks == b' ',
            "masking strings changed byte {at} to {blanks:#x}, keeping them gave {keeps:#x}"
        );
    }
    oracles::idempotent(|text: &String| mask_query(text, false), &blanked);
}

// ---- parse_telemetry_query ----

/// `text` as one word of a shell: single-quoted, an apostrophe written
/// between double quotes.
fn quoted(text: &str) -> String {
    format!("'{}'", text.replace('\'', "'\"'\"'"))
}

/// A telemetry query that reads is a known source and filters of unique
/// fields; written again, word by word, it reads as itself.
fn telemetry(query: &str) {
    if query.len() > MAX_TEXT {
        return;
    }
    let Ok((source, filters)) = parse_telemetry_query(query) else {
        return;
    };
    assert!(
        TELEMETRY_SOURCES.iter().any(|(name, _)| *name == source),
        "{source:?} is no telemetry source"
    );
    let mut fields: Vec<&str> = filters.iter().map(|(field, _)| field.as_str()).collect();
    let count = fields.len();
    fields.sort_unstable();
    fields.dedup();
    assert_eq!(fields.len(), count, "a field twice in {filters:?}");
    assert!(fields.iter().all(|field| !field.is_empty()), "{filters:?}");
    let mut again = source.clone();
    for (field, value) in &filters {
        again.push(' ');
        again.push_str(&quoted(&format!("{field}={value}")));
    }
    assert_eq!(
        parse_telemetry_query(&again),
        Ok((source, filters)),
        "the query written again reads differently: {again:?}"
    );
}

// ---- A generated query of one dialect ----

/// What a generated query's pieces are drawn from, by dialect.
struct Dialect {
    language: Option<LanguageId>,
    rewrite: Rewriter,
    /// How a query starts.
    heads: &'static [&'static str],
    /// A stage, which may be the limit's own kind.
    stages: &'static [&'static str],
    /// What ends a query: a comment, a semicolon, space.
    tails: &'static [&'static str],
}

const COMMON_TAILS: &[&str] = &[
    "",
    " ",
    "\n",
    ";",
    " ;",
    "\n// a comment",
    "\n// | take 5",
    " // limit 3",
];

const KQL: Dialect = Dialect {
    language: Some(LanguageId::Kql),
    rewrite: kql_with_limit,
    heads: &["Event", "SecurityEvent", "DeviceProcessEvents"],
    stages: &[
        "| where EventID == 4688",
        "| where Name == \"| take 5\"",
        "| take 5",
        "| limit 7",
        "| take 5 // done",
        "| project A, B",
        "| summarize count() by A",
        "| TAKE 3",
    ],
    tails: COMMON_TAILS,
};

const CQL: Dialect = Dialect {
    language: Some(LanguageId::Cql),
    rewrite: cql_with_limit,
    heads: &[
        "#event_simpleName=ProcessRollup2",
        "*",
        "event_platform=Win",
    ],
    stages: &[
        "| head(10)",
        "| tail (5)",
        "| groupBy([aid])",
        "| ImageFileName=/cmd/i",
        "| select([aid, ImageFileName])",
        "| \"head(3)\" = x",
    ],
    tails: COMMON_TAILS,
};

const ESQL: Dialect = Dialect {
    language: Some(LanguageId::Esql),
    rewrite: esql_with_limit,
    heads: &["FROM logs-*", "FROM idx METADATA _id", "ROW a = 1"],
    stages: &[
        "| WHERE process.name == \"| LIMIT 5\"",
        "| LIMIT 5",
        "| limit 100",
        "| KEEP a, b",
        "| STATS c = COUNT(*) BY a",
        "| SORT a DESC",
        "| LIMIT 5 // done",
    ],
    tails: COMMON_TAILS,
};

const POWERQUERY: Dialect = Dialect {
    language: None,
    rewrite: powerquery_with_limit,
    heads: &[
        "event.type = 'Process Creation'",
        "src.process.name contains 'x'",
    ],
    stages: &[
        "| limit 10",
        "| columns a, b",
        "| group n = count() by a",
        "| sort -n",
        "| filter a = '| limit 5'",
    ],
    tails: COMMON_TAILS,
};

/// A query of a dialect from the bytes: a head, a few stages and a tail; and
/// the rewriter and language of that dialect.
fn pipeline(u: &mut Unstructured<'_>) -> arbitrary::Result<(String, Rewriter, Option<LanguageId>)> {
    let dialect = *u.choose(&[&KQL, &CQL, &ESQL, &POWERQUERY])?;
    let mut query = (*u.choose(dialect.heads)?).to_owned();
    for _ in 0..u.int_in_range(0..=4)? {
        query.push_str(if u.ratio(1, 4)? { "\n" } else { " " });
        query.push_str(u.choose(dialect.stages)?);
    }
    query.push_str(u.choose(dialect.tails)?);
    Ok((query, dialect.rewrite, dialect.language))
}

// ---- compile_kql_query ----

/// A query's tail, and a let's name and value.
const EXCLUSIONS: &[&str] = &["| where A != 1", "| where B !in (\"x\", \"y\")", "| take 5"];
const NAMES: &[&str] = &["a", "limit", "x_1", "b2"];
const STRINGS: &[&str] = &[
    "plain",
    "with space",
    "q\"uote",
    "back\\slash",
    "new\nline",
    "é",
];

/// `compile_kql_query` on a base query and exclusions of some tenants: each
/// let is written once, with the last value given; an exclusion of another
/// tenant is not in it; and it parses when the pieces do.
fn compile(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let base = *u.choose(&["Event | where A == 1", "T", "SecurityEvent\n| project A"])?;
    let tenants = ["prod", "dev"];
    let tenant = *u.choose(&tenants)?;
    let mut exclusions = Vec::new();
    for n in 0..u.int_in_range(0..=3)? {
        let mut lets = Vec::new();
        for _ in 0..u.int_in_range(0..=3)? {
            let value = match u.int_in_range(0..=3)? {
                0 => LetValue::Bool(u.arbitrary()?),
                1 => LetValue::Number(u.int_in_range(0..=999)?.to_string()),
                _ => LetValue::String((*u.choose(STRINGS)?).to_owned()),
            };
            lets.push(((*u.choose(NAMES)?).to_owned(), value));
        }
        // The marker names which exclusion a tail is, for the check below.
        let query = format!("{} // exclusion {n}", u.choose(EXCLUSIONS)?);
        let own = if u.ratio(1, 3)? {
            None
        } else {
            Some((*u.choose(&tenants)?).to_owned())
        };
        exclusions.push(Exclusion {
            tenant: own,
            query,
            lets,
        });
    }
    compiled(base, &exclusions, tenant);
    Ok(())
}

/// One exclusion that sets one string, from a text: the query, the
/// exclusion's stage, the let's name and its value, `\0`-separated.
fn compile_text(text: &str) {
    let mut parts = text.split('\0');
    let (Some(base), Some(query), Some(name), Some(value)) =
        (parts.next(), parts.next(), parts.next(), parts.next())
    else {
        return;
    };
    let is_name = name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !name.is_empty();
    if text.len() > MAX_TEXT || !is_name {
        return;
    }
    let exclusion = Exclusion {
        tenant: None,
        query: query.to_owned(),
        lets: vec![(name.to_owned(), LetValue::String(value.to_owned()))],
    };
    compiled(base, &[exclusion], "prod");
}

/// The compiled query holds the query, each let once, only the exclusions of
/// its tenant, and parses when the pieces do.
fn compiled(base: &str, exclusions: &[Exclusion], tenant: &str) {
    let out = compile_kql_query(base, exclusions, tenant);
    assert!(out.contains(base), "the query is not in the compiled one");
    let mut last = std::collections::BTreeSet::new();
    for exclusion in exclusions {
        let applies = exclusion.tenant.as_deref().is_none_or(|t| t == tenant);
        assert_eq!(
            out.contains(&exclusion.query),
            applies,
            "{exclusion:?} for {tenant}: wrong in\n{out}"
        );
        if applies {
            for (name, _) in &exclusion.lets {
                last.insert(name.as_str());
            }
        }
    }
    for name in &last {
        let lines = out
            .lines()
            .filter(|line| line.starts_with(&format!("let {name} = ")))
            .count();
        assert_eq!(lines, 1, "let {name} is written {lines} times in\n{out}");
    }
    // The pieces parse alone (an exclusion as a stage of a table), so the
    // whole does: the lets are values, the query and the tails follow them.
    let alone = exclusions
        .iter()
        .all(|e| oracles::syntax_errors(LanguageId::Kql, &format!("T\n{}", e.query)).is_empty());
    if alone && oracles::syntax_errors(LanguageId::Kql, base).is_empty() {
        // A string that holds a quote, a backslash or a line break is #2799:
        // it is written as it is. The class is tolerated in random runs; the
        // known input is strict.
        let unescaped = exclusions
            .iter()
            .filter(|e| e.tenant.as_deref().is_none_or(|t| t == tenant))
            .flat_map(|e| &e.lets)
            .any(|(_, value)| {
                matches!(value, LetValue::String(text) if text.contains(['"', '\\', '\n', '\r']))
            });
        if unescaped && !oracles::syntax_errors(LanguageId::Kql, &out).is_empty() {
            known::fail(
                "compile_let_string",
                &format!(
                    "compile_let_string: a string let is written as it is, and the query does not parse: {:?}",
                    out.escape_debug().to_string()
                ),
            );
            return;
        }
        oracles::reparses(LanguageId::Kql, &out);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_limit_is_added_once() {
        limited(
            "Event | where A == 1",
            10,
            kql_with_limit,
            Some(LanguageId::Kql),
        );
        limited("Event | take 5;", 10, kql_with_limit, Some(LanguageId::Kql));
    }

    #[test]
    fn a_telemetry_query_is_written_again_as_it_reads() {
        telemetry("processes name='a b' user=\"x'y\"");
        telemetry("DNS  q=1");
    }

    #[test]
    fn a_mask_is_a_mask() {
        mask("a \"b\" // c\n'd'");
    }

    #[test]
    fn a_word_is_quoted_for_a_shell() {
        assert_eq!(quoted("a'b"), "'a'\"'\"'b'");
    }
}
