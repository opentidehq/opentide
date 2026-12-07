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
        0 => limited(text(u), limit, Kind::Kql),
        1 => limited(text(u), limit, Kind::Cql),
        2 => limited(text(u), limit, Kind::Esql),
        3 => limited(text(u), limit, Kind::PowerQuery),
        4 => splunk(text(u)),
        5 => mask(text(u)),
        6 => telemetry(text(u)),
        7 => {
            let (query, kind) = pipeline(u)?;
            limited(&query, limit, kind);
        }
        8 => compile(u)?,
        _ => compile_text(text(u)),
    }
    Ok(())
}

// ---- The limit rewriters ----

/// The four dialects with a limit rewriter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Kql,
    Cql,
    Esql,
    PowerQuery,
}

impl Kind {
    fn rewrite(self) -> Rewriter {
        match self {
            Self::Kql => kql_with_limit,
            Self::Cql => cql_with_limit,
            Self::Esql => esql_with_limit,
            Self::PowerQuery => powerquery_with_limit,
        }
    }

    /// The engine that reads the dialect here, if there is one.
    fn language(self) -> Option<LanguageId> {
        match self {
            Self::Kql => Some(LanguageId::Kql),
            Self::Cql => Some(LanguageId::Cql),
            Self::Esql => Some(LanguageId::Esql),
            Self::PowerQuery => None,
        }
    }

    /// The query as the rewriter trims it. KQL's loses the `;` that ends it
    /// (and any that follow, white space or comments between), since a pipe
    /// after one starts a statement (#2983).
    fn trimmed(self, query: &str) -> String {
        match self {
            Self::Kql => {
                let text = query.trim_end().trim_end_matches(';').trim_end();
                let code = mask_query(text, true);
                let mut cut = Vec::new();
                for (at, byte) in code.bytes().enumerate().rev() {
                    if byte == b';' {
                        cut.push(at);
                    } else if !byte.is_ascii_whitespace() {
                        break;
                    }
                }
                text.char_indices()
                    .filter(|(at, _)| !cut.contains(at))
                    .map(|(_, c)| c)
                    .collect()
            }
            _ => query.trim().to_owned(),
        }
    }

    /// What the rewriter is documented to write: the query as the rewriter
    /// trims it, and, unless it has the limit stage its dialect looks for
    /// (read from the query with its strings and comments blanked), one
    /// stage on a line of its own with the limit plus one. The rule of each:
    /// KQL gives none to a query that ends in `take` or `limit`, CQL to one
    /// with a top-level `head(` or `tail(` stage (and no second pipe to one
    /// that ends in a pipe), ES|QL and PowerQuery to one with a
    /// `limit` stage.
    fn expected(self, query: &str, limit: usize) -> String {
        let n = limit.saturating_add(1);
        let text = self.trimmed(query);
        let text = text.as_str();
        let blank = mask_query(text, false);
        let (has, stage) = match self {
            // No stage follows a text whose last statement is no query (a
            // `let`: `let x = x` and `| take 11` parses, but limits the value,
            // #3058), the reading `kql_with_limit` goes by.
            Self::Kql => (
                ends_in_stage(&blank, &["take", "limit"]) || !opentide_kql::ending(text).tabular,
                format!("\n| take {n}"),
            ),
            Self::Cql => {
                let pipe = if cql_trailing_pipe(text) { "" } else { "| " };
                (cql_limited(text), format!("\n{pipe}head(limit={n})"))
            }
            Self::Esql => (
                any_stage(&blank, &["limit"], false),
                format!("\n| LIMIT {n}"),
            ),
            Self::PowerQuery => (
                any_stage(&blank, &["limit"], false),
                format!("\n| limit {n}"),
            ),
        };
        if has {
            text.to_owned()
        } else {
            format!("{text}{stage}")
        }
    }
}

/// The top-level steps of a CQL pipeline, read from the raw text: split at
/// the pipes that are outside brackets, strings, comments and regex literals.
/// A string is one `"` atom, a comment is dropped, and a regex literal
/// (`/body/flags`, where an atom may start: at the start, or after `=`, `|`,
/// `(`, `,`, `:`, `<`, `>`, `!` or `~`) is one `/` atom, so a pipe or a bracket
/// inside it counts for nothing, as the lexer reads it (a body is one or more
/// of anything but `/`, `\`, `[` and a line break, an escape, or a class).
/// A `//` right after a word character is no comment: a pattern holds slashes
/// (`%//H` is one word, as the lexer reads it, #2982).
fn cql_steps(text: &str) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    let mut steps = vec![String::new()];
    let (mut depth, mut at) = (0_i32, 0);
    let mut previous: Option<char> = None;
    // The character just before is part of a word, with nothing between.
    let mut in_word = false;
    while let Some(&c) = chars.get(at) {
        let next = chars.get(at + 1).copied();
        let word = std::mem::take(&mut in_word);
        if c == '"' {
            at += 1;
            while let Some(&d) = chars.get(at) {
                at += 1;
                if d == '\\' {
                    at += 1;
                } else if d == '"' {
                    break;
                }
            }
            put(&mut steps, '"');
            previous = Some('"');
            continue;
        }
        if c == '/' && next == Some('/') && !word {
            // To the end of the line: the lexer's line break is `\r` or `\n`
            // (`line_break`), so a `|` after a `\r` is outside the comment.
            while chars.get(at).is_some_and(|d| !matches!(d, '\n' | '\r')) {
                at += 1;
            }
            continue;
        }
        if c == '/' && next == Some('*') {
            at += 2;
            while chars.get(at).is_some()
                && !(chars.get(at) == Some(&'*') && chars.get(at + 1) == Some(&'/'))
            {
                at += 1;
            }
            at += 2;
            continue;
        }
        if c == '/'
            && previous.is_none_or(|p| "=|(,:<>!~".contains(p))
            && let Some(end) = regex_end(&chars, at)
        {
            put(&mut steps, '/');
            previous = Some('/');
            at = end;
            continue;
        }
        match c {
            '(' | '{' | '[' => depth += 1,
            ')' | '}' | ']' => depth -= 1,
            '|' if depth == 0 => {
                steps.push(String::new());
                previous = Some('|');
                at += 1;
                continue;
            }
            _ => {}
        }
        put(&mut steps, c);
        if !c.is_whitespace() {
            previous = Some(c);
        }
        in_word = is_word_char(c);
        at += 1;
    }
    steps
}

/// A character a CQL word (a field name or a pattern) is made of: a letter,
/// a digit, `_`, `#`, `%`, `&`, `.`, `@`, `^`, `~`, `\\`, `*`, `+`, `-`, `/`, `:`,
/// or any other that is no ASCII.
fn is_word_char(c: char) -> bool {
    c.is_alphanumeric()
        || "_#%&.@^~\\*+-/:".contains(c)
        || (!c.is_ascii() && !c.is_whitespace() && !c.is_control())
}

/// `c` at the end of the last step.
fn put(steps: &mut [String], c: char) {
    if let Some(step) = steps.last_mut() {
        step.push(c);
    }
}

/// Where the regex literal that opens at `open` (a `/`) ends, flags included:
/// `None` when no body or no closing slash on the line reads as one.
fn regex_end(chars: &[char], open: usize) -> Option<usize> {
    let mut at = open + 1;
    let start = at;
    loop {
        match *chars.get(at)? {
            '/' => break,
            '\n' | '\r' => return None,
            '\\' => {
                if matches!(chars.get(at + 1), None | Some('\n' | '\r')) {
                    return None;
                }
                at += 2;
            }
            '[' => {
                at += 1;
                loop {
                    match *chars.get(at)? {
                        ']' => break,
                        '\n' | '\r' => return None,
                        '\\' => at += 2,
                        _ => at += 1,
                    }
                }
                at += 1;
            }
            _ => at += 1,
        }
    }
    if at == start {
        return None;
    }
    at += 1;
    while chars.get(at).is_some_and(|c| c.is_alphabetic()) {
        at += 1;
    }
    Some(at)
}

/// A top-level step is a `head(` or `tail(` call: the name right before the
/// bracket. (A head inside a `join({..})` or a `case {..}` is not one; a bare
/// `{..}` or `[..]` step is no CQL, and the engine says so.)
fn cql_limited(text: &str) -> bool {
    cql_steps(text).iter().any(|step| {
        let step = step.trim_start();
        ["head", "tail"].iter().any(|word| {
            step.get(..word.len())
                .zip(step.get(word.len()..))
                .is_some_and(|(name, after)| {
                    name.eq_ignore_ascii_case(word) && after.starts_with('(')
                })
        })
    })
}

/// The last thing in the query is a pipe: a last step with nothing in it.
fn cql_trailing_pipe(text: &str) -> bool {
    let steps = cql_steps(text);
    steps.len() > 1 && steps.last().is_some_and(|step| step.trim().is_empty())
}

/// A stage (the text after a pipe) that starts with one of `words`, in any
/// case, and then a call `(` or white space and a number.
fn is_stage(stage: &str, words: &[&str], call: bool) -> bool {
    let stage = stage.trim_start();
    words.iter().any(|word| {
        let Some((head, after)) = stage.get(..word.len()).zip(stage.get(word.len()..)) else {
            return false;
        };
        if !head.eq_ignore_ascii_case(word) {
            return false;
        }
        let tail = after.trim_start();
        if call {
            tail.starts_with('(')
        } else {
            after.len() > tail.len() && tail.starts_with(|c: char| c.is_ascii_digit())
        }
    })
}

/// A stage of `words` after any pipe of `text`.
fn any_stage(text: &str, words: &[&str], call: bool) -> bool {
    text.split('|')
        .skip(1)
        .any(|stage| is_stage(stage, words, call))
}

/// The last stage of `text` is `take N` or `limit N` and nothing follows.
fn ends_in_stage(text: &str, words: &[&str]) -> bool {
    let text = text.trim_end();
    text.contains('|')
        && text.rsplit('|').next().is_some_and(|stage| {
            is_stage(stage, words, false)
                && stage
                    .trim_start()
                    .trim_start_matches(|c: char| c.is_ascii_alphabetic())
                    .trim()
                    .chars()
                    .all(|c| c.is_ascii_digit())
        })
}

/// Every bracket of `text` closes the one before it, in order.
fn nested(text: &str) -> bool {
    let mut open = Vec::new();
    for c in text.chars() {
        let opener = match c {
            '(' | '[' | '{' => {
                open.push(c);
                continue;
            }
            ')' => '(',
            ']' => '[',
            '}' => '{',
            _ => continue,
        };
        if open.pop() != Some(opener) {
            return false;
        }
    }
    open.is_empty()
}

/// `query` through the dialect's rewriter: the answer is the query and one
/// limit stage, or the query as it is when it has one; it parses when the
/// query did, and writing it again changes nothing.
fn limited(query: &str, limit: usize, kind: Kind) {
    let rewrite = kind.rewrite();
    let language = kind.language();
    // A text with no code (blank, or only comments) is no query. The digits
    // a stage's number is read from are ASCII ones.
    if query.len() > MAX_TEXT
        || mask_query(query, true).trim().is_empty()
        || query.chars().any(|c| c.is_numeric() && !c.is_ascii_digit())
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
        None => {
            !query.contains(['\'', '"', '`', '/', '#'])
                && query
                    .chars()
                    .all(|c| c.is_ascii_graphic() || c.is_ascii_whitespace())
                && nested(query)
        }
    };
    if let Some(language) = language
        && well_formed
    {
        oracles::reparses(language, &once);
    }
    // The limit appears once: the query and one stage, or the query alone
    // when it has the dialect's own. A control command is left as written
    // (#2809), so it has no stage to expect; KQL has no block comment, where
    // the rewriter's blanking and the mask's differ.
    let control = query.trim_start().starts_with('.');
    if well_formed && control && kind == Kind::Kql {
        // A control command is left as written (#2809).
        assert_eq!(
            once,
            query.trim_end().trim_end_matches(';').trim_end(),
            "a control command was changed: {query:?}"
        );
    }
    let block_comment = kind == Kind::Kql && query.contains("/*");
    // `'` and a backtick are no string delimiters in CQL: a query with one
    // outside a `"` string, a comment or a regex literal is a syntax error to
    // the engine (`seeds/rewriters/cql-single-quote` and `cql-backtick`), so
    // `well_formed` leaves it out and the model needs no rule for them.
    if well_formed && !control && !block_comment {
        let expected = kind.expected(query, limit);
        assert_eq!(
            once, expected,
            "{kind:?}: the rewrite of {query:?} is not the query and one limit stage"
        );
    }
    // Writing it again changes nothing. A text that is no query (an unclosed
    // string swallows what follows it) has no stages to read.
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
    kind: Kind,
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
    kind: Kind::Kql,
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
    kind: Kind::Cql,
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
        "| name=/a|b/",
        "| /x(/",
        "| f=/(/",
        "| /[(|]/i",
        "| f=/x | head(3)/",
        "| join({a=1 | head(3)})",
    ],
    tails: COMMON_TAILS,
};

const ESQL: Dialect = Dialect {
    kind: Kind::Esql,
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
    kind: Kind::PowerQuery,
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
/// the dialect.
fn pipeline(u: &mut Unstructured<'_>) -> arbitrary::Result<(String, Kind)> {
    let dialect = *u.choose(&[&KQL, &CQL, &ESQL, &POWERQUERY])?;
    let mut query = (*u.choose(dialect.heads)?).to_owned();
    for _ in 0..u.int_in_range(0..=4)? {
        query.push_str(if u.ratio(1, 4)? { "\n" } else { " " });
        query.push_str(u.choose(dialect.stages)?);
    }
    query.push_str(u.choose(dialect.tails)?);
    Ok((query, dialect.kind))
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
                1 => LetValue::Long(u.arbitrary()?),
                2 => LetValue::Real(u.arbitrary()?),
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
    // A name that is no identifier (or a keyword) writes nothing.
    let Ok(out) = compile_kql_query(base, exclusions, tenant) else {
        return;
    };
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
    // A tail is written after the base on a line of its own, so it reads as
    // the base's stage only where the base ends in a query with no `;` of its
    // own: not a blank or comment-only base, one that ends in a `let`, or one
    // that ends in a `;` (#3020: `let E = "";` and a lone `;` is an empty
    // statement). The same reading `kql_with_limit` goes by.
    let tails = exclusions
        .iter()
        .any(|e| e.tenant.as_deref().is_none_or(|t| t == tenant));
    let ending = opentide_kql::ending(base);
    let stageable = !tails || (ending.tabular && ending.semicolon.is_none());
    if alone && stageable && oracles::syntax_errors(LanguageId::Kql, base).is_empty() {
        oracles::reparses(LanguageId::Kql, &out);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_limit_is_added_once() {
        limited("Event | where A == 1", 10, Kind::Kql);
        limited("Event | take 5;", 10, Kind::Kql);
    }

    #[test]
    fn a_telemetry_query_is_written_again_as_it_reads() {
        telemetry("processes name='a b' user=\"x'y\"");
        telemetry("DNS  q=1");
    }

    /// #3020: a tail written after a base that no stage can follow (blank, a
    /// comment, a `let`, a `;`) is not a stage, so the whole need not parse:
    /// `let E = "";` and a lone `;` is `expected a name`. The product writes
    /// what it is given; the check took every base that parses for one a stage
    /// follows.
    #[test]
    fn a_tail_after_a_base_no_stage_can_follow_is_not_read_as_a_stage() {
        for (base, tail) in [
            ("", ";"),
            ("", "| take 1"),
            ("// c", "| take 1"),
            ("let x = 1", "| take 1"),
            ("T;", "| take 1"),
        ] {
            let text = format!("{base}\0{tail}\0E\0");
            compile_text(&text);
        }
        // A base a stage follows is still held to it.
        compile_text("T\0| take 1\0E\0v");
    }

    /// #3021: a CQL `//` comment ends at a `\r` as at a `\n`, so the `|` after
    /// it is the query's own and the rewriter writes no second one. The model
    /// read the comment to the `\n` and expected a pipe.
    #[test]
    fn a_cql_comment_ends_at_a_carriage_return() {
        assert!(cql_trailing_pipe("a //\r|"));
        assert!(!cql_trailing_pipe("a //\n|x"));
        assert!(!cql_trailing_pipe("a //\r|x"));
        limited("a //\r|", 10, Kind::Cql);
    }

    /// #3058: a text whose last statement is a `let` has no query to limit,
    /// though `let x = x` and `| take 11` parses (it limits the value): it is
    /// kept as written, and the check expects that, not a stage.
    #[test]
    fn a_kql_text_ending_in_a_let_expects_no_stage() {
        assert_eq!(Kind::Kql.expected("let x =x;", 10), "let x =x");
        assert_eq!(kql_with_limit("let x =x;", 10), "let x =x");
        assert_eq!(
            Kind::Kql.expected("let x = 1; T", 10),
            "let x = 1; T\n| take 11"
        );
        limited("let x =x;", 10, Kind::Kql);
        limited("let x = 1; T", 10, Kind::Kql);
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
