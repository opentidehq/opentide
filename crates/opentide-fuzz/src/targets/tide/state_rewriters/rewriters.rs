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
    rewriters_mode(u).map(|_| ())
}

/// `rewriters`, saying which check its mode byte (modulo 10) ran and the limit
/// its limit byte chose.
fn rewriters_mode(u: &mut Unstructured<'_>) -> arbitrary::Result<(&'static str, usize)> {
    let mode = u.arbitrary::<u8>()? % 10;
    let limit = LIMITS[usize::from(u.arbitrary::<u8>()?) % LIMITS.len()];
    let name = match mode {
        0 => {
            limited(text(u), limit, Kind::Kql);
            "kql"
        }
        1 => {
            limited(text(u), limit, Kind::Cql);
            "cql"
        }
        2 => {
            limited(text(u), limit, Kind::Esql);
            "esql"
        }
        3 => {
            limited(text(u), limit, Kind::PowerQuery);
            "powerquery"
        }
        4 => {
            splunk(text(u));
            "splunk"
        }
        5 => {
            mask(text(u));
            "mask"
        }
        6 => {
            telemetry(text(u));
            "telemetry"
        }
        7 => {
            let (query, kind) = pipeline(u)?;
            limited(&query, limit, kind);
            "pipeline"
        }
        8 => {
            compile(u)?;
            "compile"
        }
        _ => {
            compile_text(text(u));
            "compile_text"
        }
    };
    Ok((name, limit))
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
/// query did, and writing it again changes nothing. Returns whether it took the query: not
/// one over [`MAX_TEXT`], with no code in it, or with a digit that is not ASCII.
fn limited(query: &str, limit: usize, kind: Kind) -> bool {
    limited_ran(query, limit, kind).is_some()
}

/// Which of the checks of [`limited`] ran on a query it took.
#[derive(Debug, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "one flag for each check, which a test reads by name"
)]
struct Ran {
    /// The engine's text, or a dialect's with no engine here, is one the
    /// checks may hold the rewriter to.
    well_formed: bool,
    /// The rewritten query was read again by the engine.
    reparsed: bool,
    /// A control command was held to be left as written.
    control_kept: bool,
    /// The rewrite was held to the query and one limit stage.
    expected: bool,
    /// Writing it again was held to change nothing.
    idempotent: bool,
}

/// [`limited`], saying which checks ran: `None` for a query it did not take.
fn limited_ran(query: &str, limit: usize, kind: Kind) -> Option<Ran> {
    let rewrite = kind.rewrite();
    let language = kind.language();
    // A text with no code (blank, or only comments) is no query. The digits
    // a stage's number is read from are ASCII ones.
    if query.len() > MAX_TEXT
        || mask_query(query, true).trim().is_empty()
        || query.chars().any(|c| c.is_numeric() && !c.is_ascii_digit())
    {
        return None;
    }
    let once = rewrite(query, limit);
    // What the engine reads: its own text, or for a dialect with no engine
    // here one with no string or comment to hide a stage in.
    let balanced = ['\'', '"', '`']
        .iter()
        .all(|quote| query.matches(*quote).count() % 2 == 0)
        && query.matches("/*").count() == query.matches("*/").count();
    // Elasticsearch reads four characters as white space. Another one in front
    // is a part of the first command's name, an unknown command and no syntax
    // error, and the rewriter trims it: what it writes is another query.
    let unread_lead = kind == Kind::Esql
        && query.trim_start() != query.trim_start_matches([' ', '\t', '\n', '\r']);
    let well_formed = match language {
        Some(language) => {
            balanced && !unread_lead && oracles::syntax_errors(language, query).is_empty()
        }
        None => {
            !query.contains(['\'', '"', '`', '/', '#'])
                && query
                    .chars()
                    .all(|c| c.is_ascii_graphic() || c.is_ascii_whitespace())
                && nested(query)
        }
    };
    let mut ran = Ran {
        well_formed,
        reparsed: false,
        control_kept: false,
        expected: false,
        idempotent: false,
    };
    if let Some(language) = language
        && well_formed
    {
        oracles::reparses(language, &once);
        ran.reparsed = true;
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
        ran.control_kept = true;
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
        ran.expected = true;
    }
    // Writing it again changes nothing. A text that is no query (an unclosed
    // string swallows what follows it) has no stages to read.
    if well_formed {
        oracles::idempotent(|text: &String| rewrite(text, limit), &once);
        ran.idempotent = true;
    }
    Some(ran)
}

/// `spl_search`: a query that does not start with a command gets `search `;
/// the answer parses when the query did, and is not changed again. Returns whether it took the
/// query: not one over [`MAX_TEXT`] or a blank one.
fn splunk(query: &str) -> bool {
    if query.len() > MAX_TEXT || query.trim().is_empty() {
        return false;
    }
    let once = spl_search(query);
    if oracles::syntax_errors(LanguageId::Spl, query).is_empty() {
        oracles::reparses(LanguageId::Spl, &once);
    }
    oracles::idempotent(|text: &String| spl_search(text), &once);
    true
}

// ---- mask_query ----

/// A mask is as long as the text, keeps a byte or blanks it, never touches a
/// line break, is idempotent, and with `keep_strings` off blanks every byte
/// that it blanks with it on. Returns whether it took the query: not one over
/// [`MAX_TEXT`].
fn mask(query: &str) -> bool {
    if query.len() > MAX_TEXT {
        return false;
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
    true
}

// ---- parse_telemetry_query ----

/// `text` as one word of a shell: single-quoted, an apostrophe written
/// between double quotes.
fn quoted(text: &str) -> String {
    format!("'{}'", text.replace('\'', "'\"'\"'"))
}

/// A telemetry query that reads is a known source and filters of unique
/// fields; written again, word by word, it reads as itself. Returns whether it took the query:
/// not one over [`MAX_TEXT`].
fn telemetry(query: &str) -> bool {
    if query.len() > MAX_TEXT {
        return false;
    }
    let Ok((source, filters)) = parse_telemetry_query(query) else {
        return true;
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
    true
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
    let (base, tenant, exclusions) = compile_inputs(u)?;
    compiled(base, &exclusions, tenant);
    Ok(())
}

/// The base query, the tenant and the exclusions [`compile`] draws from the bytes.
fn compile_inputs(
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<(&'static str, &'static str, Vec<Exclusion>)> {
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
    Ok((base, tenant, exclusions))
}

/// One exclusion that sets one string, from a text: the query, the
/// exclusion's stage, the let's name and its value, `\0`-separated. Returns whether it took the
/// text: four parts, a name of letters, digits and `_`, and not over [`MAX_TEXT`].
fn compile_text(text: &str) -> bool {
    let mut parts = text.split('\0');
    let (Some(base), Some(query), Some(name), Some(value)) =
        (parts.next(), parts.next(), parts.next(), parts.next())
    else {
        return false;
    };
    let is_name = name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !name.is_empty();
    if text.len() > MAX_TEXT || !is_name {
        return false;
    }
    let exclusion = Exclusion {
        tenant: None,
        query: query.to_owned(),
        lets: vec![(name.to_owned(), LetValue::String(value.to_owned()))],
    };
    compiled(base, &[exclusion], "prod");
    true
}

/// Whether the compiled query is held to parse: with no tail there is nothing
/// to stage, and with one the base must end in a query with no `;` of its own.
fn is_stageable(tails: bool, tabular: bool, semicolon: bool) -> bool {
    !tails || (tabular && !semicolon)
}

/// The compiled query holds the query, each let once, only the exclusions of
/// its tenant, and parses when the pieces do. Returns the compiled query, `None` when the pieces
/// do not compile.
fn compiled(base: &str, exclusions: &[Exclusion], tenant: &str) -> Option<String> {
    // A name that is no identifier (or a keyword) writes nothing.
    let Ok(out) = compile_kql_query(base, exclusions, tenant) else {
        return None;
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
    let stageable = is_stageable(tails, ending.tabular, ending.semicolon.is_some());
    if alone && stageable && oracles::syntax_errors(LanguageId::Kql, base).is_empty() {
        oracles::reparses(LanguageId::Kql, &out);
    }
    Some(out)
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

    /// A form feed in front is part of an ES|QL command's name (#4808), no
    /// syntax error, and the rewriter trims it: the answer need not parse.
    #[test]
    fn an_esql_text_behind_a_form_feed_is_not_held_to_parse() {
        let ran = |query: &str| limited_ran(query, 10, Kind::Esql).expect("it was taken");
        assert!(!ran("\u{c}]").well_formed);
        assert!(!ran("\u{a0}FROM t").well_formed);
        assert!(ran(" \t\r\nFROM t").reparsed);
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
        assert!(mask("a \"b\" // c\n'd'"));
    }

    #[test]
    fn a_mask_is_taken_up_to_the_size_limit() {
        assert!(mask(&"a".repeat(MAX_TEXT)));
        assert!(!mask(&"a".repeat(MAX_TEXT + 1)));
    }

    #[test]
    fn a_text_of_exactly_the_size_limit_is_taken_by_telemetry_and_compile_text() {
        // Not a telemetry query, so it is taken whatever it holds.
        assert!(telemetry(&"x".repeat(MAX_TEXT)));
        assert!(!telemetry(&"x".repeat(MAX_TEXT + 1)));
        let head = "T\0| take 1\0E\0";
        assert!(compile_text(&format!(
            "{head}{}",
            "v".repeat(MAX_TEXT - head.len())
        )));
        assert!(!compile_text(&format!(
            "{head}{}",
            "v".repeat(MAX_TEXT - head.len() + 1)
        )));
    }

    #[test]
    fn a_control_command_is_held_to_no_stage_only_in_kql() {
        // KQL leaves it as written; the other dialects add their stage, so the
        // "control command is unchanged" check must not run for them.
        assert!(limited(".show tables", 10, Kind::Kql));
        assert!(limited(".show tables", 10, Kind::Esql));
        assert!(limited(".show tables", 10, Kind::PowerQuery));
        // A block comment in KQL is not held to the model; a query without one is.
        assert!(limited("T /* c */ | where A == 1", 10, Kind::Kql));
        assert!(limited("T | where A == 1", 10, Kind::Kql));
    }

    #[test]
    fn a_compiled_query_is_held_to_parse_with_no_tail_or_a_base_ending_in_a_query() {
        // (tails, tabular, semicolon) -> stageable
        for (tails, tabular, semicolon, want) in [
            (false, false, false, true),
            (false, false, true, true),
            (false, true, false, true),
            (false, true, true, true),
            (true, false, false, false),
            (true, false, true, false),
            (true, true, false, true),
            (true, true, true, false),
        ] {
            assert_eq!(
                is_stageable(tails, tabular, semicolon),
                want,
                "tails {tails}, tabular {tabular}, semicolon {semicolon}"
            );
        }
    }

    #[test]
    fn an_exclusion_of_another_tenant_is_no_tail_of_the_compiled_query() {
        let exclusion = |tenant: Option<&str>| Exclusion {
            tenant: tenant.map(str::to_owned),
            query: "| where A == 1".to_owned(),
            lets: vec![],
        };
        // A base that ends in a `let` takes no stage: the same tenant's tail
        // is not checked to parse after it, another tenant's is no tail.
        assert!(compiled("let x = 1;", &[exclusion(Some("prod"))], "prod").is_some());
        assert!(compiled("let x = 1;", &[exclusion(Some("dev"))], "prod").is_some());
        assert!(compiled("T", &[exclusion(Some("dev"))], "prod").is_some());
    }

    #[test]
    fn a_word_is_quoted_for_a_shell() {
        assert_eq!(quoted("a'b"), "'a'\"'\"'b'");
    }

    fn steps(text: &str) -> Vec<String> {
        cql_steps(text)
    }

    #[test]
    fn a_cql_pipeline_is_split_at_the_pipes_outside_brackets_strings_and_comments() {
        assert_eq!(steps("a | b"), ["a ", " b"]);
        assert_eq!(steps(""), [""]);
        assert_eq!(steps("a |"), ["a ", ""]);
        // Brackets of every kind hold a pipe, however deep, and close again.
        assert_eq!(steps("f(a | b) | c"), ["f(a | b) ", " c"]);
        assert_eq!(steps("f({a | [b | c]}) | d"), ["f({a | [b | c]}) ", " d"]);
        assert_eq!(steps("f(a) | g(b | c) | h"), ["f(a) ", " g(b | c) ", " h"]);
        // A string is one `"` atom, whatever it holds, and an escape does not close it.
        assert_eq!(steps(r#"f("x | y") | g"#), ["f(\") ", " g"]);
        assert_eq!(steps(r#""a\"b|c" | d"#), ["\" ", " d"]);
        assert_eq!(steps(r#""a\\" | d"#), ["\" ", " d"]);
        // A line comment is dropped to its line break, which stays.
        assert_eq!(steps("a // x | y\n| b"), ["a \n", " b"]);
        assert_eq!(steps("a // x | y\r| b"), ["a \r", " b"]);
        // A block comment is dropped whole, and an unclosed one takes the rest.
        assert_eq!(steps("a /* | */ | b"), ["a  ", " b"]);
        assert_eq!(steps("a /* | b"), ["a "]);
        assert_eq!(steps("a /* * / | */ | b"), ["a  ", " b"]);
        // `//` right after a word character is no comment (#2982).
        assert_eq!(steps("%//H | x"), ["%//H ", " x"]);
        assert_eq!(steps("a //H | x"), ["a "]);
    }

    #[test]
    fn a_cql_regex_literal_is_one_atom_where_an_atom_may_start() {
        assert_eq!(steps("x = /a|b/i | y"), ["x = / ", " y"]);
        assert_eq!(steps("/a(b/ | y"), ["/ ", " y"]);
        assert_eq!(steps("f(/a)/) | y"), ["f(/) ", " y"]);
        // Not after a word: a slash there is a slash, so the pipe in it splits.
        assert_eq!(steps("a /b|c/ | y"), ["a /b", "c/ ", " y"]);
        // One that does not close on its line is no regex.
        assert_eq!(steps("x = /a|b\n| y"), ["x = /a", "b\n", " y"]);
    }

    fn end_of(text: &str, open: usize) -> Option<usize> {
        let chars: Vec<char> = text.chars().collect();
        regex_end(&chars, open)
    }

    #[test]
    fn a_regex_literal_ends_after_its_closing_slash_and_its_flags() {
        assert_eq!(end_of("/a/i x", 0), Some(4));
        assert_eq!(end_of("/a/", 0), Some(3));
        assert_eq!(end_of("/ab/ig|", 0), Some(6));
        assert_eq!(end_of("x=/a/", 2), Some(5));
        // An escape holds a slash; a class holds a slash and escapes its own bracket.
        assert_eq!(end_of(r"/a\/b/", 0), Some(6));
        assert_eq!(end_of("/[/]x/", 0), Some(6));
        assert_eq!(end_of(r"/[\]]/", 0), Some(6));
        assert_eq!(end_of(r"/[a\\]b/", 0), Some(8));
        assert_eq!(end_of("/[a][b]/", 0), Some(8));
        // No body, no closing slash, a line break, or an escape with nothing after it.
        assert_eq!(end_of("//", 0), None);
        assert_eq!(end_of("/abc", 0), None);
        assert_eq!(end_of("/a\nb/", 0), None);
        assert_eq!(end_of("/a\rb/", 0), None);
        assert_eq!(end_of("/a\\", 0), None);
        assert_eq!(end_of("/a\\\n/", 0), None);
        assert_eq!(end_of("/[a\nb]/", 0), None);
        assert_eq!(end_of("/[a", 0), None);
    }

    #[test]
    fn a_query_is_taken_up_to_the_size_limit_and_not_when_it_has_no_code_or_a_wide_digit() {
        let long = |n: usize| format!("T {}", "a ".repeat(n / 2));
        assert!(limited(&long(2000), 10, Kind::Kql), "a query of 2 KB");
        assert!(limited(&"a".repeat(MAX_TEXT), 10, Kind::Kql));
        assert!(!limited(&"a".repeat(MAX_TEXT + 1), 10, Kind::Kql));
        assert!(!limited("  ", 10, Kind::Kql));
        assert!(!limited("// only a comment", 10, Kind::Kql));
        assert!(!limited("T | where A == ٣", 10, Kind::Kql));
        assert!(limited("T | where A == 3", 10, Kind::Kql));
        for kind in [Kind::Cql, Kind::Esql, Kind::PowerQuery] {
            assert!(limited("a = 1", 10, kind), "{kind:?}");
            assert!(!limited(&"a".repeat(MAX_TEXT + 1), 10, kind), "{kind:?}");
        }
    }

    #[test]
    fn spl_and_telemetry_queries_are_taken_up_to_the_size_limit() {
        assert!(splunk("index=main error"));
        assert!(splunk(&"a ".repeat(MAX_TEXT / 2)));
        assert!(!splunk(&"a ".repeat(MAX_TEXT / 2 + 1)));
        assert!(!splunk("   "));
        assert!(!splunk(""));
        // A query that does not read is taken (and nothing is held to it).
        assert!(telemetry("no such source x=1"));
        assert!(telemetry("processes name=a"));
        assert!(!telemetry(&format!(
            "processes name={}",
            "a".repeat(MAX_TEXT)
        )));
    }

    #[test]
    fn a_compile_text_needs_four_parts_a_name_and_a_size() {
        assert!(compile_text("T\0| take 1\0E\0v"));
        assert!(compile_text("T\0| take 1\0a_1\0"));
        assert!(!compile_text("T\0| take 1\0E"));
        assert!(!compile_text("T\0| take 1\0\0v"), "no name");
        assert!(
            !compile_text("T\0| take 1\0a-b\0v"),
            "a name of letters, digits and _"
        );
        assert!(!compile_text(&format!(
            "T\0| take 1\0E\0{}",
            "v".repeat(MAX_TEXT)
        )));
        assert!(compile_text(&format!(
            "T\0| take 1\0E\0{}",
            "v".repeat(MAX_TEXT - 16)
        )));
    }

    #[test]
    fn a_compiled_query_holds_the_base_and_the_exclusions_of_its_tenant() {
        let exclusion = |tenant: Option<&str>, query: &str| Exclusion {
            tenant: tenant.map(str::to_owned),
            query: query.to_owned(),
            lets: vec![("a".to_owned(), LetValue::Long(5))],
        };
        let out = compiled(
            "T",
            &[
                exclusion(Some("prod"), "| where A != 1"),
                exclusion(Some("dev"), "| where B != 2"),
                exclusion(None, "| where C != 3"),
            ],
            "prod",
        )
        .expect("these pieces compile");
        assert!(
            out.contains('T') && out.contains("A != 1") && out.contains("C != 3"),
            "{out}"
        );
        assert!(!out.contains("B != 2"), "{out}");
        assert_eq!(out.matches("let a = ").count(), 1, "{out}");
        // No tail on a base that ends in a let, no tenant's: it is the base.
        assert!(compiled("T", &[], "prod").is_some());
        // A name that is a keyword compiles to nothing.
        let keyword = Exclusion {
            tenant: None,
            query: "| take 1".to_owned(),
            lets: vec![("let".to_owned(), LetValue::Bool(true))],
        };
        assert_eq!(compiled("T", &[keyword], "prod"), None);
    }

    #[test]
    fn the_compile_draw_gives_every_kind_of_let_a_tenant_and_a_base() {
        let (mut kinds, mut tenants, mut bases, mut own) = (
            std::collections::BTreeSet::new(),
            std::collections::BTreeSet::new(),
            std::collections::BTreeSet::new(),
            std::collections::BTreeSet::new(),
        );
        for seed in 0..200u32 {
            let mut state = u64::from(seed).wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
            let data: Vec<u8> = (0..120)
                .map(|_| {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    u8::try_from((state >> 24) & 0xff).unwrap_or(0)
                })
                .collect();
            let Ok((base, tenant, exclusions)) = compile_inputs(&mut Unstructured::new(&data))
            else {
                continue;
            };
            bases.insert(base);
            tenants.insert(tenant);
            for exclusion in &exclusions {
                own.insert(exclusion.tenant.is_some());
                assert!(exclusion.query.contains("// exclusion "), "{exclusion:?}");
                for (_, value) in &exclusion.lets {
                    kinds.insert(match value {
                        LetValue::Bool(_) => "bool",
                        LetValue::Long(_) => "long",
                        LetValue::Real(_) => "real",
                        LetValue::String(_) => "string",
                    });
                }
            }
        }
        assert_eq!(kinds, ["bool", "long", "real", "string"].into());
        assert_eq!(tenants, ["dev", "prod"].into());
        assert_eq!(bases.len(), 3, "{bases:?}");
        assert_eq!(own, [false, true].into());
    }

    #[test]
    fn the_compile_mode_reads_its_draw() {
        let data = vec![7u8; 300];
        let mut u = Unstructured::new(&data);
        compile(&mut u).expect("a long input is read");
        assert!(u.len() < data.len());
    }

    #[test]
    fn each_mode_and_limit_byte_of_rewriters_names_its_check() {
        let bytes: Vec<u8> = (0..600u32)
            .map(|at| u8::try_from((at * 7 + 3) % 128).unwrap_or(1).max(32))
            .collect();
        let ten = [
            "kql",
            "cql",
            "esql",
            "powerquery",
            "splunk",
            "mask",
            "telemetry",
            "pipeline",
            "compile",
            "compile_text",
        ];
        for mode in 0..30u8 {
            let data = [&[mode, 0][..], &bytes].concat();
            let (name, _) = rewriters_mode(&mut Unstructured::new(&data)).expect("read");
            assert_eq!(name, ten[usize::from(mode) % 10], "mode byte {mode}");
        }
        for byte in 0..15u8 {
            let data = [&[0, byte][..], &bytes].concat();
            let (_, limit) = rewriters_mode(&mut Unstructured::new(&data)).expect("read");
            assert_eq!(limit, LIMITS[usize::from(byte) % 5], "limit byte {byte}");
        }
    }

    #[test]
    fn the_target_reads_its_mode_from_the_input() {
        let data = [&[8u8, 0][..], &[b'x'; 200][..]].concat();
        let mut u = Unstructured::new(&data);
        rewriters(&mut u).expect("a long input is read");
        assert!(u.len() < data.len() - 2, "the mode's check read its input");
    }

    #[test]
    fn each_dialect_names_its_engine() {
        assert_eq!(Kind::Kql.language(), Some(LanguageId::Kql));
        assert_eq!(Kind::Cql.language(), Some(LanguageId::Cql));
        assert_eq!(Kind::Esql.language(), Some(LanguageId::Esql));
        assert_eq!(Kind::PowerQuery.language(), None);
    }

    /// A `;` before a comment that ends the query is cut with the last one:
    /// the comment is no code to stop at (#2983).
    #[test]
    fn a_kql_semicolon_before_a_trailing_comment_is_cut() {
        assert_eq!(Kind::Kql.trimmed("T; // c"), "T // c");
        assert_eq!(Kind::Kql.trimmed("T;"), "T");
        assert_eq!(Kind::Kql.trimmed("T ; ;"), "T ");
        assert_eq!(Kind::Esql.trimmed(" T; "), "T;");
    }

    /// A block comment ends at its `*/`, and the steps go on after it: a
    /// pipe inside it is none, one after it is.
    #[test]
    fn a_cql_block_comment_is_skipped_to_its_end() {
        assert_eq!(cql_steps("a /* b | c */ | d"), ["a  ", " d"]);
        assert_eq!(cql_steps("a /* | */ b | c"), ["a  b ", " c"]);
    }

    /// A block comment starts after its own `/*`: a `*/` just before it ends
    /// nothing, and a comment far into the text is read from its start.
    #[test]
    fn a_cql_block_comment_is_read_from_its_start() {
        assert_eq!(cql_steps("a*/* | */ b"), ["a* b"]);
        assert_eq!(cql_steps("abcdef/* */| y"), ["abcdef", " y"]);
        assert_eq!(cql_steps("abcdef/* | */ y"), ["abcdef y"]);
    }

    #[test]
    fn a_cql_word_is_made_of_letters_marks_and_non_ascii_text() {
        for word in [
            'a', 'Z', '7', '_', '#', '%', '&', '.', '@', '^', '~', '\\', '*', '+', '-', '/', ':',
        ] {
            assert!(is_word_char(word), "{word:?}");
        }
        // Non-ASCII, and no letter: a symbol is a word character.
        assert!(is_word_char('\u{2192}'));
        assert!(is_word_char('\u{e9}'));
        for other in [
            ' ', '(', ')', '|', '"', ',', '=', '\t', '\n', '\u{a0}', '\u{90}', '\u{2028}',
        ] {
            assert!(!is_word_char(other), "{other:?}");
        }
    }

    #[test]
    fn a_regex_literal_skips_an_escape_and_an_escaped_bracket_in_a_class() {
        let chars = |text: &str| text.chars().collect::<Vec<char>>();
        // An escaped `/` is no end; the escape is two characters.
        assert_eq!(regex_end(&chars("/abcd\\/e/"), 0), Some(9));
        // An escaped `]` does not end a class, which holds a `/`.
        assert_eq!(regex_end(&chars("/[\\]/]/"), 0), Some(7));
        assert_eq!(regex_end(&chars("/[ab]/i"), 0), Some(7));
        assert_eq!(regex_end(&chars("/[ab"), 0), None);
    }

    #[test]
    fn a_cql_head_or_tail_step_is_the_limit_stage() {
        assert!(cql_limited("a | head(limit=5)"));
        assert!(cql_limited("a | TAIL(5)"));
        assert!(cql_limited("head(3)"));
        // The name and the bracket are both needed.
        assert!(!cql_limited("a | head x"));
        assert!(!cql_limited("a | abcd(x)"));
        assert!(!cql_limited("a | headx(1)"));
        assert!(!cql_limited("a | tail"));
        assert!(!cql_limited("a | b"));
    }

    #[test]
    fn a_trailing_cql_pipe_is_a_last_step_with_nothing_in_it() {
        assert!(cql_trailing_pipe("a |"));
        assert!(cql_trailing_pipe("a | b |  "));
        assert!(!cql_trailing_pipe("a | b"));
        // One step only: a blank text has no pipe.
        assert!(!cql_trailing_pipe(""));
        assert!(!cql_trailing_pipe("  "));
    }

    #[test]
    fn a_stage_is_a_word_and_then_a_call_or_a_number() {
        // A call: the word and then `(`, white space allowed between.
        assert!(is_stage(" head(3)", &["head"], true));
        assert!(is_stage("HEAD (3)", &["head"], true));
        assert!(!is_stage("head 3", &["head"], true));
        assert!(!is_stage("heads(3)", &["head"], true));
        assert!(!is_stage("he", &["head"], true));
        // A number: white space, then digits.
        assert!(is_stage(" take 5", &["take", "limit"], false));
        assert!(is_stage("LIMIT  7", &["take", "limit"], false));
        assert!(!is_stage("take5", &["take"], false));
        assert!(!is_stage("take", &["take"], false));
        assert!(!is_stage("take x", &["take"], false));
        assert!(!is_stage("limit 5", &["take"], false));
        // A word with nothing after it: the stage is the word alone.
        assert!(!is_stage("take", &["take"], true));
        assert!(!is_stage("", &["take"], false));
    }

    #[test]
    fn a_stage_is_read_after_a_pipe_only() {
        assert!(any_stage("a | take 5", &["take"], false));
        assert!(any_stage("a | b | take 5 | c", &["take"], false));
        assert!(!any_stage("take 5", &["take"], false));
        assert!(!any_stage("a | b", &["take"], false));
        assert!(any_stage("a | head(1)", &["head"], true));
    }

    #[test]
    fn a_query_ends_in_a_stage_when_the_last_one_is_the_stage_alone() {
        assert!(ends_in_stage("a | take 5", &["take", "limit"]));
        assert!(ends_in_stage("a | b | limit 5  ", &["take", "limit"]));
        assert!(!ends_in_stage("a | take 5 | b", &["take", "limit"]));
        assert!(!ends_in_stage("a | take 5 x", &["take", "limit"]));
        assert!(!ends_in_stage("take 5", &["take", "limit"]));
        assert!(!ends_in_stage("a | b", &["take", "limit"]));
        // The pipe is needed, though the text reads as a stage.
        assert!(!ends_in_stage("take 5", &["take"]));
    }

    #[test]
    fn brackets_nest_when_each_closes_the_one_before() {
        assert!(nested(""));
        assert!(nested("a(b[c]{d})e"));
        assert!(!nested("(]"));
        assert!(!nested("([)]"));
        assert!(!nested(")"));
        assert!(!nested("(("));
        assert!(!nested("(a"));
    }

    /// Which checks `limited` holds a rewrite to, for a query of each kind: a
    /// well-formed one is held to every one, a text the engine would read
    /// otherwise (an odd quote, an unclosed comment) to none.
    #[test]
    fn limited_says_which_checks_each_query_is_held_to() {
        let all = Ran {
            well_formed: true,
            reparsed: true,
            control_kept: false,
            expected: true,
            idempotent: true,
        };
        let none = Ran {
            well_formed: false,
            reparsed: false,
            control_kept: false,
            expected: false,
            idempotent: false,
        };
        let ran = |query: &str, kind: Kind| limited_ran(query, 10, kind).expect("it was taken");
        assert_eq!(ran("T | where a == 1", Kind::Kql), all);
        assert_eq!(ran("FROM t", Kind::Esql), all);
        assert_eq!(ran("a | b |", Kind::Cql), all);
        // An odd number of a quote, though the engine reads the text.
        assert_eq!(ran("T | where a == \"it's\"", Kind::Kql), none);
        assert_eq!(ran("T | where a == 'x", Kind::Kql), none);
        assert_eq!(ran("T | where a == 'x' and b == 'y", Kind::Kql), none);
        assert_eq!(ran("T | where a == \"x", Kind::Kql), none);
        // A `/*` with no `*/`: the text does not balance.
        assert_eq!(ran("T | where a == \"/*\"", Kind::Kql), none);
        // A balanced one, in a string: KQL has no block comment, so the
        // rewrite is not held to the query and one stage.
        assert_eq!(
            ran("T | where a == \"/**/\"", Kind::Kql),
            Ran {
                expected: false,
                ..all
            }
        );
        assert_eq!(ran("FROM t | where a == \"/**/\"", Kind::Esql), all);
        // A control command is kept as written, in KQL alone.
        let control = Ran {
            expected: false,
            ..all
        };
        assert_eq!(
            ran(".show tables", Kind::Kql),
            Ran {
                control_kept: true,
                ..control
            }
        );
        assert_eq!(ran(".show tables", Kind::Cql), control);
        assert_eq!(ran(".show tables", Kind::Esql), control);
        // PowerQuery is a profile of S1QL, which this check does not ask
        // (`language` names none): its text must be plain, with no quote,
        // `/`, `#`, non-ASCII or unclosed bracket.
        let plain = Ran {
            reparsed: false,
            ..all
        };
        assert_eq!(ran("a | b", Kind::PowerQuery), plain);
        assert_eq!(ran("a | (b)", Kind::PowerQuery), plain);
        for text in [
            "a | b\"",
            "a | b '",
            "a | b `",
            "a | b /",
            "a # b",
            "a | caf\u{e9}",
            "a (b",
        ] {
            assert_eq!(ran(text, Kind::PowerQuery), none, "{text:?}");
        }
    }
}
