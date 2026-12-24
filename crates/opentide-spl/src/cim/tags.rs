//! Raw searches scoped by a CIM tag: `tag=authentication`.
//!
//! CIM selects the events of a dataset by tags (its search constraint:
//! `tag=process tag=report` for Endpoint.Processes, `tag=network tag=resolution
//! tag=dns` for Network_Resolution), recorded as `tags` on the root datasets of
//! `datamodels.toml`. A base search that names the tags of exactly one root
//! reads that dataset's events, and the fields of its terms are the dataset's
//! (field aliases and calculated fields make CIM-tagged events carry them).
//!
//! `usr=alice` in `tag=authentication usr=alice` is then a near miss of
//! `user`: `spl_unknown_datamodel_field`, as a **warning**, with the field as
//! the suggestion. Precision over recall:
//!
//! - Only the tags that are ANDed at the top of the base search select a
//!   dataset: not an `OR` operand, not `NOT`, not inside parentheses, not a
//!   comparison other than `=`. Tags that fit more than one root select none.
//! - The names checked are the base search's terms (`field=value`,
//!   `field IN (...)`), then the `search` and `where` stages that follow, and the
//!   `by` fields of a `stats`-family stage, for as long as no stage could have
//!   created or renamed a field (`eval`, `rex`, `rename`, `lookup`, a macro, ...
//!   anything outside [`PASS`]). A `stats`-family stage ends the scope. `table`,
//!   `fields`, `sort` and `dedup` keep it but are not read.
//! - A name is a miss only when it is lower case (CIM's fields are; a raw
//!   sourcetype's `User`, `CommandLine` are its own), not a Splunk default
//!   field, not a column `visibility.toml` declares, and one edit from a field
//!   of the dataset's tree that it is not another word for (`one_edit_away`).
//!
//! Verus: out of scope (rule 1): a near-miss heuristic over CIM's datasets: no exact spec ("a good suggestion"), held by unit tests and the ESCU field-name proxy.

use super::{Cim, Diagnostic, LineIndex, Model, cut, range};
use crate::scan::{end_of_brackets, skip_ws_and_comments};
use opentide_core::codes;
use std::collections::BTreeSet;

/// Fields every event has, or a search keyword that looks like one.
const DEFAULT_FIELDS: &[&str] = &[
    "_bkt",
    "_cd",
    "_indextime",
    "_kv",
    "_raw",
    "_serial",
    "_si",
    "_sourcetype",
    "_subsecond",
    "_time",
    "earliest",
    "eventtype",
    "host",
    "index",
    "latest",
    "linecount",
    "punct",
    "source",
    "sourcetype",
    "splunk_server",
    "splunk_server_group",
    "tag",
    "timeendpos",
    "timestartpos",
];

/// What follows `date_` in the fields Splunk reads from an event's time stamp.
///
/// Kept without the prefix: the compiler lays string literals end to end, and
/// `_subsecond` or `date_second` before a `date_` field spells `seconddate`, the
/// name of an implant that a public YARA rule
/// (`FVEY_ShadowBroker_Auct_Dez16_Strings`) looks for in Linux binaries.
const DATE_PARTS: &[&str] = &[
    "hour", "mday", "minute", "month", "second", "wday", "year", "zone",
];

/// Whether every event has the field `name`, or it is a search keyword.
fn is_default_field(name: &str) -> bool {
    DEFAULT_FIELDS.contains(&name)
        || name
            .strip_prefix("date_")
            .is_some_and(|part| DATE_PARTS.contains(&part))
}

/// Commands that read fields but create and rename none: the scope stays open
/// after them.
const PASS: &[&str] = &[
    "search", "where", "head", "tail", "reverse", "dedup", "sort", "table", "fields", "regex",
    "uniq",
];

/// Commands whose `by` clause names input fields and whose output is new.
const BY_COMMANDS: &[&str] = &[
    "stats",
    "eventstats",
    "streamstats",
    "chart",
    "timechart",
    "sistats",
    "sichart",
    "sitimechart",
];

/// Operators of an `eval` expression, and its literals.
const EXPRESSION_WORDS: &[&str] = &[
    "and", "or", "not", "xor", "like", "in", "true", "false", "null",
];

/// Whether `source` can name a tag at all: [`named_tags`] reads only the words
/// that start with `tag=` or `TAG=`, so a search with neither text has no tag
/// scope, and its base search need not be found or scanned. Every pipeline of
/// every search asks, so it is two searches for a short text, which measured
/// cheaper on a rule's short queries than reading each `=` for the three
/// bytes before it (ADR 0014).
pub(super) fn mentions_tags(source: &str) -> bool {
    source.contains("tag=") || source.contains("TAG=")
}

/// The dataset a pipeline's base search reads, and whether it is still known.
pub(super) enum TagScope<'c> {
    /// The base search has not been reached.
    Unset,
    /// A dataset is read, and no stage since could have made new fields.
    Open(Scoped<'c>),
    /// No dataset, or a stage made fields.
    Closed,
}

pub(super) struct Scoped<'c> {
    /// `Endpoint.Processes`.
    dataset: &'c str,
    /// The tags that selected it, as `tag=process tag=report`.
    tags: String,
    /// The fields of its tree.
    known: &'c BTreeSet<&'static str>,
}

impl Cim {
    /// The one root dataset whose tags the search names, or `None` for none
    /// or several (`tag=change tag=ticketing` fits Change and Ticket_Management).
    pub(super) fn dataset_of_tags(
        &self,
        named: &BTreeSet<String>,
    ) -> Option<(&Model, &'static crate::DatamodelRow)> {
        let mut found = None;
        for model in self.models.iter().filter(|m| m.complete) {
            for root in model.roots() {
                let tags = root.tags();
                if !tags.is_empty() && tags.iter().all(|t| named.contains(t)) {
                    if found.is_some() {
                        return None;
                    }
                    found = Some((model, root));
                }
            }
        }
        found
    }
}

/// One stage: the base search sets the scope, the stages after it use it.
#[expect(
    clippy::too_many_arguments,
    reason = "the stage's text, its command and its scope, with the sinks"
)]
pub(super) fn stage<'c>(
    source: &str,
    (start, end): (usize, usize),
    word: &str,
    is_base: bool,
    cim: &'c Cim,
    state: &mut TagScope<'c>,
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    if is_base && matches!(state, TagScope::Unset) {
        let named = named_tags(source, start, end);
        *state = match cim.dataset_of_tags(&named) {
            Some((model, root)) => TagScope::Open(Scoped {
                dataset: root.name.as_str(),
                tags: root
                    .tags()
                    .iter()
                    .map(|t| format!("tag={t}"))
                    .collect::<Vec<_>>()
                    .join(" "),
                known: model.tree_fields(&root.prefix),
            }),
            None => TagScope::Closed,
        };
        if let TagScope::Open(scoped) = state {
            check_names(source, search_terms(source, start, end), scoped, lines, out);
        }
        return;
    }
    let TagScope::Open(scoped) = state else {
        return;
    };
    if word == "search" {
        check_names(source, search_terms(source, start, end), scoped, lines, out);
    } else if word == "where" {
        check_names(source, where_names(source, start, end), scoped, lines, out);
    } else if BY_COMMANDS.contains(&word) {
        check_names(source, by_names(source, start, end), scoped, lines, out);
    }
    if !PASS.contains(&word) {
        *state = TagScope::Closed;
    }
}

/// The warnings for the names of one stage.
fn check_names(
    source: &str,
    names: Vec<(usize, usize)>,
    scoped: &Scoped<'_>,
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    for (start, end) in names {
        let name = cut(source, start, end);
        if !is_plain(name) || scoped.known.contains(name) || is_default_field(name) {
            continue;
        }
        let Some(best) = one_edit_away(name, scoped.known) else {
            continue;
        };
        if crate::declared::declares_column(name) {
            continue;
        }
        out.push(
            Diagnostic::warning(
                codes::SPL_UNKNOWN_DATAMODEL_FIELD,
                format!(
                    "`{name}` is not a field of the CIM {} dataset that `{}` selects; did you mean `{best}`?",
                    scoped.dataset, scoped.tags
                ),
                range(lines, start, end),
            )
            .with_suggestion(best),
        );
    }
}

/// Names shorter than this are never misses in a raw search: four and five
/// letters are one edit from a CIM field too often (`count` and `mount`,
/// `rest` and `dest`).
const MIN_NAME: usize = 6;

/// The field of the dataset `name` is one edit away from (a swapped pair counts
/// as one), when it has no other reading. Stricter than the near miss the
/// prefixed names get (two edits from six characters): a raw sourcetype's own
/// field is never a prefixed one, so `username` or `querytype` is not
/// `user_name` or `query_type` misspelt, nor `time` `_time`, and the fields
/// every event has are never the suggestion. Nor is a raw name that is
/// another word: an inflection of the field ([`inflected`], `comment` for
/// `comments`, `enable` for `enabled`), the HTTP header's own spelling
/// (`http_referer` for `http_referrer`), or one letter replaced in a short
/// word ([`short_word_swapped`], `role_id` for `rule_id`).
fn one_edit_away(name: &str, known: &BTreeSet<&'static str>) -> Option<&'static str> {
    if name.chars().count() < MIN_NAME {
        return None;
    }
    let squeezed = |s: &str| s.replace('_', "");
    let near: Vec<&'static str> = known
        .iter()
        .copied()
        .filter(|c| {
            c.chars().count() >= 4
                && !c.starts_with('_')
                && !is_default_field(c)
                && strsim::osa_distance(name, c) == 1
                && squeezed(name) != squeezed(c)
                && !inflected(name, c)
                && !inflected(c, name)
                && name.replace("referer", "referrer") != *c
                && !short_word_swapped(name, c)
        })
        .collect();
    opentide_core::suggest::best(name, near)
}

/// Whether `long` is `short` inflected: a plural (`actions` lists what
/// `action` is, `comments` holds `comment`s) or a past participle
/// (`enabled`, the state, of `enable`, the setting). Another field, not a
/// typo, in either direction.
fn inflected(long: &str, short: &str) -> bool {
    long.strip_suffix('s') == Some(short)
        || (short.ends_with('e') && long.strip_suffix('d') == Some(short))
}

/// Whether `name` is `field` with one letter replaced inside a word of four
/// letters or fewer (`role_id` for `rule_id`, `node` for `mode`): such a
/// change makes another word too often to be a typo of a raw field.
fn short_word_swapped(name: &str, field: &str) -> bool {
    let (a, b) = (name.as_bytes(), field.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut differ = (0..a.len()).filter(|&i| a[i] != b[i]);
    let (Some(at), None) = (differ.next(), differ.next()) else {
        // Equal, or two positions apart: a swapped pair, not a replacement.
        return false;
    };
    let word_start = a[..at]
        .iter()
        .rposition(|&c| c == b'_')
        .map_or(0, |p| p + 1);
    let word_end = a[at..]
        .iter()
        .position(|&c| c == b'_')
        .map_or(a.len(), |p| at + p);
    word_end - word_start <= 4
}

/// A lower-case field name: letters, digits and `_`, not starting with a digit.
fn is_plain(name: &str) -> bool {
    name.bytes()
        .next()
        .is_some_and(|b| b.is_ascii_lowercase() || b == b'_')
        && name
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
}

/// The `tag=value` terms ANDed at the top of a base search, lower-cased.
pub(super) fn named_tags(source: &str, start: usize, end: usize) -> BTreeSet<String> {
    let bytes = source.as_bytes();
    // The top-level words, by span; a parenthesised group is a word of its own.
    let mut words: Vec<(usize, usize)> = Vec::new();
    let mut depth = 0usize;
    let mut i = start;
    let mut word_start: Option<usize> = None;
    let close = |words: &mut Vec<(usize, usize)>, at: usize, from: &mut Option<usize>| {
        if let Some(s) = from.take() {
            words.push((s, at));
        }
    };
    while i < end {
        if let Some(next) = crate::hidden::skip_hidden_at(source, i, end) {
            if depth == 0 {
                if bytes[i] == b'`' {
                    // A macro or a comment between words is neither.
                    close(&mut words, i, &mut word_start);
                } else {
                    // A quoted value continues its word (`tag="x"`).
                    word_start.get_or_insert(i);
                }
            }
            i = next;
            continue;
        }
        let b = bytes[i];
        match b {
            b'[' => {
                i = end_of_brackets(source, i, end);
                close(&mut words, i, &mut word_start);
                continue;
            }
            b'(' => {
                if depth == 0 {
                    close(&mut words, i, &mut word_start);
                    // The group is a word of its own, which no tag or operator matches:
                    // only its place between the words is read, so it holds no text.
                    words.push((i, i));
                }
                depth += 1;
            }
            b')' => {
                depth = depth.saturating_sub(1);
            }
            _ if b.is_ascii_whitespace() => {
                if depth == 0 {
                    close(&mut words, i, &mut word_start);
                }
            }
            _ => {
                if depth == 0 {
                    word_start.get_or_insert(i);
                }
            }
        }
        i += 1;
    }
    close(&mut words, end, &mut word_start);
    let operator =
        |w: &(usize, usize), name: &str| cut(source, w.0, w.1).eq_ignore_ascii_case(name);
    let mut named = BTreeSet::new();
    for (n, &(s, e)) in words.iter().enumerate() {
        let text = cut(source, s, e);
        let Some(value) = text
            .strip_prefix("tag=")
            .or_else(|| text.strip_prefix("TAG="))
        else {
            continue;
        };
        let value = value.trim_matches('"');
        if value.is_empty() || value.contains(['*', '"', '=', '\'', '$']) {
            continue;
        }
        let before = n.checked_sub(1).and_then(|p| words.get(p));
        let after = words.get(n + 1);
        if before.is_some_and(|w| operator(w, "OR") || operator(w, "NOT"))
            || after.is_some_and(|w| operator(w, "OR"))
        {
            continue;
        }
        named.insert(value.to_ascii_lowercase());
    }
    named
}

/// The field names of the `name=value`, `name!=value`, `name<value` and
/// `name IN (...)` terms of a search, at any depth outside strings, macros and
/// subsearches.
fn search_terms(source: &str, start: usize, end: usize) -> Vec<(usize, usize)> {
    let bytes = source.as_bytes();
    let mut out = Vec::new();
    let mut i = start;
    let is_stop = |b: u8| {
        b.is_ascii_whitespace()
            || matches!(
                b,
                b'(' | b')'
                    | b'['
                    | b']'
                    | b'='
                    | b'<'
                    | b'>'
                    | b'!'
                    | b','
                    | b'"'
                    | b'\''
                    | b'`'
                    | b'|'
            )
    };
    while i < end {
        if let Some(next) = crate::hidden::skip_hidden_at(source, i, end) {
            i = next;
            continue;
        }
        if bytes[i] == b'[' {
            i = end_of_brackets(source, i, end);
            continue;
        }
        if is_stop(bytes[i]) {
            i += 1;
            continue;
        }
        let name_start = i;
        while i < end && !is_stop(bytes[i]) {
            i += 1;
        }
        let after = skip_ws_and_comments(source, i, end);
        let op = bytes.get(after).copied().filter(|_| after < end);
        let comparison = match op {
            Some(b'=' | b'<' | b'>') => true,
            Some(b'!') => bytes.get(after + 1) == Some(&b'='),
            _ => false,
        };
        let in_list = !comparison
            && cut(source, after, end.min(after + 2)) == "IN"
            && bytes
                .get(after + 2)
                .is_some_and(|b| b.is_ascii_whitespace() || *b == b'(');
        if comparison || in_list {
            out.push((name_start, i));
        }
        if comparison {
            // Skip the value, so a literal is not read as a name.
            let mut j = after;
            while j < end && matches!(bytes[j], b'=' | b'<' | b'>' | b'!') {
                j += 1;
            }
            let j = skip_ws_and_comments(source, j, end);
            if j < end && (bytes[j] == b'"' || bytes[j] == b'\'') {
                i = crate::hidden::quote_end_at(source, j, end);
            } else {
                let mut k = j;
                while k < end
                    && !(bytes[k].is_ascii_whitespace() || matches!(bytes[k], b')' | b'|'))
                {
                    k += 1;
                }
                i = k.max(i);
            }
        }
    }
    out
}

/// The bare names of a `where` expression: not a function, a keyword, a string
/// or a quoted name, a number or a dotted name.
fn where_names(source: &str, start: usize, end: usize) -> Vec<(usize, usize)> {
    let bytes = source.as_bytes();
    let mut out = Vec::new();
    let word = |b: u8| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.');
    // After the command word.
    let mut i = skip_ws_and_comments(source, start, end);
    while i < end && word(bytes[i]) {
        i += 1;
    }
    while i < end {
        if let Some(next) = crate::hidden::skip_hidden_at(source, i, end) {
            i = next;
            continue;
        }
        if bytes[i] == b'[' {
            i = end_of_brackets(source, i, end);
            continue;
        }
        if !word(bytes[i]) {
            i += 1;
            continue;
        }
        let from = i;
        while i < end && word(bytes[i]) {
            i += 1;
        }
        let name = cut(source, from, i);
        let after = skip_ws_and_comments(source, i, end);
        let call = bytes.get(after) == Some(&b'(') && after < end;
        if !call && !EXPRESSION_WORDS.contains(&name.to_ascii_lowercase().as_str()) {
            out.push((from, i));
        }
    }
    out
}

/// The fields after `by` in a `stats`-family stage.
fn by_names(source: &str, start: usize, end: usize) -> Vec<(usize, usize)> {
    // Cut at the stage's end: nothing past it is read.
    let bytes = &source.as_bytes()[..end];
    let mut out = Vec::new();
    let word = |b: u8| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-' | b'*' | b':');
    let mut i = start;
    let mut after_by = false;
    while i < end {
        if let Some(next) = crate::hidden::skip_hidden_at(source, i, end) {
            i = next;
            continue;
        }
        if bytes[i] == b'[' {
            i = end_of_brackets(source, i, end);
            continue;
        }
        if !word(bytes[i]) {
            i += 1;
            continue;
        }
        let from = i;
        while i < end && word(bytes[i]) {
            i += 1;
        }
        let name = cut(source, from, i);
        if !after_by {
            after_by = name.eq_ignore_ascii_case("by");
            continue;
        }
        let next = skip_ws_and_comments(source, i, end);
        // `limit=10` and the like: an option, and its value is not a name.
        if bytes.get(next) == Some(&b'=') {
            i = next + 1;
            while i < end && word(bytes[i]) {
                i += 1;
            }
            continue;
        }
        if !name.eq_ignore_ascii_case("where") {
            out.push((from, i));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{
        by_names, is_default_field, is_plain, named_tags, search_terms, short_word_swapped,
        where_names,
    };

    fn names(source: &str, spans: &[(usize, usize)]) -> Vec<String> {
        spans
            .iter()
            .map(|&(a, b)| source.get(a..b).unwrap_or_default().to_owned())
            .collect()
    }

    /// A quoted value is skipped whole: a `name=` inside it is no term.
    #[test]
    fn a_term_inside_a_quoted_value_is_no_name() {
        let source = "a=\"b c=d\" e=f";
        assert_eq!(
            names(source, &search_terms(source, 0, source.len())),
            ["a", "e"]
        );
    }

    /// A comparison whose value is not written yet is a term, up to the end read.
    #[test]
    fn a_term_with_no_value_ends_the_source() {
        assert_eq!(names("a=", &search_terms("a=", 0, 2)), ["a"]);
    }

    /// The command word is not a name, and the end of the stage is where reading stops.
    #[test]
    fn the_where_command_word_is_no_name() {
        let source = "where x";
        assert_eq!(names(source, &where_names(source, 0, source.len())), ["x"]);
        assert!(where_names("where", 0, 5).is_empty());
        let source = "where x | y";
        assert_eq!(names(source, &where_names(source, 0, 7)), ["x"]);
    }

    /// An option after `by` (`limit=10`) is skipped, its value with it.
    #[test]
    fn an_option_after_by_and_its_value_are_no_names() {
        let source = "stats count by host limit=10 user";
        assert_eq!(
            names(source, &by_names(source, 0, source.len())),
            ["host", "user"]
        );
    }

    /// Reading stops at the end of the stage: a name that runs to it, an operator at it, or a
    /// value that is only its operator.
    #[test]
    fn a_term_is_read_up_to_the_end_of_the_stage() {
        let source = "a=b c";
        assert_eq!(names(source, &search_terms(source, 0, source.len())), ["a"]);
        let source = "x=1 y=2";
        assert_eq!(names(source, &search_terms(source, 0, 5)), ["x"]);
        let source = "a=";
        assert_eq!(names(source, &search_terms(source, 0, source.len())), ["a"]);
    }

    /// A bare word is no name, `IN` makes one, and a value is skipped whole, an `=` in it
    /// too.
    #[test]
    fn a_bare_word_or_a_value_is_no_name() {
        let source = "a=1 bare c IN (x)";
        assert_eq!(
            names(source, &search_terms(source, 0, source.len())),
            ["a", "c"]
        );
        let source = "url=http://a?b=c d=e";
        assert_eq!(
            names(source, &search_terms(source, 0, source.len())),
            ["url", "d"]
        );
    }

    /// A word before `(` is a call, not a name, while the `(` is in the stage; a keyword is no
    /// name either.
    #[test]
    fn a_function_or_a_keyword_of_where_is_no_name() {
        let source = "where isnull(user) AND x";
        assert_eq!(
            names(source, &where_names(source, 0, source.len())),
            ["user", "x"]
        );
        let source = "where x(y)";
        assert_eq!(names(source, &where_names(source, 0, 7)), ["x"]);
    }

    /// A replaced letter counts in its own word, between the `_`s around it.
    #[test]
    fn a_short_word_is_the_one_between_the_underscores_around_the_letter() {
        assert!(short_word_swapped("ab_cdef_g", "ab_cxef_g"));
        assert!(!short_word_swapped("ab_cdefg_h", "ab_cxefg_h"));
        assert!(short_word_swapped("role_id", "rule_id"));
    }

    /// A macro or a group right after a tag ends its word; a quote starts one.
    #[test]
    fn a_macro_or_a_group_ends_a_tags_word_and_a_quote_starts_one() {
        let named = |source: &str| named_tags(source, 0, source.len());
        assert_eq!(named("tag=a`m` x"), ["a".to_owned()].into());
        assert_eq!(named("tag=a(x) y"), ["a".to_owned()].into());
        assert!(named("\"x\"tag=a y").is_empty());
        assert!(named("(tag=a) y").is_empty());
    }

    /// `(` after `where` opens a call's arguments: the names in them are read.
    #[test]
    fn a_name_in_a_calls_arguments_is_a_name() {
        let source = "where len(x)";
        assert_eq!(names(source, &where_names(source, 0, source.len())), ["x"]);
    }

    /// `name IN (...)` is a term, with or without a space before the list;
    /// a word that only starts with `IN` is none.
    #[test]
    fn a_term_with_in_needs_its_list() {
        for source in ["a IN (b)", "a IN(b)"] {
            assert_eq!(
                names(source, &search_terms(source, 0, source.len())),
                ["a"],
                "{source}"
            );
        }
        let source = "a INx";
        assert!(search_terms(source, 0, source.len()).is_empty());
    }

    #[test]
    fn a_plain_name_starts_with_a_lower_case_letter_or_an_underscore() {
        assert!(is_plain("_a"));
        assert!(is_plain("a_1"));
        assert!(!is_plain("1abc"));
        assert!(!is_plain("Ab"));
        assert!(!is_plain("aB"));
        assert!(!is_plain(""));
    }

    /// The fields of an event's time stamp are fields every event has, by their
    /// whole name only.
    #[test]
    fn the_date_fields_are_default_fields() {
        for name in [
            "date_hour",
            "date_mday",
            "date_minute",
            "date_month",
            "date_second",
            "date_wday",
            "date_year",
            "date_zone",
            "_time",
            "host",
        ] {
            assert!(is_default_field(name), "{name}");
        }
        for name in ["second", "date_", "date_secnd", "date_date_second", "hosts"] {
            assert!(!is_default_field(name), "{name}");
        }
    }
}
