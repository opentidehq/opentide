//! `query_at` (#2768): a query checked on its own, in a position, on a platform
//! and a stack: `analyze_query_at`, `validate_position` and
//! `StackTarget::parse`.
//!
//! The input is four bytes (the language, the platform, the position and the
//! stack, each taken modulo its choices; a stack byte of 6 or 7 takes the
//! text's first line as the stack, so that `StackTarget::parse` reads what a
//! user types), then the query's text up to its first invalid UTF-8 byte.

use arbitrary::Unstructured;
use opentide_analysis::{
    LanguageId, MemoryWorkspace, QueryPosition, QueryRequest, analyze_queries, analyze_query_at,
    codes, validate_position,
};
use opentide_core::Range;
use opentide_esql::StackTarget;

use super::{STACKS, platforms};
use crate::input::{rest, valid_prefix};
use crate::oracles;

/// What [`draw`] reads from the front of the input: the request [`check`] is
/// asked, and the query's text.
type Drawn<'a> = (
    LanguageId,
    Option<&'a str>,
    QueryPosition,
    Option<&'a str>,
    &'a str,
);

/// Reads the language, the platform, the position and the stack from the first
/// four bytes, each modulo its choices, and the text from the rest.
fn draw<'a>(u: &mut Unstructured<'a>) -> Drawn<'a> {
    let mut byte = || {
        u.bytes(1)
            .ok()
            .and_then(<[u8]>::first)
            .copied()
            .unwrap_or(0)
    };
    let languages = LanguageId::QUERY_LANGUAGES;
    let language = languages
        .get(byte() as usize % languages.len())
        .copied()
        .unwrap_or(LanguageId::Kql);
    let all = platforms(language);
    let platform = all.get(byte() as usize % all.len()).copied().unwrap_or("");
    let position = if byte() % 2 == 0 {
        QueryPosition::Search
    } else {
        QueryPosition::Rule
    };
    let stack_byte = byte();
    let text = valid_prefix(rest(u));
    let typed = text.lines().next().unwrap_or_default();
    let stack = match stack_byte % 8 {
        6 | 7 => Some(typed),
        n => STACKS.get(n as usize).copied().flatten(),
    };
    // An empty platform is no platform: a rule on it is refused.
    let platform = (!platform.is_empty() || stack_byte % 2 == 0).then_some(platform);
    (language, platform, position, stack, text)
}

/// The target: see the module.
pub fn run(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let (language, platform, position, stack, text) = draw(u);
    check(language, platform, position, stack, text);
    Ok(())
}

/// The comparisons [`check`] made besides the request's own answer.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Compared {
    /// An ES|QL query with a stack that does not read was checked against the same
    /// query with none: a stack that is no stack checks every one.
    pub stackless: bool,
    /// The findings were compared with the same query in its platform's rule
    /// block: only a query read as a rule, on a platform whose block carries it,
    /// for no particular stack.
    pub block: bool,
}

/// What `analyze_query_at` must answer for one request. Returns the comparisons
/// it made.
pub fn check(
    language: LanguageId,
    platform: Option<&str>,
    position: QueryPosition,
    stack: Option<&str>,
    text: &str,
) -> Compared {
    let mut compared = Compared::default();
    let request = QueryRequest::new(language, text)
        .with_platform(platform)
        .with_stack(stack);
    // The work the check takes grows with the query and no faster.
    let work = super::Work::read(language);
    let found = analyze_query_at(&request, position);
    work.check(language, text.len());
    // The position needs a platform, or says so and checks nothing.
    let refused = validate_position(&request, position).is_err();
    let needs = found
        .iter()
        .filter(|d| d.code == codes::QUERY_POSITION_NEEDS_PLATFORM)
        .count();
    if refused {
        assert!(
            needs == 1 && found.len() == 1,
            "query_at: a rule with no platform is one error and no check: {:?}",
            found.iter().map(|d| &d.code).collect::<Vec<_>>()
        );
        return compared;
    }
    assert!(needs == 0, "query_at: a request that is valid was refused");
    let ranges: Vec<Range> = found.iter().map(|d| d.range).collect();
    oracles::ranges_valid(text, &ranges);
    oracles::deterministic(text.as_bytes(), || {
        analyze_query_at(&request, position)
            .into_iter()
            .map(|d| (d.code, d.range, d.message))
            .collect::<Vec<_>>()
    });
    // A stack that does not parse is no stack: it checks every one.
    if let Some(stack) = stack {
        let parsed = StackTarget::parse(stack);
        match parsed {
            Some(target) => {
                assert_eq!(
                    StackTarget::parse(&target.to_string()),
                    Some(target),
                    "query_at: stack {stack:?} is {target} and `{target}` does not read back"
                );
            }
            None if language == LanguageId::Esql => {
                let none = QueryRequest::new(language, text).with_platform(platform);
                oracles::same_codes(&found, &analyze_query_at(&none, position));
                compared.stackless = true;
            }
            None => {}
        }
    }
    // The same query in a rule block of its platform has the same findings.
    if position == QueryPosition::Rule
        && stack.is_none()
        && let Some(platform) = platform
        && let Some(object) = rule_object(language, platform, text)
    {
        compared.block = in_block(language, platform, text, &object, &found);
    }
    compared
}

/// The Tide object whose `platform` block carries `text` as its query, when
/// the language is one that block reads and the text can be a YAML block
/// scalar as it is: no tab or other control, no line break but `\n`, no
/// leading blank, nothing a YAML reader folds.
fn rule_object(language: LanguageId, platform: &str, text: &str) -> Option<String> {
    let plain = !text.is_empty()
        && !text.starts_with([' ', '\n'])
        && !text.contains(['\u{85}', '\u{2028}', '\u{2029}', '\u{feff}'])
        && text.chars().all(|c| c == '\n' || !c.is_control())
        // The block is `|-`, which strips the last line break, and a query's
        // trailing white space is part of what it means (Lucene's `+` followed
        // by white space is a term, `+` ending the text is a syntax error,
        // #3017): a text that ends in white space is not the block's.
        && text.trim_end().len() == text.len();
    if !plain {
        return None;
    }
    // The block's own lines before the query, the key the query is under, and
    // how far the query's lines are indented.
    let (head, key, indent) = match (platform, language) {
        ("sentinel" | "microsoft_defender", LanguageId::Kql)
        | ("splunk", LanguageId::Spl)
        | ("crowdstrike", LanguageId::Cql)
        | ("carbon_black_cloud" | "graylog", LanguageId::Lucene) => ("", "    query: |-\n", 6),
        ("elastic", LanguageId::Esql) => ("    type: esql\n", "    query: |-\n", 6),
        ("elastic", LanguageId::Eql) => ("    type: eql\n", "    query: |-\n", 6),
        ("elastic", LanguageId::Kuery) => (
            "    type: query\n    language: kuery\n",
            "    query: |-\n",
            6,
        ),
        ("elastic", LanguageId::Lucene) => (
            "    type: query\n    language: lucene\n",
            "    query: |-\n",
            6,
        ),
        ("datadog", LanguageId::Datadog) => ("    queries:\n", "      - query: |-\n", 10),
        ("exabeam", LanguageId::Exabeam) => ("    sequences:\n", "      - query: |-\n", 10),
        ("sentinel_one", LanguageId::S1ql) => (
            "    condition:\n      type: Single Event\n      single_event:\n",
            "        query: |-\n",
            10,
        ),
        ("sysdig", LanguageId::Falco) => ("", "    condition: |-\n", 6),
        ("bitdefender", LanguageId::Yara) => ("    yara:\n", "      signature: |-\n", 8),
        _ => return None,
    };
    let pad = " ".repeat(indent);
    let body: String = text
        .lines()
        .map(|line| {
            if line.is_empty() {
                "\n".to_string()
            } else {
                format!("{pad}{line}\n")
            }
        })
        .collect();
    Some(format!(
        "name: r\nmetadata:\n  schema: rule::1.0\nconfigurations:\n  {platform}:\n{head}{key}{body}"
    ))
}

/// Codes a rule block raises from its other fields, which a query on its own
/// cannot: Defender's alert mapping (`opentide_analysis::analyze_query_at`).
const BLOCK_ONLY: [&str; 1] = ["microsoft_defender_unprojected_output"];

/// The findings of the query in `object` are `found`'s.
fn in_block(
    language: LanguageId,
    platform: &str,
    text: &str,
    object: &str,
    found: &[opentide_analysis::Diagnostic],
) -> bool {
    let host = MemoryWorkspace::default();
    let reports = analyze_queries(&host, object);
    let mut ours = reports.iter().filter(|report| {
        report.language == language
            && report.platform == platform
            && matches!(
                report.field_path.last().map(String::as_str),
                Some("query" | "condition" | "signature")
            )
    });
    let (Some(report), None) = (ours.next(), ours.next()) else {
        return false;
    };
    // The checks that read the rest of a block need the object, not the
    // query (`analyze_query_at`'s docs): they are left out of both.
    let keep = |d: &&opentide_analysis::Diagnostic| !BLOCK_ONLY.contains(&d.code.as_str());
    let ours: Vec<_> = found.iter().filter(keep).cloned().collect();
    let block: Vec<_> = report.diagnostics.iter().filter(keep).cloned().collect();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        oracles::same_codes(&ours, &block);
    }));
    if let Err(payload) = result {
        let message = payload
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| payload.downcast_ref::<&str>().map(|m| (*m).to_owned()))
            .unwrap_or_default();
        panic!(
            "query_at: {language:?} on {platform} at rule differs from the same query in its block: {message}\n  query: {}",
            text.escape_debug()
        );
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    fn drawn(bytes: &[u8]) -> Drawn<'_> {
        draw(&mut Unstructured::new(bytes))
    }

    #[test]
    fn the_first_byte_picks_the_language() {
        assert_eq!(drawn(&[0, 0, 0, 0]).0, LanguageId::Kql);
        for byte in [1u8, 15, 29] {
            assert_eq!(drawn(&[byte, 0, 0, 0]).0, LanguageId::Spl, "{byte}");
        }
    }

    #[test]
    fn the_second_byte_picks_the_platform_of_the_language() {
        // KQL's platforms: none, sentinel, microsoft_defender; with an even stack byte.
        assert_eq!(drawn(&[0, 0, 0, 0]).1, Some(""));
        assert_eq!(drawn(&[0, 3, 0, 0]).1, Some(""));
        for byte in [1u8, 4] {
            assert_eq!(drawn(&[0, byte, 0, 0]).1, Some("sentinel"), "{byte}");
        }
        for byte in [2u8, 5] {
            assert_eq!(
                drawn(&[0, byte, 0, 0]).1,
                Some("microsoft_defender"),
                "{byte}"
            );
        }
    }

    #[test]
    fn the_third_byte_picks_the_position() {
        for byte in [0u8, 2, 4] {
            assert!(drawn(&[0, 0, byte, 0]).2 == QueryPosition::Search, "{byte}");
        }
        for byte in [1u8, 3] {
            assert!(drawn(&[0, 0, byte, 0]).2 == QueryPosition::Rule, "{byte}");
        }
    }

    #[test]
    fn the_fourth_byte_picks_the_stack_and_6_and_7_read_the_first_line() {
        assert_eq!(drawn(&[0, 0, 0, 0]).3, None);
        assert_eq!(drawn(&[0, 0, 0, 2]).3, Some("9.1"));
        assert_eq!(drawn(&[0, 0, 0, 3]).3, Some("9.5"));
        assert_eq!(drawn(&[0, 0, 0, 11]).3, Some("9.5"));
        for byte in [6u8, 7, 14] {
            let mut bytes = vec![0, 0, 0, byte];
            bytes.extend_from_slice(b"9.1\nsecond");
            assert_eq!(drawn(&bytes).3, Some("9.1"), "{byte}");
            assert_eq!(drawn(&bytes).4, "9.1\nsecond");
        }
    }

    /// An empty platform is no platform for an odd stack byte, and is the empty
    /// platform, which a rule refuses, for an even one; a named platform is kept.
    #[test]
    fn an_empty_platform_is_none_for_an_odd_stack_byte() {
        assert_eq!(drawn(&[0, 0, 0, 1]).1, None);
        assert_eq!(drawn(&[0, 0, 0, 3]).1, None);
        assert_eq!(drawn(&[0, 0, 0, 2]).1, Some(""));
        assert_eq!(drawn(&[0, 0, 0, 4]).1, Some(""));
        assert_eq!(drawn(&[0, 1, 0, 1]).1, Some("sentinel"));
        assert_eq!(drawn(&[0, 1, 0, 2]).1, Some("sentinel"));
    }

    /// The target reads a request from its bytes and checks it: it is not a
    /// no-op (a KQL query is parsed by it).
    #[test]
    fn the_target_checks_the_request_its_bytes_name() {
        let mut bytes = vec![0u8; 5];
        bytes.extend_from_slice(b"T | take 1");
        let before = opentide_kql::inspect::parse_count();
        let mut u = Unstructured::new(&bytes);
        run(&mut u).expect("run");
        assert!(
            opentide_kql::inspect::parse_count() > before,
            "the target parsed no query"
        );
    }

    /// #3017: `+\n` on Elastic is no syntax error (Lucene reads `+` and the line
    /// break after it as a term), and the same text in a `|-` block is `+`,
    /// which is one. The comparison is not made for a text that ends in white
    /// space: the block is not the same query.
    #[test]
    fn a_text_ending_in_white_space_is_not_put_in_a_block() {
        for text in ["+\n", "+ ", "a +\n", "x:y\n\n"] {
            assert_eq!(
                rule_object(LanguageId::Lucene, "elastic", text),
                None,
                "{text:?}"
            );
        }
        assert!(rule_object(LanguageId::Lucene, "elastic", "+").is_some());
        assert!(rule_object(LanguageId::Lucene, "elastic", "a\nb").is_some());
        // The saved input: it is the target's own check that must hold.
        check(
            LanguageId::Lucene,
            Some("elastic"),
            QueryPosition::Rule,
            None,
            "+\n",
        );
    }

    /// Every platform and language `rule_object` knows reaches a report in its
    /// block: the comparison runs, it is not skipped for want of a match.
    #[test]
    fn every_head_reaches_its_block() {
        let heads: [(LanguageId, &str, &str); 15] = [
            (LanguageId::Kql, "sentinel", "SecurityEvent | take 1"),
            (
                LanguageId::Kql,
                "microsoft_defender",
                "DeviceProcessEvents | take 1",
            ),
            (
                LanguageId::Spl,
                "splunk",
                "index=main | stats count by host",
            ),
            (
                LanguageId::Cql,
                "crowdstrike",
                "#event_simpleName=ProcessRollup2",
            ),
            (
                LanguageId::Lucene,
                "carbon_black_cloud",
                "process_name:cmd.exe",
            ),
            (LanguageId::Lucene, "graylog", "message:foo"),
            (LanguageId::Lucene, "elastic", "process.name:cmd.exe"),
            (LanguageId::Esql, "elastic", "FROM logs-* | LIMIT 1"),
            (
                LanguageId::Eql,
                "elastic",
                "process where process.name == \"a\"",
            ),
            (LanguageId::Kuery, "elastic", "process.name: a"),
            (LanguageId::Datadog, "datadog", "source:okta"),
            (
                LanguageId::S1ql,
                "sentinel_one",
                "event.type = 'Login' and src.ip.address = '10.0.0.1'",
            ),
            (
                LanguageId::Exabeam,
                "exabeam",
                "SELECT user WHERE vendor:\"a\"",
            ),
            (LanguageId::Falco, "sysdig", "evt.type = open"),
            (
                LanguageId::Yara,
                "bitdefender",
                "rule a { condition: true }",
            ),
        ];
        for (language, platform, text) in heads {
            let request = QueryRequest::new(language, text).with_platform(Some(platform));
            let found = analyze_query_at(&request, QueryPosition::Rule);
            let object = rule_object(language, platform, text)
                .unwrap_or_else(|| panic!("{platform} {language:?}: no rule block"));
            assert!(
                in_block(language, platform, text, &object, &found),
                "{platform} {language:?}: no report found in the block:\n{object}"
            );
        }
    }

    /// What no block carries: YARA-L, HarfangLab's YARA, a text a block scalar
    /// cannot hold.
    #[test]
    fn what_has_no_block_is_not_compared() {
        assert!(rule_object(LanguageId::Yaral, "google_secops", "rule r {}").is_none());
        assert!(rule_object(LanguageId::Yara, "harfanglab", "rule a {}").is_none());
        assert!(rule_object(LanguageId::Kql, "sentinel", " T").is_none());
        assert!(rule_object(LanguageId::Kql, "sentinel", "T\t| take 1").is_none());
    }
    /// The comparison with the rule block is made for a rule on a platform
    /// whose block carries the query, and for nothing else.
    #[test]
    fn only_a_rule_on_a_platform_with_a_block_is_compared_with_it() {
        let block = |language, platform, position, stack, text| {
            check(language, platform, position, stack, text).block
        };
        let query = "SecurityEvent | take 1";
        let sentinel = Some("sentinel");
        assert!(block(
            LanguageId::Kql,
            sentinel,
            QueryPosition::Rule,
            None,
            query
        ));
        // A search is no rule.
        assert!(!block(
            LanguageId::Kql,
            sentinel,
            QueryPosition::Search,
            None,
            query
        ));
        // A stack is a request for one engine: no block says it.
        let esql = Some("elastic");
        let from = "FROM a | LIMIT 1";
        assert!(block(
            LanguageId::Esql,
            esql,
            QueryPosition::Rule,
            None,
            from
        ));
        assert!(!block(
            LanguageId::Esql,
            esql,
            QueryPosition::Rule,
            Some("9.1"),
            from
        ));
        // No platform: a search is not compared, a rule is refused.
        assert!(!block(
            LanguageId::Kql,
            None,
            QueryPosition::Search,
            None,
            query
        ));
        assert!(!block(
            LanguageId::Kql,
            None,
            QueryPosition::Rule,
            None,
            query
        ));
        // A platform whose blocks the target does not build.
        let yara = "rule a { condition: true }";
        assert!(!block(
            LanguageId::Yara,
            Some("harfanglab"),
            QueryPosition::Rule,
            None,
            yara
        ));
    }

    /// An ES|QL query with a stack that is no stack is checked against the same
    /// query with none; one with a stack that reads, with none, or in another
    /// language, is not.
    #[test]
    fn a_stack_that_does_not_read_is_checked_against_none() {
        let stackless = |language, platform, stack, text| {
            check(language, platform, QueryPosition::Search, stack, text).stackless
        };
        let from = "FROM a | LIMIT 1";
        let esql = Some("elastic");
        assert!(stackless(
            LanguageId::Esql,
            esql,
            Some("no such stack"),
            from
        ));
        assert!(stackless(LanguageId::Esql, esql, Some(""), from));
        assert!(!stackless(LanguageId::Esql, esql, Some("9.1"), from));
        assert!(!stackless(LanguageId::Esql, esql, Some("serverless"), from));
        assert!(!stackless(LanguageId::Esql, esql, None, from));
        let kql = "SecurityEvent | take 1";
        assert!(!stackless(
            LanguageId::Kql,
            Some("sentinel"),
            Some("no such stack"),
            kql
        ));
        assert!(!stackless(
            LanguageId::Eql,
            esql,
            Some("no such stack"),
            "process where a"
        ));
    }

    /// The block's query is the one of the language and the platform asked for, and no other:
    /// a report of another language or another platform is not "the same query in its block".
    #[test]
    fn a_block_holds_the_query_only_of_its_own_language_and_platform() {
        let text = "SecurityEvent | take 1";
        let request = QueryRequest::new(LanguageId::Kql, text).with_platform(Some("sentinel"));
        let found = analyze_query_at(&request, QueryPosition::Rule);
        let object = rule_object(LanguageId::Kql, "sentinel", text).expect("a rule object");
        assert!(in_block(LanguageId::Kql, "sentinel", text, &object, &found));
        // Same platform, other language; same language, other platform.
        assert!(!in_block(
            LanguageId::Spl,
            "sentinel",
            text,
            &object,
            &found
        ));
        assert!(!in_block(
            LanguageId::Kql,
            "microsoft_defender",
            text,
            &object,
            &found
        ));
        // Neither.
        assert!(!in_block(LanguageId::Spl, "splunk", text, &object, &found));
    }
}
