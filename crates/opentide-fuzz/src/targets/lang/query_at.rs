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

/// The target: see the module.
pub fn run(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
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
    check(language, platform, position, stack, text);
    Ok(())
}

/// What `analyze_query_at` must answer for one request.
pub fn check(
    language: LanguageId,
    platform: Option<&str>,
    position: QueryPosition,
    stack: Option<&str>,
    text: &str,
) {
    let request = QueryRequest::new(language, text)
        .with_platform(platform)
        .with_stack(stack);
    let found = analyze_query_at(&request, position);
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
        return;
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
        in_block(language, platform, text, &object, &found);
    }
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
        && text.trim_end().len()
            == text
                .len()
                .saturating_sub(text.len() - text.trim_end().len());
    if !plain {
        return None;
    }
    let head = match (platform, language) {
        ("sentinel" | "microsoft_defender", LanguageId::Kql)
        | ("splunk", LanguageId::Spl)
        | ("crowdstrike", LanguageId::Cql)
        | ("carbon_black_cloud", LanguageId::Lucene) => String::new(),
        ("elastic", LanguageId::Esql) => "    type: esql\n".to_string(),
        ("elastic", LanguageId::Eql) => "    type: eql\n".to_string(),
        ("elastic", LanguageId::Kuery) => "    type: query\n    language: kuery\n".to_string(),
        ("elastic", LanguageId::Lucene) => "    type: query\n    language: lucene\n".to_string(),
        _ => return None,
    };
    let body: String = text
        .lines()
        .map(|line| {
            if line.is_empty() {
                "\n".to_string()
            } else {
                format!("      {line}\n")
            }
        })
        .collect();
    Some(format!(
        "name: r\nmetadata:\n  schema: rule::1.0\nconfigurations:\n  {platform}:\n{head}    query: |-\n{body}"
    ))
}

/// The findings of the query in `object` are `found`'s.
fn in_block(
    language: LanguageId,
    platform: &str,
    text: &str,
    object: &str,
    found: &[opentide_analysis::Diagnostic],
) {
    let host = MemoryWorkspace::default();
    let reports = analyze_queries(&host, object);
    let mut ours = reports.iter().filter(|report| {
        report.language == language
            && report.platform == platform
            && report.field_path.last().map(String::as_str) == Some("query")
    });
    let (Some(report), None) = (ours.next(), ours.next()) else {
        return;
    };
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        oracles::same_codes(found, &report.diagnostics);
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
}
