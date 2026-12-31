//! ES|QL: the query inside `KQL("…")` and `QSTR("…")` (#4475) has, in the string,
//! what it has on its own. The strings are read here, not by the engine's code: the
//! tree gives the literal, and its escapes are decoded in this module.
//!
//! - `findings`: the outer analysis has each finding of the inner query's own
//!   engine, with its code and message, on the bytes of the string that write what
//!   it covers, and no other finding of that language there; and its suggestion,
//!   read back from the string, is the inner one. But a hint where the outer
//!   analysis has an ECS error is not said: it gives way to it, as in every
//!   language checked against ECS (`opentide_ecs::merge`).
//! - `cursor`: at the byte that writes byte `k` of the query, `query_at` answers
//!   the language, the whole query and `k`; hover and completion there are the
//!   inner query's own.

use std::collections::BTreeMap;

use opentide_analysis::{LanguageId, MemoryWorkspace};
use opentide_core::{Diagnostic, LineIndex, Severity, codes};
use opentide_esql::{SyntaxKind as K, SyntaxNode};
use opentide_lucene::Dialect;

use super::super::extra_max_input;

/// How many of a text's calls are asked at, and at how many places of each: an
/// answer reads the whole text.
const CALLS: usize = 4;
const PLACES: usize = 6;

/// A call whose first argument is a string.
struct Call {
    language: LanguageId,
    /// The string's body in the text, its quotes left out.
    body: std::ops::Range<usize>,
    /// What the string holds.
    query: String,
    /// Where each byte of `query`, and its end, is written in the text.
    places: Vec<usize>,
    /// Whether the string is a `"""` one, which has no escapes.
    raw: bool,
    /// The call's text after the string: its options.
    options: String,
}

/// The value of a string literal at `start` and the place of each of its bytes and of
/// its end; `None` for one with an escape ES|QL does not have.
fn decoded(raw: &str, start: usize) -> Option<(std::ops::Range<usize>, String, Vec<usize>)> {
    if let Some(body) = raw
        .strip_prefix("\"\"\"")
        .and_then(|r| r.strip_suffix("\"\"\""))
    {
        let from = start + 3;
        let places = (from..=from + body.len()).collect();
        return Some((from..from + body.len(), body.to_owned(), places));
    }
    let body = raw.strip_prefix('"')?.strip_suffix('"')?;
    let from = start + 1;
    let (mut query, mut places) = (String::new(), Vec::new());
    let mut chars = body.char_indices();
    while let Some((at, c)) = chars.next() {
        let value = if c == '\\' {
            match chars.next()?.1 {
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                c @ ('"' | '\\') => c,
                _ => return None,
            }
        } else {
            c
        };
        // The bytes of a character are written one after the other.
        places.extend((0..value.len_utf8()).map(|n| from + at + n));
        query.push(value);
    }
    places.push(from + body.len());
    Some((from..from + body.len(), query, places))
}

/// The calls of `text` whose string is the query: what follows the string is a `,`, a
/// `)` or a comment (`KQL("a:"b"")` is no string of a query).
fn calls(text: &str) -> Vec<Call> {
    opentide_esql::syntax_tree(text)
        .descendants()
        .filter(|node| node.kind() == K::FUNCTION_CALL)
        .filter_map(|node| call(&node, text))
        .collect()
}

fn call(node: &SyntaxNode, text: &str) -> Option<Call> {
    let slice = |n: &SyntaxNode| {
        let range = std::ops::Range::<usize>::from(n.text_range());
        (range.start, text.get(range).unwrap_or_default())
    };
    let mut children = node.children();
    let (_, name) = slice(&children.next()?);
    let language = match name.trim().to_ascii_lowercase().as_str() {
        "kql" => LanguageId::Kuery,
        "qstr" => LanguageId::Lucene,
        _ => return None,
    };
    let string = children.next().filter(|n| n.kind() == K::STRING)?;
    let (start, raw) = slice(&string);
    let after = text.get(start + raw.len()..)?.trim_start();
    if !(after.is_empty() || after.starts_with([',', ')', '/'])) {
        return None;
    }
    let (body, query, places) = decoded(raw, start)?;
    Some(Call {
        language,
        body,
        query,
        places,
        raw: raw.starts_with("\"\"\""),
        options: slice(node)
            .1
            .get(start + raw.len() - usize::from(node.text_range().start())..)
            .unwrap_or_default()
            .to_owned(),
    })
}

/// A finding as the two analyses are compared by: its code, its severity, its message,
/// the bytes of the text it covers, and what it suggests.
type Found = (String, &'static str, String, usize, usize, Option<String>);

/// How many times each finding is made.
fn counted(found: impl Iterator<Item = Found>) -> BTreeMap<Found, usize> {
    let mut all = BTreeMap::new();
    for one in found {
        *all.entry(one).or_default() += 1;
    }
    all
}

/// The findings of `call`'s query by its own engine, at their places in the text.
fn inner(call: &Call, lenient: bool) -> BTreeMap<Found, usize> {
    let result = if call.language == LanguageId::Kuery {
        opentide_kuery::elasticsearch::analyze(&call.query, opentide_lucene::parses)
    } else {
        opentide_lucene::analyze_with(&call.query, Dialect::Esql { lenient })
    };
    let lines = LineIndex::new(&call.query);
    let place = |at: usize| call.places.get(at).copied().unwrap_or(usize::MAX);
    counted(result.diagnostics.into_iter().map(|d| {
        (
            d.code,
            d.severity.as_str(),
            d.message,
            place(lines.offset(d.range.start)),
            place(lines.offset(d.range.end)),
            d.suggestion,
        )
    }))
}

/// The outer analysis's findings about `call`'s query, their suggestions read back
/// from the string.
fn outer(call: &Call, diagnostics: &[Diagnostic], lines: &LineIndex<'_>) -> BTreeMap<Found, usize> {
    let prefix = if call.language == LanguageId::Kuery {
        "kuery_"
    } else {
        "lucene_"
    };
    counted(diagnostics.iter().filter_map(|d| {
        let (start, end) = (lines.offset(d.range.start), lines.offset(d.range.end));
        let inside = call.body.start <= start && end <= call.body.end;
        (inside && d.code.starts_with(prefix)).then(|| {
            let suggestion = d.suggestion.as_ref().map(|fix| {
                if call.raw {
                    return fix.clone();
                }
                decoded(&format!("\"{fix}\""), 0)
                    .map_or_else(|| format!("no string: {fix}"), |(_, fix, _)| fix)
            });
            (
                d.code.clone(),
                d.severity.as_str(),
                d.message.clone(),
                start,
                end,
                suggestion,
            )
        })
    }))
}

/// The bytes each ECS error of the outer analysis covers.
fn ecs_errors(diagnostics: &[Diagnostic], lines: &LineIndex<'_>) -> Vec<(usize, usize)> {
    diagnostics
        .iter()
        .filter(|d| d.code.starts_with("ecs_") && d.severity == Severity::Error)
        .map(|d| (lines.offset(d.range.start), lines.offset(d.range.end)))
        .collect()
}

/// Whether `found` is a hint an ECS error of `errors` takes the place of: the two
/// ranges share a byte, or are the same.
fn gives_way(found: &Found, errors: &[(usize, usize)]) -> bool {
    let (severity, start, end) = (found.1, found.3, found.4);
    severity == Severity::Hint.as_str()
        && errors
            .iter()
            .any(|&(from, to)| (start < to && from < end) || (start, end) == (from, to))
}

/// What `options`, a call's text after its string, says of the query: whether it runs
/// leniently, and whether it names a default field. One option as the generator writes it is
/// read; of any other text that names one, each answer it can mean is right.
fn modes(options: &str) -> Vec<(bool, bool)> {
    match options {
        ", {\"default_field\": \"message\"})" => return vec![(true, true)],
        ", {\"lenient\": false})" => return vec![(false, false)],
        ", {\"lenient\": \"true\"})" => return vec![(true, false)],
        _ => {}
    }
    let lenient: &[bool] = if options.contains("lenient") {
        &[true, false]
    } else {
        &[true]
    };
    let named: &[bool] = if options.contains("default_field") {
        &[true, false]
    } else {
        &[false]
    };
    lenient
        .iter()
        .flat_map(|&lenient| named.iter().map(move |&field| (lenient, field)))
        .collect()
}

/// `findings`: what the outer analysis says wrong of `call`'s query, if it does.
fn findings_fault(
    call: &Call,
    diagnostics: &[Diagnostic],
    lines: &LineIndex<'_>,
) -> Option<String> {
    let found = outer(call, diagnostics, lines);
    let errors = ecs_errors(diagnostics, lines);
    let mut expected = Vec::new();
    for (lenient, default_field) in modes(&call.options) {
        let mut all = inner(call, lenient);
        all.retain(|found, _| !gives_way(found, &errors));
        if default_field {
            all.retain(|found, _| {
                found.0 != codes::KUERY_FREE_TEXT && found.0 != codes::LUCENE_BARE_TERM
            });
        }
        expected.push(all);
    }
    (!expected.contains(&found)).then(|| {
        format!(
            "the query {:?} has {:?} on its own and {found:?} in the string",
            call.query,
            expected.first()
        )
    })
}

/// `cursor`: what is wrong at a place of `call`'s query, if something is.
fn cursor_fault(call: &Call, text: &str) -> Option<String> {
    let ask = |language, text: &str, offset| {
        let host = MemoryWorkspace { files: Vec::new() };
        let labels: Vec<String> = opentide_analysis::completions(&host, language, text, offset)
            .into_iter()
            .map(|item| item.label)
            .collect();
        (
            opentide_analysis::hover(&host, language, text, offset),
            labels,
        )
    };
    let boundaries: Vec<usize> = (0..=call.query.len())
        .filter(|&at| call.query.is_char_boundary(at))
        .collect();
    // The first and the last, and some between, evenly.
    let step = boundaries.len().div_ceil(PLACES).max(1);
    let last = boundaries.last().copied();
    let asked = boundaries.into_iter().step_by(step).chain(last);
    asked.into_iter().find_map(|at| {
        let offset = call.places.get(at).copied()?;
        let found = opentide_esql::query_at(text, offset);
        let right = found
            .as_ref()
            .is_some_and(|q| q.language == call.language && q.text == call.query && q.offset == at);
        if !right {
            return Some(format!(
                "at byte {offset}, byte {at} of the query {:?}, `query_at` says {found:?}",
                call.query
            ));
        }
        (ask(LanguageId::Esql, text, offset) != ask(call.language, &call.query, at)).then(|| {
            format!(
                "hover or completion at byte {offset} is not that of byte {at} of the query {:?}",
                call.query
            )
        })
    })
}

/// The checks of the module's header on the analysis of `text`.
pub(super) fn fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let calls = calls(text);
    if calls.is_empty() {
        return None;
    }
    let lines = LineIndex::new(text);
    calls
        .iter()
        .find_map(|call| findings_fault(call, diagnostics, &lines))
        .or_else(|| {
            // Where the text does not parse, an earlier string may be read as still open,
            // and a string the parser took for the first argument may not be. Each request
            // reads the whole text, so a long one is not asked.
            let whole = diagnostics
                .iter()
                .all(|d| d.code != codes::ESQL_PARSE_ERROR);
            if !whole || text.len() > extra_max_input(LanguageId::Esql) {
                return None;
            }
            calls
                .iter()
                .take(CALLS)
                .find_map(|call| cursor_fault(call, text))
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn found(text: &str) -> Vec<Diagnostic> {
        opentide_esql::analyze(text).diagnostics
    }

    const QUERIES: [&str; 7] = [
        // An escape and characters of two and four bytes before the finding.
        r#"FROM i | WHERE KQL("a:\"é😀\\\\x\" and b:1 or c:2")"#,
        r#"FROM i | WHERE kql("""a:"é" and b:1 or c:2""", {"boost": 1})"#,
        r#"FROM i | WHERE QSTR("a:1 AND (b:2")"#,
        r#"FROM i | WHERE QSTR("a:/fo[o/ b", {"lenient": false, "default_field": "c"})"#,
        // The suggestion is written with its backslash escaped.
        r#"FROM i | WHERE KQL("a:\"C:\\\\\" or b:\"x\"")"#,
        r#"FROM i | WHERE KQL("") AND QSTR(/* c */ "x")"#,
        // #5589: the hint on the `?` gives way to the ECS error at the value.
        r#"FROM logs-* | WHERE KQL("client.nat.ip:p?apa and host.name:a?b")"#,
    ];

    #[test]
    fn the_real_answers_pass() {
        for text in QUERIES {
            assert!(!calls(text).is_empty(), "{text}");
            assert_eq!(fault(text, &found(text)), None, "{text}");
        }
        // An earlier string left open, no first argument, and `"""` elsewhere in the call.
        for text in [
            r#"FROM i | WHERE KQL("""x" | WHERE KQL("b")"#,
            r#"FROM i | WHERE KQL(, "x")"#,
            r#"FROM i | WHERE QSTR("fo*o:b", {"default_field": """x"""})"#,
            r#"FROM i | WHERE QSTR("fo*o:b" /* """ */)"#,
        ] {
            assert_eq!(fault(text, &found(text)), None, "{text}");
        }
        // An option of another name, a blank apart.
        for text in [
            r#"FROM i | WHERE KQL("a b", {"default_fi eld": "message"})"#,
            r#"FROM i | WHERE KQL("a b", {"default_field ": "message"})"#,
            r#"FROM i | WHERE QSTR("a:/fo[o/ b", {"len ient": false})"#,
        ] {
            assert_eq!(fault(text, &found(text)), None, "{text}");
        }
        // No query of a string: another function's, a parameter, a string a quote ends early.
        for text in [
            r#"FROM i | WHERE STARTS_WITH(a, "a:(")"#,
            "FROM i | WHERE KQL(?q)",
            r#"FROM i | WHERE KQL("a:"b"")"#,
        ] {
            assert!(calls(text).is_empty(), "{text}");
        }
    }

    /// A finding lost, moved by a byte, given twice, or with its suggestion as the inner
    /// query writes it fails the check.
    #[test]
    fn a_wrong_answer_fails() {
        for text in &QUERIES[..5] {
            let real = found(text);
            let at = real
                .iter()
                .position(|d| d.code.starts_with("kuery_") || d.code.starts_with("lucene_"))
                .unwrap_or_else(|| panic!("{text}: {real:?}"));
            let mut lost = real.clone();
            lost.remove(at);
            let mut moved = real.clone();
            moved[at].range.start.character -= 1;
            let mut twice = real.clone();
            twice.push(real[at].clone());
            let mut fixed = real.clone();
            fixed[at].suggestion = Some("\\u005C".to_owned());
            for wrong in [lost, moved, twice, fixed] {
                assert!(fault(text, &wrong).is_some(), "{text}: {wrong:?}");
            }
        }
    }

    /// #5589: only an ECS error takes a hint's place; without it the hint is missing.
    #[test]
    fn a_hint_is_left_out_only_where_an_ecs_error_takes_its_place() {
        let text = r#"FROM logs-* | WHERE KQL("client.nat.ip:p?apa")"#;
        let real = found(text);
        assert!(real.iter().all(|d| d.code != codes::KUERY_QUESTION_MARK));
        assert!(real.iter().any(|d| d.code == codes::ECS_TYPE_MISMATCH));
        assert_eq!(fault(text, &real), None);
        let without: Vec<Diagnostic> = real
            .into_iter()
            .filter(|d| d.code != codes::ECS_TYPE_MISMATCH)
            .collect();
        assert!(fault(text, &without).is_some());
    }

    /// A finding at another severity fails, and so does one an option written plainly
    /// takes away or brings.
    #[test]
    fn an_option_and_a_severity_are_held() {
        let text = r#"FROM i | WHERE KQL("a b")"#;
        let named = r#"FROM i | WHERE KQL("a b", {"default_field": "message"})"#;
        let real = found(text);
        assert!(real.iter().any(|d| d.code == codes::KUERY_FREE_TEXT));
        assert!(fault(named, &real).is_some());
        assert_eq!(fault(named, &found(named)), None);
        let mut louder = real;
        for d in &mut louder {
            d.severity = Severity::Error;
        }
        assert!(fault(text, &louder).is_some());
        let mixed = r#", {"lenient": true, "default_field": "x"})"#;
        assert_eq!(modes(mixed).len(), 4);
        assert_eq!(modes(")"), [(true, false)]);
        assert_eq!(modes(r#", {"lenient": false})"#), [(false, false)]);
    }

    /// The place of each byte: an escape's two bytes write one, and a raw string's are its own.
    #[test]
    fn a_string_is_decoded_with_the_place_of_each_byte() {
        let (body, query, places) = decoded(r#""a\"é\\""#, 10).expect("a string");
        assert_eq!((body, query.as_str()), (11..18, "a\"é\\"));
        assert_eq!(places, [11, 12, 14, 15, 16, 18]);
        let (body, query, places) = decoded(r#""""a\"""""#, 0).expect("a raw string");
        assert_eq!((body, query.as_str()), (3..6, "a\\\""));
        assert_eq!(places, [3, 4, 5, 6]);
        assert_eq!(decoded(r#""a\x""#, 0), None);
        assert_eq!(decoded("\"a", 0), None);
    }
}
