//! The unit tests of the checks, the highlight and the assists.

use super::*;
use crate::check::{VISITS, looks_like_regex};
use crate::highlight::CAPTURES;
use opentide_core::{Diagnostic, Severity, codes};

/// [`super::analyze`] with a Lucene grammar that accepts nothing: the
/// Lucene engine depends on this crate, so its verdict is out of reach
/// here. opentide-lucene's `tests/language_hints.rs` runs the two
/// engines together.
fn analyze(source: &str) -> AnalyzeResult {
    super::analyze(source, |_| false)
}

#[test]
fn range_on_an_ecs_text_field_is_a_hint() {
    let hints = |src: &str| -> Vec<String> {
        analyze(src)
            .diagnostics
            .into_iter()
            .filter(|d| d.code == codes::KUERY_RANGE_TYPE)
            .map(|d| d.message)
            .collect()
    };
    assert_eq!(hints("process.name >= 10").len(), 1);
    assert!(hints("source.port >= 1024").is_empty());
    assert!(hints("@timestamp > now-1d").is_empty());
    assert!(hints("my.custom.count > 5").is_empty());
    // A quoted field name is read as Kibana reads it, escapes decoded
    // (review of #3194): it named no ECS field.
    assert_eq!(hints(r#""process\u002Ename" >= 10"#).len(), 1);
    assert_eq!(hints(r#""process.name" >= 10"#).len(), 1);
    // Kibana trims an unquoted field name and keeps a quoted one's spaces
    // (`QuotedString` has no `trim()`): ` process.name` is no ECS field.
    assert!(hints(r#"" process.name" >= 10"#).is_empty());
    assert!(hints(r#""process.name " >= 10"#).is_empty());
}

#[test]
fn a_quoted_field_name_is_read_with_its_escapes() {
    assert_eq!(
        crate::assist::fields(r#""process\u002Ename": x and "a\"b": y and event.*: z"#),
        ["a\"b", "event.*", "process.name"]
    );
    // A quoted name keeps its spaces; an unquoted one is trimmed, escaped
    // whitespace included, as Kibana trims after it decodes.
    assert_eq!(
        crate::assist::fields(r#"" process.name": x and "user.name ": y and host.name\t: z"#),
        [" process.name", "host.name", "user.name "]
    );
}

fn codes_of(src: &str) -> Vec<String> {
    analyze(src)
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect()
}

#[test]
fn detection_query_is_clean() {
    let src = "event.category:process and process.name:(\"cmd.exe\" or powershell.exe) and not user.name:SYSTEM and source.port >= 1024";
    let r = analyze(src);
    assert!(r.diagnostics.is_empty(), "{:?}", r.diagnostics);
    assert!(r.tokens.iter().any(|t| t.capture == "property"));
    assert!(r.tokens.iter().any(|t| t.capture == "keyword"));
}

/// Kibana 9.6 reads a `not` inside an unquoted value as text
/// (elastic/kibana#297585): through the engine, with the stack a workspace
/// targets, the finding is for an older or unknown Kibana only (#3124).
#[test]
fn an_embedded_not_is_text_from_kibana_9_6() {
    use opentide_highlight::{QueryEngine, Setting};
    let engine = Engine {
        lucene_parses: |_| false,
    };
    let found = |stack: Option<&str>| -> Vec<String> {
        engine
            .analyze_for(
                "message: cannot run",
                &Setting {
                    stack,
                    ..Setting::default()
                },
            )
            .diagnostics
            .into_iter()
            .map(|d| d.code)
            .collect()
    };
    let parse_error = vec![codes::KUERY_PARSE_ERROR.to_string()];
    for stack in [None, Some("8.19"), Some("9.5"), Some("nine"), Some("9.6.1")] {
        assert_eq!(found(stack), parse_error, "{stack:?}");
    }
    for stack in [
        Some("9.6"),
        Some("9.7"),
        Some("10.0"),
        Some("serverless"),
        Some(" Serverless "),
    ] {
        assert!(found(stack).is_empty(), "{stack:?}: {:?}", found(stack));
    }
    assert_eq!(Kibana::from_stack(Some("9.12")), Kibana::Line(9, 12));
    assert_eq!(Kibana::from_stack(Some("+9.6")), Kibana::Unknown);
    assert_eq!(Kibana::from_stack(None), Kibana::Unknown);
}

/// The codes the engine finds in `source` for the stack `stack` on
/// `platform` (`""` for none).
fn codes_on(source: &str, platform: &str, stack: Option<&str>) -> Vec<String> {
    use opentide_highlight::{QueryEngine, Setting};
    let engine = Engine {
        lucene_parses: |_| false,
    };
    engine
        .analyze_for(
            source,
            &Setting {
                platform,
                stack,
                ..Setting::default()
            },
        )
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect()
}

/// Kibana 9.6's `TrailingNot`: a `not` that white space and no clause
/// follow is text, so `response:200 and not ` searches `not` (#3253). An
/// older or unknown Kibana fails the query there, as before.
#[test]
fn a_trailing_not_is_text_from_kibana_9_6() {
    let syntax = codes::KUERY_PARSE_ERROR.to_string();
    for source in [
        "response:200 and not ",
        "not ",
        "(a and not )",
        "f:(a or not )",
        "n:{ a and not }",
    ] {
        for stack in [None, Some("9.5"), Some("8.19")] {
            let found = codes_on(source, "", stack);
            assert!(
                found.contains(&syntax),
                "{source:?} on {stack:?}: {found:?}"
            );
        }
        for stack in [Some("9.6"), Some("serverless")] {
            let found = codes_on(source, "elastic", stack);
            assert!(
                !found.contains(&syntax),
                "{source:?} on {stack:?}: {found:?}"
            );
        }
    }
    // A `not` with a clause after it still negates it.
    let (root, parse) = parser::parse_memo_on("a and not b", true).as_ref().clone();
    assert!(parse.errors.is_empty());
    assert!(
        root.descendants()
            .any(|n| n.kind() == crate::syntax::SyntaxKind::NotQuery),
        "{root:#?}"
    );
}

/// Only the `not` before the end, a `)` or a `}` is text: an earlier `not`
/// in a query that fails for its trailing one still negates its clause.
#[test]
fn a_not_with_a_clause_after_it_negates_beside_a_trailing_one() {
    for source in ["not b and not ", "(not b and not )", "f:(not b or not )"] {
        assert!(
            !parser::parse_memo_on(source, false).1.errors.is_empty(),
            "{source:?}"
        );
        let (root, parse) = parser::parse_memo_on(source, true).as_ref().clone();
        assert!(parse.errors.is_empty(), "{source:?}: {root:#?}");
        let negations = root
            .descendants()
            .filter(|n| {
                matches!(
                    n.kind(),
                    crate::syntax::SyntaxKind::NotQuery | crate::syntax::SyntaxKind::NotList
                )
            })
            .count();
        assert_eq!(negations, 1, "{source:?}: {root:#?}");
    }
}

/// `parse_memo_on` reads a trailing `not` as text only when asked: the
/// default reading of a broken query is returned as it is (a mutant that
/// parsed with the flag whenever the text had an error went unseen).
#[test]
fn the_trailing_not_reading_is_the_flags_alone() {
    for source in ["a and not ", "not "] {
        assert!(
            !parser::parse_memo_on(source, false).1.errors.is_empty(),
            "{source:?}"
        );
        assert!(
            parser::parse_memo_on(source, true).1.errors.is_empty(),
            "{source:?}"
        );
    }
}

/// OpenSearch Dashboards runs its own fork of Kibana's grammar: a stack
/// does not lift its findings (#3253, review of #3244).
#[test]
fn opensearch_kuery_is_not_targeted_by_a_kibana_stack() {
    let parse_error = codes::KUERY_PARSE_ERROR.to_string();
    let syntax = codes::KUERY_PARSE_ERROR.to_string();
    for stack in [Some("9.6"), Some("serverless")] {
        assert!(codes_on("message: cannot run", "opensearch", stack).contains(&parse_error));
        assert!(codes_on("response:200 and not ", "opensearch", stack).contains(&syntax));
        assert!(!codes_on("message: cannot run", "", stack).contains(&parse_error));
    }
}

#[test]
fn not_inside_an_unquoted_value_fails_in_kibana() {
    assert!(codes_of("message: cannot run").contains(&codes::KUERY_PARSE_ERROR.to_string()));
    assert!(codes_of("message:knot and x:1").contains(&codes::KUERY_PARSE_ERROR.to_string()));
    assert!(codes_of("message:knot").is_empty());
    assert!(codes_of("message:\"cannot run\"").is_empty());
    // `\not` escapes the keyword, but Kibana reads `\n` first.
    let c = codes_of("message: can\\not run");
    assert!(!c.contains(&codes::KUERY_PARSE_ERROR.to_string()), "{c:?}");
    assert!(c.contains(&codes::KUERY_ESCAPE.to_string()), "{c:?}");
    assert!(codes_of("not message:x").is_empty());
    assert!(codes_of("process.executable:/var/lib/command-not-found/").is_empty());
    assert!(codes_of("file.name:PROGRA~1").is_empty());
}

/// The embedded `not` fix writes `not`'s `n` as `\u006E`, on `not`'s three
/// bytes: Kibana decodes the escape before it looks for the keyword, so the
/// value is the same unquoted text, a `match` and not a `match_phrase`, and a
/// wildcard stays one. Quoting the value changed the search; quoting it over
/// `not` alone wrote `can"cannot run" run` (#2925).
#[test]
fn the_embedded_not_fix_escapes_its_n() {
    let fix = |src: &str| {
        let d = find(src, codes::KUERY_PARSE_ERROR).unwrap_or_else(|| panic!("{src}"));
        let span = (
            d.range.start.character as usize,
            d.range.end.character as usize,
        );
        (src.get(span.0..span.1).unwrap().to_owned(), d.suggestion)
    };
    let escaped = |s: &str| ("not".to_owned(), Some(s.to_owned()));
    assert_eq!(fix("message: cannot run"), escaped(r"\u006Eot"));
    assert_eq!(fix("message:cannot "), escaped(r"\u006Eot"));
    assert_eq!(fix("message: can*not run"), escaped(r"\u006Eot"));
    let upper = fix("message: CANNOT run");
    assert_eq!(upper, ("NOT".into(), Some(r"\u004EOT".into())));
    let mixed = fix("message: canNoT run");
    assert_eq!(mixed, ("NoT".into(), Some(r"\u004EoT".into())));
}

/// Kibana reads escapes as pairs from the start (#3135): in `a\\not run`
/// the `\\` is one backslash and `not ` then ends the value, so the query
/// fails and no `\n` is read; in `a\\\not run` the third `\` starts `\n`;
/// in `a\not run` the `\` starts `\n`. Each case through both checks: the
/// embedded `not` error and the `\not` warning, with their ranges.
#[test]
fn an_escaped_backslash_before_not_escapes_nothing() {
    let spans = |src: &str, code: &str| -> Vec<(u32, u32)> {
        analyze(src)
            .diagnostics
            .into_iter()
            .filter(|d| d.code == code)
            .map(|d| (d.range.start.character, d.range.end.character))
            .collect()
    };
    let not = codes::KUERY_PARSE_ERROR;
    let newline = codes::KUERY_ESCAPE;
    assert_eq!(spans(r"message: a\\not run", not), [(12, 15)]);
    assert_eq!(spans(r"message: a\\not run", newline), []);
    assert_eq!(spans(r"message: a\\\not run", not), []);
    assert_eq!(spans(r"message: a\\\not run", newline), [(12, 16)]);
    assert_eq!(spans(r"message: a\not run", not), []);
    assert_eq!(spans(r"message: a\not run", newline), [(10, 14)]);
    assert_eq!(spans(r"message: \\\\not run", not), [(13, 16)]);
}

/// The message names the letter the fix escapes, `n` or `N` (#3113's review).
#[test]
fn the_embedded_not_message_names_its_letter() {
    let message = |src: &str| find(src, codes::KUERY_PARSE_ERROR).unwrap().message;
    assert!(
        message("message: cannot run")
            .ends_with(r"write its `n` as `\u006E`, which reads as the same value")
    );
    assert!(
        message("message: CANNOT run")
            .ends_with(r"write its `N` as `\u004E`, which reads as the same value")
    );
}

/// Every embedded `not` fixed, by one edit each as `source.fixAll` applies
/// them: the query parses with no error and no new finding, and each value
/// reads as it did before (its text, and whether it is a wildcard), with
/// tabs, line breaks, escapes, wildcards and multi-byte text around it.
#[test]
fn the_fixed_query_reads_as_the_same_value() {
    use crate::syntax::SyntaxKind as K;
    let values = |src: &str| -> Vec<(String, bool)> {
        let parsed = crate::parser::parse_memo(src);
        let (root, _) = &*parsed;
        root.descendants()
            .filter(|n| n.kind() == K::UnquotedLiteral)
            .filter(|n| n.parent().is_some_and(|p| p.kind() != K::Field))
            .map(|n| crate::ecs::literal(&rowan::NodeOrToken::Node(n), src))
            .collect()
    };
    // Applies every embedded `not` fix of `text`, from the last so earlier
    // offsets stay right, and returns the fixes applied.
    let fix_once = |text: &mut String| -> Vec<Diagnostic> {
        let mut found: Vec<Diagnostic> = analyze(text)
            .diagnostics
            .into_iter()
            .filter(|d| d.code == codes::KUERY_PARSE_ERROR)
            .collect();
        found.sort_by_key(|d| std::cmp::Reverse((d.range.start.line, d.range.start.character)));
        let source = text.clone();
        for d in &found {
            let start = opentide_core::position_to_offset(&source, d.range.start);
            let end = opentide_core::position_to_offset(&source, d.range.end);
            text.replace_range(start..end, d.suggestion.as_deref().unwrap());
        }
        found
    };
    for src in [
        "message: cannot run",
        "message: CANNOT run and x:1",
        "message: can*not run",
        "message: a\\tb cannot run\\n",
        "message: a\\:b cannot run",
        "message: café 😀 cannot run",
        "message: cannot knot run",
        "message: cannot\trun",
        "message: cannot\nrun",
        "message: x\\*cannot run*",
        // #3135: an escaped backslash, then `not ` that ends the value.
        "message: a\\\\not run",
    ] {
        // A value with two embedded `not`s has one finding at a time, the
        // first: applied until none is left, as a second `source.fixAll` would.
        let mut fixed = src.to_owned();
        assert!(!fix_once(&mut fixed).is_empty(), "{src:?}");
        for _ in 0..4 {
            if fix_once(&mut fixed).is_empty() {
                break;
            }
        }
        let after = analyze(&fixed).diagnostics;
        assert!(after.is_empty(), "{src:?} -> {fixed:?}: {after:?}");
        assert_eq!(values(&fixed), values(src), "{src:?} -> {fixed:?}");
    }
}

#[test]
fn lucene_constructs_are_flagged() {
    for src in [
        "bytes:[100 TO 200]",
        "_exists_:host.name",
        "name:jon~2",
        "title:/joh?n/",
        "path:/[a-z]+/",
        "-user.name:root",
    ] {
        assert!(
            codes_of(src).contains(&codes::KUERY_LUCENE_SYNTAX.to_string()),
            "{src}"
        );
    }
}

/// A Lucene range is brackets with `TO` between two words: neither alone is one.
#[test]
fn a_lucene_range_needs_brackets_and_to() {
    for (src, range) in [
        ("message:[1 TO 5]", true),
        ("message:{1 to 5}", true),
        ("message:back TO front", false),
        ("message:[a b c]", false),
        ("message:{abc}", false),
        ("items:{ name:a }", false),
    ] {
        let flagged = analyze(src)
            .diagnostics
            .iter()
            .any(|d| d.code == codes::KUERY_LUCENE_SYNTAX && d.message.contains("TO b"));
        assert_eq!(flagged, range, "{src}");
    }
}

/// #2927: a quoted value reads as Kibana's `QuotedCharacter` reads it: a
/// backslash before a character it does not escape is kept (`"a\:b"` is
/// `a\:b`), where unquoted it is dropped (`a\:b` is `a:b`). The ECS value
/// checks read this value.
#[test]
fn a_quoted_value_keeps_a_backslash_kibana_keeps() {
    use crate::syntax::SyntaxKind as K;
    let quoted = |src: &str| {
        let parsed = crate::parser::parse_memo(src);
        let (root, _) = &*parsed;
        let token = root
            .descendants_with_tokens()
            .find(|e| e.kind() == K::QuotedString)
            .unwrap();
        crate::ecs::literal(&token, src).0
    };
    assert_eq!(quoted(r#"message:"a\:b""#), r"a\:b");
    assert_eq!(quoted(r#"message:"a\\:b""#), r"a\:b");
    assert_eq!(quoted(r#"message:"a\"b\tc""#), "a\"b\tc");
    assert_eq!(quoted(r#"message:"\u0041\*""#), r"A\*");
}

/// #3179: Kibana reads `\n` as a newline whatever the case of what
/// follows, so `\nOT`, `\nOt` and `\noT` are a newline too; `\NOT` is the
/// escaped keyword, and `\\nOT` an escaped backslash then text. Each warning's
/// fix writes the `n` as `\u006E`: the fixed value is the author's text and
/// raises nothing.
#[test]
fn a_newline_escape_before_ot_in_any_case_is_named() {
    let warned = |src: &str| -> Vec<(u32, u32, Option<String>)> {
        analyze(src)
            .diagnostics
            .into_iter()
            .filter(|d| d.code == codes::KUERY_ESCAPE)
            .map(|d| (d.range.start.character, d.range.end.character, d.suggestion))
            .collect()
    };
    for rest in ["ot", "OT", "Ot", "oT"] {
        let src = format!(r"message: a\n{rest} run");
        let fix = format!(r"\u006E{rest}");
        assert_eq!(warned(&src), [(10, 14, Some(fix))], "{src}");
        let fixed = src.replace(r"\n", r"\u006E");
        assert!(analyze(&fixed).diagnostics.is_empty(), "{fixed}");
        // The fixed value reads as the author's text: the `n` kept.
        assert_eq!(unquoted_values(&fixed), [(format!("an{rest} run"), false)]);
    }
    assert_eq!(warned(r"message: a\NOT run"), []);
    assert_eq!(warned(r"message: a\\nOT run"), []);
    assert_eq!(warned(r"message: a\nox run"), []);
    assert_eq!(warned(r"message: a\no"), []);
    assert_eq!(
        warned(r"message: a\\\nOT run"),
        [(12, 16, Some(r"\u006EOT".into()))]
    );
}

/// The values of `src`'s unquoted literals, as `ecs::literal` reads them
/// (text, and whether a wildcard is in it).
fn unquoted_values(src: &str) -> Vec<(String, bool)> {
    use crate::syntax::SyntaxKind as K;
    let parsed = crate::parser::parse_memo(src);
    let (root, _) = &*parsed;
    root.descendants()
        .filter(|n| n.kind() == K::UnquotedLiteral)
        .filter(|n| n.parent().is_some_and(|p| p.kind() != K::Field))
        .map(|n| crate::ecs::literal(&rowan::NodeOrToken::Node(n), src))
        .collect()
}

/// Every text of up to `len` characters of `alphabet`.
fn texts(alphabet: &[char], len: usize) -> Vec<String> {
    let mut all = vec![String::new()];
    let mut last = all.clone();
    for _ in 0..len {
        last = last
            .iter()
            .flat_map(|t| alphabet.iter().map(move |c| format!("{t}{c}")))
            .collect();
        all.extend(last.iter().cloned());
    }
    all
}

/// #2926: `control_escape` and `newline_escapes` (proved) against a
/// reference scan that reads the escapes as pairs from the start, on every
/// text of up to five characters of an alphabet with `\`, the letters they
/// look for in both cases, `r` and `u` (a control escape and a Unicode one),
/// a carriage return, a digit and a two-byte character. The span each
/// gives is on char boundaries (`str::get` takes it).
#[test]
fn the_escape_warnings_land_on_the_escapes_they_name() {
    use crate::check::{control_escape, newline_escapes};
    for text in texts(
        &['\\', 'n', 'N', 'o', 'O', 't', 'T', 'r', 'u', '\r', '1', 'é'],
        5,
    ) {
        let b = text.as_bytes();
        // Where each escape starts, reading pairs from the start.
        let mut starts = Vec::new();
        let mut i = 0;
        while i < b.len() {
            if b[i] == b'\\' && i + 1 < b.len() {
                starts.push(i);
                i += 2;
            } else {
                i += 1;
            }
        }
        let control = starts.iter().copied().find(|&i| {
            matches!(b[i + 1], b't' | b'r' | b'n')
                && b.get(i + 2).is_some_and(u8::is_ascii_alphanumeric)
        });
        assert_eq!(
            control_escape(&text),
            control.map(|i| (i, b[i + 1])),
            "{text:?}"
        );
        if let Some(i) = control {
            assert!(text.get(i..i + 2).is_some(), "{text:?}");
        }
        let newline: Vec<usize> = starts
            .iter()
            .copied()
            .filter(|&i| {
                b[i + 1] == b'n'
                    && b.get(i + 2..i + 4)
                        .is_some_and(|r| r.eq_ignore_ascii_case(b"ot"))
            })
            .collect();
        assert_eq!(newline_escapes(&text), newline, "{text:?}");
        for i in newline {
            assert!(text.get(i..i + 4).is_some(), "{text:?}");
        }
    }
}

/// #2926: the `not` fixes' escapes read back, through kuery's decoding of
/// `\uXXXX` (`unescape`, proved), as the letters they replace.
#[test]
fn the_not_fixes_escapes_read_as_their_letters() {
    for (word, letter) in [("not", "n"), ("NOT", "N")] {
        let src = format!("message: a{word} run");
        let found = analyze(&src);
        let d = found
            .diagnostics
            .iter()
            .find(|d| d.code == codes::KUERY_PARSE_ERROR)
            .unwrap_or_else(|| panic!("{src}"));
        let fix = d.suggestion.as_deref().unwrap_or_default();
        let fixed = src.replacen(word, fix, 1);
        assert_eq!(
            unquoted_values(&fixed),
            [(
                format!("a{letter}{} run", word.get(1..).unwrap_or_default()),
                false
            )],
            "{fixed}"
        );
    }
}

/// #2926: the quoting fix of a control escape (`"C:\temp"` → `"C:\\temp"`)
/// reads back, through the proved quoted decoder (`unescape_quoted`), as a
/// backslash and the letter, which is what the author wrote; the rest of the
/// value is as it read before. A fix is applied until none is left.
#[test]
fn the_control_escape_fix_reads_as_a_backslash_and_the_letter() {
    use crate::syntax::SyntaxKind as K;
    let quoted_values = |src: &str| -> Vec<String> {
        let parsed = crate::parser::parse_memo(src);
        let (root, _) = &*parsed;
        root.descendants_with_tokens()
            .filter(|e| e.kind() == K::QuotedString)
            .map(|e| crate::ecs::literal(&e, src).0)
            .collect()
    };
    for (src, expected) in [
        (r#"file.path: "C:\temp""#, r"C:\temp"),
        (r#"file.path: "C:\temp\new\run1""#, r"C:\temp\new\run1"),
        (r#"file.path: "é\tA\\tB😀\r2""#, "é\\tA\\tB😀\\r2"),
    ] {
        let mut fixed = src.to_owned();
        for _ in 0..8 {
            let found = analyze(&fixed)
                .diagnostics
                .into_iter()
                .find(|d| d.code == codes::KUERY_ESCAPE);
            let Some(d) = found else { break };
            let start = opentide_core::position_to_offset(&fixed, d.range.start);
            let end = opentide_core::position_to_offset(&fixed, d.range.end);
            fixed.replace_range(start..end, d.suggestion.as_deref().unwrap());
        }
        assert_eq!(quoted_values(&fixed), [expected], "{src} -> {fixed}");
    }
}

/// `escaped_at` against a scan from the start that pairs backslashes, on
/// every text of up to six bytes of `\`, `a` and the first byte of `é`, at
/// every offset and one past the end.
#[test]
fn escaped_at_pairs_backslashes_from_the_start() {
    let alphabet = [b'\\', b'a', 0xC3];
    let mut texts: Vec<Vec<u8>> = vec![Vec::new()];
    let mut last = texts.clone();
    for _ in 0..6 {
        last = last
            .iter()
            .flat_map(|t| alphabet.iter().map(move |b| [t.as_slice(), &[*b]].concat()))
            .collect();
        texts.extend(last.iter().cloned());
    }
    for text in texts {
        let mut pending = false;
        for at in 0..=text.len() + 1 {
            let expected = at <= text.len() && pending;
            assert_eq!(
                crate::check::escaped_at(&text, at),
                expected,
                "{text:?} at {at}"
            );
            pending = at < text.len() && !pending && text[at] == b'\\';
        }
    }
}

#[test]
fn kibana_whitespace_and_escape_rules() {
    for src in ["not(a:1)", "a:1 and(b:2)", "(a:1)and(b:2)"] {
        assert!(
            codes_of(src).contains(&codes::KUERY_PARSE_ERROR.to_string()),
            "{src}"
        );
    }
    assert!(codes_of("(a:1) and (b:2)").is_empty());
    assert!(codes_of("x:{1 TO 5}").contains(&codes::KUERY_LUCENE_SYNTAX.to_string()));
    assert!(codes_of("path:\"C:\\temp\\x\"").contains(&codes::KUERY_ESCAPE.to_string()));
    assert!(codes_of("path:\"C:\\\\temp\"").is_empty());
    assert!(codes_of("msg:can\\not").contains(&codes::KUERY_ESCAPE.to_string()));
    let r = analyze("process.name:\"cmd*\"");
    let d = r
        .diagnostics
        .iter()
        .find(|d| d.code == codes::KUERY_QUOTED_WILDCARD)
        .expect("quoted wildcard");
    assert_eq!(d.severity, opentide_core::Severity::Hint);
    assert!(codes_of("x:\"*\"").is_empty());
}

#[test]
fn keywords_are_case_insensitive() {
    assert!(codes_of("a:1 AND b:2 Or NOT c:3").is_empty());
}

fn find(src: &str, code: &str) -> Option<Diagnostic> {
    analyze(src)
        .diagnostics
        .into_iter()
        .find(|d| d.code == code)
}

#[test]
fn trailing_keywords_are_values() {
    // Kibana reads a keyword with no whitespace after it as value text.
    for src in [
        "process.name:cmd.exe or",
        "tags:(a and)",
        "host.os.type:(not)",
        "host.os.type:(windows or)",
        "a:(b or) or c:(d and)",
        "f:{a:1 and}",
        "not",
    ] {
        let r = analyze(src);
        assert!(
            r.diagnostics.iter().all(|d| d.severity != Severity::Error),
            "{src}: {:?}",
            r.diagnostics
        );
    }
    // With whitespace after it, it is a keyword again, and the query fails.
    for src in ["response:200 or ", "response:(200 or )", "tags:(a and )"] {
        assert!(
            codes_of(src).contains(&codes::KUERY_PARSE_ERROR.to_string()),
            "{src}"
        );
    }
    // Directly before `:` or a range operator, it is a field's name (#4789).
    for src in ["not:a", "not<5", "a and not >=5", "NOT:(a or b)", "a and:b"] {
        let refused = codes_of(src).contains(&codes::KUERY_PARSE_ERROR.to_string());
        assert_eq!(refused, src == "a and not >=5", "{src}");
    }
    let r = analyze("process.name:cmd.exe or");
    assert!(r.tokens.iter().all(|t| t.capture != "keyword"));
}

#[test]
fn parse_errors_say_what_is_wrong() {
    let message = |src: &str| {
        find(src, codes::KUERY_PARSE_ERROR)
            .unwrap_or_else(|| panic!("{src}"))
            .message
    };
    assert!(message("a:1 b:2").contains("no implicit `and`"));
    assert!(message("message:\"failed login").contains("never closed"));
    assert!(message("(a:1 or b:2").contains("`(` is never closed"));
    assert!(message("process.name:").contains("missing after `process.name:`"));
    assert!(message("a:1 or ").contains("missing after `or`"));
    // `not ` at the very end fails in Kibana as well.
    assert!(codes_of("message:cannot ").contains(&codes::KUERY_PARSE_ERROR.to_string()));
}

/// #3604: a brace ends a clause as a bracket does: `1}or b` is no value Kibana reads as
/// one (`}` is one of its special characters), so the message names none.
#[test]
fn an_implicit_and_names_no_value_across_a_brace() {
    let message = |src: &str| {
        find(src, codes::KUERY_PARSE_ERROR)
            .unwrap_or_else(|| panic!("{src}"))
            .message
    };
    for src in ["(a:1}or b:2)", "(a:1 or}b:2) c:3", "a:1}b c:2"] {
        let said = message(src);
        assert!(!said.contains("no implicit"), "{src}: {said}");
        assert!(said.contains("near `}"), "{src}: {said}");
    }
    // Inside braces, two values with no `and` are still named.
    assert!(message("x:{y:1 z:2}").contains("no implicit `and`; `1 z`"));
    assert!(message("a:1 b:2").contains("no implicit `and`; `1 b`"));
}

#[test]
fn recovery_fragments_get_no_advice() {
    // Kibana reads nothing past the first error: one syntax error, no
    // free-text or Lucene advice on what recovery rebuilt after it.
    for src in [
        r"process\-name:cmd.exe",
        "} or x\" and not  and :b}",
        r"\ not  and 1 :ba:",
    ] {
        let codes = codes_of(src);
        for code in [
            codes::KUERY_FREE_TEXT,
            codes::KUERY_LUCENE_SYNTAX,
            codes::KUERY_LOOKS_LIKE_LUCENE,
        ] {
            assert!(!codes.contains(&code.to_string()), "{src}: {codes:?}");
        }
    }
    // Before the error, a value that ends where the error starts included, and on a clean parse,
    // the advice stays.
    assert!(codes_of("powershell)").contains(&codes::KUERY_FREE_TEXT.to_string()));
    assert!(codes_of("powershell and (b:").contains(&codes::KUERY_FREE_TEXT.to_string()));
    assert!(codes_of("a:[1 TO 2] OR b:x~").contains(&codes::KUERY_LUCENE_SYNTAX.to_string()));
}

#[test]
fn an_unclosed_quote_after_the_first_error_is_named() {
    let d = find("\u{e9}:b1not :b or \"x", codes::KUERY_PARSE_ERROR).expect("an error");
    assert!(
        d.message.ends_with("a quoted string is never closed"),
        "{}",
        d.message
    );
    assert_eq!(d.range.start.character, 14);
}

#[test]
fn an_escaped_line_break_stays_in_the_quoted_value() {
    // #3204: inside quotes Kibana reads a `\` before anything but `\` or `"`
    // as itself (`QuotedCharacter`'s `[^"]`), so a line break after it is
    // text too and the string closes, in each line-break spelling. The value
    // keeps the `\` and the break.
    for brk in ["\n", "\r\n", "\r"] {
        let src = format!("a:\"x\\{brk}y\"");
        assert!(
            find(&src, codes::KUERY_PARSE_ERROR).is_none(),
            "{src:?}: {:?}",
            analyze(&src).diagnostics
        );
        assert_eq!(quoted_values(&src), [format!("x\\{brk}y")], "{src:?}");
    }
    assert!(find("a:\"x\\ny\"", codes::KUERY_PARSE_ERROR).is_none());
    // Still never closed: a `\` that takes the closing quote.
    let d = find("a:\"x\\\ny\\\"", codes::KUERY_PARSE_ERROR).expect("an error");
    assert!(
        d.message.ends_with("a quoted string is never closed"),
        "{}",
        d.message
    );
    assert_eq!(d.range.start.character, 2);
}

/// The values of `src`'s quoted strings, as `ecs::literal` reads them.
fn quoted_values(src: &str) -> Vec<String> {
    use crate::syntax::SyntaxKind as K;
    let parsed = crate::parser::parse_memo(src);
    let (root, _) = &*parsed;
    root.descendants_with_tokens()
        .filter(|e| e.kind() == K::QuotedString)
        .map(|e| crate::ecs::literal(&e, src).0)
        .collect()
}

#[test]
fn a_missing_value_names_the_field_not_the_bracket() {
    let d = find("a and (b:", codes::KUERY_PARSE_ERROR).expect("an error");
    assert_eq!(d.message, "KQL syntax error: a value is missing after `b:`");
}

#[test]
fn many_diagnostics_convert_their_spans_in_linear_time() {
    // Each diagnostic's range used to scan from the start of the text.
    // A non-ASCII line too: its columns came from a scan of the line.
    for src in [
        format!("a:{}", "\"x ".repeat(8_000)),
        "\u{e9}:\"\u{fc} ".repeat(8_000),
    ] {
        let started = std::time::Instant::now();
        let n = analyze(&src).diagnostics.len();
        assert!(n >= 1);
        assert!(
            started.elapsed() < std::time::Duration::from_secs(2),
            "{n} diagnostics took {:?}",
            started.elapsed()
        );
    }
}

/// An analysis visits each element of its tree once: the checks, the
/// error tokens and the highlight read one walk (ADR 0014 §5a), where
/// they walked it two or three times.
#[test]
fn an_analysis_visits_each_element_once() {
    for src in [
        "source.port:80 and process.name:x",
        "a:{ b:c } and not d < 5",
        "process\\-name:x or (a:\"b\" and c:d*",
        "a: (1 or 2) and",
        ")",
        "",
    ] {
        let root = parser::parse_memo(src).0.clone();
        let elements = root.descendants_with_tokens().count();
        let tokens = root
            .descendants_with_tokens()
            .filter(|e| e.as_token().is_some())
            .count();
        VISITS.set(0);
        CAPTURES.set(0);
        let _ = analyze(src);
        // No other walk: the walk visits every element, and the
        // highlight reads each token once, from it.
        assert_eq!(VISITS.get(), elements, "{src:?}");
        assert_eq!(CAPTURES.get(), tokens, "{src:?}");
    }
}

#[test]
fn analyze_fields_and_ecs_share_one_parse() {
    let src = "source.port:80 and process.name:x";
    let first = parser::parse_memo(src);
    let _ = (analyze(src), fields(src), ecs_diagnostics(src));
    assert!(std::rc::Rc::ptr_eq(&first, &parser::parse_memo(src)));
    assert!(!std::rc::Rc::ptr_eq(&first, &parser::parse_memo("a:1")));
    // A text past the cap is parsed but not kept.
    let large = "a:1 or ".repeat(opentide_parse::MEMO_MAX / 7 + 1) + "b:2";
    let once = parser::parse_memo(&large);
    assert!(!std::rc::Rc::ptr_eq(&once, &parser::parse_memo(&large)));
}

#[test]
fn hints_for_kql_literals() {
    let d = find("user.name:jo?n", codes::KUERY_QUESTION_MARK).expect("?");
    assert_eq!(d.severity, Severity::Hint);
    assert!(find("url.original:/a?b=1", codes::KUERY_QUESTION_MARK).is_none());
    assert!(find("uri:/api/v1/secrets?limit*", codes::KUERY_QUESTION_MARK).is_none());
    assert!(find("path:*/GitHub?Copilot/*", codes::KUERY_QUESTION_MARK).is_some());
    assert!(find("user.name:\"jo?n\"", codes::KUERY_QUESTION_MARK).is_none());
    let d = find("powershell", codes::KUERY_FREE_TEXT).expect("free text");
    assert_eq!(d.severity, Severity::Hint);
    let d = find(
        "process.name:cmd.exe and powershell.exe",
        codes::KUERY_FREE_TEXT,
    )
    .expect("free text after a field");
    assert!(
        d.message
            .contains("process.name:(cmd.exe and powershell.exe)"),
        "{}",
        d.message
    );
    assert!(find("*", codes::KUERY_FREE_TEXT).is_none());
    assert!(find("a:1 and b:2", codes::KUERY_FREE_TEXT).is_none());
    assert!(find("user:{ name:x }", codes::KUERY_FREE_TEXT).is_none());
}

#[test]
fn lucene_text_in_a_kuery_rule() {
    let d = find(
        "_exists_:host.name AND bytes:[100 TO 200]",
        codes::KUERY_LOOKS_LIKE_LUCENE,
    )
    .expect("two signals");
    assert_eq!(d.severity, Severity::Warning);
    assert!(d.message.contains("language: lucene"));
    // One signal alone is not enough.
    assert!(find("bytes:[100 TO 200]", codes::KUERY_LOOKS_LIKE_LUCENE).is_none());
}

/// Text that KQL refuses and the Lucene grammar takes is a Lucene sign of its own. What KQL
/// parses is not, whatever the Lucene grammar says of it.
#[test]
fn text_only_lucene_parses_is_a_lucene_sign() {
    fn warning(source: &str, lucene_parses: fn(&str) -> bool) -> Option<String> {
        super::analyze(source, lucene_parses)
            .diagnostics
            .into_iter()
            .find(|d| d.code == codes::KUERY_LOOKS_LIKE_LUCENE)
            .map(|d| d.message)
    }
    let refused = r#"_exists_:host.name AND message:"failed login"~3"#;
    assert_eq!(
        warning(refused, |_| true).as_deref(),
        Some(
            "this query reads like Lucene (`_exists_`, text only Lucene parses); if it is an Elastic rule, set `language: lucene`"
        )
    );
    assert_eq!(warning(refused, |_| false), None);
    assert_eq!(warning("bytes:[100 TO 200]", |_| true), None);
}

#[test]
fn hover_and_completion() {
    let h = hover("a:1 and b:2", 5).expect("hover");
    assert!(h.contains("and"));
    let items = completions("host.name:x ", 12);
    assert!(items.iter().any(|i| i.label == "and"));
    assert!(items.iter().any(|i| i.label == "host.name"));
}

#[test]
fn an_offset_inside_a_character_is_answered_empty() {
    // A cursor inside a decoded escape (`\u00e9` in a double-quoted Tide
    // query) can reach the engine as the second byte of `\u{e9}`.
    let src = "user.name:\u{e9} and host.name:x";
    let inside = src.find('\u{e9}').unwrap() + 1;
    assert!(completions(src, inside).is_empty());
    assert_eq!(hover(src, inside), None);
}

/// Queries with multi-byte text in every place the crate cuts: parse
/// errors, keyword spacing, implicit `and`, regex-looking values and the
/// word lexer's escapes. The ranges are checked in debug builds (`cut`).
const MULTI_BYTE: &[&str] = &[
    "é😀:(é or 😀 and(é😀:1) not(😀) é:{😀:é} é😀 😀:é é:/é^😀/ é:/é/😀/",
    "é:\\é\\😀\\u00e9\\:é\\and😀 or é\u{a0}or\u{a0}😀 é:\"😀 é",
    "é😀 é: < é > 😀 é:(é😀 é:\"😀\" é😀:é😀~2 é:é^😀",
    "not é😀:é and",
];

#[test]
fn multi_byte_text_is_read_whole_everywhere() {
    for query in MULTI_BYTE {
        let result = analyze(query);
        for token in &result.tokens {
            assert!(
                query.get(token.span.start..token.span.end).is_some(),
                "{query}"
            );
        }
        let _ = fields(query);
        for (offset, _) in query.char_indices().chain([(query.len(), ' ')]) {
            let _ = hover(query, offset);
            let _ = completions(query, offset);
            let _ = super::analyze(query.get(..offset).unwrap(), |_| true);
        }
    }
}

#[test]
fn a_regex_looking_value_reads_multi_byte_text() {
    assert!(looks_like_regex("/é^😀/"));
    assert!(!looks_like_regex("/é😀/"));
    assert!(!looks_like_regex("/😀"));
    assert!(!looks_like_regex("//"));
    assert!(!looks_like_regex("/"));
}

#[test]
fn cut_reads_a_range_on_char_boundaries() {
    assert_eq!(cut("é😀x", 0, 2), "é");
    assert_eq!(cut("é😀x", 2, 7), "😀x");
}

/// `this query reads like Lucene (...)` names each kind of Lucene syntax the
/// query holds, once, in the order they appear: what the checks found, not
/// the words of their own messages.
#[test]
fn the_lucene_warning_names_each_kind_found_once_in_order() {
    let said = |src: &str| {
        find(src, codes::KUERY_LOOKS_LIKE_LUCENE)
            .map(|d| d.message)
            .unwrap_or_default()
    };
    for (src, kinds) in [
        (
            "_exists_:host.name AND bytes:[100 TO 200]",
            "`_exists_`, ranges",
        ),
        (
            "bytes:[100 TO 200] AND -user.name:root",
            "ranges, `+`/`-` prefixes",
        ),
        ("a:1 and && and b:[1 TO 2]", "`&&`/`||`, ranges"),
        (
            "path:/[a-z]+/ and bytes:[1 TO 2]",
            "a regular expression, ranges",
        ),
        (
            "name:jon~2 and bytes:[1 TO 2]",
            "fuzzy or boost suffixes, ranges",
        ),
        ("bytes:[1 TO 2] and c:[3 TO 4]", ""),
        (
            "a:[1 TO 2] OR b:x~ OR c:[3 TO 4] OR d:y^2",
            "ranges, fuzzy or boost suffixes",
        ),
    ] {
        let message = said(src);
        if kinds.is_empty() {
            assert_eq!(message, "", "{src}");
        } else {
            assert_eq!(
                message,
                format!(
                    "this query reads like Lucene ({kinds}); if it is an Elastic rule, set `language: lucene`"
                ),
                "{src}"
            );
        }
    }
}
