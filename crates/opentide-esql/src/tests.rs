#[test]
fn lifecycle_fallback_checks_a_declared_target() {
    let ga = Lifecycle::parse("ga 9.3");
    let to_range = |span: ByteSpan| span_to_range("x", span);
    let check = |target| {
        availability(
            target,
            "f",
            "function",
            false,
            &ga,
            None,
            ByteSpan::new(0, 1),
            &to_range,
        )
        .map(|d| d.severity)
    };
    assert_eq!(check(StackTarget::parse("8.19")), Some(Severity::Warning));
    assert_eq!(check(StackTarget::parse("9.2")), Some(Severity::Warning));
    assert_eq!(check(StackTarget::parse("9.3")), None);
    assert_eq!(check(StackTarget::parse("serverless")), None);
    assert_eq!(check(None), Some(Severity::Information));
}

#[test]
fn escape_fix_keeps_valid_escapes() {
    assert_eq!(
        double_invalid_escapes(r#""C:\Users\n\Bob""#),
        r#""C:\\Users\n\\Bob""#
    );
    assert_eq!(double_invalid_escapes(r#""a\\b\*\"q""#), r#""a\\b\\*\"q""#);
}

/// #2591: an invalid escape of a multi-byte character was reported as its first byte
/// (`\Ã` for `\é`) on a span that ended inside the character.
#[test]
fn an_invalid_escape_of_a_multi_byte_character_is_one_error_on_it() {
    for (src, escaped) in [
        (r#"ROW a = "x\é""#, "é"),
        (r#"ROW a = "D:\日本""#, "日"),
        (r#"ROW a = "tab\😀t""#, "😀"),
    ] {
        let found = analyze(src).diagnostics;
        let errors: Vec<_> = found
            .iter()
            .filter(|d| d.code == codes::ESQL_PARSE_ERROR)
            .collect();
        assert_eq!(errors.len(), 1, "{src}: {found:?}");
        assert!(
            errors[0].message.contains(&format!("`\\{escaped}`")),
            "{src}: {}",
            errors[0].message
        );
        let start = errors[0].range.start.character as usize;
        let end = errors[0].range.end.character as usize;
        let utf16: Vec<u16> = src.encode_utf16().collect();
        assert_eq!(
            String::from_utf16(&utf16[start..end]).unwrap(),
            format!("\\{escaped}")
        );
    }
}

use super::*;
use crate::check::gates::{self, element_span, span_of};
use crate::check::{
    Lines, NAMED_READ, VISITS, availability, double_invalid_escapes, expression_depth, named_nodes,
    walk,
};
use crate::embedded::InnerTokens;
use crate::highlight::{self, highlight, highlight_leaves};
use crate::syntax::SyntaxKind as K;
use crate::{catalog, tree, version};
use opentide_core::{ByteSpan, CompletionKind, Diagnostic, Severity, codes, span_to_range};
use opentide_highlight::HighlightSpec;
use rowan::NodeOrToken;

#[test]
fn declared_targets_order_and_skip_the_metadata_advisory() {
    let t = |s: &str| StackTarget::parse(s).unwrap();
    assert_eq!(
        StackTarget::lowest([t("9.5"), t("8.19"), t("serverless")]),
        Some(t("8.19"))
    );
    assert!(t("serverless").at_least(StackVersion::new(9, 4)));
    assert!(!t("9.3").at_least(StackVersion::new(9, 4)));
    let src = "FROM logs-* | WHERE a == 1";
    let codes = |target| -> Vec<String> {
        analyze_with(src, target)
            .diagnostics
            .into_iter()
            .map(|d| d.code)
            .collect()
    };
    assert!(codes(None).contains(&codes::ESQL_METADATA_ID.to_string()));
    assert!(codes(Some(t("9.3"))).contains(&codes::ESQL_METADATA_ID.to_string()));
    assert!(!codes(Some(t("9.4"))).contains(&codes::ESQL_METADATA_ID.to_string()));
    assert!(!codes(Some(t("serverless"))).contains(&codes::ESQL_METADATA_ID.to_string()));
}

fn codes_of(src: &str) -> Vec<String> {
    analyze(src)
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect()
}

#[test]
fn clean_rule_has_no_diagnostics() {
    let src = "FROM logs-endpoint.events.process-* METADATA _id, _version, _index\n| WHERE process.name == \"cmd.exe\" AND host.os.type == \"windows\"\n| KEEP @timestamp, host.name, process.*\n| LIMIT 100";
    let r = analyze(src);
    assert!(r.diagnostics.is_empty(), "{:?}", r.diagnostics);
    assert!(r.tokens.iter().any(|t| t.capture == "keyword"));
    assert!(r.tokens.iter().any(|t| t.capture == "type"));
}

#[test]
fn unknown_command_is_named_with_a_suggestion() {
    let r = analyze("FROM logs-* METADATA _id | WEHRE x == 1");
    let d = r
        .diagnostics
        .iter()
        .find(|d| d.code == codes::ESQL_UNKNOWN_COMMAND)
        .expect("unknown command");
    assert_eq!(d.suggestion.as_deref(), Some("WHERE"));
    assert!(
        !r.diagnostics
            .iter()
            .any(|d| d.code == codes::ESQL_PARSE_ERROR)
    );
}

#[test]
fn unknown_function_is_diagnosed() {
    let c = codes_of("FROM logs-* METADATA _id | EVAL x = STARTSWITH(a, \"b\")");
    assert!(
        c.contains(&codes::ESQL_UNKNOWN_FUNCTION.to_string()),
        "{c:?}"
    );
}

/// Each subquery that asks for `_id` keeps it (#4810); one that does not is
/// where the finding is.
#[test]
fn metadata_id_of_subqueries() {
    let at = |query: &str| -> Vec<u32> {
        analyze(query)
            .diagnostics
            .iter()
            .filter(|d| d.code == codes::ESQL_METADATA_ID)
            .map(|d| d.range.start.character)
            .collect()
    };
    for query in [
        "FROM (FROM a METADATA _id), (FROM b METADATA _id)",
        "FROM (FROM a METADATA _id), (FROM b METADATA _index, _id) | WHERE x == 1",
        "FROM (FROM (FROM a METADATA _id))",
        "FROM (FROM a METADATA _id), (FROM b | STATS c = COUNT(*) BY d)",
        "FROM (FROM a), (FROM b) | STATS c = COUNT(*)",
        "FROM a, (FROM b METADATA _id) METADATA _id",
    ] {
        assert_eq!(at(query), [0; 0], "{query}");
    }
    assert_eq!(at("FROM (FROM a METADATA _id), (FROM b)"), [29]);
    assert_eq!(
        at("FROM (FROM a METADATA _id), (FROM b METADATA _index)"),
        [36]
    );
    // The index the query reads itself needs the query's own clause.
    assert_eq!(at("FROM a, (FROM b METADATA _id)"), [0]);
}

/// A misspelt command is one finding, wherever it is (#4810).
#[test]
fn an_unknown_command_in_parentheses_is_no_parse_error() {
    for command in [
        "WHER x == 1",
        "WHER f(x) == (1)",
        "WHER x",
        "WHER x == \")\"",
    ] {
        for query in [
            format!("FROM a METADATA _id | {command}"),
            format!("FROM a METADATA _id | FORK ({command}) (LIMIT 1)"),
            format!("FROM a METADATA _id | FORK (LIMIT 1) (LIMIT 2 | {command})"),
            format!("FROM a METADATA _id | FORK ({command} | LIMIT 1) (LIMIT 1) | KEEP y"),
            format!("FROM (FROM a METADATA _id | {command}), (FROM b METADATA _id) | LIMIT 1"),
        ] {
            let found: Vec<String> = analyze(&query)
                .diagnostics
                .into_iter()
                .map(|d| d.code)
                .filter(|code| code != codes::ESQL_UNAVAILABLE)
                .collect();
            assert_eq!(found, [codes::ESQL_UNKNOWN_COMMAND], "{query}");
        }
    }
    // A bracket that is not there is still missing.
    let found = analyze("FROM a | FORK (WHER x == 1").diagnostics;
    assert!(
        found.iter().any(|d| d.code == codes::ESQL_PARSE_ERROR),
        "{found:?}"
    );
}

#[test]
fn metadata_id_advisory_only_for_non_aggregating_from() {
    assert!(codes_of("FROM logs-* | WHERE a == 1").contains(&codes::ESQL_METADATA_ID.to_string()));
    assert!(
        !codes_of("FROM logs-* | STATS c = COUNT(*) BY host.name")
            .contains(&codes::ESQL_METADATA_ID.to_string())
    );
    assert!(
        !codes_of("FROM logs-* METADATA _id | WHERE a == 1")
            .contains(&codes::ESQL_METADATA_ID.to_string())
    );
    assert!(!codes_of("ROW a = 1").contains(&codes::ESQL_METADATA_ID.to_string()));
}

/// A catalog row's `versions` and `stack` are read once, not on each
/// lookup (ADR 0014 §2, §7): every lookup formatted the eight release
/// lines and parsed the lifecycle again.
#[test]
fn a_rows_versions_are_read_once_not_per_lookup() {
    let queries = [
        "FROM logs-* | EVAL x = TO_LOWER(a::keyword) | STATS c = COUNT(*) BY x | LIMIT 10",
        "FROM logs-* | EVAL y = TO_UPPER(b::keyword) | STATS d = COUNT(*) BY y | LIMIT 11",
    ];
    for q in queries {
        analyze(q);
    }
    let before = version::catalog_reads();
    for _ in 0..3 {
        for q in queries {
            analyze(q);
        }
    }
    assert_eq!(version::catalog_reads() - before, 0);
}

/// A name and a suggestion are found in the bundled catalog's indexes,
/// with no scan of its rows (ADR 0014 §2, §7): every command, function
/// and cast scanned the rows, and every unknown name prepared every
/// candidate again.
#[test]
fn names_and_suggestions_scan_no_rows() {
    let queries = [
        "FROM logs-* | EVAL x = TO_LOWR(a::keywrd) | STATZ c = COUNT(*) BY x | LIMIT 10",
        "FROM logs-* | EVAL y = TO_UPER(b::kyword) | SORTT y | LIMIT 11",
    ];
    for q in queries {
        analyze(q);
    }
    let before = catalog::scans();
    for _ in 0..3 {
        for q in queries {
            assert!(!analyze(q).diagnostics.is_empty());
        }
    }
    assert_eq!(catalog::scans() - before, 0);
}

/// [`expression_depth`] as it was: every child collected, tokens
/// included, then the nodes kept.
fn expression_depth_by_all_children(root: &SyntaxNode) -> (usize, Option<ByteSpan>) {
    const NESTING: &[K] = &[
        K::NOT_EXPRESSION,
        K::AND_EXPRESSION,
        K::OR_EXPRESSION,
        K::IN_EXPRESSION,
        K::IS_NULL_EXPRESSION,
        K::LIKE_EXPRESSION,
        K::MATCH_EXPRESSION,
        K::COMPARISON,
        K::UNARY_EXPRESSION,
        K::BINARY_EXPRESSION,
        K::PARENTHESIZED_EXPRESSION,
        K::INLINE_CAST,
        K::FUNCTION_CALL,
    ];
    // Iterative: a 10 000-term chain must not overflow the stack.
    let mut stack = vec![(root.clone(), 0usize)];
    let (mut max, mut deepest) = (0usize, None);
    while let Some((node, base)) = stack.pop() {
        let kids: Vec<SyntaxNode> = gates::children_of(&node)
            .into_iter()
            .filter_map(NodeOrToken::into_node)
            .collect();
        let flat = matches!(
            node.kind(),
            K::AND_EXPRESSION | K::OR_EXPRESSION | K::BINARY_EXPRESSION
        ) && kids.len() > 1;
        let mut depths = vec![base; kids.len()];
        if NESTING.contains(&node.kind()) {
            let levels = if flat { kids.len() - 1 } else { 1 };
            if base + levels > max {
                max = base + levels;
                deepest = Some(if flat {
                    ByteSpan::new(span_of(&node).start, span_of(&kids[1]).end)
                } else {
                    span_of(&node)
                });
            }
            for (i, d) in depths.iter_mut().enumerate() {
                *d = base
                    + if !flat {
                        1
                    } else if i == 0 {
                        levels
                    } else {
                        kids.len() - i
                    };
            }
        }
        for (kid, depth) in kids.into_iter().zip(depths).rev() {
            stack.push((kid, depth));
        }
    }
    (max, deepest)
}

fn depth_probes() -> Vec<String> {
    // Queries like the corpus's and Elastic's rules, written here: an
    // engine crate reads no file, its tests in `src/` included
    // (`check-io-free.sh`).
    let mut out: Vec<String> = [
        r#"FROM logs-* METADATA _id
| WHERE process.name == "cmd.exe" AND NOT host.os.type == "linux"
| KEEP @timestamp, host.*, `process.name`"#,
        r#"FROM logs-endpoint.events.process-* METADATA _id, _index, _version
| WHERE event.category == "process" AND (process.name IN ("powershell.exe", "pwsh.exe") OR process.args RLIKE ".*-enc.*")
| EVAL cmd = TO_LOWER(process.command_line), len = LENGTH(cmd)
| STATS n = COUNT(*), hosts = COUNT_DISTINCT(host.id) BY user.name, cmd
| WHERE n > 5 AND len >= 20
| SORT n DESC
| LIMIT 100"#,
        r#"FROM logs-* METADATA _id
| COMPLETION summary = message WITH { "inference_id": "my-llm" }"#,
        r#"FROM logs-*
| WHERE MATCH(message, "failed login", {"operator": "AND", "boost": (1 + (2 * 3))}) AND @timestamp > NOW() - 1 day"#,
        r#"FROM logs-* | EVAL port = destination.port::integer, ok = port BETWEEN 1 AND 1024 | WHERE NOT ok IS NULL"#,
        r#"TS metrics-* | STATS avg = AVG(RATE(bytes)) BY TBUCKET(1 hour)"#,
        r#"FROM logs-* | RENAME a AS b, new = old | DISSECT message "%{a} %{b}" | GROK message "%{IP:ip}""#,
        r#"FROM a, b:c::data | LOOKUP JOIN threat_intel ON source.ip | ENRICH policy ON host WITH x = y"#,
        r#"ROW a = [1, 2, 3], b = CASE(a > 1, "x", a < -1, "y", "z") | MV_EXPAND a | FORK (WHERE a > 1) (WHERE a < 1)"#,
        r#"FROM logs-* | WHERE (a == 1 AND (b == 2 OR (c == 3 AND NOT (d == 4)))) | EVAL x = ABS(ABS(ABS(-1)))"#,
        r#"FROM logs-* | WHERE a LIKE ("x*", "y*") OR b RLIKE "z.*" | EVAL d = DATE_TRUNC(1 hour, @timestamp) | EVAL"#,
        r#"FROM logs-* | WHERE a == | STATS BY"#,
    ]
    .map(str::to_owned)
    .to_vec();
    for n in [1, 2, 150, 299, 300, 301, 400, 401] {
        let chain = vec!["a == 1"; n + 1].join(" AND ");
        out.push(format!("FROM i | WHERE {chain}"));
        out.push(format!(
            "FROM i | WHERE {}a{}",
            "(".repeat(n),
            ")".repeat(n)
        ));
        out.push(format!(
            "FROM i | EVAL x = {}1{}",
            "ABS(".repeat(n),
            ")".repeat(n)
        ));
        out.push(format!("FROM i | WHERE {}", vec!["NOT a"; n].join(" OR ")));
        out.push(format!(
            "FROM i | EVAL x = {}",
            vec!["1 + 2"; n].join(" * ")
        ));
        out.push(format!(
            "FROM i | WHERE MATCH(a, \"x\", {{\"boost\": {}1{}}}) AND b",
            "(".repeat(n),
            ")".repeat(n)
        ));
    }
    let cut: Vec<String> = out
        .iter()
        .filter(|t| t.len() < 2_000)
        .flat_map(|t| {
            let ends: Vec<usize> = t.char_indices().map(|(i, _)| i).step_by(7).collect();
            ends.into_iter()
                .map(|i| t.get(..i).unwrap().to_owned())
                .collect::<Vec<_>>()
        })
        .collect();
    out.extend(cut);
    out
}

/// The node walk measures what the walk over every child measured (ADR 0014 §5).
#[test]
fn the_depth_walk_over_nodes_is_the_walk_over_every_child() {
    let mut deep = 0;
    for source in depth_probes() {
        let root = tree::parse(&source).syntax;
        let walked = expression_depth(&root);
        assert_eq!(
            walked,
            expression_depth_by_all_children(&root),
            "{source:?}"
        );
        deep += usize::from(walked.0 > 300);
    }
    assert!(deep >= 10, "{deep}");
}

/// Inputs for the single walk: the depth probes, and comments, empty and
/// blank `WITH {…}` maps, and empty texts.
fn walk_probes() -> Vec<String> {
    let mut out = depth_probes();
    out.extend(
        [
            "",
            " ",
            "// only a comment",
            "FROM a /* c */ | WHERE b == 1 // end",
            "FROM a | COMPLETION s = m WITH {}",
            "FROM a | COMPLETION s = m WITH { }",
            "FROM a | COMPLETION s = m WITH { /* c */ }",
            "FROM a | RERANK \"q\" ON f WITH { \"inference_id\": \"x\", \"k\": {\"n\": 1} }",
            "FROM a | WHERE MATCH(m, \"x\", {})",
            "FROM a | EVAL x = \"\" | EVAL y = ``",
            "|||",
            "FROM",
        ]
        .map(str::to_owned),
    );
    out
}

/// One walk gives the checks the nodes [`named_nodes`] gives, in its
/// order, and the highlight the leaves of the walk over
/// [`gates::tree_children`] (ADR 0014 §5a).
#[test]
fn one_walk_gives_the_named_nodes_and_the_highlight() {
    let spec = HighlightSpec::shared().unwrap();
    let catalog = Catalog::cached();
    for source in walk_probes() {
        let tree = tree::parse(&source);
        let walked = walk(&tree.syntax);
        assert_eq!(
            walked.named,
            named_nodes(&tree.syntax).collect::<Vec<_>>(),
            "{source:?}"
        );
        assert_eq!(
            highlight_leaves(spec, walked.leaves, &source, catalog, &InnerTokens::new()),
            highlight(spec, &tree, &source, catalog),
            "{source:?}"
        );
    }
}

/// An analysis visits each element of its tree once for its checks and
/// its highlight, where it walked the named nodes and then the tree
/// again (ADR 0014 §7).
#[test]
fn the_checks_and_the_highlight_visit_each_element_once() {
    for source in walk_probes().iter().take(20) {
        let tree = tree::parse(source);
        let elements = tree.syntax.descendants_with_tokens().count();
        // The highlight reads each non-empty leaf once.
        let leaves = walk(&tree.syntax)
            .leaves
            .iter()
            .filter(|l| {
                let span = element_span(l);
                span.end > span.start
            })
            .count();
        VISITS.set(0);
        NAMED_READ.set(0);
        highlight::CAPTURES.set(0);
        let _ = analyze(source);
        // No other walk: the walk visits every element, the checks read
        // no node from `named_nodes`, and the highlight no leaf twice.
        assert_eq!(VISITS.get(), elements, "{source:?}");
        assert_eq!(NAMED_READ.get(), 0, "{source:?}");
        assert_eq!(highlight::CAPTURES.get(), leaves, "{source:?}");
    }
}

/// The depth walk visits the nodes only, no token (ADR 0014 §5, §7): it
/// collected every token of the tree, each a cursor allocated.
#[test]
fn the_depth_walk_visits_no_token() {
    let source = "FROM logs-* METADATA _id | WHERE (a == 1 AND b != \"x\") OR NOT c IN (1, 2, 3) | EVAL d = TO_LOWER(e::keyword) | STATS n = COUNT(*) BY d";
    let root = tree::parse(source).syntax;
    let nodes = root.descendants().count();
    let before = gates::children_read();
    expression_depth(&root);
    let visits = gates::children_read() - before;
    // Each node but the root is read once, as a child of its parent.
    assert!(visits < nodes, "{visits} children read for {nodes} nodes");
}

#[test]
fn newer_commands_report_availability() {
    let r = analyze("FROM logs-* METADATA _id | INLINE STATS c = COUNT(*) BY host.name");
    let d = r
        .diagnostics
        .iter()
        .find(|d| d.code == codes::ESQL_UNAVAILABLE)
        .expect("availability");
    assert_eq!(d.severity, Severity::Information);
    assert!(d.message.contains("9.2"), "{}", d.message);
}

#[test]
fn lexer_rules_from_elasticsearch() {
    let c = codes_of("FROM logs-* METADATA _id | WHERE file.path == \"C:\\Windows\"");
    assert!(c.contains(&codes::ESQL_PARSE_ERROR.to_string()), "{c:?}");
    assert!(
        codes_of("FROM logs-* METADATA _id | WHERE file.path == \"\"\"C:\\Windows\"\"\"")
            .is_empty()
    );
    assert!(codes_of("FROM logs-* METADATA _id | WHERE a == \"x\\ty\"").is_empty());
    assert!(
        codes_of("FROM logs-* METADATA _id | WHERE @timestamp > NOW() - 1.5 hours")
            .contains(&codes::ESQL_PARSE_ERROR.to_string())
    );
    assert!(
        codes_of("FROM logs-* METADATA _id | EVAL s = TO_STR(x)").is_empty(),
        "registered alias"
    );
    assert!(
        codes_of("FROM logs-* METADATA _id | WHERE a =~ \"x\"")
            .contains(&codes::ESQL_PARSE_ERROR.to_string())
    );
}

#[test]
fn expression_keywords_are_reserved() {
    let c = codes_of("FROM logs-* METADATA _id | INLINE STATS BY");
    assert!(c.contains(&codes::ESQL_PARSE_ERROR.to_string()), "{c:?}");
    assert!(codes_of("FROM logs-* METADATA _id | WHERE `by` == 1").is_empty());
    assert!(
        codes_of("FROM logs-* | STATS f = FIRST(x, @timestamp) BY host.name")
            .iter()
            .all(|c| c != codes::ESQL_PARSE_ERROR)
    );
    assert!(codes_of("FROM logs-* METADATA _id | WHERE source.as.number == 1").is_empty());
}

#[test]
fn parse_error_has_a_range() {
    let r = analyze("FROM logs-* | WHERE (a == ");
    assert!(
        r.diagnostics
            .iter()
            .any(|d| d.code == codes::ESQL_PARSE_ERROR)
    );
}

#[test]
fn hover_names_commands_and_functions() {
    let src = "FROM logs-* | WHERE STARTS_WITH(process.name, \"x\")";
    let h = hover(src, 15).expect("command hover");
    assert!(h.contains("WHERE"), "{h}");
    let h = hover(src, 22).expect("function hover");
    assert!(h.contains("STARTS_WITH"), "{h}");
    assert!(h.contains("elastic.co"), "{h}");
}

#[test]
fn completion_by_position() {
    let items = completions("FROM logs-* | ", 14);
    assert!(items.iter().any(|i| i.label == "WHERE"));
    assert!(!items.iter().any(|i| i.label == "FROM"));
    let items = completions("FR", 2);
    assert!(items.iter().any(|i| i.label == "FROM"));
    let items = completions("FROM logs-* METADATA ", 21);
    assert!(items.iter().any(|i| i.label == "_id"));
    let src = "FROM logs-* | WHERE ";
    let items = completions(src, src.len());
    assert!(items.iter().any(|i| i.label == "STARTS_WITH"));
    assert!(
        !items.iter().any(|i| i.label == "COUNT"),
        "aggregations only in STATS"
    );
}

fn find<'a>(diags: &'a [Diagnostic], code: &str, needle: &str) -> Option<&'a Diagnostic> {
    diags
        .iter()
        .find(|d| d.code == code && d.message.contains(needle))
}

fn at(version: &str) -> Option<StackTarget> {
    StackTarget::parse(version)
}

#[test]
fn presence_matrix_drives_name_availability() {
    let r = analyze("FROM logs-* METADATA _id | FORK (WHERE a == 1) (WHERE b == 2)");
    let d = find(&r.diagnostics, codes::ESQL_UNAVAILABLE, "FORK").expect("fork");
    assert_eq!(d.severity, Severity::Information);
    assert!(
        d.message.contains("8.19 and 9.0 reject it"),
        "{}",
        d.message
    );
    let r = analyze("ROW a = COPY_SIGN(1, -2)");
    let d = find(&r.diagnostics, codes::ESQL_UNAVAILABLE, "COPY_SIGN").expect("copy_sign");
    assert_eq!(d.severity, Severity::Information);
    // Removed after 9.3: a warning, never an unknown-function error.
    let r = analyze("FROM a METADATA _id | WHERE MULTI_MATCH(\"x\", b, c)");
    let d = find(&r.diagnostics, codes::ESQL_UNAVAILABLE, "MULTI_MATCH").expect("multi_match");
    assert_eq!(d.severity, Severity::Warning);
    assert!(d.message.contains("9.1 to 9.3"), "{}", d.message);
    assert!(
        !r.diagnostics
            .iter()
            .any(|d| d.code == codes::ESQL_UNKNOWN_FUNCTION)
    );
    assert!(
        codes_of("ROW a = ABS(-1)").is_empty(),
        "abs is in the math module"
    );
}

#[test]
fn declared_target_reports_only_that_stack() {
    let q = "FROM logs-* METADATA _id | INLINE STATS c = COUNT(*) BY host.name";
    let on = |v: &str| analyze_with(q, at(v)).diagnostics;
    let d = on("8.19");
    let d = find(&d, codes::ESQL_UNAVAILABLE, "INLINE STATS").expect("8.19 lacks it");
    assert_eq!(d.severity, Severity::Warning);
    assert!(
        d.message.contains("Elasticsearch 8.19 rejects it"),
        "{}",
        d.message
    );
    // A comment between the two keywords is under the line too (#4669).
    for keywords in ["INLINE /* c */ STATS", "/* d */ INLINE // c\n STATS"] {
        let q = format!("FROM logs-* METADATA _id | {keywords} c = COUNT(*) BY host.name");
        let d = analyze_with(&q, at("8.19")).diagnostics;
        let d: Vec<_> = d
            .iter()
            .filter(|d| d.code == codes::ESQL_UNAVAILABLE)
            .collect();
        let [d] = d[..] else { panic!("{d:?}") };
        let end = opentide_core::offset_to_position(&q, q.find(" c = COUNT").unwrap());
        assert_eq!(d.range.end, end, "{q}");
        let start = opentide_core::offset_to_position(&q, q.find("INLINE").unwrap());
        assert_eq!(d.range.start, start, "{q}");
    }
    assert!(on("9.3").is_empty(), "{:?}", on("9.3"));
    assert!(on("9.12").is_empty());
    assert!(on("serverless").is_empty());
    // 9.0 is the only line without `RENAME new = old`.
    let q = "ROW a = 1 | RENAME b = a";
    assert!(analyze_with(q, at("8.19")).diagnostics.is_empty());
    let d = analyze_with(q, at("9.0")).diagnostics;
    assert!(find(&d, codes::ESQL_UNAVAILABLE, "RENAME new = old").is_some());
    // Snapshot-only stays an error for every target.
    let d = analyze_with("FROM a METADATA _id | FILLNULL 0 ON b", at("9.6")).diagnostics;
    assert!(d.iter().any(|d| d.severity == Severity::Error));
}

#[test]
fn syntax_gates_name_the_versions() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "ROW a = 1 | RENAME b = a",
            "RENAME new = old",
            "9.0 rejects it",
        ),
        (
            "ROW a = \"x\" | WHERE a LIKE (\"x\", \"y\")",
            "LIKE (…)",
            "9.0 rejects it",
        ),
        (
            "ROW a = \"x\" | WHERE a RLIKE (\"x\", \"y\")",
            "RLIKE (…)",
            "needs Elasticsearch 9.2",
        ),
        (
            "FROM logs-*::failures METADATA _id",
            "::failures",
            "9.0 rejects it",
        ),
        (
            "FROM c:logs-*::data METADATA _id",
            "cluster:index::selector",
            "needs Elasticsearch 9.4",
        ),
        ("ROW a = 1 | WHERE a == ??b", "??", "9.0 rejects it"),
        (
            "ROW a = NOW() - 5 m",
            "minute unit `m`",
            "needs Elasticsearch 9.3",
        ),
        (
            "ROW a = NOW() - 5M",
            "minute unit `m`",
            "needs Elasticsearch 9.3",
        ),
        (
            "FROM a, (FROM b) METADATA _id",
            "subquery in `FROM`",
            "needs Elasticsearch 9.4",
        ),
        (
            "FROM a METADATA _id | WHERE b IN (FROM c | KEEP d)",
            "IN (subquery)",
            "needs Elasticsearch 9.5",
        ),
        (
            "FROM a | STATS c = COUNT(*) WHERE b IN (FROM c | KEEP d)",
            "aggregate filter",
            "needs Elasticsearch 9.6",
        ),
        (
            "FROM a METADATA _id | WHERE (b, e) IN (FROM c | KEEP d, f)",
            "tuple",
            "needs Elasticsearch 9.6",
        ),
        (
            "ROW a = 1 | LIMIT 1 BY a",
            "LIMIT … BY",
            "needs Elasticsearch 9.4",
        ),
        (
            "ROW a = \"x\" | GROK a \"%{WORD:b}\", \"%{WORD:c}\"",
            "several patterns",
            "needs Elasticsearch 9.3",
        ),
    ];
    for (q, subject, versions) in cases {
        let r = analyze(q);
        let d = find(&r.diagnostics, codes::ESQL_UNAVAILABLE, subject)
            .unwrap_or_else(|| panic!("{q}: {:?}", r.diagnostics));
        assert!(d.message.contains(versions), "{q}: {}", d.message);
        assert_eq!(d.severity, Severity::Information, "{q}");
    }
    let r = analyze("ROW a = NOW() - 5 min");
    assert!(r.diagnostics.is_empty(), "{:?}", r.diagnostics);
}

#[test]
fn old_forms_warn_with_the_versions() {
    let r = analyze("FROM logs-* [METADATA _id] | LIMIT 1");
    let d = find(&r.diagnostics, codes::ESQL_UNAVAILABLE, "[METADATA").expect("brackets");
    assert_eq!(d.severity, Severity::Warning);
    assert!(
        d.message.contains("only Elasticsearch 8.19 accepts it"),
        "{}",
        d.message
    );
    assert_eq!(d.suggestion.as_deref(), Some("METADATA _id"));
    assert!(
        !r.diagnostics
            .iter()
            .any(|d| d.code == codes::ESQL_PARSE_ERROR)
    );
    let r = analyze("FROM a METADATA _id | COMPLETION c = p WITH my_endpoint");
    let d = find(&r.diagnostics, codes::ESQL_UNAVAILABLE, "WITH endpoint").expect("with id");
    assert_eq!(d.severity, Severity::Warning);
    assert!(d.message.contains("8.19 and 9.1"), "{}", d.message);
    assert!(
        d.message.contains("\"inference_id\": \"my_endpoint\""),
        "{}",
        d.message
    );
    assert!(
        analyze_with(
            "FROM a METADATA _id | COMPLETION c = p WITH {\"inference_id\": \"e\"}",
            at("9.3")
        )
        .diagnostics
        .is_empty()
    );
}

#[test]
fn command_name_spacing_follows_the_lexer() {
    let r = analyze("FROM a METADATA _id | where(b == 1)");
    let d = find(&r.diagnostics, codes::ESQL_UNAVAILABLE, "`where(`").expect("where(");
    assert_eq!(d.severity, Severity::Warning);
    assert!(
        d.message.contains("needs Elasticsearch 9.6"),
        "{}",
        d.message
    );
    assert_eq!(d.suggestion.as_deref(), Some("where ("));
    assert!(
        analyze_with("FROM a METADATA _id | where(b == 1)", at("9.6"))
            .diagnostics
            .is_empty()
    );
    assert!(
        analyze_with("FROM a METADATA _id | EVAL(x = 1)", at("9.5"))
            .diagnostics
            .iter()
            .any(|d| d.message.contains("`EVAL(`"))
    );
    assert!(codes_of("FROM a METADATA _id | where (b == 1)").is_empty());
    let r = analyze("FROM a METADATA _id | KEEP\"b\"");
    assert!(r.diagnostics.iter().any(|d| d.severity == Severity::Error));
}

#[test]
fn cast_types_are_checked() {
    let r = analyze("ROW a = 1 | EVAL b = a::strng");
    let d = r
        .diagnostics
        .iter()
        .find(|d| d.code == codes::ESQL_UNKNOWN_TYPE)
        .expect("unknown type");
    assert_eq!(d.severity, Severity::Error);
    assert_eq!(d.suggestion.as_deref(), Some("string"));
    assert!(codes_of("ROW a = 1 | EVAL b = a::STRING, c = a::long, d = a::datetime").is_empty());
    let r = analyze("ROW a = 1 | EVAL b = a::text");
    assert!(
        r.diagnostics
            .iter()
            .any(|d| d.code == codes::ESQL_UNKNOWN_TYPE)
    );
    let r = analyze("ROW a = 1 | EVAL b = a::aggregate_metric_double");
    let d = find(
        &r.diagnostics,
        codes::ESQL_UNAVAILABLE,
        "aggregate_metric_double",
    )
    .expect("gate");
    assert_eq!(d.severity, Severity::Information);
}

#[test]
fn nested_block_comments_follow_elasticsearch() {
    assert!(codes_of("FROM a /* x /* y */ z */ METADATA _id | LIMIT 1").is_empty());
    assert!(codes_of("FROM a METADATA _id /* x /* y */ | LIMIT 1").is_empty());
    assert!(
        codes_of("FROM a METADATA _id /* x */ */ | LIMIT 1")
            .contains(&codes::ESQL_PARSE_ERROR.to_string())
    );
    assert!(
        codes_of("FROM a METADATA _id /* x /* y | LIMIT 1")
            .contains(&codes::ESQL_PARSE_ERROR.to_string())
    );
    assert!(codes_of("ROW a = 4 /* c */ / 2, b = 4/2 // end").is_empty());
}

/// #4329: Elasticsearch refuses these characters in an index name when it
/// parses the query.
#[test]
fn an_index_name_has_no_character_elasticsearch_refuses() {
    for (from, refused) in [
        ("logs/a", '/'),
        ("logs-*, logs/a", '/'),
        ("logs/a::data", '/'),
        ("logs?", '?'),
        ("logs<a", '<'),
        ("logs>a", '>'),
        ("<logs-{now/d}", '<'),
        (r"logs\a", '\\'),
        (r#""logs/a""#, '/'),
        (r#""logs-*,logs/a""#, '/'),
        (r#""logs/a::data""#, '/'),
        (r#""logs a""#, ' '),
        (r#""logs|a""#, '|'),
        (r#""logs\\a""#, '\\'),
        (r#""logs\"a""#, '"'),
        (r#""""logs/a""""#, '/'),
        (r#""<logs-{now/d}>,logs/a""#, '/'),
    ] {
        let source = format!("FROM {from} METADATA _id | LIMIT 1");
        // `::data` has an availability note of its own.
        let mut found = analyze(&source).diagnostics;
        found.retain(|d| d.code == codes::ESQL_PARSE_ERROR);
        assert_eq!(found.len(), 1, "{source}: {found:?}");
        assert_eq!(found[0].severity, Severity::Error, "{source}");
        assert!(
            found[0]
                .message
                .starts_with(&format!("an index name cannot contain `{refused}`;")),
            "{source}: {}",
            found[0].message
        );
    }
    let found = analyze("FROM logs-*, logs/a METADATA _id").diagnostics;
    let range = found[0].range;
    assert_eq!(
        (range.start.character, range.end.character),
        (13, 19),
        "{range:?}"
    );
    assert!(codes_of("TS logs/a | LIMIT 1").contains(&codes::ESQL_PARSE_ERROR.to_string()));
}

/// #4329: what Elasticsearch takes in an index's place is no finding: date
/// math, a remote cluster, a wildcard, an exclusion, a selector, and a quoted
/// list of them with spaces around its names.
#[test]
fn an_index_name_elasticsearch_takes_is_no_finding() {
    for from in [
        "logs-*,-logs-a",
        "<logs-{now/d}>",
        "-<logs-{now/d}>",
        r#""<logs-{now/d}>""#,
        r#""<logs-{now/d{yyyy.MM.dd|+12:00}}>""#,
        r#""<logs-{now/d{yyyy,MM}}>,logs""#,
        "logs-*,-logs/a",
        r#""logs-*,-logs/a""#,
        "logs-*,-<logs-{now/d}/a",
        "remote:logs-*",
        "a:b",
        "*:logs-*",
        "remote:<logs-{now/d}>",
        "remote:<logs-{now/d}>*",
        "remote:-<logs-{now/d}>",
        "remote:logs::data",
        "remote:<logs-{now/d}>::data",
        "<a-{now/d}>:logs",
        "*/:logs",
        "a*/:logs",
        r#""remote:* <logs-{now/d}>""#,
        "<logs-{now/d}>/a:logs",
        r#""remote:<logs-{now/d}> *""#,
        r#""remote:*-/""#,
        r#""remote:<logs-{now/d}>""#,
        r#""remote:logs-*,<logs-{now/d}>""#,
        r#""logs-*, winlogbeat-* ""#,
        r#""logs-*,-logs-a""#,
        r#""this=that", """this[that""""#,
        r#""logs::data""#,
        ".logs_a+b.c@d~e",
    ] {
        let source = format!("FROM {from} METADATA _id | LIMIT 1");
        let found = codes_of(&source);
        assert!(
            !found.contains(&codes::ESQL_PARSE_ERROR.to_string()),
            "{source}: {found:?}"
        );
    }
    for join in [
        "idx",
        r#""idx""#,
        "<logs-{now/d}>",
        r#""<logs-{now/d}>""#,
        "idx/* a comment */",
        "idx // a comment\n",
    ] {
        let source = format!("FROM a | LOOKUP JOIN {join} ON a");
        let found = codes_of(&source);
        assert!(
            !found.contains(&codes::ESQL_PARSE_ERROR.to_string()),
            "{source}: {found:?}"
        );
    }
}

/// #5359: a `/` takes the character after it into an index pattern, so one in
/// a remote name or in `LOOKUP JOIN` must be reported where it is, as
/// Elasticsearch refuses it.
#[test]
fn a_slash_in_a_remote_name_or_a_lookup_join_is_refused() {
    const INDEX: &str = "an index name cannot contain `/`;";
    const CLUSTER: &str = "a cluster name cannot contain `/`;";
    const QUALIFIER: &str = "a `LOOKUP JOIN` qualifier cannot contain `/`";
    for (source, message) in [
        ("FROM a:b/ | LIMIT 1", INDEX),
        ("FROM cluster_one:logs/\n| LIMIT 1", INDEX),
        ("FROM logs-*, remote:logs-*/  METADATA _id", INDEX),
        ("FROM a:/ | LIMIT 1", INDEX),
        ("TS a:/ | LIMIT 1", INDEX),
        ("FROM a:logs/a", INDEX),
        ("FROM a:logs-{now/d}", INDEX),
        ("FROM a:<logs-{now/d}>-*", INDEX),
        ("FROM logs-*,-remote:logs/a", INDEX),
        (r#"FROM "remote:logs/a""#, INDEX),
        (r#"FROM "a:logs, b:x/y""#, INDEX),
        ("FROM a,(FROM r:b/ )", INDEX),
        ("FROM logs | LOOKUP JOIN -/a ON a", INDEX),
        ("FROM a/: | LIMIT 1", CLUSTER),
        ("FROM a/:b | LIMIT 1", CLUSTER),
        ("FROM a/b:logs | LIMIT 1", CLUSTER),
        (r#"FROM "a/b:logs" | LIMIT 1"#, CLUSTER),
        ("FROM logs | LOOKUP JOIN b/  ON a", INDEX),
        ("FROM logs | LOOKUP JOIN / lookup_idx ON a", INDEX),
        ("FROM logs | LOOKUP JOIN/ lookup_idx ON a", INDEX),
        ("FROM logs | LOOKUP JOIN i/dx ON a", INDEX),
        (r#"FROM logs | LOOKUP JOIN "i/dx" ON a"#, INDEX),
        ("FROM logs | LOOKUP JOIN b /  ON a", QUALIFIER),
        ("FROM logs | LOOKUP JOIN b AS q/ ON a", QUALIFIER),
    ] {
        let found = analyze(source).diagnostics;
        assert!(
            found
                .iter()
                .any(|d| d.severity == Severity::Error && d.message.starts_with(message)),
            "{source}: {found:?}"
        );
    }
    // Other characters in these names are left to Elasticsearch.
    for source in [
        "FROM a:b? | LIMIT 1",
        "FROM a:b# | LIMIT 1",
        "FROM logs | LOOKUP JOIN b? ON a",
        r#"FROM logs | LOOKUP JOIN "b c" ON a"#,
    ] {
        let found = analyze(source).diagnostics;
        assert!(
            !found.iter().any(|d| d.message.contains("cannot contain")),
            "{source}: {found:?}"
        );
    }
}

/// #5359: a `"` that never closes is no part of a PromQL query's text.
#[test]
fn an_unclosed_string_of_promql_is_an_error() {
    for source in [
        "PROMQL \"",
        "PROMQL \"abc",
        "PROMQL rate(a{b=\"c}[5m]) | LIMIT 1",
    ] {
        let found = codes_of(source);
        assert!(
            found.contains(&codes::ESQL_PARSE_ERROR.to_string()),
            "{source}: {found:?}"
        );
    }
}

#[test]
fn keywords_cannot_name_functions() {
    let c = codes_of("ROW a = 1 | EVAL b = in(a)");
    assert!(c.contains(&codes::ESQL_PARSE_ERROR.to_string()), "{c:?}");
}

#[test]
fn hover_shows_the_catalog_summary() {
    let src = "ROW a = TO_LOWER(\"X\")";
    let h = hover(src, 10).expect("function hover");
    assert!(h.contains("Lower-cases a string."), "{h}");
    let h = hover("ROW a = COPY_SIGN(1, 2)", 10).expect("hover");
    assert!(h.contains("Releases: 9.1 to 9.6."), "{h}");
}

#[test]
fn signature_help_tracks_the_active_parameter() {
    let src = "FROM logs-* | EVAL x = STARTS_WITH(process.name, ";
    let help = signature_help(src, src.len()).expect("signature");
    assert_eq!(help.active_parameter, 1);
    assert!(help.signatures[0].label.starts_with("STARTS_WITH("));
}

#[test]
fn an_offset_inside_a_character_is_answered_empty() {
    // A cursor inside a decoded escape (`\u00e9` in a double-quoted Tide
    // query) can reach the engine as the second byte of `\u{e9}`.
    let src = "FROM logs | WHERE user == \"\u{e9}\"";
    let inside = src.find('\u{e9}').unwrap() + 1;
    assert!(completions(src, inside).is_empty());
    assert_eq!(hover(src, inside), None);
    assert!(signature_help(src, inside).is_none());
}

#[test]
fn a_map_recovery_makes_up_has_no_gate() {
    let maps = |src: &str| {
        analyze(src)
            .diagnostics
            .into_iter()
            .filter(|d| d.message.contains("an empty or nested map"))
            .count()
    };
    // `{` missing: the parse error only, no hint on a map nobody wrote.
    assert_eq!(maps("FROM docs | DENSE_VECTOR embedding = WITH"), 0);
    // A written empty map keeps its gate.
    assert_eq!(maps("FROM docs | DENSE_VECTOR embedding = WITH {}"), 1);
}

#[test]
fn a_name_before_a_stray_token_is_still_a_column() {
    // The problem is at `)`, after the name: `foo)` reads as `foo )` does.
    for src in [
        "FROM a | WHERE foo)",
        "FROM a | WHERE foo )",
        "FROM a | KEEP foo)",
    ] {
        let labels: Vec<String> = completions(src, src.len())
            .into_iter()
            .map(|c| c.label)
            .collect();
        assert!(labels.iter().any(|l| l == "foo"), "{src}: {labels:?}");
    }
}

#[test]
fn the_line_table_answers_as_the_scan_does() {
    for source in [
        "",
        "FROM a",
        "FROM a\n| WHERE b == \"\u{e9}\u{1f600}x\"\r\n| KEEP c\n",
        "\u{e9}\n\n\u{1f600}\u{1f600}\na",
    ] {
        let lines = Lines::new(source);
        for offset in 0..=source.len() + 2 {
            let span = ByteSpan::new(offset.min(source.len()), offset);
            let expected = span_to_range(source, span);
            assert_eq!(
                (
                    lines.position(source, span.start),
                    lines.position(source, span.end)
                ),
                (expected.start, expected.end),
                "{source:?} at {offset}"
            );
        }
    }
}

#[test]
fn a_syntax_error_quotes_the_token_not_the_chunk() {
    let message = |src: &str| {
        analyze(src)
            .diagnostics
            .into_iter()
            .find(|d| d.code == codes::ESQL_PARSE_ERROR)
            .map(|d| d.message)
            .unwrap_or_default()
    };
    let m = message("FROM a | WHERE x == 1)| KEEP a,b,c,d");
    assert!(m.contains("near `)`"), "{m}");
    let m = message("FROM a | WHERE (\"a\", \"b\") IN (1)");
    assert!(!m.contains("`(\"a\",`"), "{m}");
}

#[test]
fn an_error_at_the_end_is_an_empty_span_after_the_last_token() {
    let d = analyze("FROM logs-* | WHERE (\n")
        .diagnostics
        .into_iter()
        .find(|d| d.code == codes::ESQL_PARSE_ERROR)
        .expect("a parse error");
    assert!(
        d.message.contains("at the end of the query"),
        "{}",
        d.message
    );
    // Right after the last token, `(`, not past the final newline: as
    // every engine reports the end of a query (#1431 follow-up).
    assert_eq!((d.range.start.line, d.range.start.character), (0, 21));
    assert_eq!((d.range.end.line, d.range.end.character), (0, 21));
}

/// What the analysis walk reads from each node: a join's two words, an
/// escape's place, a command's spelling, the innermost pair of a long
/// chain; and not the inside of a one-token node (an index name's
/// string is no string literal).
#[test]
fn the_walk_reads_each_node_s_parts() {
    let found = |q: &str, code: &str| -> Vec<(u32, u32, String)> {
        analyze_with(q, at("8.19"))
            .diagnostics
            .into_iter()
            .filter(|d| d.code == code)
            .map(|d| (d.range.start.character, d.range.end.character, d.message))
            .collect()
    };
    let join = found(
        "FROM a METADATA _id | LEFT JOIN t ON x",
        codes::ESQL_UNAVAILABLE,
    );
    assert_eq!((join[0].0, join[0].1), (22, 31), "{join:?}");
    // A comment between them is under the line too (#4669).
    let join = found(
        "FROM a METADATA _id | LEFT /* c */ JOIN t ON x",
        codes::ESQL_UNAVAILABLE,
    );
    assert_eq!((join[0].0, join[0].1), (22, 39), "{join:?}");
    let escape = found("ROW a = \"C:\\Windows\"", codes::ESQL_PARSE_ERROR);
    assert_eq!((escape[0].0, escape[0].1), (11, 13), "{escape:?}");
    assert!(
        found("FROM \"a\\qb\" METADATA _id", codes::ESQL_PARSE_ERROR).is_empty(),
        "an index name's string is not checked as a literal"
    );
    let inline = found(
        "ROW a = 1 | INLINESTATS c = COUNT(*)",
        codes::ESQL_UNAVAILABLE,
    );
    assert!(inline[0].2.contains("`INLINESTATS`"), "{inline:?}");
    let inline = found(
        "ROW a = 1 | INLINE STATS c = COUNT(*)",
        codes::ESQL_UNAVAILABLE,
    );
    assert!(inline[0].2.contains("`INLINE STATS`"), "{inline:?}");
    assert_eq!((inline[0].0, inline[0].1), (12, 24), "both words");
    // The advisory reads the query, not what recovery left after it,
    // and INLINE STATS does not aggregate the rows away.
    for q in ["FROM a | KEEP b )", "FROM a | INLINE STATS c = COUNT(*)"] {
        assert_eq!(found(q, codes::ESQL_METADATA_ID).len(), 1, "{q}");
    }
    // A parameter names no function.
    assert!(analyze("ROW a = 1 | EVAL x = ?p(a)").diagnostics.is_empty());
    // A chain of names: the innermost pair, `a AND a`.
    let chain = format!(
        "FROM a METADATA _id | WHERE {}",
        vec!["a"; 302].join(" AND ")
    );
    let deep = found(&chain, codes::ESQL_EXPRESSION_DEPTH);
    assert_eq!((deep[0].0, deep[0].1), (28, 35), "{deep:?}");
}

/// `FROM` and `EXPLAIN` are keywords wherever they stand: after a nested
/// block comment and inside `EXPLAIN (…)` (a contrast audit saw them as
/// `enumMember`, which is `boolean` / `constant`).
#[test]
fn source_commands_are_keywords_after_nested_comments_and_in_explain() {
    for query in [
        "/* /* */ */ FROM logs-* | LIMIT 1",
        "/* /* */ */\nFROM logs-*\n| LIMIT 1",
        "// c\n/* a /* b */ c */\nfrom logs-* METADATA _id",
        "EXPLAIN (FROM logs-* | LIMIT 1)",
        "EXPLAIN (\n  FROM logs-*\n  | LIMIT 1\n)",
        "/* /* */ */ EXPLAIN (FROM logs-*)",
    ] {
        let tokens = analyze(query).tokens;
        for word in ["FROM", "from", "EXPLAIN"] {
            for (at, _) in query.match_indices(word) {
                let token = tokens.iter().find(|t| t.span.start == at);
                assert_eq!(
                    token.map(|t| t.capture.as_str()),
                    Some("keyword"),
                    "`{word}` in {query:?}: {tokens:?}"
                );
            }
        }
    }
}

/// Highlight, hover and the debug kinds read the tree as tree-sitter did:
/// only a call's first node is its name, an element ends before the
/// offset at its end, and a comment is a named node.
#[test]
fn highlight_hover_and_kinds_read_the_tree() {
    let tokens = analyze("ROW x = f(?p)").tokens;
    let at = |start: usize| {
        tokens
            .iter()
            .find(|t| t.span.start == start)
            .map(|t| t.capture.as_str())
    };
    assert_eq!((at(8), at(10)), (Some("function"), Some("constant")));
    assert!(debug_kinds("ROW a = 1 // c").1.contains(&"comment"));
    let q = "ROW a = 1 | WHERE a == 1";
    let eq = q.find("==").unwrap_or_default();
    assert!(hover(q, eq + 1).is_some_and(|h| h.contains("`==`")));
    assert_eq!(hover(q, eq + 2), None, "the space after `==`");
    let comment = analyze("ROW a = 1 // c").tokens;
    assert!(
        comment
            .iter()
            .any(|t| t.span.start == 10 && t.capture == "comment")
    );
    // A problem inside the query, not only at its end, hides its indices.
    assert_eq!(source_indices("FROM a | KEEP , b"), None);
    // Completions offer the names that parse, not one with a problem.
    let q = "FROM docs\n| RERANK ON title | WHERE a.b == 1 | EVAL x = ";
    let columns: Vec<String> = completions(q, q.len())
        .into_iter()
        .filter(|c| c.kind == CompletionKind::Property)
        .map(|c| c.label)
        .collect();
    assert_eq!(columns, ["a.b", "x"]);
}

/// Queries with multi-byte text in every place the crate cuts: the
/// lexer's modes (commands, sources, policies, names, quoted identifiers),
/// parse errors, grok and dissect patterns, pipes and calls. The ranges are
/// checked in debug builds (`cut`).
const MULTI_BYTE: &[&str] = &[
    "FROM logs-é😀*, `é😀` | WHERE é😀 == \"😀\" AND `a``é` > 1 | EVAL x = CONCAT(é, \"😀\", ",
    "FROM é | DISSECT é \"%{+é😀} %{?😀} %{é->} %{&é}\" | GROK é \"%{WORD:é😀} (?<😀>é) (?=é)\" | KEEP é😀*, *😀",
    "FROM a | ENRICH é😀:policy ON é WITH 😀 = é | LOOKUP JOIN é😀 ON é | é😀 bad | STATS c = COUNT(é) BY 😀",
    "ROW é = 1 /* é😀 */ // 😀\n | WHERE é IN (FROM é😀 | KEEP é) | RENAME é AS 😀 | é😀(",
    "TS é😀 | PROMQL é😀{a=\"😀\"} | FORK (WHERE é) (WHERE 😀) | EXPLAIN (ROW 😀",
    "😀 é | FROM",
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
        let _ = output_columns(query);
        for (offset, _) in query.char_indices().chain([(query.len(), ' ')]) {
            let _ = hover(query, offset);
            let _ = completions(query, offset);
            let _ = signature_help(query, offset);
            let prefix = query.get(..offset).unwrap();
            let _ = analyze(prefix);
            let _ = output_columns(prefix);
        }
    }
}

#[test]
fn cut_reads_a_range_on_char_boundaries() {
    assert_eq!(cut("é😀x", 0, 2), "é");
    assert_eq!(cut("é😀x", 2, 7), "😀x");
    assert_eq!(cut("é😀x", 7, 7), "");
}

#[test]
fn a_parse_error_on_multi_byte_text_quotes_the_whole_word() {
    let messages: Vec<String> = analyze("FROM a | WHERE x == é😀,(y")
        .diagnostics
        .into_iter()
        .map(|d| d.message)
        .collect();
    assert!(messages.iter().any(|m| m.contains("`é😀`")), "{messages:?}");
}

/// #3604: `ON` starts the names of `HIGHLIGHT` and `FILLNULL` inside a subquery as it does at
/// the top: `*x` and `b.*` are name patterns there too. Inside the command's own parentheses
/// it starts none.
#[test]
fn highlight_and_fillnull_take_patterns_inside_a_subquery() {
    let parse_errors = |q: &str| -> Vec<String> {
        analyze(q)
            .diagnostics
            .into_iter()
            .filter(|d| d.code == codes::ESQL_PARSE_ERROR)
            .map(|d| d.message)
            .collect()
    };
    for q in [
        "FROM a | HIGHLIGHT ON *x, b.*",
        "EXPLAIN (FROM a | HIGHLIGHT ON *x, b.*)",
        "EXPLAIN (FROM a | FILLNULL 0 ON *, b.*)",
        "FROM a, (FROM b | FILLNULL \"x\" ON c.*) | KEEP d",
        "EXPLAIN (FROM a | HIGHLIGHT x == 1 ON *x)",
        "EXPLAIN (FROM a | HIGHLIGHT length(x) > 1 ON *x WITH { \"k\": 1 })",
        // A FORK branch is a frame of its own too.
        "FROM a | FORK (WHERE x > 1 | HIGHLIGHT ON *x) (WHERE y > 1)",
        "FROM a | FORK (WHERE x > 1) (FILLNULL 0 ON *, b.*)",
    ] {
        assert_eq!(parse_errors(q), Vec::<String>::new(), "{q}");
    }
    // In the operand's parentheses `on` starts no names, in a subquery as at the top: it is
    // the keyword out of place, said the same in both.
    let top = parse_errors("FROM a | HIGHLIGHT (on > 1) ON b");
    assert_eq!(top.len(), 1, "{top:?}");
    assert!(top[0].contains("`on` is an ES|QL keyword here"), "{top:?}");
    assert_eq!(
        parse_errors("EXPLAIN (FROM a | HIGHLIGHT (on > 1) ON b)"),
        top
    );
    assert_eq!(
        parse_errors("FROM a | FORK (WHERE x > 1 | HIGHLIGHT (on > 1) ON b) (WHERE y > 1)"),
        top
    );
}

/// #4808: Elasticsearch 9.5.5 refuses each of these with "token recognition error" or
/// "mismatched input", and reads the last as the index `logs\u{a0}`.
#[test]
fn a_no_break_space_is_no_white_space() {
    for src in [
        "FROM logs | KEEP a\u{a0}",
        "FROM logs \u{a0}| LIMIT 1",
        "FROM logs | WHERE a\u{a0}== 1",
        "FROM logs |\u{a0}LIMIT 1",
        "FROM\u{a0}logs",
        "FROM logs | LIMIT 1\u{b}",
        "FROM logs | LIMIT 1\u{3000}",
        "FROM logs\u{a0}| LIMIT 1",
    ] {
        let found = analyze(src).diagnostics;
        let d = found
            .iter()
            .find(|d| d.message.contains("no white space to Elasticsearch"))
            .unwrap_or_else(|| panic!("{src:?}: {found:?}"));
        let index = src.starts_with("FROM logs\u{a0}");
        assert_eq!(d.severity == Severity::Warning, index, "{src:?}");
    }
    // In a string or a comment it is text.
    for src in [
        "FROM logs | WHERE a == \"x\u{a0}y\"",
        "FROM logs // a\u{a0}b\n| LIMIT 1\t\r\n",
    ] {
        assert!(
            !codes_of(src).contains(&codes::ESQL_PARSE_ERROR.to_string()),
            "{src:?}"
        );
    }
}

/// A name pattern may start with `@*` or `_*`, as in Elasticsearch, though
/// `@` alone is no name (#4951).
#[test]
fn a_name_pattern_starts_with_an_at_sign() {
    let refused = |src: &str| codes_of(src).iter().any(|c| c == codes::ESQL_PARSE_ERROR);
    for src in [
        "FROM logs | KEEP @*",
        "FROM logs | DROP @*, _*",
        "FROM logs | KEEP @*, host.name | LIMIT 1",
    ] {
        assert!(!refused(src), "{src}: {:?}", codes_of(src));
    }
    for src in ["FROM logs | KEEP @", "FROM logs | EVAL a = @*"] {
        assert!(refused(src), "{src}");
    }
}

/// What `opentide-lower` reads of a query: each value exactly, and `None` where
/// the text does not say one.
#[test]
fn the_reader_says_what_the_text_says() {
    use crate::reading::{Does, Says, Title, read};

    let steps = |source: &str| {
        let query = read(source).expect("it parses").expect("a query");
        query.main.steps.into_iter().map(|s| s.does)
    };
    let owned = |names: &[&str]| Some(names.iter().map(|n| (*n).to_owned()).collect::<Vec<_>>());

    let source = r#"FROM i | EVAL a = "a\tb", b = "x\q", host.`odd``name`, d = c.?p, ?e = 1"#;
    let Some(Does::Eval(fields)) = steps(source).nth(1) else {
        panic!("an EVAL");
    };
    let says: Vec<&Says> = fields.iter().map(|f| &f.value.says).collect();
    assert_eq!(says[0], &Says::Text(Some("a\tb".to_owned())));
    assert_eq!(says[1], &Says::Text(None));
    assert_eq!(says[2], &Says::Name(Some("host.odd`name".to_owned())));
    assert_eq!(says[3], &Says::Name(None));
    assert!(fields[3].value.has_parameter);
    assert_eq!(fields[2].name, Title::Name("host.odd`name".to_owned()));
    assert_eq!(fields[4].name, Title::Parameter);

    for (pattern, sets) in [
        ("%{ip} - %{user}", owned(&["ip", "user"])),
        ("%{*key}", None),
    ] {
        let source = format!("FROM i | DISSECT a \"{pattern}\"");
        let Some(Does::Other(other)) = steps(&source).nth(1) else {
            panic!("a DISSECT");
        };
        assert_eq!(other.sets, sets, "{pattern}");
    }
    for (pattern, sets) in [
        ("%{IP:src} %{NUMBER:bytes}", owned(&["src", "bytes"])),
        ("%{UNNAMED}", None),
    ] {
        let source = format!("FROM i | GROK a \"{pattern}\"");
        let Some(Does::Grok(grok)) = steps(&source).nth(1) else {
            panic!("a GROK");
        };
        assert_eq!(grok.sets, sets, "{pattern}");
    }
}

/// The names of the steps of a pipeline, each `SORT` and `LIMIT` with what it says.
fn step_names(of: &crate::reading::Pipeline) -> String {
    use crate::reading::{Does, Says};

    let name = |does: &Does| match does {
        Does::From(_) => "from".to_owned(),
        Does::Limit(count, by) => match &count.says {
            Says::Number(count) => format!("limit {count} by {}", by.len()),
            _ => "limit".to_owned(),
        },
        Does::Sort(keys) => {
            let keys = keys.iter().map(|key| match &key.by.says {
                Says::Name(Some(name)) => {
                    format!("{name} {} {:?}", key.is_descending, key.nulls_first)
                }
                _ => "?".to_owned(),
            });
            format!("sort {}", keys.collect::<Vec<_>>().join(", "))
        }
        _ => "other".to_owned(),
    };
    let steps: Vec<String> = of.steps.iter().map(|s| name(&s.does)).collect();
    steps.join(" | ")
}

/// Elasticsearch sorts a `TS` by its time before the first `LIMIT`, where nothing else
/// orders the query and `@timestamp` is still the events' own.
#[test]
fn a_series_is_sorted_by_its_time_before_its_first_limit() {
    use crate::reading::read;

    const NEWEST: &str = "sort @timestamp true Some(false)";
    let steps = |source: &str| {
        let query = read(source).expect("it parses").expect("a query");
        step_names(&query.main)
    };
    for (source, expected) in [
        ("TS m", format!("from | {NEWEST}")),
        ("TS m | LIMIT 2", format!("from | {NEWEST} | limit 2 by 0")),
        (
            "TS m | WHERE g > 1 | LIMIT 2 | LIMIT 1",
            format!("from | other | {NEWEST} | limit 2 by 0 | limit 1 by 0"),
        ),
        (
            "TS m | LIMIT 2 BY h | LIMIT 1",
            format!("from | limit 2 by 1 | {NEWEST} | limit 1 by 0"),
        ),
    ] {
        assert_eq!(steps(source), expected, "{source}");
    }
    for keeps in [
        "EVAL k = g, g + 1",
        "KEEP h, @timestamp",
        "DROP h, g",
        "RENAME h AS host",
        "MV_EXPAND h",
        "GROK h \"%{WORD:w}\"",
        "DISSECT h \"%{a}-%{b}\"",
        "KEEP h, *",
        "KEEP @*p",
        "DROP h*, g",
        "SAMPLE 0.5",
    ] {
        let source = format!("TS m | {keeps} | LIMIT 2");
        let expected = format!("from | other | {NEWEST} | limit 2 by 0");
        assert_eq!(steps(&source), expected, "{source}");
    }
    for loses in [
        "EVAL @timestamp = NOW()",
        "EVAL ?a = 1",
        "KEEP h",
        "KEEP h*",
        "KEEP @*n",
        "DROP @timestamp",
        "DROP @*",
        "DROP h, *stamp",
        "RENAME @timestamp AS t",
        "RENAME h AS @timestamp",
        "MV_EXPAND @timestamp",
        "GROK h \"%{WORD:@timestamp}\"",
        "DISSECT h \"%{@timestamp}\"",
        "DISSECT h \"%{*a} %{&a}\"",
        "LOOKUP JOIN look ON h",
    ] {
        let source = format!("TS m | {loses} | LIMIT 2");
        assert_eq!(steps(&source), "from | other | limit 2 by 0", "{source}");
    }
    for (source, expected) in [
        ("FROM m | LIMIT 2", "from | limit 2 by 0"),
        (
            "TS m | SORT g | LIMIT 2",
            "from | sort g false None | limit 2 by 0",
        ),
        (
            "TS m | LIMIT 2 | SORT g",
            "from | limit 2 by 0 | sort g false None",
        ),
        (
            "TS m | STATS c = COUNT(*) | LIMIT 2",
            "from | other | limit 2 by 0",
        ),
        (
            "TS m | INLINE STATS c = COUNT(*) | LIMIT 2",
            "from | other | limit 2 by 0",
        ),
    ] {
        assert_eq!(steps(source), expected, "{source}");
    }
}

/// So does the first `LIMIT` of a subquery, of the query of an `IN` and of a branch.
#[test]
fn a_series_inside_a_query_is_sorted_by_its_time() {
    use crate::reading::{Does, Says, read};

    const NEWEST: &str = "sort @timestamp true Some(false)";
    let steps = |source: &str| {
        let query = read(source).expect("it parses").expect("a query").main;
        let mut out = vec![step_names(&query)];
        for step in &query.steps {
            match &step.does {
                Does::From(source) => out.extend(source.subqueries.iter().map(step_names)),
                Does::Fork(branches) => out.extend(branches.iter().map(step_names)),
                Does::Where(of) => {
                    if let Says::InQuery(_, _, of) = &of.says {
                        out.push(step_names(of));
                    }
                }
                _ => {}
            }
        }
        out.join(" / ")
    };
    for (source, expected) in [
        (
            "FROM (TS m | LIMIT 2) | LIMIT 1",
            format!("from | limit 1 by 0 / from | {NEWEST} | limit 2 by 0"),
        ),
        (
            "FROM (TS m | WHERE g > 1) | LIMIT 1",
            format!("from | {NEWEST} | limit 1 by 0 / from | other"),
        ),
        ("FROM (TS m)", format!("from | {NEWEST} / from")),
        (
            "FROM (TS m) | KEEP g | LIMIT 1",
            "from | other | limit 1 by 0 / from".to_owned(),
        ),
        (
            "FROM a, (TS m | LIMIT 2) | LIMIT 1",
            format!("from | limit 1 by 0 / from | {NEWEST} | limit 2 by 0"),
        ),
        (
            "FROM a, (TS m) | LIMIT 1",
            "from | limit 1 by 0 / from".to_owned(),
        ),
        (
            "FROM a, (TS m | LIMIT 2) | SORT g",
            "from | sort g false None / from | limit 2 by 0".to_owned(),
        ),
        (
            "FROM a | WHERE g IN (TS m | LIMIT 2 | KEEP g)",
            format!("from | other / from | {NEWEST} | limit 2 by 0 | other"),
        ),
        (
            "TS m | WHERE g > 1 | FORK (WHERE g > 2 | LIMIT 2) (KEEP g | LIMIT 1) (WHERE g > 3)",
            format!(
                "from | other | other / other | {NEWEST} | limit 2 by 0 / other | limit 1 by 0 / other"
            ),
        ),
        (
            "TS m | FORK (LIMIT 2) (SORT g | LIMIT 1)",
            "from | other / limit 2 by 0 / sort g false None | limit 1 by 0".to_owned(),
        ),
    ] {
        assert_eq!(steps(source), expected, "{source}");
    }
}

/// Elasticsearch keeps 10,000 rows of a subquery that sorts and has no `LIMIT` after that,
/// where the `FROM` has another part.
#[test]
fn a_subquery_that_sorts_without_a_limit_has_one_in_a_union() {
    use crate::reading::{Does, read};

    let parts = |source: &str| {
        let query = read(source).expect("it parses").expect("a query");
        match &query.main.steps[0].does {
            Does::From(source) => source.subqueries.iter().map(step_names).collect::<Vec<_>>(),
            _ => panic!("a FROM"),
        }
    };
    const SORTED: &str = "from | sort k false None";
    for (source, expected) in [
        (
            "FROM a, (FROM b | SORT k)",
            vec![format!("{SORTED} | limit 10000 by 0")],
        ),
        (
            "FROM a, (FROM b | SORT k | WHERE k > 1)",
            vec![format!("{SORTED} | other | limit 10000 by 0")],
        ),
        (
            "FROM (FROM a | LIMIT 5 | SORT k), (FROM b | SORT k | LIMIT 5)",
            vec![
                "from | limit 5 by 0 | sort k false None | limit 10000 by 0".to_owned(),
                format!("{SORTED} | limit 5 by 0"),
            ],
        ),
        (
            "FROM a, (FROM b | SORT k | LIMIT 5 BY h)",
            vec![format!("{SORTED} | limit 5 by 1 | limit 10000 by 0")],
        ),
        (
            "FROM a, (FROM b | WHERE k > 1)",
            vec!["from | other".to_owned()],
        ),
        ("FROM (FROM b | SORT k)", vec![SORTED.to_owned()]),
    ] {
        assert_eq!(parts(source), expected, "{source}");
    }
}

/// Elasticsearch takes the condition of each aggregate for a `WHERE` of the query where all
/// have the same one and nothing groups them.
#[test]
fn one_condition_of_every_aggregate_is_a_filter() {
    use crate::reading::{Does, read};

    let filters = |stats: &str| {
        let source = format!("FROM i | {stats}");
        let query = read(&source).expect("it parses").expect("a query");
        match &query.main.steps[1].does {
            Does::Stats(stats) => stats.gives.iter().map(|f| f.is_filter).collect::<Vec<_>>(),
            _ => panic!("a STATS"),
        }
    };
    for (stats, expected) in [
        ("STATS c = COUNT(*) WHERE a == 1", vec![true]),
        ("INLINE STATS c = COUNT(*) WHERE a == 1", vec![true]),
        (
            "STATS c = COUNT(*) WHERE NOT (a==1), SUM(b) where not ( a == /* one */ 1 )",
            vec![true, true],
        ),
        (
            "STATS c = COUNT(*), c = SUM(b) WHERE a == 1",
            vec![true, true],
        ),
        ("STATS c = COUNT(*)", vec![false]),
        ("STATS c = COUNT(*) WHERE a == 1 BY k", vec![false]),
        (
            "STATS c = COUNT(*) WHERE a == 1, d = SUM(b)",
            vec![false, false],
        ),
        (
            "STATS c = COUNT(*) WHERE a == 1, d = SUM(b) WHERE a == 2",
            vec![false, false],
        ),
        (
            "STATS c = COUNT(*) WHERE a == \"x\", d = SUM(b) WHERE a == \"X\"",
            vec![false, false],
        ),
        ("STATS c = COUNT(*) + 1 WHERE a == 1", vec![false]),
        // The engine takes the count from the field before it.
        (
            "STATS c = COUNT(*) WHERE a == 1, d = ROUND(-COUNT(*) + 1) WHERE a == 1",
            vec![true, true],
        ),
        (
            "STATS d = COUNT(*) + 1 WHERE a == 1, c = COUNT(*) WHERE a == 1",
            vec![false, false],
        ),
        (
            "STATS c = COUNT(*) WHERE a == 1, d = COUNT(b) + 1 WHERE a == 1",
            vec![false, false],
        ),
    ] {
        assert_eq!(filters(stats), expected, "{stats}");
    }
}

/// A condition that every aggregate has among others becomes one of the query, so a null of an
/// `OR` in it is gone.
#[test]
fn what_every_aggregate_asks_for_loses_its_nulls() {
    use crate::reading::{Does, Says, read};

    // For each aggregate, whether a null is still in what it asks for.
    let nulls = |stats: &str| {
        let source = format!("FROM i | {stats}");
        let query = read(&source).expect("it parses").expect("a query");
        let Does::Stats(stats) = &query.main.steps[1].does else {
            panic!("a STATS")
        };
        let has_null = |of: &crate::reading::Expr| format!("{:?}", of.says).contains("Null");
        let only = stats.gives.iter().map(|f| f.only.as_ref().map(has_null));
        only.map(Option::unwrap_or_default).collect::<Vec<_>>()
    };
    for (stats, expected) in [
        (
            "STATS c = COUNT(*) WHERE NOT (s OR null), d = COUNT(*) WHERE n == 1 AND NOT (s OR null)",
            vec![false, false],
        ),
        (
            "STATS c = COUNT(*) WHERE NOT (s OR null) AND NOT (t OR null), d = COUNT(*) WHERE NOT (s OR null)",
            vec![true, false],
        ),
        (
            "STATS c = COUNT(*) WHERE NOT (s OR null), d = COUNT(*) WHERE NOT (t OR null)",
            vec![true, true],
        ),
        (
            "STATS c = COUNT(*) WHERE NOT (s OR null), d = COUNT(*) WHERE n == 1 AND NOT (s OR null) BY k",
            vec![true, true],
        ),
    ] {
        assert_eq!(nulls(stats), expected, "{stats}");
    }
    let query = read("FROM i | WHERE NOT (s OR null)").expect("it parses");
    let query = query.expect("a query");
    assert!(
        matches!(&query.main.steps[1].does, Does::Where(of) if matches!(of.says, Says::Not(_)))
    );
}

/// What the reader looks at to see which sides are dropped is not read again: each level of
/// these would double the work.
#[test]
fn conditions_inside_functions_are_read_once() {
    use crate::reading::read;

    for (open, close) in [
        ("b AND CASE(", ", true)"),
        ("b OR NOT COALESCE(", ", b)"),
        ("n IS NULL AND COALESCE(", ", n == 1)"),
    ] {
        let source = format!("FROM i | WHERE {}b{}", open.repeat(36), close.repeat(36));
        assert!(read(&source).expect("it parses").is_some());
    }
}

/// A part of a pattern with a backquoted name in it is the name those pieces spell; a part
/// without one is as the query writes it, a space in a `HIGHLIGHT` pattern too.
#[test]
fn a_patterns_name_reads_its_backquoted_pieces() {
    use crate::columns::qualified_of;

    for (source, expected) in [
        ("ROW x = 1 | RENAME x AS `a``b`c", "a`bc"),
        ("ROW x = 1 | RENAME x AS a`b`.c", "ab.c"),
        ("FROM i | HIGHLIGHT q ON a *", "a *"),
    ] {
        let names: Vec<Option<String>> = syntax_tree(source)
            .descendants()
            .filter(|n| n.kind() == SyntaxKind::NAME_PATTERN)
            .map(|n| qualified_of(&n, source))
            .collect();
        assert_eq!(names.last(), Some(&Some(expected.to_string())), "{source}");
    }
    let source = "ROW x = 1 | RENAME x AS `a`b";
    assert!(crate::columns::redefines_column(source, "ab"));
    assert!(!crate::columns::redefines_column(source, "`a`b"));
}

/// #5221: Elasticsearch lexes the name after `MV_EXPAND` and the names of `CHANGE_POINT` in modes
/// of their own, with no keyword but the command's. An option's name is an expression's word.
#[test]
fn a_keyword_is_a_name_where_its_command_does_not_reserve_it() {
    let keywords = |q: &str| {
        analyze(q)
            .diagnostics
            .iter()
            .filter(|d| d.message.contains("keyword here"))
            .count()
    };
    for (q, expected) in [
        ("FROM a | MV_EXPAND first", 0),
        ("FROM a | MV_EXPAND with.null", 0),
        ("FROM a | CHANGE_POINT with ON first", 0),
        ("FROM a | CHANGE_POINT a AS null, last BY b", 0),
        ("FROM a | CHANGE_POINT with BY on", 1),
        ("FROM a | CHANGE_POINT a.by", 1),
        ("FROM a | DISSECT b \"%{c}\" null = 1", 1),
        ("SET null = 1; FROM a", 1),
        ("FROM a | SORT on", 1),
    ] {
        assert_eq!(keywords(q), expected, "{q}");
    }
}

/// #5221: `` `my-*`b* `` keeps the columns that start with `my-*b`: the quoted star is a character.
#[test]
fn a_pattern_of_a_quoted_name_and_a_star_matches_columns() {
    let kept = |command: &str| {
        crate::columns::output_columns(&format!(
            "ROW `my-field` = 1, `my-*b1` = 2, other = 3 | {command}"
        ))
        .unwrap()
    };
    assert_eq!(kept("KEEP `my-`f*"), ["my-field"]);
    assert_eq!(kept("KEEP `my-*`b*"), ["my-*b1"]);
    assert_eq!(kept("KEEP `my-`*"), ["my-field", "my-*b1"]);
    assert_eq!(kept("DROP `my-`*"), ["other"]);
    assert_eq!(
        kept("RENAME oth`er` AS `new-`name"),
        ["my-field", "my-*b1", "new-name"]
    );
}

/// #5221: a type in backquotes is checked as the type it names.
#[test]
fn a_quoted_type_is_checked() {
    let codes =
        |q: &str| -> Vec<String> { analyze(q).diagnostics.into_iter().map(|d| d.code).collect() };
    for name in ["foo", "long", "aggregate_metric_double"] {
        assert_eq!(
            codes(&format!("ROW a = 1::`{name}`")),
            codes(&format!("ROW a = 1::{name}"))
        );
    }
    assert!(!codes("ROW a = 1::`foo`").is_empty());
}

/// #5359: Elasticsearch's grammar reads these and its `LogicalPlanBuilder` or its lexer refuses
/// them, before it runs the query.
#[test]
fn a_value_elasticsearch_refuses_is_reported() {
    let errors = |q: &str| -> Vec<String> {
        analyze(q)
            .diagnostics
            .into_iter()
            .filter(|d| d.code == codes::ESQL_PARSE_ERROR && d.severity == Severity::Error)
            .map(|d| d.message)
            .collect()
    };
    for (q, message) in [
        ("FROM a | LIMIT 1.5", "whole number, not `1.5`"),
        ("FROM a | LIMIT \"x\"", "whole number, not `\"x\"`"),
        ("FROM a | LIMIT null", "whole number"),
        ("FROM a | LIMIT 2147483648", "whole number"),
        ("FROM a | LIMIT 1 day", "whole number"),
        ("FROM a | SAMPLE 0", "between 0 and 1"),
        ("FROM a | SAMPLE 1", "between 0 and 1"),
        ("FROM a | SAMPLE 1.5", "between 0 and 1"),
        ("FROM a | SAMPLE \"x\"", "between 0 and 1"),
        ("FROM a | LIMIT -1", "whole number, not `-1`"),
        ("FROM a | LIMIT +1.5", "whole number, not `+1.5`"),
        ("FROM a | LIMIT +1 day", "whole number"),
        ("FROM a | FORK (LIMIT 1.5) (LIMIT 2)", "whole number"),
        ("FROM a | WHERE x IN (FROM b | SAMPLE 2)", "between 0 and 1"),
        ("FROM a | SAMPLE - /* c */ 0.5", "between 0 and 1"),
        ("FROM a | MMR f ON g LIMIT 0", "at least 1, not `0`"),
        ("FROM a | MMR f ON g LIMIT -3", "at least 1, not `-3`"),
        ("FROM a METADATA _id, ?p", "a field, not `?p`"),
        ("FROM a METADATA ??p", "a field, not `??p`"),
        ("SET a = {\"b\": -1}; FROM a", "has no sign"),
        ("SET a = [1, +1]; FROM a", "has no sign"),
        ("SET a = 1;", "a query must follow"),
        ("SET a = 1; SET b = 2;", "a query must follow"),
    ] {
        let found = errors(q);
        assert_eq!(found.len(), 1, "{q}: {found:?}");
        assert!(found[0].contains(message), "{q}: {found:?}");
    }
    for q in [
        "FROM a | LIMIT 0",
        "FROM a | LIMIT 2147483647 BY b",
        "FROM a | LIMIT +5 BY b",
        "FROM a | LIMIT - /* c */ 0",
        "FROM a | SAMPLE +0.5",
        "FROM a | FORK (LIMIT +5) (SAMPLE .2)",
        "FROM a | MMR f ON g LIMIT +3",
        "FROM a | MMR 1 ON g LIMIT 10",
        "FROM a | LIMIT ?n",
        "FROM a | SAMPLE 0.5",
        "FROM a | SAMPLE 1e-3",
        "FROM a | SAMPLE ?p",
        "FROM a METADATA _id, x?p",
        "FROM a METADATA ?p-x",
        "SET a = {\"b\": 1}; SET b = [1]; FROM a | WHERE b == -1",
    ] {
        assert_eq!(errors(q), Vec::<String>::new(), "{q}");
    }
}

/// #5359: a query in `` `KQL`("…") `` is read as one in `KQL("…")`.
#[test]
fn a_query_in_a_quoted_function_is_checked() {
    let codes =
        |q: &str| -> Vec<String> { analyze(q).diagnostics.into_iter().map(|d| d.code).collect() };
    for name in ["kql", "QSTR"] {
        let quoted = codes(&format!("FROM a METADATA _id | WHERE `{name}`(\"a : (\")"));
        assert_eq!(
            quoted,
            codes(&format!("FROM a METADATA _id | WHERE {name}(\"a : (\")"))
        );
        assert!(!quoted.is_empty(), "{name}");
    }
}

/// The settings of a query are looked at once each: a walk of all of them at each one took 14 s
/// on the 64,000 the review of #5359 tried.
#[test]
fn many_settings_are_checked_in_linear_time() {
    let query = format!("{}FROM a", "SET a = 1;".repeat(64_000));
    let start = std::time::Instant::now();
    let found = analyze(&query).diagnostics;
    let error = found.iter().find(|d| d.severity == Severity::Error);
    assert_eq!(error, None);
    assert!(start.elapsed().as_secs() < 10, "{:?}", start.elapsed());
}

/// #5359: a function in backquotes is the function it names.
#[test]
fn a_quoted_function_is_checked_as_the_one_it_names() {
    let codes =
        |q: &str| -> Vec<String> { analyze(q).diagnostics.into_iter().map(|d| d.code).collect() };
    for name in ["abs", "nosuch", "count"] {
        assert_eq!(
            codes(&format!("FROM a | EVAL x = `{name}`(y)")),
            codes(&format!("FROM a | EVAL x = {name}(y)")),
            "{name}"
        );
    }
    // Two backquotes in a quoted name are one of the name.
    assert!(codes("FROM a | EVAL x = `abs```(y)").contains(&codes::ESQL_UNKNOWN_FUNCTION.into()));
    assert!(codes("FROM a | EVAL x = `nosuch`(y)").contains(&codes::ESQL_UNKNOWN_FUNCTION.into()));
}

/// A condition that asks for the null of one column often, in two spellings that meet, is asked of
/// Elasticsearch, and any other one is read. Each of the first was measured to find other rows
/// than what it says (#6268).
#[test]
fn a_condition_with_many_null_tests_in_two_spellings_is_not_read() {
    let is_asked = |query: &str| format!("{:?}", crate::reading::read(query)).contains("Deep");
    for query in [
        "FROM t | WHERE (NOT n IS NULL) AND n IS NOT NULL AND (n IS NOT NULL OR t)",
        "FROM t | WHERE (NOT `n` IS NULL) AND n is not null AND (n /* a */ IS NOT NULL OR t)",
        "FROM t | WHERE k == \"a\" AND (NOT n IS NULL) AND NOT (NOT n IS NOT NULL)",
        "FROM t | WHERE k == \"a\" AND (n IS NOT NULL) == true AND NOT n IS NULL",
        "FROM t | WHERE k == \"a\" AND ABS(n) IS NOT NULL AND NOT ABS(n) IS NULL",
        "FROM t | WHERE n IS NOT NULL | WHERE NOT n IS NULL | WHERE n IS NOT NULL",
        "FROM t | WHERE n IS NOT NULL | STATS c = COUNT(*) WHERE (NOT n IS NULL) AND t",
        "FROM t | WHERE n IS NOT NULL | STATS c = COUNT(*) WHERE NOT n IS NULL, \
         d = COUNT(m) WHERE NOT n IS NULL",
        "FROM t | WHERE n IS NOT NULL AND t | FORK (WHERE NOT n IS NULL) (WHERE t)",
        "FROM t | FORK (WHERE NOT n IS NULL) (WHERE t) | WHERE n IS NOT NULL AND t",
        "FROM (FROM t | WHERE t AND n IS NOT NULL) | WHERE NOT n IS NULL",
        "FROM t | EVAL z = n | WHERE t AND z IS NOT NULL AND NOT n IS NULL",
        "FROM t | EVAL z = k | EVAL z = n | WHERE t AND z IS NOT NULL AND NOT n IS NULL",
        "FROM t | EVAL z = n | WHERE z IS NULL AND t | WHERE NOT (n == 1 AND t)",
        "FROM t | WHERE t AND (n IS NOT NULL OR (false OR NOT true)) AND NOT n IS NULL",
        "FROM t | WHERE n IS NOT NULL | INLINE STATS c = COUNT(*) | WHERE NOT n IS NULL",
        "FROM t | WHERE t AND n IS NOT NULL | RENAME n AS z | STATS c = COUNT(*) WHERE NOT z IS NULL",
        "FROM t | WHERE n IS NOT NULL AND t \
         | FORK (STATS c = COUNT(*) WHERE (NOT n IS NULL) AND t) (STATS c = COUNT(*))",
        "FROM t | WHERE n IS NULL | STATS c = COUNT(*) WHERE NOT (n == 1 AND t)",
    ] {
        assert!(is_asked(query), "{query}");
    }
    for query in [
        "FROM t | WHERE n IS NOT NULL AND (n IS NOT NULL OR t) AND (n IS NOT NULL OR m == 1)",
        "FROM t | WHERE n IS NOT NULL | WHERE n IS NOT NULL | WHERE n IS NOT NULL AND t",
        "FROM t | WHERE (n IS NULL AND t) OR (NOT n IS NULL AND m == 1) OR (n IS NOT NULL AND m > 1)",
        "FROM t | WHERE (n IS NOT NULL AND m > 1) OR (NOT n IS NULL AND m == 1) OR (n IS NULL AND t)",
        "FROM t | WHERE CASE(n IS NOT NULL, t, l) AND CASE(t, n IS NOT NULL, l) AND NOT n IS NULL",
        "FROM t | WHERE n IS NOT NULL AND NOT n IS NULL AND NOT m IS NULL",
        "FROM t | WHERE n IS NOT NULL | STATS c = COUNT(*) WHERE NOT n IS NULL BY k",
        "FROM t | WHERE n IS NOT NULL | LIMIT 5 | WHERE NOT n IS NULL AND n IS NOT NULL",
        "FROM t | WHERE NOT n IS NULL AND n IS NOT NULL \
         AND id IN (FROM u | WHERE n IS NOT NULL | KEEP id)",
        "FROM t | WHERE t AND n IS NOT NULL AND NOT n IS NULL | EVAL n = m",
        "FROM t | EVAL z = n | EVAL n = m | WHERE t AND z IS NOT NULL AND NOT n IS NULL",
        "FROM t | WHERE n IS NOT NULL \
         | STATS c = COUNT(*) WHERE NOT n IS NULL AND t, d = COUNT(*) WHERE m == 1",
        "FROM t | WHERE n IS NULL | STATS c = COUNT(*) WHERE NOT n == 1",
    ] {
        assert!(!is_asked(query), "{query}");
    }
}

/// Each aggregate that shares a part with the `WHERE` before it is asked by a text of its own, and
/// so is the `WHERE`: they have different answers.
#[test]
fn aggregates_that_are_asked_are_asked_apart() {
    let query = "FROM t | WHERE (n IS NOT NULL) | STATS c = COUNT(*) WHERE (NOT n IS NULL) AND t, \
                 d = COUNT(*) WHERE (NOT n IS NULL) AND m == 1";
    let read = format!("{:?}", crate::reading::read(query));
    let asked = |text: &str| {
        let start = query.find("(n IS").unwrap_or_default();
        let end = query.find(text).unwrap_or_default() + text.len();
        let at = opentide_core::ByteSpan::new(start, end);
        let mut asked = read
            .split("Expr { at: ")
            .filter(|of| of.contains("says: Deep"));
        asked.any(|of| of.starts_with(&format!("{at:?}")))
    };
    for text in ["NOT NULL)", "NULL) AND t", "AND m == 1"] {
        assert!(asked(text), "{text}: {read}");
    }
}

/// A subquery stays in the query when a side beside it is asked of Elasticsearch.
#[test]
fn a_subquery_beside_what_is_asked_is_read() {
    let query = "FROM t | WHERE n IS NOT NULL AND (NOT n IS NULL) AND n IS NOT NULL \
                 AND id IN (FROM u | WHERE m == 1 | KEEP id)";
    let read = format!("{:?}", crate::reading::read(query));
    assert!(read.contains("Deep") && read.contains("InQuery"), "{read}");
}

/// Each part that the lowering tells apart, as [`crate::reading::read`] gives it: the text
/// after each query stands in what `Debug` writes of it.
#[test]
#[expect(clippy::too_many_lines, reason = "a table of cases")]
fn the_reader_loses_no_part_of_a_query() {
    let span = |start: usize, end: usize| format!("ByteSpan {{ start: {start}, end: {end} }}");
    for (query, parts) in [
        ("ROW x = `to_lower`(a)", vec!["is_quoted: true".to_owned()]),
        ("ROW x = to_lower(a)", vec!["is_quoted: false".to_owned()]),
        (
            "ROW x = @timestamp - (1 month)",
            vec![format!("at: {}, outer: {}", span(22, 29), span(21, 30))],
        ),
        (
            "ROW x = [-1, 2]",
            vec!["List([(true, ".to_owned(), "(false, ".to_owned()],
        ),
        (
            "FROM t | LIMIT 5 BY a, b",
            vec![
                r#"Name(Some("b")) }])"#.to_owned(),
                "is_limited: false".to_owned(),
            ],
        ),
        (
            "FROM (FROM a | LIMIT 1) | LIMIT 2 BY x",
            vec!["is_limited: true".to_owned()],
        ),
        (
            "FROM t | LOOKUP JOIN u ON k | KEEP x, y",
            vec![
                r#"on: ["k"]"#.to_owned(),
                "names: (0, 1)".to_owned(),
                "names: (1, 3)".to_owned(),
                r#"names: ["k", "x", "y"]"#.to_owned(),
            ],
        ),
        (
            "FROM t | LEFT JOIN u ON a",
            vec![r#"name: "left join""#.to_owned(), "lookup: None".to_owned()],
        ),
        (
            "FROM t | STATS a WHERE b > 1",
            vec!["name: Text,".to_owned()],
        ),
        ("FROM t | STATS a", vec![r#"name: Name("a")"#.to_owned()]),
        (
            "FROM t | CHANGE_POINT v ON k AS t, p",
            vec!["is_assigned: false, has_as: true, has_options: false".to_owned()],
        ),
        (
            r#"FROM t | USER_AGENT p = a WITH {"x": true}"#,
            vec![
                format!("kind: UserAgent, parts: [Text({})", span(20, 21)),
                r#"target: Some("p"), is_assigned: true, has_as: false, has_options: true"#
                    .to_owned(),
            ],
        ),
        (
            r#"FROM t | RERANK s = "q" ON a WITH {"inference_id": "m"}"#,
            vec![format!(
                "kind: Else, parts: [Text({}), Value(",
                span(16, 17)
            )],
        ),
        (
            r#"FROM t | COMPLETION x = a WITH {"inference_id": "m"}"#,
            vec!["kind: Completion".to_owned()],
        ),
        (
            "FROM t | IP_LOCATION x = a",
            vec!["kind: IpLocation".to_owned()],
        ),
        (
            "FROM t | URI_PARTS x = a",
            vec!["kind: UriParts".to_owned()],
        ),
        (
            "FROM t | REGISTERED_DOMAIN x = a",
            vec!["kind: RegisteredDomain".to_owned()],
        ),
        (
            "FROM t | ENRICH p ON a WITH x = y, z",
            vec![r#"sets: Some(["x", "z"])"#.to_owned()],
        ),
        (
            r#"FROM t | GROK a::keyword "%{FOO:x}""#,
            vec!["is_value: false".to_owned()],
        ),
        (
            r#"FROM t | GROK a "%{FOO:x}""#,
            vec!["is_value: true".to_owned()],
        ),
        (
            "FROM t | WHERE (a, b) NOT IN (FROM c | KEEP x, y)",
            vec![r#"Name(Some("b")) }], true)"#.to_owned()],
        ),
        (
            "FROM t | WHERE (a, b) IN (FROM c | KEEP x, y)",
            vec![r#"Name(Some("b")) }], false)"#.to_owned()],
        ),
        (
            r#"FROM "logs-a, logs-b""#,
            vec![r#"indices: ["logs-a", "logs-b"]"#.to_owned()],
        ),
        (
            "SET a = 1; SET b = 2; FROM t",
            vec![format!("settings: [{}, {}]", span(0, 10), span(11, 21))],
        ),
        (
            "FROM t | FORK (WHERE a) (WHERE b) (WHERE c)",
            vec![r#"Name(Some("c"))"#.to_owned()],
        ),
        ("ROW x = a::`keyword`", vec![r#"}, "keyword")"#.to_owned()]),
        (
            "ROW x = TRUE, y = FALSE",
            vec!["Bool(true)".to_owned(), "Bool(false)".to_owned()],
        ),
        (
            r#"ROW x = concat(b, "b")"#,
            vec![format!(
                "outer: {}, has_parameter: false, has_name: true",
                span(8, 22)
            )],
        ),
        (
            r#"ROW x = concat("a", "b")"#,
            vec![format!(
                "outer: {}, has_parameter: false, has_name: false",
                span(8, 24)
            )],
        ),
        (
            "FROM t | KEEP `a``b`*",
            vec![r#"name: Some("a`b*"), pieces: ["a`b", ""]"#.to_owned()],
        ),
        ("FROM t | WHERE a == ", vec![span(19, 20)]),
    ] {
        let read = format!("{:?}", crate::reading::read(query));
        for part in parts {
            assert!(read.contains(&part), "{query}: {part} is not in {read}");
        }
    }
}

/// A condition on a column that has one value for all rows is read as Elasticsearch reads it, and
/// where that takes more than one `AND` or `OR` under a `NOT` it is asked (#6301).
#[test]
fn a_condition_on_a_column_of_one_value_is_read_or_asked() {
    let read = |query: &str| format!("{:?}", crate::reading::read(query));
    let maximum = "FROM t | INLINE STATS c = MAX(m)";
    for condition in [
        "NOT (k == \"a\" OR (c == 1 AND m == 1))",
        "NOT (c == 1 AND c == m AND t)",
        "NOT (c == m OR n IN (1, null))",
        "NOT (c == 1 AND n == 1 AND n > 2)",
        "NOT (m == c AND m == 2)",
        "NOT (m IN (c, 2) OR t)",
        "CASE(NOT (c == 1 OR m == 1), true, false)",
        "NOT (m IS NULL AND c == 1 AND m == 2)",
    ] {
        let query = format!("{maximum} | WHERE {condition}");
        assert!(read(&query).contains("Deep"), "{query}");
    }
    for (query, is_changed) in [
        (format!("{maximum} | WHERE NOT (c == 1 OR m == 1)"), true),
        (format!("{maximum} | WHERE NOT (c == m OR t)"), true),
        // A null and false are the same to a `WHERE`.
        (format!("{maximum} | WHERE c == 1 OR m == 1"), false),
        (
            format!("{maximum} | WHERE NOT c == 1 AND NOT m == 1"),
            false,
        ),
        // These have a value for each group, and none that a `LIMIT` lets through.
        (
            format!("{maximum} BY k | WHERE NOT (c == 1 OR m == 1)"),
            false,
        ),
        (
            format!("{maximum} | LIMIT 5 | WHERE NOT (c == 1 OR m == 1)"),
            false,
        ),
        (
            format!("{maximum} | EVAL c = m | WHERE NOT (c == 1 OR m == 1)"),
            false,
        ),
        // `n / c` is null where `c` is.
        (
            format!("{maximum} | EVAL d = n / c | WHERE NOT (d > 2 OR m == 1)"),
            true,
        ),
        (
            format!("{maximum} | WHERE NOT (n > 3 AND c > 5) AND k == \"a\""),
            true,
        ),
        (
            "FROM t | EVAL c = 30 * 2 | WHERE NOT (t AND (m > c OR k == \"a\"))".to_owned(),
            false,
        ),
        (
            "FROM t | EVAL c = 3 | WHERE NOT (n > c OR t)".to_owned(),
            false,
        ),
        // A count and a number are never null.
        (
            "FROM t | INLINE STATS c = COUNT(*) | WHERE NOT (c > 1 OR m == 1)".to_owned(),
            false,
        ),
        (
            "FROM t | EVAL c = 5 | WHERE NOT (c > n OR m == 1)".to_owned(),
            false,
        ),
    ] {
        let read = read(&query);
        assert!(!read.contains("Deep"), "{query}");
        assert_eq!(read.contains("IsNull"), is_changed, "{query}");
    }
}
