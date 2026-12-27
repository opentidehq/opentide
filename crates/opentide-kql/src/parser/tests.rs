//! Tree snapshots of the productions, error recovery and depth. The corpus
//! tests are in `tests/parser_corpus.rs`.

use super::parse;
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use opentide_parse::{ErrorKind, debug_errors, debug_tree};

/// The tree and the errors of `source`, as the snapshots show them.
fn show(source: &str) -> String {
    let parsed = parse(source);
    let tree = SyntaxNode::new_root(parsed.green);
    assert_eq!(tree.to_string(), source, "the tree is lossless");
    let mut out = debug_tree(&tree, |k| format!("{k:?}"));
    let errors = debug_errors(&parsed.errors, |k| K::from_raw(k).describe());
    if !errors.is_empty() {
        out.push_str("errors:\n");
        out.push_str(&errors);
    }
    out
}

fn errors(source: &str) -> Vec<String> {
    parse(source)
        .errors
        .into_iter()
        .map(|e| e.message)
        .collect()
}

macro_rules! snapshots {
    ($($name:ident: $source:expr;)*) => {$(
        #[test]
        fn $name() {
            insta::assert_snapshot!(show($source));
        }
    )*};
}

snapshots! {
    comparison_levels: "T | where a has b < c == d =~ e and * == a >= b + c has -d * e";
    let_scalar: "let x = 1;\nlet y = a + 1;\nT";
    let_table_and_call: "let x = T;\nlet y = f(1);\nlet z = (T | take 1);\nT";
    let_function: "let f = (a: int, t: (*), u: (c: string, d: dynamic) = 1) { let y = 2; T | take 5 };\nf(1, 2)";
    control_command: ".show tables details";
    precedence: "T | where a or b and not(c has \"x\") or d == 1 + 2 * 3 - 4";
    flat_chain: "T | where a or b or c or d";
    sign_and_literals: "T | where x == -1 and y == 5m and z == datetime(2024-01-01) and w == null and v == True";
    member_and_index: "T | where a.b[0].c == d[\"k\"] and e.[\"x.y\"] == f['q']['r']";
    calls: "T | where f(a, b = 1, *) and g() and count() > 0 and not(a == b)";
    sets_and_ranges: "T | where a in (1, 2) and b !in~ (\"x\") and c between (1 .. 3) and d matches regex \"x\" and e in (T2 | project x)";
    dynamic_and_toscalar: "T | where a == dynamic([1, -2, \"x\", {\"k\": [true, null]}]) and b == toscalar(U | count) and c == dynamic(null)";
    keywords_are_names: "T | where on == step and from != count and kind has_any (1)";
    unknown_operator: "T | frobnicate a";
    quoted_names: "let n = 1;\nT | where ['a b'] == n";
}

snapshots! {
    error_missing_operand: "T | where a ==";
    error_missing_semicolon: "let x = 1\nT";
    error_unclosed_paren: "T | where (a";
    error_not_not: "T | where not not a";
    error_not_without_parens: "T | where a == 1 and not b == 2 or c";
    error_keyword_called: "T | where and(a) | sort by asc (b)";
    not_is_a_function_or_a_name: "T | where not(a) == b and not == 1 | sort by not";
    error_double_sign: "T | where --a";
    error_comparison_chain: "T | where a == b == c";
    error_trailing_input: "T | take 5 )";
    error_empty_call_argument: "T | where f(a,)";
    error_unclosed_function: "let f = () { T ;\nf()";
}

snapshots! {
    op_project_family: "T | project a, b = 1, (c, d) = f() | project-away Foo*, *Bar, ['x y'], * | project-keep a* | project-reorder a desc, *, b granny-asc | project-rename n = o | extend e = 1, f(x)";
    op_summarize: "T | summarize hint.strategy = shuffle count(), c = dcount(a) by bin(t, 1h), k = b | summarize by x | summarize count()";
    op_join_lookup: "T | join kind = inner (U | project a) on $left.a == $right.a, b | join U on a | lookup kind=leftouter V on k";
    op_union_parse: "T | union withsource = S A, (B | take 1), f(\"a\") | parse Msg with \"id=\" id:long * \"x\" rest | parse-where Msg with * \"a\" b | parse-kv Msg as (k: string)";
    op_take_top_sort: "T | take 5 | limit 3 | top 5 by a desc nulls last | count | sort by a asc nulls first, b | order a";
    op_mv: "T | mv-expand kind = array a, b = c to typeof(int) limit 10 | mvexpand x | mv-apply e = a on (where e > 1 | take 2)";
    op_make_series: "T | make-series c = count() default = 0 on t from ago(1d) to now() step 1h by k | make-series s = sum(v) on t in range(a, b, 1h)";
    op_evaluate_distinct_render: "T | evaluate hint.distribution = single bag_unpack(x) | distinct a, b = c | distinct * | render timechart";
    op_range_and_sources: "let r = range(1, 5, 1);\nrange x from 1 to 3 step 1 | extend y = x";
    op_print_and_datatable: "let d = datatable (a: string, b: int) [\"x\", 1, ];\nprint a = 1, 2 | union d";
    op_externaldata: "externaldata (c: string, d: dynamic,) [@\"https://e/x.csv\", \"b\"] with (format = \"csv\") | take 1";
    op_search_source: "search kind = case_sensitive \"x\" | search \"y\" | take 1";
    op_search_in: "search in (A, B) c == 1";
    op_find_in: "find in (T) where a == 1 | take 1";
    op_top_nested_sample: "T | top-nested 3 of x with others = \"o\" by count() desc, top-nested of y by sum(z) asc nulls last | sample-distinct 10 of a";
    op_fork_facet_partition: "T | fork a = (where x > 1 | take 5) (count) | facet by a, b with (where x > 1 | take 5) | facet by c with take 5 | partition hint.strategy = native by k (top 1 by t) | partition by k in dynamic([1]) { U | take 1 }";
    op_scan: "T | scan order by t partition by k declare (n: long = 0) with (step s output = last: x == 1 => n = s.n + 1; step t optional: y == 2;)";
    op_keyword_operators: "T | getschema | invoke f() | as R | serialize | sample 10 | consume";
    op_hyphen_names_in_expressions: "T | extend d = a - parse - b";
    op_parenthesised_pipelines: "let x = materialize(T | take 1);\nlet y = (U | take 2);\n(x | take 1) | union y, (print 1)";
}

snapshots! {
    error_pipe_without_operator: "T | | take 1";
    error_trailing_pipe: "T |";
    error_join_without_on: "T | join U a";
    error_unclosed_subquery: "T | mv-apply e = a on (take 1";
    error_unclosed_fork: "T | fork (take 1";
    error_missing_top_count: "T | top by a";
    error_parse_without_pattern: "T | parse Msg with";
    error_scan_without_step: "T | scan with ()";
    error_make_series_without_step: "T | make-series c = count() on t";
}

#[test]
fn a_column_pattern_is_the_touching_tokens_only() {
    // `a *` is a name and a star (an error after project-away: a second item needs a comma).
    assert!(errors("T | project-away Foo*, *Bar, *").is_empty());
    assert!(!errors("T | project-away a *").is_empty());
    let tree = SyntaxNode::new_root(parse("T | project-away User*Id1").green);
    let patterns = tree
        .descendants()
        .filter(|n| n.kind() == K::COLUMN_PATTERN)
        .count();
    assert_eq!(patterns, 1);
}

#[test]
fn deep_pipelines_stop_at_the_limit_with_one_error() {
    let nested = format!("{}T | take 1{}", "(".repeat(5_000), ")".repeat(5_000));
    let deep = parse(&nested);
    assert_eq!(deep.errors.len(), 1, "{:?}", deep.errors);
    let forks = format!("T | {}take 1{}", "fork (".repeat(5_000), ")".repeat(5_000));
    assert_eq!(parse(&forks).errors.len(), 1);
}

#[test]
fn a_long_pipeline_is_not_deep() {
    let source = format!("T{}", " | take 1".repeat(20_000));
    let parsed = parse(&source);
    assert!(parsed.errors.is_empty());
    assert!(parsed.depth < 20, "{} levels", parsed.depth);
}

/// Found by the differential: a lone name, call or group in a list is a
/// table, as tree-sitter read it; a member, index or literal is a value.
#[test]
fn a_lone_name_in_a_list_is_a_table() {
    let tabular = |source: &str| {
        let tree = SyntaxNode::new_root(parse(source).green);
        tree.descendants()
            .find(|n| n.kind() == K::EXPRESSION_LIST)
            .is_some_and(|list| list.children().any(|c| c.kind() == K::TABULAR_EXPRESSION))
    };
    for source in [
        "T | where a in (b)",
        "T | where a in (f(1))",
        "T | where a in ((b))",
    ] {
        assert!(tabular(source), "{source}");
    }
    for source in [
        "T | where a in (b.c)",
        "T | where a in (b[0])",
        "T | where a in (1)",
    ] {
        assert!(!tabular(source), "{source}");
    }
}

/// Found by the differential: a source keyword with nothing after it, and a
/// hint that is not an option, are errors (tree-sitter took the keyword and
/// the `hint.` token whatever followed).
#[test]
fn a_bare_source_keyword_is_an_error() {
    for source in [
        "range x",
        "datatable",
        "materialize",
        "T | summarize hint.shuffle",
    ] {
        assert!(!errors(source).is_empty(), "{source}");
    }
}

#[test]
fn an_empty_source_and_a_comment_are_valid() {
    assert!(errors("").is_empty());
    assert!(errors("// nothing\n").is_empty());
}

#[test]
fn a_long_chain_is_flat_and_parses() {
    let source = format!("T | where {}", vec!["a == 1"; 20_000].join(" or "));
    let parsed = parse(&source);
    assert!(parsed.errors.is_empty());
    assert!(parsed.depth < 20, "{} levels", parsed.depth);
}

#[test]
fn a_long_member_chain_does_not_overflow() {
    let source = format!("T | where {}", vec!["a"; 10_000].join("."));
    let _ = parse(&source);
}

/// Runs `run` on a 1 MB stack, as the browser's WASM module has: a recursion
/// the nesting guard misses aborts the test process.
fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(run)
        .expect("spawn")
        .join()
        .expect("the parser panicked")
}

/// Found by review (#1361): deciding whether `((...(T)...))` is a table read
/// the group once per level and recursed once per level, so 3,000 balanced
/// levels in a `let` or an `in` list burnt the fuel (a `Stalled` panic in a
/// debug build) instead of reaching the nesting limit. One scan now: one
/// `TooDeep`, on a 1 MB stack.
#[test]
fn a_deep_balanced_group_is_one_nesting_error() {
    for n in [3_000, 50_000] {
        for source in [
            format!("let x = {}T{};\nx", "(".repeat(n), ")".repeat(n)),
            format!("T | where a in {}b{}", "(".repeat(n), ")".repeat(n)),
        ] {
            let errors = on_small_stack(move || parse(&source).errors);
            assert_eq!(errors.len(), 1, "{n}: {:?}", &errors[..errors.len().min(3)]);
            assert!(matches!(errors[0].kind, ErrorKind::TooDeep { .. }), "{n}");
        }
    }
    // Read through, level by level, as before.
    let tabular = |source: &str| {
        let tree = SyntaxNode::new_root(parse(source).green);
        tree.descendants()
            .find(|n| n.kind() == K::EXPRESSION_LIST)
            .is_some_and(|list| list.children().any(|c| c.kind() == K::TABULAR_EXPRESSION))
    };
    for (source, is_tabular) in [
        ("T | where a in (((b)))", true),
        ("T | where a in (((b) | take 1))", true),
        ("T | where a in (((b), c))", false),
        ("T | where a in (((b) + 1))", false),
        ("T | where a in ((((f(1)))))", true),
        ("T | where a in (((1)))", false),
    ] {
        assert_eq!(tabular(source), is_tabular, "{source}");
    }
}

/// Found by review (#1314): a long run of unexpected tokens is one error, not
/// one per token (`-` x200,000 then `a` gave 100,000).
#[test]
fn a_run_of_unexpected_tokens_is_one_error() {
    for source in [
        format!("{}a", "-".repeat(200_000)),
        format!("T | where {}a", "-".repeat(200_000)),
        format!("T | where a == {}", "+".repeat(200_000)),
        format!("T | project {}", ",".repeat(200_000)),
        format!("T {}", ")".repeat(200_000)),
    ] {
        let errors = on_small_stack(move || parse(&source).errors.len());
        assert!(errors <= 3, "{errors} errors");
    }
}

/// Found by the differential at four times its scale: `search in` and an
/// mv-expand option name without `=` are errors, as tree-sitter read them.
#[test]
fn keywords_that_start_a_clause_need_the_clause() {
    for source in [
        "search in ",
        "search in x",
        "T | mv-expand bagexpansion ",
        "T | mv-expand kind =",
    ] {
        assert!(!errors(source).is_empty(), "{source}");
    }
    for source in [
        "search in (T) x",
        "T | mv-expand kind = array x",
        "T | mv-expand x",
    ] {
        assert!(errors(source).is_empty(), "{source}");
    }
}

/// Found by the differential at four times its scale: a keyword used as a
/// column and indexed (`step ['x']`) is an index, as tree-sitter read it; the
/// lexer reads `['x']` as a quoted name, so the parser has it lexed again.
#[test]
fn a_quoted_name_after_an_expression_is_an_index() {
    for source in [
        "T | where step ['ResultType'] == \"0\"",
        "T | where on ['a'] == 1 and step [\"b\"] == 2",
    ] {
        assert!(errors(source).is_empty(), "{source}: {:?}", errors(source));
        let tree = SyntaxNode::new_root(parse(source).green);
        assert!(
            tree.descendants().any(|n| n.kind() == K::INDEX_EXPR),
            "{source}"
        );
    }
    // A quoted name where a name is wanted stays one.
    let tree = SyntaxNode::new_root(parse("T | project ['a b'], c").green);
    assert!(tree.descendants().all(|n| n.kind() != K::INDEX_EXPR));
}

/// Found by the differential: `with` starts an operator only in `facet`;
/// elsewhere it is a name, and `project-reorder` after it a subtraction,
/// which Kusto rejects: `project` and `asc` are no names (#1650).
#[test]
fn a_hyphen_keyword_after_with_is_an_operator_only_in_facet() {
    assert!(!errors("SigninLogs | with project-reorder * asc").is_empty());
    assert!(errors("T | facet by a with project-away b").is_empty());
}

/// Kusto reads an operator's name with a hyphen as one word, and as no name
/// (#5314): opentide read a subtraction there.
#[test]
fn a_hyphen_keyword_is_no_name_and_no_subtraction() {
    for word in [
        "top-nested",
        "top-hitters",
        "mv-expand",
        "mv-apply",
        "make-series",
        "make-graph",
        "parse-kv",
        "parse-where",
        "project-away",
        "graph-match",
        "graph-mark-components",
        "graph-shortest-paths",
        "granny-asc",
    ] {
        for source in [
            format!("T | where {word} == 1"),
            format!("T | where a-{word} == 1"),
            format!("T | where a.{word} == 1"),
            format!("T | where {word}-a == 1"),
            format!("T | where {word}(1)"),
            format!("T | extend a = f(b, {word})"),
            format!("T | extend a = ({word})"),
            format!("T | summarize count({word} ) by a"),
            format!("T | summarize by {word}"),
            format!("T | sort by {word}"),
            format!("T | mv-expand a, {word}"),
            format!("print {word}"),
        ] {
            assert!(!errors(&source).is_empty(), "{source} parses");
        }
        assert_eq!(
            errors(&format!("T | where {word} == 1")),
            [format!(
                "`{word}` is a keyword; to use it as a name, bracket it as ['{word}']"
            )]
        );
        let bracketed = format!("T | where ['{word}'] == 1");
        assert!(errors(&bracketed).is_empty(), "{bracketed}");
    }
    // The word goes on, or has blanks in it: a subtraction.
    for source in [
        "T | where top-nestedb == 1",
        "T | where mv-expand1 == 1",
        "T | project mv-expand_",
        "T | where top - nested == 1",
        "T | where amv-expand == 1",
    ] {
        assert!(errors(source).is_empty(), "{source}: {:?}", errors(source));
        let tree = SyntaxNode::new_root(parse(source).green);
        assert!(
            tree.descendants().any(|n| n.kind() == K::ADDITIVE_EXPR),
            "{source}"
        );
    }
    // Where a sub-pipeline starts, it is still an operator.
    for source in [
        "T | fork (project-away y) (take 1)",
        "T | mv-apply x on (project-away y)",
        "T | partition by x (project-away y)",
    ] {
        assert!(errors(source).is_empty(), "{source}: {:?}", errors(source));
        let tree = SyntaxNode::new_root(parse(source).green);
        assert!(
            tree.descendants()
                .any(|n| n.kind() == K::PROJECT_AWAY_OPERATOR),
            "{source}"
        );
    }
}

/// Found by the switch's full differential (seed 3): in an expression or as
/// the name an assignment makes, and as a `let` value, `dynamic` and
/// `toscalar` are no column or table, as the old grammar read them
/// (`split(a, "b", dynamic -1)` is broken); they still open their literal
/// and call. Kusto takes `toscalar` as an assignment's name, and `dynamic` as
/// no table (#4812).
#[test]
fn dynamic_and_toscalar_are_not_columns() {
    for source in [
        "T | where dynamic == 1",
        "T | where toscalar == 1",
        "T | project dynamic",
        "T | extend dynamic = 1",
        "T | extend x = split(a, \"b\", dynamic -1)[-1]",
        "let t = (\ndynamic\n| where a == 1);\nt",
        "let t = dynamic;\nt",
        "let t = toscalar;\nt",
        "dynamic",
        "(dynamic | take 1)",
        "T | join (dynamic | take 1) on a",
    ] {
        assert!(!errors(source).is_empty(), "{source}");
    }
    for source in [
        "T | extend toscalar = 1",
        "let t = dynamic([1]);\nprint t",
        "T | extend x = dynamic([1]), y = toscalar(T | count)",
        "datatable(a: dynamic) [dynamic(1)]",
    ] {
        assert!(errors(source).is_empty(), "{source}: {:?}", errors(source));
    }
}

/// Class (b), an old-engine false error kept fixed (#1230): Kusto's
/// multi-line string literals, ```` ```…``` ```` and `~~~…~~~`, are string
/// literals wherever a string is
/// (<https://learn.microsoft.com/kusto/query/scalar-data-types/string#multi-line-string-literals>);
/// tree-sitter rejected them everywhere (the full differential's seed-3
/// verdict difference).
#[test]
fn fenced_multi_line_strings_are_string_literals() {
    for source in [
        "print s = ```a\nmulti-line\nstring```",
        "T | where a == ~~~x~~~",
        "T | extend b = strlen(```y```) | where c has ```z```",
    ] {
        assert!(errors(source).is_empty(), "{source}: {:?}", errors(source));
        let tree = SyntaxNode::new_root(parse(source).green);
        assert!(
            tree.descendants_with_tokens()
                .any(|t| t.kind() == K::STRING && t.to_string().starts_with(['`', '~'])),
            "{source}"
        );
    }
}

/// Found by review (#1411's coverage follow-up): `parse-kv` took an
/// expression only, so its documented form
/// (<https://learn.microsoft.com/kusto/query/parse-kv-operator>), with the
/// keys `as (...)` and the delimiters `with (...)`, was a syntax error.
#[test]
fn parse_kv_takes_its_keys_and_options() {
    for source in [
        "Syslog | parse-kv SyslogMessage as (Level: string, Host: string) with (pair_delimiter = \" \", kv_delimiter = \"=\")",
        "T | parse-kv Text as (a: long) with (quote = '\"', greedy = true)",
        "T | parse-kv Text as (a: long, b: string,)",
        "T | parse-kv Text as (a: long) with ()",
    ] {
        assert!(errors(source).is_empty(), "{source}: {:?}", errors(source));
        let tree = SyntaxNode::new_root(parse(source).green);
        let op = tree
            .descendants()
            .find(|n| n.kind() == K::PARSE_KV_OPERATOR)
            .expect("a parse-kv operator");
        assert_eq!(
            op.to_string().trim_end(),
            source
                .get(source.find("parse-kv").unwrap_or(0)..)
                .unwrap()
                .trim_end()
        );
    }
    assert!(!errors("T | parse-kv Text as (a long)").is_empty());
    for source in [
        "T | parse-kv Text",
        "T | parse-kv as (a: long)",
        "T | parse-kv Text as (a: long) with (pair_delimiter)",
        "T | parse-kv Text as (a: long) with (quotes = 'x')",
        "T | parse-kv Text as (a: long) with (Regex = 'x')",
    ] {
        assert!(!errors(source).is_empty(), "{source} parses");
    }
}

// The operator forms Kusto's parser (12.4.1) accepts that were syntax errors.
snapshots! {
    serialize_assignment: "T | serialize rn = row_number(), x";
    render_with_properties: "T | render timechart with (title=\"x\", ycolumns=a, b, ymin=-1)";
    as_hint_materialized: "T | as hint.materialized=true T2 | take 1";
    top_hitters_of_by: "T | top-hitters 5 of x by y";
    reduce_kind_by_with: "T | reduce kind=source by x with threshold=0.1, characters=\"ab\"";
    declare_query_parameters: "declare query_parameters(p:string = \"x\", n:int);\nlet y = 1;\nT | where c == p";
}

#[test]
fn operator_forms_parse_and_their_broken_twins_do_not() {
    for source in [
        "T | serialize",
        "T | as T2",
        "T | render barchart",
        "T | render barchart with ()",
        "T | reduce by x",
        "T | top-hitters 5 of x",
        "T | reduce by x with",
        "T | reduce by x with kind=source, characters=\"a\", threshold=0.2",
        "T | render barchart with (ycolumns=a, b, title=\"x\", series=c, d)",
    ] {
        assert_eq!(errors(source), Vec::<String>::new(), "{source}");
    }
    for source in [
        "T | top-hitters 5",
        "T | top-hitters 5 of x by",
        "T | reduce x",
        "T | reduce by x with threshold=0.1,",
        "T | render barchart with (title=\"x\",)",
        "T | render barchart with title=\"x\"",
        "T | as hint.materialized=true",
        "declare query_parameters(p:string)\nT",
        "declare query_parameters(p);\nT",
        "declare query_parameters();\nT",
        "T | reduce foo=1 by x",
        "T | reduce Kind=source by x",
        "T | reduce by x with foo=1",
        "T | reduce by x with Threshold=0.1",
        "T | render barchart with (a)",
        "T | render barchart with (title=\"x\", a)",
        "T | as hint.progressive_fetch=true T2",
    ] {
        assert!(!errors(source).is_empty(), "{source} parses");
    }
}

// Forms Kusto's parser (12.4.1) accepts that were syntax errors after #1646.
snapshots! {
    render_legacy_properties: "T | render barchart kind=stacked title=\"x\" accumulate=true with (ymin=0)";
    option_signed_number: "T | reduce by x with threshold=-0.1, characters=\"a\"";
    statement_without_semicolon: "declare query_parameters(p:string = \"x\");\nlet y = 1";
}

/// `3Dchart`, Kusto's chart type that starts with a digit, is a chart name
/// (#3440). Kusto (12.4.1) rejects `3dchart` and `3 Dchart`.
#[test]
fn render_3dchart_is_a_chart_name() {
    for source in [
        "T | render 3Dchart",
        "T | render 3Dchart with (title=\"x\")",
        "T | render 3Dchart kind=stacked | take 1",
    ] {
        assert_eq!(errors(source), Vec::<String>::new(), "{source}");
        let tree = SyntaxNode::new_root(parse(source).green);
        let render = tree
            .descendants()
            .find(|n| n.kind() == K::RENDER_OPERATOR)
            .unwrap_or_else(|| panic!("{source}"));
        let name: String = render
            .children_with_tokens()
            .filter_map(rowan::NodeOrToken::into_token)
            .filter(|t| t.kind() == K::IDENT)
            .map(|t| t.text().to_owned())
            .collect();
        assert_eq!(name, "3Dchart", "{source}");
    }
    for source in [
        "T | render 3dchart",
        "T | render 3 Dchart",
        "T | render 4Dchart",
        "T | render 3Chart",
    ] {
        assert!(!errors(source).is_empty(), "{source} parses");
    }
}

#[test]
fn legacy_render_signed_options_and_a_last_statement_without_semicolon() {
    for source in [
        "T | render timechart kind=stacked",
        "T | render barchart title=strcat(\"a\") | take 1",
        "T | reduce by x with threshold=+0.1",
        "T | join kind=-1 (U) on x",
        "declare query_parameters(p:string = \"x\")",
        "let x = 1",
        "let x = 1;\nlet y = 2",
        "T | render timechart kind=-1 accumulate=true title=a.b[0]",
        "T | render timechart title=strcat(\"a\", \"b\") kind=1h",
        "T | reduce by x with threshold=-1h",
        "T | join kind=1h (U) on x",
    ] {
        assert_eq!(errors(source), Vec::<String>::new(), "{source}");
    }
    for source in [
        "T | render barchart ytitle=\"y\"",
        "T | render barchart Kind=stacked",
        "T | render barchart kind=stacked, title=\"x\"",
        "T | render barchart with (title=\"x\") kind=stacked",
        "T | reduce by x with threshold=- 0.1",
        "T | reduce by x with threshold=-x",
        "declare query_parameters(p:string = \"x\")\nT",
        "let x = 1\nT",
        "let f = () { let y = 1 y };\nT",
        "T | render timechart title=\"a\" + \"b\"",
        "T | render timechart kind=1+2",
        "T | render timechart kind=strcat(\"a\")",
        "T | render timechart accumulate=f(1)",
        "T | render timechart title=-1",
        "T | render timechart title=a==b",
        "T | render timechart title=a has \"b\"",
    ] {
        assert!(!errors(source).is_empty(), "{source} parses");
    }
}

// The search and find forms Kusto's parser (12.4.1) accepts that were errors.
snapshots! {
    search_star_colon: "search * : \"error\" and Column : \"x\"";
    search_operator_kind_in: "T | search kind=case_sensitive in (U, V*) * has \"x\"";
    find_project_columns: "find in (T1) where x == 1 project Column1, ['a b']:long";
    find_project_smart: "find in (T1) where x == 1 project-smart | take 1";
}

#[test]
fn search_and_find_forms_parse_and_their_broken_twins_do_not() {
    for source in [
        "search Column : \"error\"",
        "T | search * has \"x\"",
        "T | search Col : \"a\" and * : \"b\"",
        "search a : \"x\" == true",
        "search a == \"x\" : true",
        "T | where a : \"x\"",
        "find \"x\" project Col1",
        "find in (T1) where x == 1 project Col1:dynamic",
        "T | search in (T2) \"x\"",
        "T | where a : \"x\" != \"y\"",
        "T | where a <= \"y\" : \"x\"",
        "T | where * == \"x\" : true",
        "T | where a : \"x\" !in (\"y\")",
        "T | where a : \"x\" has_all (\"y\")",
        "T | where a : \"x\" !between (1 .. 2)",
        "T | search withsource=src with_source=s bagexpansion=bag isfuzzy=true \"x\"",
        "T | search kind=default \"x\"",
        "find in (T) where a == 1",
    ] {
        assert_eq!(errors(source), Vec::<String>::new(), "{source}");
    }
    for source in [
        "search a : b : c",
        "search a :",
        "search : \"x\"",
        "search * :",
        "search * != \"x\"",
        "find in (T1) where x == 1 project",
        "find in (T1) where x == 1 project Col1,",
        "find in (T1) where x == 1 project pack_all()",
        "find in (T1) where x == 1 project-away Col1",
        "find in (T1) where x == 1 project - smart",
        "find in (T1) where x == 1 project-smart, Col1",
        "find in (T1) where x == 1 project Col1:(a:int)",
        "search \"x\" project Col1",
        "T | search foo=1 \"x\"",
        "T | search kind=case_sensitive",
        "T | where a : \"x\" has \"y\"",
        "T | where a has \"y\" : \"x\"",
        "T | where a : \"x\" =~ \"y\"",
        "T | where a : \"x\" matches regex \"y\"",
        "T | where * has \"x\" : true",
        "T | where a in (\"y\") : \"x\"",
        "T | search kind=simple \"x\"",
        "T | search hint.x=1 \"x\"",
        "T | search where a == 1",
        "search in (T) where a == 1",
    ] {
        assert!(!errors(source).is_empty(), "{source} parses");
    }
}

#[test]
fn an_unclosed_value_list_before_a_pipe_is_a_missing_paren() {
    // B21 (smoke test): the outer pipeline's next `|` sat inside the open
    // group, so the list read as a sub-query and `4688` as its table
    // ("expected a name"). The `)` is missing right after the list.
    for (source, after) in [
        (
            "SecurityEvent\n| where EventID in (4688, 4689\n| project Account",
            "4689",
        ),
        ("SecurityEvent\n| where EventID in (4688, 4689", "4689"),
        ("T | where a in (\"x\", \"y\" | take 1", "\"y\""),
        ("T | where x has_any (\"x\", \"y\"\n| take 1", "\"y\""),
        ("T | where x in (a, b\n| take 1", "b"),
    ] {
        let parsed = parse(source);
        let first = parsed.errors.first().expect("an error");
        assert_eq!(first.message, "expected `)`", "{source}");
        let at = source.find(after).expect("in the source") + after.len();
        assert_eq!(usize::from(first.gap.start()), at, "{source}");
    }
    // A sub-query that never closes is still read as one, whatever names
    // its source: only the `)` is missing.
    // The `)` is missing at the end of the input; read as a list instead,
    // the error would stand inside it (round 1 of the review).
    for source in [
        "T | where a in (S | project a",
        "T | where a in (database(\"d\").S | project a",
        "T | where a in (['My Table'] | project a",
        "T | where a in ((S | project a)\n| project b",
        "T | where a in (union A, B | project a",
    ] {
        let parsed = parse(source);
        let found: Vec<&str> = parsed.errors.iter().map(|e| e.message.as_str()).collect();
        assert_eq!(found, ["expected `)`"], "{source}: {found:?}");
        assert_eq!(
            usize::from(parsed.errors[0].gap.start()),
            source.len(),
            "{source}"
        );
    }
}

// #1638: `materialize(...)` is a tabular keyword; in a scalar position Kusto
// rejects it and hints at the bracketed name. As a table it is the whole value of
// a `let` and nothing else (#5370).
#[test]
fn materialize_is_the_whole_value_of_a_let_and_nothing_else() {
    for source in [
        "T | extend x = materialize(y)",
        "T | where materialize(a) == 1",
        "T | project f(materialize(a))",
        "print materialize(1)",
    ] {
        let found = errors(source);
        assert_eq!(found.len(), 1, "{source}: {found:?}");
        assert!(found[0].contains("['materialize']"), "{source}: {found:?}");
    }
    for source in [
        "let x = materialize(T | take 10); x",
        "let f = () { let m = materialize(T); m }; f()",
        "T | extend ['materialize'] = 1",
        "T | extend x = ['materialize']",
    ] {
        assert_eq!(errors(source), Vec::<String>::new(), "{source}");
    }
    for source in [
        "materialize(T | take 10)",
        "materialize(T | take 10) | take 1",
        "(materialize(T))",
        "T | join (materialize(U | take 1)) on a",
        "union (materialize(T)), U",
        "T | where a in (materialize(U | take 1))",
        "print toscalar(materialize(T))",
        "let x = (materialize(T)); x",
        "let x = materialize(T) | take 1; x",
        "let x = materialize(materialize(T)); x",
        "let f = () { materialize(T) }; f()",
    ] {
        let found = errors(source);
        assert_eq!(found.len(), 1, "{source}: {found:?}");
        assert!(found[0].contains("name it first"), "{source}: {found:?}");
    }
}

// #739: a lone `*` is the whole predicate of a `search`, and `* has` works in
// the `where` after it. Bare `*` stays an error anywhere else.
#[test]
fn search_star_alone_parses_and_a_bare_star_elsewhere_does_not() {
    for source in [
        "search * | where * has 'term'",
        "search *",
        "T | search *",
        "search kind=case_sensitive * | take 1",
        "search in (T) *",
        "let q = (search *); q",
    ] {
        assert_eq!(errors(source), Vec::<String>::new(), "{source}");
    }
    for source in [
        "T | where *",
        "T | extend a = *",
        "find *",
        "search * extra",
    ] {
        assert!(!errors(source).is_empty(), "{source} parses");
    }
}

// #5431, #5432: what ends a function's body.
snapshots! {
    error_function_as_body_value: "let f = () { () { 1 } };\nf()";
    error_function_then_value: "let f = () { view() { T }; U };\nf()";
    view_call_ends_a_body: "let f = () { view() };\nf()";
    search_star_ends_a_body: "let f = () { T | search * };\nf()";
}

/// The message and the offset of each error.
fn errors_at(source: &str) -> Vec<(String, usize)> {
    parse(source)
        .errors
        .into_iter()
        .map(|e| (e.message, usize::from(e.gap.start())))
        .collect()
}

const FUNCTION_AS_VALUE: &str = "a function's body must end in a table or a value, not a function: \
                                 name the function first, as in `let g = () { T };`, then call it, \
                                 as in `g()`";

/// #5431: a body's value is a table or a scalar. A function there is one error,
/// where it starts, and it is read, so that nothing after it is noise.
#[test]
fn a_function_is_no_value_of_a_body() {
    for (source, function) in [
        ("let f = () { () { 1 } }; f()", "() { 1"),
        ("let f = () { view() { T } }; f()", "view()"),
        ("let f = () { view () { T } }; f()", "view ()"),
        ("let f = () { (a: int) { a } }; f()", "(a: int)"),
        ("let f = () { view (s: string) { T } }; f()", "view (s"),
        // A head that is no function's either: the `{` says what was meant.
        ("let f = () { (a) { 1 } }; f()", "(a)"),
        // After a `let`, before a `;`, and before more of the body.
        ("let f = () { let a = 1; () { a } }; f()", "() { a"),
        ("let f = () { () { 1 }; }; f()", "() { 1"),
        ("let f = () { () { 1 }; T }; f()", "() { 1"),
        ("let f = () { () { 1 }; let a = 1; a }; f()", "() { 1"),
        ("let f = () { () { 1 }; T; }; f() | take 1", "() { 1"),
        ("let f = () { () { 1 } | take 1 }; f()", "() { 1"),
        (
            "let f = () { view() { T } | where a | take 1; }; f()",
            "view()",
        ),
        // In a function that a `let` in a body binds.
        ("let f = () { let g = () { () { 1 } }; g }; f()", "() { 1"),
    ] {
        // The gap before the function: it starts where the last token ends.
        let (before, _) = source.split_once(function).expect("in the source");
        let at = before.trim_end().len();
        assert_eq!(
            errors_at(source),
            [(FUNCTION_AS_VALUE.to_owned(), at)],
            "{source}"
        );
    }
    // A head that is wrong too is reported after it: the parameter has no type.
    let found = errors("let f = () { view(a) { T } }; f()");
    assert_eq!(found, [FUNCTION_AS_VALUE, "expected `:`"]);
    // A function in it is still a function in the tree.
    let tree = SyntaxNode::new_root(parse("let f = () { () { 1 } }; f()").green);
    let functions = tree
        .descendants()
        .filter(|n| n.kind() == K::FUNCTION_DEFINITION)
        .count();
    assert_eq!(functions, 2);
}

/// #5431: what stands close to a function as a body's value, and is none.
#[test]
fn a_body_ends_in_a_table_or_a_scalar() {
    for source in [
        "let f = () { view }; f()",
        "let f = () { view() }; f()",
        "let f = () { view () }; f()",
        "let f = () { view(); }; f()",
        "let f = () { view() | take 1 }; f()",
        "let f = () { view() + 1 }; f()",
        "let f = () { view().x }; f()",
        "let f = () { view(a) }; f()",
        "let f = () { (view()) }; f()",
        "let f = () { (T) }; f()",
        "let f = () { (a) + 1 }; f()",
        "let f = () { let g = () { 1 }; g() }; f()",
        "let f = () { let g = () { 1 }; g }; f()",
        "let f = () { let g = view() { T }; g }; f()",
        "let f = () { let g = () { let h = (a: int) { a }; h(1) }; g() }; f()",
    ] {
        assert_eq!(errors(source), Vec::<String>::new(), "{source}");
    }
    // A `let` still binds a function to `view()`, and a `{` after a call is
    // still not one.
    verdicts(
        &[],
        &[
            "let f = view(); f()",
            "let f = () { let g = view(); g }; f()",
            "let f = () { g() { T } }; f()",
            "let f = () { view { T } }; f()",
            "let f = () { T { 1 } }; f()",
        ],
    );
}

/// #5432: `search *` may end a body, as it may end a query.
#[test]
fn search_star_may_stand_before_a_brace() {
    for source in [
        "let f = () { search * }; f()",
        "let f = () { T | search * }; f()",
        "let f = () { search in (T) * }; f()",
        "let f = () { search kind = default * }; f()",
        "let f = () { let a = 1; search * }; f()",
        "T | partition by a { search * }",
        "T | partition by a { T | search * }",
    ] {
        assert_eq!(errors(source), Vec::<String>::new(), "{source}");
    }
    let tree = SyntaxNode::new_root(parse("let f = () { search * }; f()").green);
    let stars: Vec<String> = tree
        .descendants()
        .filter(|n| n.kind() == K::STAR_EXPR)
        .map(|n| n.text().to_string().trim().to_owned())
        .collect();
    assert_eq!(stars, ["*"]);
    // The star is still the whole predicate, or the left of an `and`.
    for source in [
        "let f = () { search * x }; f()",
        "let f = () { search * ] }; f()",
        "let f = () { T | where * }; f()",
    ] {
        assert!(!errors(source).is_empty(), "{source} parses");
    }
}

// The graph operators (#1637): their trees.
snapshots! {
    graph_make_graph: "T | make-graph a --> b with N on id, (M | take 1) on id2 partitioned-by p (take 1)";
    graph_match: "T | graph-match cycles=none (a)-[e*1..3]->(b)<-[f]-(c), ()-->(d) where a.x == 1 project y = a.x, b";
    graph_shortest_paths: "T | graph-shortest-paths output=any (a)-[e*1..5]->(b) project a";
    graph_to_table: "T | graph-to-table nodes as N with_node_id=id, edges with_source_id=s";
    graph_mark_components: "T | graph-mark-components kind=weak with_component_id=c";
}

/// The graph operator forms Kusto's parser takes.
const GRAPH_ACCEPTED: &[&str] = &[
    "T | make-graph a --> b",
    "T | make-graph a -- b",
    "T | make-graph a-->b",
    "T | make-graph ['a b'] --> ['c d']",
    "T | make-graph a --> b with N on id, M on id2, K on id3",
    "T | make-graph a --> b with (N | where x) on id",
    "T | make-graph a --> b with_node_id = id",
    "T | make-graph a --> b with_node_id=id partitioned-by p (take 1 | where x)",
    "T | make-graph a --> b with N on id partitioned-by ['p q'] (take 1)",
    "T | make-graph a --> b | make-graph c --> d",
    "T | graph-match (a)-[e]->(b) project a, b",
    "T | graph-match (a)<-[e]-(b) project a",
    "T | graph-match (a)-[e]-(b) project a",
    "T | graph-match (a)<-[e]->(b) project a",
    "T | graph-match (a)-->(b)--(c)<--(d) project a",
    "T | graph-match (a) -[e]-> (b) project a",
    "T | graph-match (a)-[]->(b) project a",
    "T | graph-match ()-[e]->() project e",
    "T | graph-match ( a )-[ e ]->(b) project a",
    "T | graph-match (['x y'])-[['e f']]->(b) project a",
    "T | graph-match (a)-[e*1..3]->(b) project a",
    "T | graph-match (a)-[*1..3]->(b) project a",
    "T | graph-match (a)-[e * 1 .. 3]->(b) project a",
    "T | graph-match (a)-[e*-1..3]->(b) project a",
    "T | graph-match (a)-[e*x..(3)]->(b) project a",
    "T | graph-match (a)-[e*1.5..3]->(b) project a",
    "T | graph-match (a)-[e]->(b)-[f*2..4]-(c) project a",
    "T | graph-match (a)-[e]->(b), (b)-[f]->(c) project a",
    "T | graph-match (a)-[e]->(b), (c) project a",
    "T | graph-match (a)(b) project a",
    "T | graph-match (a)",
    "T | graph-match (a)-[e]->(b)",
    "T | graph-match (a)-[e]->(b) where a.x has \"y\" and e.w in (1, 2)",
    "T | graph-match cycles=all (a)-[e]->(b) project x = a.id, b.id",
    "T | graph-match cycles = none (a)-[e]->(b) project a",
    "T | graph-match (a)-[e]->(b) project a | project-away b",
    "T | graph-shortest-paths (a)-[e*1..5]->(b) project a",
    "T | graph-shortest-paths output=all cycles=none (a)-[e*1..5]->(b) where a.id == 1 project a",
    "T | graph-to-table nodes",
    "T | graph-to-table edges",
    "T | graph-to-table nodes as N, edges as E",
    "T | graph-to-table edges as E, nodes",
    "T | graph-to-table nodes as ['a b']",
    "T | graph-to-table nodes with_node_id=id",
    "T | graph-to-table edges with_target_id=t with_source_id=s",
    "T | graph-to-table nodes as N with_node_id=id, edges as E with_source_id=s with_target_id=t",
    "T | graph-mark-components",
    "T | graph-mark-components kind=weak",
    "T | graph-mark-components kind=strong with_component_id=cid",
    "T | graph-mark-components with_component_id=cid kind=weak",
    "T | make-graph a --> b with_node_id=id | graph-match (x)-[e*1..3]->(y) where x.id == 1 project y.id | take 10",
    "let g = T | make-graph a --> b; g | graph-match (x)-[e]->(y) project x",
];

/// The graph operator forms Kusto's parser rejects.
const GRAPH_REJECTED: &[&str] = &[
    "T | make-graph",
    "T | make-graph a",
    "T | make-graph a -->",
    "T | make-graph a <-- b",
    "T | make-graph a.b --> c.d",
    "T | make-graph a + 1 --> b",
    "T | make-graph a - -> b",
    "T | make-graph a -- > b",
    "T | make-graph a --> b by p",
    "T | make-graph a --> b with N",
    "T | make-graph a --> b with N on",
    "T | make-graph a --> b with N on id,",
    "T | make-graph a --> b with N on id with_node_id=id",
    "T | make-graph a --> b with_node_id=id with N on id",
    "T | make-graph a --> b with N on id partitioned-by p",
    "T | make-graph a --> b partitioned-by (p)",
    "T | make-graph a --> b partitioned - by p (take 1)",
    "T | graph-match",
    "T | graph-match cycles=none",
    "T | graph-match (a)-[e*]->(b) project a",
    "T | graph-match (a)-[e*2..]->(b) project a",
    "T | graph-match (a)-[e*..3]->(b) project a",
    "T | graph-match (a)-[e*3]->(b) project a",
    "T | graph-match (a)-[e*1+1..3]->(b) project a",
    "T | graph-match (a)-[e*1..3..4]->(b) project a",
    "T | graph-match (a)-[e*..]->(b) project a",
    "T | graph-match (a)-[e] ->(b) project a",
    "T | graph-match (a)- [e]->(b) project a",
    "T | graph-match (a)-[e]- >(b) project a",
    "T | graph-match (a) - [e] -> (b) project a",
    "T | graph-match (a)<-->(b) project a",
    "T | graph-match (a)<-(b) project a",
    "T | graph-match (a)->(b) project a",
    "T | graph-match (a)-(b) project a",
    "T | graph-match (a)-[e]-[f]->(b) project a",
    "T | graph-match (a:T)-[e]->(b) project a",
    "T | graph-match (a)-[e:T]->(b) project a",
    "T | graph-match (a, b)-[e]->(c) project a",
    "T | graph-match (a)-[e, f]->(b) project a",
    "T | graph-match ((a))-[e]->(b) project a",
    "T | graph-match (a)-[e]->(b), project a",
    "T | graph-match foo=1 (a)-[e]->(b) project a",
    "T | graph-match output=any (a)-[e]->(b) project a",
    "T | graph-match (a)-[e]->(b) project",
    "T | graph-match (a)-[e]->(b) project a,",
    "T | graph-match (a)-[e]->(b) where",
    "T | graph-match (a)-[e]->(b) project a where a.x == 1",
    "T | graph-match (a)-[e]->(b) where a.x == 1 where b.y == 2 project a",
    "T | graph-shortest-paths",
    "T | graph-shortest-paths output=any",
    "T | graph-to-table",
    "T | graph-to-table foo",
    "T | graph-to-table nodes as",
    "T | graph-to-table nodes with_node_id",
    "T | graph-to-table nodes with_node_id=",
    "T | graph-to-table nodes as N,",
    "T | graph-to-table edges with_node_id=id",
    "T | graph-to-table nodes with_source_id=s",
    "T | graph-to-table nodes foo=1",
    "T | graph-to-table nodes as N edges as E",
    "T | graph-to-table nodes with_node_id=id as N",
    "T | graph-mark-components foo=1",
    "T | graph-mark-components with_component_id",
    "T | graph-mark-components with_component_id=",
    "T | graph-mark-components kind=weak, with_component_id=c",
    "T | graph-mark-components x",
];

/// Each form Kusto's parser (12.4.1) takes or rejects, as the oracle probes
/// recorded: `crates/testdata/oracles/kql/graph_*.kql` hold the same through
/// CI's oracle job.
#[test]
fn graph_operators_parse_as_kusto_parses_them_and_their_broken_twins_do_not() {
    for source in GRAPH_ACCEPTED {
        assert_eq!(errors(source), Vec::<String>::new(), "{source}");
    }
    for source in GRAPH_REJECTED {
        assert!(!errors(source).is_empty(), "{source} parses");
    }
}

/// #1374: a run of adjacent string literals is one `LITERAL` holding every
/// string token, in function arguments and `in (...)` too; the tree stays
/// lossless and an unterminated literal in the run recovers.
#[test]
fn adjacent_string_literals_are_one_literal_node() {
    let literals = |source: &str| -> Vec<Vec<String>> {
        assert!(errors(source).is_empty(), "{source}: {:?}", errors(source));
        let tree = SyntaxNode::new_root(parse(source).green);
        assert_eq!(tree.to_string(), source);
        tree.descendants()
            .filter(|n| n.kind() == K::LITERAL)
            .map(|n| {
                n.children_with_tokens()
                    .filter_map(rowan::NodeOrToken::into_token)
                    .filter(|t| t.kind() == K::STRING)
                    .map(|t| t.text().to_owned())
                    .collect()
            })
            .collect()
    };
    assert_eq!(
        literals("print x = \"a\" 'b' @\"c\" h\"d\""),
        [["\"a\"", "'b'", "@\"c\"", "h\"d\""]]
    );
    assert_eq!(literals("print x = \"é\"\n'😀'"), [["\"é\"", "'😀'"]]);
    assert_eq!(
        literals("T | where a in (\"x\" 'y', \"z\") | extend b = f(\"p\" 'q', 1)"),
        [
            vec!["\"x\"", "'y'"],
            vec!["\"z\""],
            vec!["\"p\"", "'q'"],
            vec![],
        ]
    );
    // An unterminated second literal is an error token, not part of the run.
    let source = "print x = \"a\" \"b";
    let parsed = parse(source);
    assert_eq!(SyntaxNode::new_root(parsed.green).to_string(), source);
    assert_eq!(parsed.errors.len(), 1, "{:?}", parsed.errors);
}

// #1650: forms Kusto parses that the parser rejected, and hints it rejects.
snapshots! {
    take_signed_count: "T | take -1 | limit + 2";
    trailing_semicolon: "T | take 1 ;";
    let_view: "let v = view() { T };\nv";
    member_call: "T | extend y = a.b(1, n = 2).c()[0]";
    known_hints: "T | distinct hint.strategy = shuffle a | sample-distinct hint.concurrency = 4 5 of a";
}

/// #1650: a `hint.*` name Kusto does not know, or spells otherwise, is no
/// hint; nor is a second sign, a second `;`, or a `view` without parameters.
#[test]
fn forms_kusto_rejects_are_errors() {
    for source in [
        "T | distinct hint.x = 1 a",
        "T | distinct hint.Strategy = shuffle a",
        "T | sample-distinct hint.x = 1 5 of a",
        "T | summarize hint.x = 1 count()",
        "T | partition hint.x = 1 by a (take 1)",
        "T | evaluate hint.x = 1 bag_unpack(a)",
        "T | take --1",
        "T | take 1 ; ;",
        "let v = view { T };\nv",
        "T | extend y = f()()",
    ] {
        assert!(!errors(source).is_empty(), "{source} parses");
    }
}

// #1650, round 2: forms Kusto parses that the parser rejected.
snapshots! {
    several_queries: "T | take 1; let x = 1; x;\nU";
    scalar_query: "2 * 3 | take 1";
    scalar_query_on_names: "T + 1; T.a; f(1) + 1; (-1)";
    count_expressions: "T | take 1 + 1 | limit toint(n) | top -1 by x";
    pipe_find: "T | find withsource=s in (U, V*) where x == 1 project a, b:long";
    qualified_search_tables: "search in (database(\"d\").T, cluster(\"c\").database(\"d\").U*) \"x\" | find in (workspace(\"w\").['V']) where y";
}

/// #1650, round 2: what Kusto still rejects around those forms: an empty
/// statement between two `;`, a `top` without its `by`, a scope call that
/// names no table, and a control command after a query.
#[test]
fn round_two_forms_kusto_rejects_are_errors() {
    for source in [
        "T;;U",
        "T | top 10",
        "T | top by x",
        "T | take",
        "T | take 1 by x",
        "search in (database(\"d\").) \"x\"",
        "T | take 1;\n.show tables",
    ] {
        assert!(!errors(source).is_empty(), "{source} parses");
    }
    // A table stays a table: no expression source around a lone name or call.
    for source in ["T", "f(1)", "database(\"d\").T", "(T)"] {
        let tree = SyntaxNode::new_root(parse(source).green);
        assert!(
            !tree.descendants().any(|n| n.kind() == K::SCALAR_SOURCE),
            "{source}"
        );
    }
}

/// #4108: a `let` whose value is a scalar expression a `|` follows is one
/// query to the vendor parser (its binder rejects the scalar, its parser does
/// not): `;` is no more needed after it than after `let x = T | take 1`.
#[test]
fn a_let_of_a_scalar_expression_piped_into_an_operator_parses() {
    for source in [
        "let q = a and b >= c\n// note\n| project x, y",
        "let q = a + 1 | take 1",
        "let q = 1 | take 1;\nq",
        "let q = a == (b + 1)\n| project x;\nq",
        "let f = () { a and b | take 1 };\nf()",
    ] {
        assert_eq!(errors(source), Vec::<String>::new(), "{source}");
    }
    // A scalar `let` that no `|` follows keeps its shape.
    for source in ["let q = a and b;\nq", "let q = a + (b + 1);\nq"] {
        let tree = SyntaxNode::new_root(parse(source).green);
        assert!(
            !tree.descendants().any(|n| n.kind() == K::SCALAR_SOURCE),
            "{source}"
        );
    }
    // The statement still needs its `;` before another one.
    assert!(!errors("let q = a and b | take 1\nq").is_empty());
}

// #1650, round 2: what Kusto rejects that the parser took.
snapshots! {
    reserved_word_as_column: "T | project a, long";
    find_keyword_column: "find in (T) where x == 1 project kind, b:foo";
    find_without_where: "find in (T) x == 1";
    unknown_type: "datatable(a: foo)[]";
}

/// #1650, round 2: a word Kusto keeps is no bare name, a type must be one
/// Kusto knows, and `find` needs its `where` after an option or an `in`
/// list; each of these is an error, as Kusto reports it.
#[test]
fn round_two_false_accepts_are_errors() {
    for source in [
        "T | project long",
        "T | project string",
        "T | where where",
        "T | extend y = to",
        "T | summarize count() by long",
        "print long",
        "find in (T1) where x == 1 project long",
        "find in (T1) where x == 1 project where",
        "find in (T1) where x == 1 project kind",
        "find in (T1) where x == 1 project a:foo",
        "find in (T1) where x == 1 project a:uniqueidentifier",
        "find in (T1) x == 1 project a",
        "find withsource=src \"x\" project a",
        "find kind=case_sensitive \"x\"",
        "T | find in (U) x == 1",
        "find foo=1 where x == 1",
        "find dataScope=all where x == 1",
        "find datascope=foo where x == 1",
        "find hint.x=1 where x == 1",
        "find kind=default datascope=all where x == 1",
        "datatable(a:foo)[]",
        "datatable(a:Long)[]",
        "datatable(a:float)[]",
        "let f = (a:foo) { 1 }; f(1)",
        "T | parse x with a:foo",
        "T | parse-kv x as (a:foo)",
        "externaldata(a:foo)[\"u\"]",
        "declare query_parameters(a:foo);\nT",
    ] {
        assert!(!errors(source).is_empty(), "{source} parses");
    }
    // What Kusto takes around them.
    for source in [
        "T | project ['long'], Long, kind",
        "T | extend y = long(1), z = time(1), t = typeof(long), d = typeof(dynamic)",
        "T | mv-expand x to typeof(foo)",
        "find \"x\" project a",
        "find x == 1",
        "find datascope=hotcache kind=foo hint.remote=x where x == 1 project a:float, ['long']",
        "datatable(a:guid, b:uniqueid, c:bool, d:int8)[]",
        "T | sort by a asc nulls first | top-nested 3 of b by count()",
    ] {
        assert!(errors(source).is_empty(), "{source}: {:?}", errors(source));
    }
}

/// What `check` reads to word a syntax error: an error that says what was
/// expected is recorded as one (`P::expected`), never found by its wording.
#[test]
fn an_error_says_it_expected_when_the_grammar_recorded_it_so() {
    let sources = [
        "T | where",
        "T | project",
        "T | summarize by",
        "T | take",
        "T | order by",
        "T | top 3",
        "T | extend a =",
        "T | join kind=inner",
        "T | parse",
        "T | mv-expand",
        "T | where x == )",
        "T | where (a",
        "let x = ;",
        "print x =",
        "cluster('c').",
        "cluster('c')",
        "T | project long",
        "T | where a b",
        "datatable(a: foo)[1]",
        "T | invoke",
        "T | evaluate",
        "T | make-graph",
        "T | sample",
        "range x from 1",
        "T | where 1 in",
        "T | where x between (1",
        "T | where dynamic(",
        "T | where x = = 1",
        "T | getschema extra tokens",
    ];
    let (mut expecting, mut other) = (0, 0);
    for source in sources {
        for error in parse(source).errors {
            assert_eq!(
                error.says_expected,
                error.message.starts_with("expected") || error.message.contains("bracket it as"),
                "{source:?}: {error:?}"
            );
            if error.says_expected {
                expecting += 1;
            } else {
                other += 1;
            }
        }
    }
    assert!(expecting > 10 && other > 0, "{expecting} {other}");
}

/// A message that begins "expected" goes through `P::expected`, so the flag
/// cannot be missed by a new site: no grammar file records one as free text.
#[test]
fn no_grammar_site_words_an_expected_error_itself() {
    for (file, text) in [
        ("mod.rs", include_str!("mod.rs")),
        ("expr.rs", include_str!("expr.rs")),
        ("statement.rs", include_str!("statement.rs")),
        ("tabular.rs", include_str!("tabular.rs")),
        ("graph.rs", include_str!("tabular/graph.rs")),
        ("rows.rs", include_str!("tabular/rows.rs")),
        ("shapes.rs", include_str!("tabular/shapes.rs")),
        ("shared.rs", include_str!("tabular/shared.rs")),
        ("sources.rs", include_str!("tabular/sources.rs")),
    ] {
        for (n, line) in text.lines().enumerate() {
            let code = line.split("//").next().unwrap_or_default();
            for recorder in ["error(", "err_until(", "report("] {
                for quote in ["\"expected", "&format!(\"expected"] {
                    assert!(
                        !code.contains(&format!("{recorder}{quote}")),
                        "{file}:{}: {line}",
                        n + 1
                    );
                }
            }
        }
    }
}

/// #4860: a set holds a value, and `top` takes one sort key. Every verdict here is Kusto 12.4.1's.
#[test]
fn an_empty_set_and_a_second_top_key_are_refused() {
    for (query, accepted) in [
        ("T | where a in (1)", true),
        ("T | where a in ((U))", true),
        ("T | where a in ()", false),
        ("T | where a !in ()", false),
        ("T | where a in~ ()", false),
        ("T | where a has_any ()", false),
        ("T | where a has_all ()", false),
        ("T | where a in (1,)", false),
        ("T | extend b = f()", true),
        ("T | top 1 by a", true),
        ("T | top 1 by a desc nulls last", true),
        ("T | top 1 by a, b", false),
        ("T | top 1 by a asc, b", false),
        ("T | sort by a, b", true),
    ] {
        assert_eq!(errors(query).is_empty(), accepted, "{query}");
    }
}

/// Which reserved words are refused as a bare name depends on where the name
/// stands (#4812). Every verdict here is Kusto 12.4.1's, taken with
/// each of its keywords in each form.
#[test]
fn a_reserved_word_is_refused_by_where_it_stands() {
    // Each form, and whether Kusto refuses `project`, `where`, `kind`, `true`.
    const DECLARED: [bool; 4] = [true, false, true, true];
    const LISTED: [bool; 4] = [true, true, true, true];
    const READ: [bool; 4] = [true, true, false, true];
    const COLUMN: [bool; 4] = [true, true, false, false];
    const SOURCE: [bool; 4] = [false, true, false, false];
    const VALUE: [bool; 4] = [true, true, true, false];
    for (form, refused) in [
        ("T | extend {} = 1", DECLARED),
        ("T | project {} = 1", DECLARED),
        ("T | summarize {} = count()", DECLARED),
        ("T | summarize count() by {} = a", DECLARED),
        ("T | extend (a, {}) = f()", DECLARED),
        ("T | extend f(a, {}=1)", DECLARED),
        ("T | project-rename {} = a", DECLARED),
        ("T | parse a with * 's' {}", DECLARED),
        ("T | parse a with * 's' {}:int", DECLARED),
        ("T | parse-kv a as ({}: int)", DECLARED),
        ("T | make-series {} = count() on t step 1", DECLARED),
        ("T | mv-expand {} = a", DECLARED),
        ("T | mv-apply {} = a on (take 1)", DECLARED),
        ("T | scan declare ({}: int) with (step s: true;)", DECLARED),
        ("T | scan with (step {}: true;)", DECLARED),
        ("print {} = 1", DECLARED),
        ("datatable({}: int)[1]", DECLARED),
        ("externaldata({}: int)['http://x']", DECLARED),
        ("let f = ({}: int) { 1 }; T", DECLARED),
        ("let f = (x: ({}: int)) { 1 }; T", DECLARED),
        ("declare query_parameters({}: int); T", DECLARED),
        ("let {} = 1; T", LISTED),
        ("T | project-away {}", LISTED),
        ("T | project-keep a, {}", LISTED),
        ("T | project-reorder {} asc", LISTED),
        ("T | as {}", LISTED),
        ("T | fork {}=(take 1)", LISTED),
        ("range {} from 1 to 2 step 1", LISTED),
        ("T | make-graph {} --> b", LISTED),
        ("T | make-graph a --> b with U on {}", LISTED),
        ("G | graph-match ({})-[e]->(b) project a", LISTED),
        ("G | graph-match (a)-[{}]->(b) project a", LISTED),
        ("T | evaluate {}(a)", LISTED),
        ("T | invoke {}(a)", LISTED),
        ("T | extend a.{}(1)", LISTED),
        ("T | extend a.{}", READ),
        ("T | union {}", READ),
        ("union a, {}", READ),
        ("find in ({}) where a == 1", READ),
        ("search in ({}) 'x'", READ),
        ("database('d').{}", READ),
        ("T | join (U) on $left.{} == $right.a", READ),
        ("T | partition by {} (take 1)", READ),
        ("T | facet by {}", READ),
        ("T | join {} on a", COLUMN),
        ("T | project-rename a = {}", COLUMN),
        ("T | mv-expand {}", COLUMN),
        ("{} | take 1", SOURCE),
        ("T | where a in (({} | take 1))", SOURCE),
        ("union withsource={} T", VALUE),
        ("T | mv-expand with_itemindex={} a", VALUE),
    ] {
        for (word, refused) in ["project", "where", "kind", "true"].iter().zip(refused) {
            let source = form.replace("{}", word);
            let found = errors(&source);
            assert_eq!(!found.is_empty(), refused, "{source}: {found:?}");
        }
        let source = form.replace("{}", "Name");
        assert!(
            errors(&source).is_empty(),
            "{source}: {:?}",
            errors(&source)
        );
    }
}

/// The words of one operator, and what Kusto reads in spite of a keyword.
#[test]
fn an_operators_own_words_are_names_where_kusto_reads_them() {
    for (source, valid) in [
        ("T | scan with (step s: true => project = 1;)", false),
        ("T | mv-expand limit", false),
        ("T | mv-expand limit = a", false),
        ("T | mv-expand a, to = b", false),
        ("T | mv-apply limit on (take 1)", false),
        ("T | mv-apply limit = a on (take 1)", true),
        ("T | mv-apply on = a on (take 1)", true),
        ("T | mv-apply on on (take 1)", false),
        ("T | make-series on = count() on t step 1", false),
        ("T | make-series from = count() on t step 1", false),
        ("T | facet by with", false),
        ("T | evaluate guid(a)", false),
        ("T | invoke long(a)", false),
        ("T | invoke totable(a)", false),
        ("T | mv-expand kind.b", true),
        ("T | mv-expand kind to typeof(string)", true),
        ("T | serialize kind = 1", true),
        ("T | serialize b = 2, kind = 1", false),
        ("T | serialize project = 1", false),
        ("range | take 1", true),
        ("let | take 1", true),
        ("let r = range; r", true),
        ("range on from 1 to 2 step 1", true),
        ("union where*", true),
        ("union true*", false),
        ("T | project-away where*", true),
        ("T | project-away kind*", false),
        ("T | project-away where *", false),
        ("T | extend ['project'] = 1", true),
        ("T | sort a", false),
        ("T | order a desc", false),
        ("T | sort by a", true),
    ] {
        let found = errors(source);
        assert_eq!(found.is_empty(), valid, "{source}: {found:?}");
    }
}

/// #5222: the operators, each compared with Kusto on every short query. The
/// verdicts are Kusto 12.4.1's, but where a note says otherwise.
fn verdicts(accepted: &[&str], refused: &[&str]) {
    for source in accepted {
        assert_eq!(errors(source), Vec::<String>::new(), "{source}");
    }
    for source in refused {
        assert!(!errors(source).is_empty(), "{source} parses");
    }
}

/// The edges of `parse-kv`, `facet` and `fork`, with the verdicts of Kusto's
/// parser: `as`, `by` and each `(` are needed, and each list has its `,` or
/// none.
#[test]
fn parse_kv_facet_and_fork_take_what_their_rules_say() {
    verdicts(
        &[
            "T | parse-kv x as () with (escape=\"a\", regex=\"a\")",
            "T | facet by a, b with take 1",
            "T | facet by a with (take 1 | count)",
            "T | facet by a with take 1 | count",
            "T | fork a=(count) (take 1) ['b']=(count)",
        ],
        &[
            "T | parse-kv x (a: string)",
            "T | parse-kv x as (a: string) with (quote=\"a\" escape=\"b\")",
            "T | parse-kv x as (a: string) with (quote=\"a\",)",
            "T | facet a",
            "T | facet by a,",
            "T | facet by a with",
            "T | facet by a, with",
            "T | fork",
            "T | fork count",
            "T | fork a (count)",
            "T | fork a=count",
            "T | fork (count), (take 1)",
            "T | fork (count) a",
            "T | fork kind=(count)",
        ],
    );
}

/// The edges of `reduce`, with the verdicts of Kusto's parser: `by` is needed,
/// `with` may bring nothing, and its options have their names and their `,`.
#[test]
fn reduce_takes_what_its_rule_says() {
    verdicts(
        &[
            "T | reduce by x",
            "T | reduce kind=source kind=mining by x",
            "T | reduce by x with",
            "T | reduce by x with | take 1",
            "T | reduce by x with threshold=0.1, characters=\"ab\", kind=a",
        ],
        &[
            "T | reduce x",
            "T | reduce by",
            "T | reduce by x, y",
            "T | reduce foo=1 by x",
            "T | reduce by x with (threshold=0.1)",
            "T | reduce by x with threshold=0.1 characters=\"ab\"",
            "T | reduce by x with threshold=0.1,",
            "T | reduce by x with foo=1",
            "T | reduce by x with threshold=0.1, foo=1",
            "T | reduce by x with threshold",
        ],
    );
}

/// The edges of `mv-expand` and `mv-apply`, with the verdicts of Kusto's
/// parser: `limit` is no column, but `mv-apply` takes `limit =`; `to` takes a
/// `typeof(...)`; and `mv-apply` needs its `on (...)`.
#[test]
fn mv_expand_and_mv_apply_take_what_their_rules_say() {
    verdicts(
        &[
            "T | mvexpand a, x = b limit 1 + 2",
            "T | mv-expand kind=array bagexpansion=bag with_itemindex=i a",
            "T | mv-expand kind",
            "T | mv-expand a to typeof(foo)",
            "T | mv-expand (a, b) = c",
            "T | mv-apply a limit 2 on (take 1)",
            "T | mv-apply x = a to typeof(int), b on (take 1 | count) | count",
            "T | mv-apply on = a on (take 1)",
            "T | mv-apply limit = a on (take 1)",
        ],
        &[
            "T | mv-expand",
            "T | mv-expand a,",
            "T | mv-expand a b",
            "T | mv-expand a limit",
            "T | mv-expand a limit 1, b",
            "T | mv-expand limit = a",
            "T | mv-expand to = a",
            "T | mv-expand a to int",
            "T | mv-expand a to typeof int",
            "T | mv-expand a to typeof(int, int)",
            "T | mv-expand bagexpansion a",
            "T | mv-expand with_itemindex = kind a",
            "T | mv-apply a",
            "T | mv-apply a, on (take 1)",
            "T | mv-apply on (take 1)",
            "T | mv-apply limit on (take 1)",
            "T | mv-apply to = a on (take 1)",
            "T | mv-apply a limit 2 (take 1)",
            "T | mv-apply a on take 1",
            "T | mv-apply a on ()",
        ],
    );
}

/// The edges of `partition`, with the verdicts of Kusto's parser: `by` and one
/// name, `in` with a list or a call, and a table in braces or operators in
/// parentheses.
#[test]
fn partition_takes_what_its_rule_says() {
    verdicts(
        &[
            "T | partition by a (take 1 | count)",
            "T | partition by ['a'] (take 1)",
            "T | partition hint.strategy=native by a { U | take 1 } | count",
            "T | partition by k in dynamic([1]) { U }",
            "T | partition by k in f(1) (take 1)",
        ],
        &[
            "T | partition a (take 1)",
            "T | partition by (take 1)",
            "T | partition by where (take 1)",
            "T | partition by a, b (take 1)",
            "T | partition hint.x=1 by a (take 1)",
            "T | partition by a",
            "T | partition by a take 1",
            "T | partition by a ()",
            "T | partition by a {}",
            "T | partition by a { U",
            "T | partition by k in U (take 1)",
            "T | partition by k in (1, 2) (take 1)",
            "T | partition by k in materialize(U) (take 1)",
            "T | partition by k in dynamic([1])",
        ],
    );
}

/// The edges of `parse`, with the verdicts of Kusto's parser: `with` is needed,
/// each piece is a string, a `*` or a name an assignment may give, with no `,`
/// between them, and only a name takes a type.
#[test]
fn parse_takes_what_its_rule_says() {
    verdicts(
        &[
            "T | parse x with *",
            "T | parse x with * \"a\" b:long \"c\" *",
            "T | parse-where x with \"a\" \"b\" c",
            "T | parse kind=regex flags=i x with a | count",
            "T | parse x with ['where']:long title",
            "T | parse x with a:dynamic",
        ],
        &[
            "T | parse x \"a\"",
            "T | parse with \"a\"",
            "T | parse x with \"a\", b",
            "T | parse x with a:",
            "T | parse x with a:foo",
            "T | parse x with \"a\":long",
            "T | parse x with *:long",
            "T | parse x with project",
            "T | parse x with kind",
            "T | parse x with a, *",
            "T | parse x with 1",
            "T | parse hint.x=1 x with a",
        ],
    );
}

#[test]
fn a_name_in_parentheses_starts_a_value() {
    verdicts(
        &[
            "let x = (a) / 2;",
            "let x = (f(1)) * 3 | take 1",
            "let x = ((a)) + 1;",
            "let x = (a) and (b);",
            "let x = (a) in (1);",
            "let x = (a) between (1 .. 2);",
            "let x = (a).b;",
            "let x = (a)[0];",
            "let x = (a) : 'x';",
            "let f = () { (a) / 2 };\nf()",
            "(a) + 1",
            "(a) matches regex 'x' | take 1",
            "a : 'x'",
            "f(1) : 'x' | take 1",
            "print toscalar((T) + 1)",
            "let x = materialize((a) / 2 | take 1);",
            "T | join (T) == 1 on a",
        ],
        // A union's leg is a table, and `in` needs its list.
        &["union (T) + 1", "(a) in", "(a) (b)", "let x = (a) (b);"],
    );
    // Alone it is still a table.
    for source in [
        "let x = (a);",
        "(a)",
        "(f(1)) | take 1",
        "T | join (U) on a",
    ] {
        let tree = SyntaxNode::new_root(parse(source).green);
        assert!(
            tree.descendants().any(|n| n.kind() == K::PAREN_TABULAR),
            "{source}"
        );
    }
}

/// `null`, a name and `['a']` as a default are Kusto's semantic errors
/// ("The expression must be a literal scalar value").
#[test]
fn a_datatable_value_and_a_default_are_literals() {
    for value in [
        "1",
        "-1",
        "+1.5",
        "-5m",
        "0x1f",
        "'a'",
        "'a' \"b\"",
        "h'x'",
        "true",
        "int(-1)",
        "datetime(2024-01-01)",
        "datetime(null)",
        "dynamic([1])",
        "dynamic(null)",
        "typeof(long)",
    ] {
        verdicts(
            &[
                &format!("datatable(a: string)[{value}]"),
                &format!("datatable(a: string)[{value}, 1,]"),
                &format!("let f = (a: string = {value}) {{ 1 }};"),
                &format!("declare query_parameters(a: string = {value}); T"),
                &format!("T | scan declare (a: string = {value}) with (step s: a == 1;)"),
            ],
            &[],
        );
    }
    for value in [
        "null",
        "a",
        "['a']",
        "- 1",
        "-long(1)",
        "-dynamic(1)",
        "(1)",
        "f(1)",
        "now()",
        "ago(1d)",
        "1 + 1",
        "'a' + 'b'",
        "1 == 1",
        "true and false",
        "1 in (1)",
        "a.b",
        "dynamic(1)[0]",
        "dynamic(1).a",
        "toscalar(T)",
    ] {
        verdicts(
            &[
                &format!("externaldata(a: string)[{value}]"),
                &format!("T | make-series count() default = {value} on a step 1"),
            ],
            &[
                &format!("datatable(a: string)[{value}]"),
                &format!("let f = (a: string = {value}) {{ 1 }};"),
                &format!("declare query_parameters(a: string = {value}); T"),
                &format!("T | scan declare (a: string = {value}) with (step s: a == 1;)"),
            ],
        );
    }
    // One error, which says what stands there and what may.
    let found = errors("datatable(t: datetime)[now() + 1d]");
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(
        found[0].starts_with("a value of `datatable` is a literal"),
        "{found:?}"
    );
}

#[test]
fn no_comma_ends_a_json_list() {
    verdicts(
        &[
            "print dynamic([])",
            "print dynamic({})",
            "print dynamic([1, 2])",
            "print dynamic({'a': 1, 'b': [2]})",
        ],
        &[
            "print dynamic([1,])",
            "print dynamic([,])",
            "print dynamic({'a': 1,})",
            "print dynamic([[1,]])",
        ],
    );
}

#[test]
fn an_operator_needs_what_it_works_on() {
    verdicts(
        &[
            "T | distinct *",
            "T | distinct a, *",
            "T | distinct *, *, b = 1",
            "T | distinct hint.strategy=shuffle *, a",
            "T | count as Total | where Total > 1",
            "T | getschema",
            "T | getschema kind=csl",
            "T | sample 1 + 1",
            "T | sample hint.strategy=shuffle 1",
            "T | take hint.strategy=shuffle 1",
            "T | limit hint.remote=x 1",
            "T | consume",
            "T | consume decodeblocks=true hint.remote=x",
            "T | print 1",
            "T | invoke f()",
            "T | invoke ['f'](1).g()",
            "T | invoke cluster('c').database('d').f()",
            "T | invoke database('d').['f']()",
            "T | make-series count() on t in range(1, 2, 3) by b",
            "T | graph-to-table nodes as N kind=weak with_node_id=x, edges kind=weak",
            "T | parse kind=regex flags='x' 'y' a with 'x'",
        ],
        &[
            "T | distinct",
            "T | distinct hint.strategy=shuffle",
            "T | distinct * a",
            "T | distinct (*)",
            "T | count as",
            "T | count as long",
            "T | count as kind",
            "T | count as take",
            "T | count as ['x']",
            "T | count as x y",
            "T | getschema a",
            "T | getschema kind=csl kind=csl",
            "T | sample",
            "T | limit hint.x=1 1",
            "T | consume a",
            "T | consume foo=1",
            "T | print",
            "T | externaldata",
            "T | externaldata (a: int) ['x']",
            "T | invoke",
            "T | invoke f",
            "T | invoke a.f()",
            "T | invoke f().g",
            "T | invoke f()[0]",
            "T | invoke f() + 1",
            "T | invoke (f())",
            "T | invoke long(1)",
            "T | invoke toscalar(T)",
            "T | make-series count() on t in f(1, 2, 3)",
            "T | make-series count() on t in Range(1, 2, 3)",
            "T | make-series count() on t in ['range'](1, 2, 3)",
            "T | graph-to-table nodes with_source_id=x",
            "T | join hint.x=1 U on a",
            "T | union hint.x=1 U",
        ],
    );
}

#[test]
fn a_graph_takes_its_nodes_from_tables() {
    verdicts(
        &[
            "T | make-graph a --> b with ['N'] on id",
            "T | make-graph a --> b with (N | take 1) on id, database('d').M on id",
            "T | make-graph a --> b with f(1) on id",
            "T | make-graph a --> b with N.b on id",
            "T | make-graph a --> b with range on id",
        ],
        &[
            "T | make-graph a --> b with N + 1 on id",
            "T | make-graph a --> b with (N) + 1 on id",
            "T | make-graph a --> b with print 1 on id",
            "T | make-graph a --> b with union N on id",
            "T | make-graph a --> b with materialize(N) on id",
            "T | make-graph a --> b with range x from 1 to 2 step 1 on id",
        ],
    );
}

#[test]
fn a_star_stands_before_a_searchs_test() {
    verdicts(
        &[
            "search *",
            "search * and 'x'",
            "search kind=default in (T) * and a == 1 or b == 2",
            "T | search * and * has 'x'",
            "search * == 1 and 'x'",
        ],
        &[
            "search * and",
            "search * or 'x'",
            "search * and *",
            "search 'x' and *",
            "search (* and 'x')",
            "find where * and 'x'",
            "T | where * and 'x'",
        ],
    );
}

#[test]
fn a_render_property_is_no_computation() {
    verdicts(
        &[
            "T | render barchart with (ycolumns=a, ['b'], c, title='x' 'y')",
            "T | render barchart with (ycolumns=title, ['title'])",
            "T | render barchart with (xcolumn=['a'], ymin=-1, ymax=datetime(2024-01-01))",
            "T | render barchart with (title=strcat('a', 'b'))",
        ],
        &[
            "T | render barchart with (ycolumns=1)",
            "T | render barchart with (series='a')",
            "T | render barchart with (anomalycolumns=f(a))",
            "T | render barchart with (ycolumns=a + 1)",
            "T | render barchart with (ycolumns=kind)",
            "T | render barchart with (ycolumns=a, long)",
            "T | render barchart with (ycolumns=a, title)",
            "T | render barchart with (ycolumns=a, series, b)",
            "T | render barchart with (title=a + 1)",
            "T | render barchart with (ymin=1 + 1)",
        ],
    );
}

// #5222: the trees of the forms that were errors.
snapshots! {
    paren_value: "let x = (a) / 2;\n(f(1)) : 'x'";
    count_as: "T | count as Total";
    distinct_star_and_columns: "T | distinct *, a, b = 1";
    search_star_and: "search * and a == 1 or b == 2";
    options_of_sample_and_consume: "T | sample hint.strategy=shuffle 5 | consume decodeblocks=true";
}

/// `view()` starts a function, and `view(T)` calls one.
#[test]
fn view_without_a_body_is_an_error() {
    verdicts(
        &[
            "let f = view() { T };\nf",
            "let f = view(T);\nf",
            "view() | take 1",
            "let f = view;\nf",
        ],
        &[
            "let f = view();\nf",
            "let f = view() | take 1;\nf",
            "let f = view() + 1;\nf",
        ],
    );
}

/// `arg("")` and `adx("…")` name another service's tables (#5288).
#[test]
fn a_table_of_another_service_is_a_table() {
    verdicts(
        &[
            "arg(\"\").Resources | where type == \"x\" | project id",
            "arg(\"\").['Resources'] | take 1",
            "adx(\"https://a.b/c\").T | count",
            "union arg(\"\").R, T",
            "T | join (arg(\"\").R | take 1) on a",
            "search in (arg(\"\").R) \"x\"",
            "let x = arg(\"\").R; x",
            "let x = cluster(\"c\").database(\"d\").f(1) | take 1; x",
            "let x = database(\"d\").T + 1; x",
            "let x = database(\"d\").T.a; x",
            "let x = cluster(\"c\").T; x",
            "arg | take 1",
        ],
        &["arg(\"\"). | take 1", "let x = arg(\"\").; x"],
    );
    for query in ["let x = arg(\"\").R; x", "arg(\"\").R | take 1"] {
        let tree = SyntaxNode::new_root(parse(query).green);
        assert!(
            tree.descendants().any(|n| n.kind() == K::QUALIFIED_TABLE),
            "{query}"
        );
    }
}

/// A `dynamic(...)` holds typed literals and other `dynamic`s, but no `int`
/// (#5288).
#[test]
fn a_dynamic_holds_typed_values() {
    verdicts(
        &[
            "print dynamic({\"a\": datetime(2024-01-01)})",
            "print dynamic([1d, long(1), -long(1), -real(1.5), - double(1)])",
            "print dynamic([bool(true), date(null), decimal(1), int64(1), -int64(1)])",
            "print dynamic([time(1d), timespan(1d), real(nan)])",
            "print dynamic(guid(00000000-0000-0000-0000-000000000000))",
            "print dynamic([dynamic({\"a\": 1}), dynamic(null)])",
        ],
        &[
            "print dynamic(int(1))",
            "print dynamic(int32(1))",
            "print dynamic(-int(1))",
            "print dynamic(-decimal(1))",
            "print dynamic(-datetime(2024-01-01))",
            "print dynamic(-1d)",
            "print dynamic(-dynamic(1))",
            "print dynamic(dynamic())",
            "print dynamic('a' long(1))",
        ],
    );
}

/// `f((T | take 1))`: a table in parentheses of its own is an argument, and
/// one without them is not (#5288).
#[test]
fn a_function_takes_a_piped_table_in_parentheses() {
    verdicts(
        &[
            "f((T | where a == 1))",
            "f((T | take 1), (U | take 1), 1)",
            "f(a = (T | take 1), b = 1)",
            "f((f(1) | take 1))",
            "f((database(\"d\").T | take 1))",
            "f(((T | take 1)))",
            "f((print 1))",
            "f((datatable(a: int)[1]))",
        ],
        &[
            "f(T | take 1)",
            "f((T | take 1)",
            "f((T | take 1) | take 1)",
            "f((a, 1))",
        ],
    );
    for (query, table) in [
        ("f((T | take 1))", true),
        ("f((print 1))", true),
        ("f((a))", false),
        ("f((g(1)))", false),
        ("f((a + 1))", false),
    ] {
        let tree = SyntaxNode::new_root(parse(query).green);
        assert_eq!(
            tree.descendants().any(|n| n.kind() == K::PAREN_TABULAR),
            table,
            "{query}"
        );
    }
}

/// How many tables `source` reads inside its first one, and where its first
/// error starts, with its message.
fn tables_and_error(source: &str) -> (usize, Option<(usize, String)>) {
    let parsed = parse(source);
    let tree = SyntaxNode::new_root(parsed.green);
    let tables = tree
        .descendants()
        .filter(|n| n.kind() == K::TABULAR_EXPRESSION)
        .count();
    let error = parsed
        .errors
        .first()
        .map(|e| (usize::from(e.gap.start()), e.message.clone()));
    (tables.saturating_sub(1), error)
}

/// `cluster("c")` is followed by a `database(...)`, bracketed or not, and by no other
/// scope.
#[test]
fn the_scope_after_a_cluster_is_a_database() {
    for database in ["database", "['database']", "[\"database\"]"] {
        let source = format!("cluster('c').{database}('d').T");
        assert_eq!(parse(&source).errors, [], "{source}");
    }
    for other in [
        "cluster",
        "workspace",
        "app",
        "Database",
        "databases",
        "['databas']",
        "f",
    ] {
        let source = format!("cluster('c').{other}('d').T");
        let errors = parse(&source).errors;
        assert_eq!(errors.len(), 1, "{source}");
        assert_eq!(
            errors[0].message, "expected `database(...)` after `cluster(...)`",
            "{source}"
        );
    }
}

/// The list of `partition by a in` opens with a `(` (#5480). The verdicts are Kusto's.
#[test]
fn a_dynamic_list_of_partition_opens() {
    for source in [
        "T | partition by k in dynamic([1]) (take 1)",
        "T | partition by k in dynamic(null) (take 1)",
        "T | partition by k in f(1) (take 1)",
    ] {
        assert_eq!(parse(source).errors, [], "{source}");
    }
    for source in [
        "T | partition by k in dynamic x 5) (take 1)",
        "T | partition by k in dynamic [ 5) (take 1)",
        "T | partition by k in dynamic (take 1)",
        "T | partition by k in dynamic",
    ] {
        assert!(!parse(source).errors.is_empty(), "{source}");
    }
    let kinds = |source: &str| {
        let tree = SyntaxNode::new_root(parse(source).green);
        let nodes = tree.descendants().map(|node| node.kind());
        nodes
            .filter(|kind| matches!(kind, K::DYNAMIC_LITERAL | K::FUNCTION_CALL))
            .collect::<Vec<_>>()
    };
    let list = "T | partition by k in dynamic([1]) (take 1)";
    assert_eq!(kinds(list), [K::DYNAMIC_LITERAL]);
    let call = "T | partition by k in f(1) (take 1)";
    assert_eq!(kinds(call), [K::FUNCTION_CALL]);
}

/// `g::table_group` and `g::query_group` on their corner cases (#5185). The
/// proof says that the parser reads them; this says what they are.
#[test]
fn a_group_is_a_table_or_a_value() {
    let ok = None::<(usize, &str)>;
    let paren = |at| Some((at, "expected `)`"));
    let name = |at| Some((at, "expected a name"));
    for (source, tables, error) in [
        // A `|` of the group's own, and only its own.
        ("T | where a in (b | take 1)", 1, ok),
        ("T | where a in (a + 1) | take 1", 0, ok),
        ("T | where a in (f(a | b))", 1, paren(19)),
        // Never closed: a list of values before the first `|` misses its `)`,
        // though the last token closes an inner group.
        ("T | where a in (1 | f(x)", 0, paren(17)),
        ("T | where a in (1 | take 1", 0, paren(17)),
        // Brackets of other kinds close a group too, so this one is closed.
        ("T | where a in (1 | take 1]", 1, paren(26)),
        // A `,` of the group's own before the first `|` makes a list; one
        // after it, or in an inner group, does not.
        ("T | where a in (b, c | project d", 0, paren(20)),
        ("T | where a in (b | project c, d", 1, paren(32)),
        ("T | where a in (f(x, y) | take 1", 1, paren(32)),
        // A source operator or a group at the start is no list, `,` or not.
        ("T | where a in (range, b | take 1", 1, name(21)),
        ("T | where a in ((S), b | take 1", 2, paren(19)),
        // `((`: the inner group is all of the outer one, and a table itself.
        ("T | where a in ((T))", 2, ok),
        ("T | where a in (((T)))", 3, ok),
        ("T | where a in ((T) | take 1)", 2, ok),
        ("T | where a in ((T), 1)", 0, ok),
        ("T | where a in ((T) (U))", 0, paren(19)),
        ("T | where a in ((1))", 0, ok),
        // One source: a lone name or call that ends at the `)`.
        ("T | where a in (b]", 1, paren(17)),
        ("T | where a in (b, c]", 0, paren(20)),
        ("T | where a in (f(1))", 1, ok),
        ("T | where a in (f(1) + 1)", 0, ok),
        ("T | where a in (range)", 1, ok),
        ("T | where a in (range + 1)", 0, ok),
        ("T | where a in (print 1)", 1, ok),
        ("T | where a in (dynamic([1]))", 0, ok),
        ("T | where a in (true)", 0, ok),
        // `toscalar(T)` is a value that holds a table.
        ("T | where a in (toscalar(T))", 1, ok),
        // As a function's argument, a group that can be a value is one.
        ("f((T))", 0, ok),
        ("f(((T)))", 0, ok),
        ("f((g(1)))", 0, ok),
        ("f((['a b']))", 0, ok),
        // More than a name or a call, however many `(` stand before it (#5450).
        ("f(((a) | count))", 2, ok),
        ("f((((a)) | count))", 3, ok),
        ("f((((g(1)) | count)))", 3, ok),
        ("f(((a) | count), 1)", 2, ok),
        ("f(1, ((['a b']) | count))", 2, ok),
        // Still being typed: a pipe after the name makes the group a table.
        ("f((T | ", 1, Some((6, "expected an operator"))),
        ("f(((T) | ", 2, Some((8, "expected an operator"))),
        ("f((T | count))", 1, ok),
        ("f((print 1))", 1, ok),
    ] {
        let (found, first) = tables_and_error(source);
        let first = first.as_ref().map(|(at, message)| (*at, message.as_str()));
        assert_eq!((found, first), (tables, error), "{source}");
    }
}

/// Kusto's three levels of comparisons, each used once, and the `*` of each
/// (#5346). Verdicts are Microsoft's own parser's.
#[test]
fn comparisons_have_three_levels() {
    for good in [
        "s has 'x' == true",
        "s contains 'x' == false",
        "a > 4 == false",
        "a == b < c",
        "a < b != c",
        "a < b has c",
        "a has b < c",
        "a =~ b in (true)",
        "a < b between (1 .. 2)",
        "s matches regex 'x' != true",
        "a : b < c == d : e",
        "a has b < c =~ d == e has f < g : h",
        "* has 'x' == true",
        "* == 1 < 2",
        "a == * has 'x'",
        "1 + * has 'x'",
        "2 * * matches regex 'x'",
        "a in (* == 2)",
        "a has b + c has d",
        "a has b * c : d",
        "a has -b * c matches regex 'x'",
    ] {
        let source = format!("T | where {good}");
        assert_eq!(errors(&source), Vec::<String>::new(), "{good}");
    }
    for bad in [
        "a == b == c",
        "a < b < c",
        "a <> b == c",
        "a has b has c",
        "a has b =~ c",
        "a has b : c",
        "a has -b has c",
        "a has b.c has d",
        "a < b + c < d",
        "a : b : c",
        "a == b in (1)",
        "a in (1) == true",
        "a in (1) has b",
        "a between (1 .. 2) == true",
        "* == 'x' == true",
        "* < 2",
        "* in ('x')",
        "a == * == 2",
        "a : * == 2",
        "1 + * == 2",
        "2 * * == 2",
        "- * has 'x'",
        "- * == 'x'",
    ] {
        assert_ne!(
            errors(&format!("T | where {bad}")),
            Vec::<String>::new(),
            "{bad}"
        );
    }
}

/// What the proof takes on trust of the texts the grammar asks about: each
/// question answers as its contract says.
#[test]
fn the_trusted_reads_of_a_text_are_as_stated() {
    use super::{expr, plain, reserved, tabular};

    for text in ["", "a", "_", "A9_z", "has"] {
        assert!(plain(text), "{text}");
    }
    for text in ["top-nested", "!has", "a b", "é", "a.b", "a\u{ff3f}"] {
        assert!(!plain(text), "{text}");
    }
    assert!(reserved::same("kind", "kind") && reserved::same("", ""));
    for other in ["Kind", "kin", "kinds", ""] {
        assert!(!reserved::same(other, "kind"), "{other}");
    }
    assert!(expr::literal_of("long(1)", "long") && expr::literal_of("long(", "long"));
    for other in [
        "long",
        "long (1)",
        "longer(1)",
        "Long(1)",
        "int(1)",
        "(long(1)",
        "",
    ] {
        assert!(!expr::literal_of(other, "long"), "{other}");
    }
    let scopes = ["cluster", "database", "workspace", "app", "arg", "adx"];
    for scope in scopes {
        for name in [
            scope.to_owned(),
            format!("['{scope}']"),
            format!("[\"{scope}\"]"),
        ] {
            assert!(tabular::is_scope(&name), "{name}");
            assert_eq!(tabular::is_cluster(&name), scope == "cluster", "{name}");
        }
    }
    for other in ["Cluster", "clusters", "table", "'cluster'x", ""] {
        assert!(
            !tabular::is_scope(other) && !tabular::is_cluster(other),
            "{other}"
        );
    }
    // `g::scalar_type`: no list holds the empty text.
    assert!(!reserved::is_type("", false) && !reserved::is_type("", true));
    // `g::one_line`: of the strings we read, a `"` or `'` one closes at a line break.
    for text in [
        "",
        "a\nb",
        "'a b'",
        "\"a\"",
        "```a\nb```",
        "@'ab'",
        "h'a\nb'",
    ] {
        assert!(super::one_line(text), "{text:?}");
    }
    for text in ["'a\nb'", "'a\rb'", "\"a\nb\"", "\"\r"] {
        assert!(!super::one_line(text), "{text:?}");
    }
}
