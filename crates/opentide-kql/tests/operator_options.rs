//! The options of KQL's tabular operators, held as Kusto holds them (#3439):
//! each query below was run through the KQL oracle (scripts/engine/oracles),
//! which accepts the ones with no expected error and rejects the others. An option's name, and most values, are exact; a `hint.*` value and
//! a boolean are not.

use opentide_core::codes;
use opentide_kql::{Dialect, analyze};

const TABLE: &str = r#"let T = datatable(A:string, N:long, d:dynamic)["a",1,dynamic([])];"#;

/// A query over `T`, and the start of the one error Kusto's rejection makes
/// (empty where it accepts the query).
const CASES: &[(&str, &str)] = &[
    ("T | join kind=inner (T) on A", ""),
    (
        "T | join kind=INNER (T) on A",
        "`INNER` is not a value of `join kind`",
    ),
    (
        "T | join kind=Inner (T) on A",
        "`Inner` is not a value of `join kind`",
    ),
    (
        "T | join kind=bogus (T) on A",
        "`bogus` is not a value of `join kind`",
    ),
    (
        "T | join KIND=inner (T) on A",
        "`KIND` is not an option of `join`",
    ),
    (
        "T | join bogus=inner (T) on A",
        "`bogus` is not an option of `join`",
    ),
    ("T | join kind=leftantisemi (T) on A", ""),
    ("T | join kind=anti (T) on A", ""),
    ("T | join hint.strategy=shuffle (T) on A", ""),
    ("T | join hint.strategy=SHUFFLE (T) on A", ""),
    ("T | join hint.strategy=auto (T) on A", ""),
    ("T | join hint.strategy=centralized (T) on A", ""),
    (
        "T | join hint.strategy=bogus (T) on A",
        "`bogus` is not a value of `join hint.strategy`",
    ),
    ("T | join hint.remote=local (T) on A", ""),
    ("T | join hint.remote=Right (T) on A", ""),
    (
        "T | join hint.remote=bogus (T) on A",
        "`bogus` is not a value of `join hint.remote`",
    ),
    ("T | join hint.num_partitions=4 (T) on A", ""),
    (
        "T | join hint.num_partitions=x (T) on A",
        "`join hint.num_partitions` takes a whole number, not `x`",
    ),
    ("T | join hint.shufflekey=A (T) on A", ""),
    (
        "T | join HINT.STRATEGY=shuffle (T) on A",
        "KQL syntax error: expected `on`",
    ),
    ("T | lookup kind=leftouter (T) on A", ""),
    (
        "T | lookup kind=LeftOuter (T) on A",
        "`LeftOuter` is not a value of `lookup kind`",
    ),
    (
        "T | lookup kind=bogus (T) on A",
        "`bogus` is not a value of `lookup kind`",
    ),
    (
        "T | lookup bogus=1 (T) on A",
        "`bogus` is not an option of `lookup`",
    ),
    ("T | lookup hint.remote=bogus (T) on A", ""),
    ("union kind=outer T, T", ""),
    (
        "union kind=OUTER T, T",
        "`OUTER` is not a value of `union kind`",
    ),
    (
        "union kind=bogus T, T",
        "`bogus` is not a value of `union kind`",
    ),
    ("union withsource=S T, T", ""),
    ("union with_source=S T, T", ""),
    (
        "union WITHSOURCE=S T, T",
        "`WITHSOURCE` is not an option of `union`",
    ),
    ("union isfuzzy=true T", ""),
    ("union isfuzzy=TRUE T", ""),
    (
        "union isfuzzy=1 T",
        "`union isfuzzy` takes `true` or `false`, not `1`",
    ),
    (
        "union isfuzzy=bogus T",
        "`union isfuzzy` takes `true` or `false`, not `bogus`",
    ),
    ("union best_effort=true T", ""),
    ("union hint.concurrency=4 T", ""),
    ("union hint.concurrency=Auto T", ""),
    (
        "union hint.concurrency=bogus T",
        "`bogus` is not a value of `union hint.concurrency`",
    ),
    ("union hint.spread=local T", ""),
    // Where a hint takes a number, any number with its sign against it, as
    // the KQL oracle (scripts/engine/oracles) gives; not a timespan, a string
    // or a real without its leading digit.
    ("union hint.concurrency=-1 T", ""),
    ("union hint.concurrency=1.5 T", ""),
    ("union hint.concurrency=1e3 T", ""),
    ("union hint.spread=+2 T", ""),
    ("union hint.spread=-0x1F T", ""),
    (
        "union hint.concurrency=3s T",
        "`3s` is not a value of `union hint.concurrency`",
    ),
    (
        "union hint.concurrency=\"3\" T",
        "`\"3\"` is not a value of `union hint.concurrency`",
    ),
    (
        "union hint.spread=bogus T",
        "`bogus` is not a value of `union hint.spread`",
    ),
    ("union hint.strategy=shuffle T", ""),
    ("union bogus=1 T", "`bogus` is not an option of `union`"),
    ("union __isFuzzy=true T", ""),
    ("T | summarize hint.strategy=shuffle count() by A", ""),
    ("T | summarize hint.strategy=SHUFFLE count() by A", ""),
    (
        "T | summarize hint.strategy=broadcast count() by A",
        "`broadcast` is not a value of `summarize hint.strategy`",
    ),
    ("T | summarize hint.num_partitions=4 count() by A", ""),
    (
        "T | summarize hint.num_partitions=x count() by A",
        "`summarize hint.num_partitions` takes a whole number, not `x`",
    ),
    // A sign against the number, and hexadecimal, Kusto takes; a sign apart
    // from it, a string or a timespan it does not (the parser takes no sign
    // apart from its number, nor a chart type of two words).
    ("T | summarize hint.num_partitions=-1 count() by A", ""),
    ("T | summarize hint.num_partitions=+2 count() by A", ""),
    ("T | summarize hint.num_partitions=0x10 count() by A", ""),
    (
        "T | summarize hint.num_partitions=0x count() by A",
        "`summarize hint.num_partitions` takes a whole number, not `0x`",
    ),
    (
        "T | summarize hint.num_partitions=- 3 count() by A",
        "KQL syntax error: expected an option value",
    ),
    (
        "T | summarize hint.num_partitions=\"3\" count() by A",
        "`summarize hint.num_partitions` takes a whole number, not `\"3\"`",
    ),
    (
        "T | summarize hint.num_partitions=3s count() by A",
        "`summarize hint.num_partitions` takes a whole number, not `3s`",
    ),
    (
        "T | union isfuzzy=-true T",
        "KQL syntax error: expected an option value",
    ),
    ("T | render 3D chart", "KQL syntax error: expected a name"),
    ("T | summarize hint.shufflekey=A count() by A", ""),
    // A value in brackets is a column, and few options take one (#5512).
    ("T | summarize hint.shufflekey=['A'] count() by A", ""),
    ("T | join hint.shufflekey=['A'] (T) on A", ""),
    ("T | join hint.pass_filters_column=['A'] (T) on A", ""),
    (
        "T | scan with_match_id=['m n'] with (step s: true;) | project ['m n']",
        "",
    ),
    (
        "T | make-graph A --> A | graph-mark-components with_component_id=['c d'] | graph-to-table nodes | project ['c d']",
        "",
    ),
    ("T | mv-expand with_itemindex=['i j'] d", ""),
    ("T | union withsource=['s t'] T", ""),
    ("T | union with_source=['s t'] T", ""),
    ("T | serialize with_step_name=['s t']", ""),
    ("T | make-graph A --> A with_node_id=['n d']", ""),
    (
        "T | make-graph A --> A | graph-to-table nodes with_node_id=['n d']",
        "",
    ),
    (
        "T | make-graph A --> A | graph-to-table edges with_source_id=['s d'] with_target_id=['t d']",
        "",
    ),
    ("T | partition hint.strategy=['native'] by A (take 1)", ""),
    ("externaldata (a:int)['x'] with (format=['csv'])", ""),
    (
        "T | join kind=['inner'] (T) on A",
        "`['inner']` is a column, and `kind` takes none",
    ),
    (
        "T | render barchart kind=['stacked']",
        "`['stacked']` is a column, and `kind` takes none",
    ),
    (
        "T | search kind=['case_sensitive'] 'x'",
        "KQL syntax error: expected `default`",
    ),
    (
        "T | search isfuzzy=['true'] 'x'",
        "`['true']` is a column, and `isfuzzy` takes none",
    ),
    (
        "T | join isfuzzy=['true'] (T) on A",
        "`isfuzzy` is not an option of `join`",
    ),
    (
        "T | getschema kind=['csl']",
        "`['csl']` is a column, and `kind` takes none",
    ),
    (
        "T | make-graph A --> A | graph-mark-components kind=['weak']",
        "`['weak']` is a column, and `kind` takes none",
    ),
    (
        "T | take hint.remote=[\"auto\"] 1",
        "`[\"auto\"]` is a column, and `hint.remote` takes none",
    ),
    (
        "T | summarize hint.remote=['auto'] count() by A",
        "`['auto']` is a column, and `hint.remote` takes none",
    ),
    (
        "T | extend x = d['k'] | take hint.strategy=['auto'] 1",
        "`['auto']` is a column, and `hint.strategy` takes none",
    ),
    (
        "externaldata foo=1 (a:int)['x']",
        "`foo` is not an option of `externaldata`",
    ),
    (
        "externaldata flags=1 (a:int)['x']",
        "`flags` is not an option of `externaldata`",
    ),
    (
        "externaldata (a:int)['x'] with (format=-1)",
        "KQL syntax error: expected a name, a string or a number with no sign",
    ),
    // A keyword as a value is one mistake and one error: what the option takes.
    (
        "T | join kind=relaxed T on A",
        "`relaxed` is not a value of `join kind`: it takes one of",
    ),
    (
        "union isfuzzy=where T",
        "`union isfuzzy` takes `true` or `false`, not `where`",
    ),
    (
        "T | mv-expand kind=long d",
        "`long` is not a value of `mv-expand kind`",
    ),
    (
        "T | getschema kind=where",
        "KQL syntax error: `where` is a keyword of KQL and no value of an option",
    ),
    // Where the option names a column, brackets make it one.
    (
        "T | summarize hint.shufflekey=long count() by A",
        "KQL syntax error: `long` is a keyword; to use it as a name, bracket it as ['long']",
    ),
    (
        "T | mv-expand with_itemindex=long d",
        "KQL syntax error: `long` is a keyword; to use it as a name, bracket it as ['long']",
    ),
    (
        "T | project-away time*",
        "KQL syntax error: `time` is a keyword of KQL and starts no pattern",
    ),
    (
        "externaldata format=1 (a:int)['x']",
        "`format` is not an option of `externaldata`",
    ),
    (
        "externaldata foo=['a'] (a:int)['x']",
        "`foo` is not an option of `externaldata`",
    ),
    (
        "externaldata hint.foo=1 (a:int)['x']",
        "KQL syntax error: `hint.foo` is no hint Kusto knows",
    ),
    (
        "externaldata (a:int)['x'] with (kind=1)",
        "KQL syntax error: expected an option",
    ),
    (
        "T | join union T on A",
        "KQL syntax error: a `join` or a `lookup` takes `print`, `union`",
    ),
    (
        "T | lookup print A='a' on A",
        "KQL syntax error: a `join` or a `lookup` takes `print`, `union`",
    ),
    (
        "T | render timechart with (title=-1)",
        "KQL syntax error: expected a value with no sign",
    ),
    (
        "T | render timechart with (xmin=(1))",
        "KQL syntax error: expected a literal or a name",
    ),
    (
        "T | parse A with a:(x:long)",
        "KQL syntax error: expected a scalar type",
    ),
    (
        "T | mv-expand hint.foo=1 d",
        "KQL syntax error: `hint.foo` is no hint Kusto knows",
    ),
    (
        "externaldata kind=['csv'] (a:int)['x']",
        "`['csv']` is a column, and `kind` takes none",
    ),
    ("T | summarize hint.remote=auto count() by A", ""),
    ("T | distinct hint.strategy=broadcast A", ""),
    (
        "T | distinct hint.strategy=bogus A",
        "`bogus` is not a value of `distinct hint.strategy`",
    ),
    ("T | sort hint.strategy=splitBlock by A", ""),
    (
        "T | sort hint.strategy=bogus by A",
        "`bogus` is not a value of `sort hint.strategy`",
    ),
    ("T | order hint.strategy=multipleBlocks by A", ""),
    ("T | top hint.progressive_top=true 1 by A", ""),
    ("T | top 1 by A", ""),
    ("T | partition hint.strategy=shuffle by A (take 1)", ""),
    ("T | evaluate hint.distribution=per_node bag_unpack(d)", ""),
    (
        "T | evaluate hint.distribution=bogus bag_unpack(d)",
        "`bogus` is not a value of `evaluate hint.distribution`",
    ),
    ("T | evaluate hint.remote=local bag_unpack(d)", ""),
    (
        "T | evaluate hint.remote=bogus bag_unpack(d)",
        "`bogus` is not a value of `evaluate hint.remote`",
    ),
    (r#"T | search kind=case_sensitive "x""#, ""),
    (
        r#"T | search kind=bogus "x""#,
        "KQL syntax error: expected `default`, `case_insensitive` or `case_sensitive`",
    ),
    ("T | parse kind=regex A with x:string", ""),
    (
        "T | parse kind=REGEX A with x:string",
        "`REGEX` is not a value of `parse kind`",
    ),
    (
        "T | parse kind=bogus A with x:string",
        "`bogus` is not a value of `parse kind`",
    ),
    ("T | parse flags=Ui A with x:string", ""),
    ("T | parse kind=regex flags=bogus A with x:string", ""),
    (
        "T | parse KIND=regex A with x:string",
        "`KIND` is not an option of `parse`",
    ),
    ("T | parse-where kind=relaxed A with x:string", ""),
    (
        "T | parse-where kind=bogus A with x:string",
        "`bogus` is not a value of `parse-where kind`",
    ),
    ("T | mv-expand kind=array d", ""),
    (
        "T | mv-expand kind=bogus d",
        "`bogus` is not a value of `mv-expand kind`",
    ),
    (
        "T | mv-expand kind=Bag d",
        "`Bag` is not a value of `mv-expand kind`",
    ),
    ("T | mv-expand bagexpansion=array d", ""),
    (
        "T | mv-expand bagexpansion=bogus d",
        "`bogus` is not a value of `mv-expand bagexpansion`",
    ),
    ("T | mv-expand with_itemindex=i d", ""),
    (
        "T | mv-apply with_itemindex=i d to typeof(long) on (take 1)",
        "",
    ),
    ("T | make-series kind=nonempty count() on N step 1", ""),
    (
        "T | make-series kind=bogus count() on N step 1",
        "`bogus` is not a value of `make-series kind`",
    ),
    (
        "T | make-series kind=NONEMPTY count() on N step 1",
        "`NONEMPTY` is not a value of `make-series kind`",
    ),
    ("T | reduce kind=source by A", ""),
    (
        "T | reduce kind=bogus by A",
        "`bogus` is not a value of `reduce kind`",
    ),
    (r#"T | reduce by A with threshold=0.1, characters="x""#, ""),
    ("T | scan kind=full with (step s: true;)", ""),
    (
        "T | scan kind=bogus with (step s: true;)",
        "`bogus` is not a value of `scan kind`",
    ),
    ("T | scan with_match_id=m with (step s: true;)", ""),
    ("T | render timechart", ""),
    (
        "T | render TIMECHART",
        "`TIMECHART` is not a chart type of `render`",
    ),
    (
        "T | render bogus",
        "`bogus` is not a chart type of `render`",
    ),
    ("T | render 3Dchart", ""),
    ("T | render card", ""),
    ("T | render map", "`map` is not a chart type of `render`"),
    ("T | render ladderchart", ""),
    ("T | render sankey", ""),
    ("T | render timechart kind=stacked", ""),
    (
        "T | render timechart kind=bogus",
        "`bogus` is not a value of `render kind`",
    ),
    // The check of `render` finds something before the option: the error stays.
    (
        "T | render timechart kind=by",
        "`by` is not a value of `render kind`",
    ),
    (
        "T | render timechart accumulate=by",
        "`render accumulate` takes `true` or `false`, not `by`",
    ),
    ("T | render timechart accumulate=true", ""),
    (
        "T | render timechart accumulate=bogus",
        "`render accumulate` takes `true` or `false`, not `bogus`",
    ),
    (r#"T | render timechart title="x""#, ""),
    (
        r#"T | render timechart with (kind=stacked100, title="x", legend=hidden, xaxis=log, yaxis=linear, ysplit=panels, ymin=0, ymax=1, xmin=0, xmax=1, xtitle="a", ytitle="b", xcolumn=A, ycolumns=N, series=A, accumulate=true)"#,
        "",
    ),
    (
        "T | render timechart with (kind=bogus)",
        "`bogus` is not a value of `render kind`",
    ),
    (
        "T | render timechart with (legend=Visible)",
        "`Visible` is not a value of `render legend`",
    ),
    (
        "T | render timechart with (bogus=1)",
        "`bogus` is not a property of `render`",
    ),
    (
        "T | render timechart with (KIND=stacked)",
        "`KIND` is not a property of `render`",
    ),
    ("T | render anomalychart with (anomalycolumns=N)", ""),
    (
        "T | render timechart with (accumulate=1)",
        "`render accumulate` takes `true` or `false`, not `1`",
    ),
    ("T | join (T) on $left.A == $right.A", ""),
    (
        "T | join (T) on $LEFT.A == $right.A",
        "`$LEFT` is not a side of a join: write `$left` or `$right`",
    ),
    (
        "T | join (T) on $left.A == $Right.A",
        "`$Right` is not a side of a join: write `$left` or `$right`",
    ),
    (
        "T | join (T) on $bogus.A == $right.A",
        "`$bogus` is not a side of a join: write `$left` or `$right`",
    ),
    ("T | lookup (T) on $left.A == $right.A", ""),
    (
        "T | lookup (T) on $Left.A == $right.A",
        "`$Left` is not a side of a join: write `$left` or `$right`",
    ),
    ("T | as hint.materialized=true X", ""),
    ("T | getschema kind=csl", ""),
    ("T | sample-distinct 1 of A", ""),
    (r#"find withsource=S in (T) where A == "a""#, ""),
    (r#"find kind=bogus in (T) where A == "a""#, ""),
    (
        "T | join kind=inner kind=leftouter (T) on A",
        "`kind` is given twice: an option is given once",
    ),
    (
        "union kind=inner kind=outer T",
        "`kind` is given twice: an option is given once",
    ),
    (
        "union withsource=a withsource=b T",
        "`withsource` is given twice: an option is given once",
    ),
    (
        "T | lookup kind=inner kind=inner (T) on A",
        "`kind` is given twice: an option is given once",
    ),
    (
        "T | summarize hint.strategy=shuffle hint.strategy=shuffle count() by A",
        "`hint.strategy` is given twice: an option is given once",
    ),
    (
        "T | parse kind=regex kind=simple A with x:string",
        "`kind` is given twice: an option is given once",
    ),
    (
        "T | mv-expand kind=bag kind=array d",
        "`kind` is given twice: an option is given once",
    ),
    (
        "T | render timechart with (kind=stacked, kind=stacked)",
        "`kind` is given twice: an option is given once",
    ),
    (
        "T | render timechart with (ycolumns=N, ycolumns=N)",
        "`ycolumns` is given twice: an option is given once",
    ),
    ("T | reduce kind=source by A with kind=source", ""),
    // A list with commas: the KQL oracle (scripts/engine/oracles) reports a
    // second one, another option between them or not; not `externaldata`'s.
    (
        "T | reduce by A with threshold=0.1, threshold=0.2",
        "`threshold` is given twice: an option is given once",
    ),
    (
        "T | reduce by A with threshold=0.1, characters=\".\", threshold=0.2",
        "`threshold` is given twice: an option is given once",
    ),
    (
        "T | parse-kv A as (a:string) with (pair_delimiter=',', pair_delimiter=';')",
        "`pair_delimiter` is given twice: an option is given once",
    ),
    (
        "T | parse-kv A as (a:string) with (pair_delimiter=',', kv_delimiter='=', pair_delimiter=';')",
        "`pair_delimiter` is given twice: an option is given once",
    ),
    (
        "externaldata(A:long)[\"https://example.com/a.csv\"] with (format=\"csv\", format=\"json\")",
        "",
    ),
    (
        "T | evaluate hint.remote=auto hint.remote=auto bag_unpack(d)",
        "`hint.remote` is given twice: an option is given once",
    ),
    (
        "T | top hint.progressive_top=true hint.progressive_top=true 1 by A",
        "",
    ),
    (
        "T | partition hint.strategy=shuffle hint.strategy=shuffle by A (take 1)",
        "`hint.strategy` is given twice: an option is given once",
    ),
    (
        "T | make-series kind=nonempty kind=nonempty count() on N step 1",
        "`kind` is given twice: an option is given once",
    ),
    (
        "T | sort hint.strategy=splitBlock hint.strategy=splitBlock by A",
        "`hint.strategy` is given twice: an option is given once",
    ),
    (
        "T | summarize hint.shufflekey=A hint.shufflekey=N count() by A, N",
        "",
    ),
];

fn parse_errors(query: &str) -> Vec<(String, Option<String>)> {
    analyze(&format!("{TABLE} {query}"), Dialect::Sentinel)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == codes::KQL_PARSE_ERROR)
        .map(|d| (d.message, d.suggestion))
        .collect()
}

#[test]
fn operator_options_are_held_as_kusto_holds_them() {
    let mut failures = Vec::new();
    for (query, expected) in CASES {
        let found = parse_errors(query);
        let ok = if expected.is_empty() {
            found.is_empty()
        } else {
            found.len() == 1 && found[0].0.starts_with(expected)
        };
        if !ok {
            failures.push(format!(
                "{query}\n  expected {expected:?}\n  found {found:?}"
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The options before the columns of `externaldata`: Kusto's parser takes each
/// of these, and no other.
#[test]
fn externaldata_takes_the_options_kustos_parser_takes() {
    for name in [
        "__crossCluster",
        "__crossDB",
        "__id",
        "__isFuzzy",
        "__noWithSource",
        "__packedColumn",
        "__sourceColumnIndex",
        "bagexpansion",
        "bin_legacy",
        "cycles",
        "decodeblocks",
        "expandoutput",
        "force_remote",
        "hint.remote",
        "isfuzzy",
        "kind",
        "with_itemindex",
        "with_match_id",
        "with_source",
        "with_step_name",
        "withsource",
    ] {
        let query = format!("externaldata {name}=1 (a:int)['x']");
        assert_eq!(parse_errors(&query), [], "{query}");
    }
}

/// The fix each error offers: the spelling when only the case differs, else
/// the closest name or value.
#[test]
fn an_option_in_another_case_or_misspelt_offers_its_spelling() {
    for (query, message, fix) in [
        (
            "T | join kind=Inner (T) on A",
            "`Inner` is not a value of `join kind`: it takes one of `innerunique`, `inner`, `leftouter`, `rightouter`, `fullouter`, `leftsemi`, `rightsemi`, `leftanti`, `anti`, `leftantisemi`, `rightanti`, `rightantisemi`; KQL names are case-sensitive: did you mean 'inner'?",
            Some("inner"),
        ),
        (
            "T | join KIND=inner (T) on A",
            "`KIND` is not an option of `join`; KQL names are case-sensitive: did you mean 'kind'?",
            Some("kind"),
        ),
        (
            "T | lookup kind=leftoutr (T) on A",
            "`leftoutr` is not a value of `lookup kind`: it takes `leftouter` or `inner`",
            Some("leftouter"),
        ),
        (
            "union withsorce=S T",
            "`withsorce` is not an option of `union`",
            Some("withsource"),
        ),
        (
            "T | make-series kind=bogus count() on N step 1",
            "`bogus` is not a value of `make-series kind`: it takes `nonempty`",
            None,
        ),
        (
            "T | render Timechart",
            "`Timechart` is not a chart type of `render`: it takes one of `table`, `list`, `barchart`, `piechart`, `ladderchart`, `timechart`, `linechart`, `anomalychart`, `pivotchart`, `areachart`, `stackedareachart`, `scatterchart`, `timepivot`, `columnchart`, `timeline`, `3Dchart`, `card`, `treemap`, `plotly`, `graph`, `sankey`; KQL names are case-sensitive: did you mean 'timechart'?",
            Some("timechart"),
        ),
        (
            "T | render timechart with (ytitel=\"x\")",
            "`ytitel` is not a property of `render`",
            Some("ytitle"),
        ),
        (
            "T | join (T) on $Left.A == $right.A",
            "`$Left` is not a side of a join: write `$left` or `$right`; KQL names are case-sensitive: did you mean '$left'?",
            Some("$left"),
        ),
        (
            "union isfuzzy=yes T",
            "`union isfuzzy` takes `true` or `false`, not `yes`",
            None,
        ),
        (
            "T | summarize hint.num_partitions=1.5 count() by A",
            "`summarize hint.num_partitions` takes a whole number, not `1.5`",
            None,
        ),
        (
            "T | join kind=inner kind=leftouter (T) on A",
            "`kind` is given twice: an option is given once",
            None,
        ),
    ] {
        assert_eq!(
            parse_errors(query),
            [(message.to_string(), fix.map(str::to_string))],
            "{query}"
        );
    }
}

/// `3Dchart` is two words to the lexer and one chart type to `render`.
#[test]
fn render_3dchart_is_a_chart_type() {
    assert_eq!(parse_errors("T | render 3Dchart"), []);
    assert_eq!(parse_errors("T | render 3Dchart with (kind=stacked)"), []);
}

/// Each wrong option of an operator is an error of its own: the error one
/// option's value gets does not take the place of another's, whether that one
/// is a value the parser refused too or what the option takes.
#[test]
fn each_wrong_option_of_an_operator_is_reported() {
    let message = |name: &str| format!("`bogus` is not a value of `join {name}`: it takes ");
    let found = parse_errors("T | join kind=bogus hint.strategy=bogus hint.remote=bogus (T) on A");
    let starts: Vec<&str> = found.iter().map(|(message, _)| message.as_str()).collect();
    assert_eq!(found.len(), 3, "{starts:?}");
    for (error, name) in found.iter().zip(["kind", "hint.strategy", "hint.remote"]) {
        assert!(error.0.starts_with(&message(name)), "{name}: {error:?}");
    }
    let found = parse_errors("T | join kind=bogus hint.num_partitions=x (T) on A");
    assert_eq!(found.len(), 2, "{found:?}");
    assert!(found[0].0.starts_with(&message("kind")), "{found:?}");
    assert_eq!(
        found[1].0,
        "`join hint.num_partitions` takes a whole number, not `x`"
    );
}
