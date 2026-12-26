//! SPL forms from deployed detections that the grammar must accept, and the
//! faults next to them it must still reject (opentidehq/language-server#117).

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]

use opentide_core::codes;
use opentide_spl::SyntaxKind as K;
use opentide_spl::analyze;
use opentide_spl::syntax::{MAX_DEPTH, parse};

fn parse_errors(src: &str) -> usize {
    analyze(src)
        .diagnostics
        .iter()
        .filter(|d| d.code == codes::SPL_PARSE_ERROR)
        .count()
}

fn assert_parses(forms: &[&str]) {
    let failing: Vec<&str> = forms
        .iter()
        .copied()
        .filter(|src| parse_errors(src) > 0)
        .collect();
    assert!(failing.is_empty(), "should parse: {failing:#?}");
}

fn assert_rejected(faults: &[&str]) {
    let accepted: Vec<&str> = faults
        .iter()
        .copied()
        .filter(|src| parse_errors(src) == 0)
        .collect();
    assert!(
        accepted.is_empty(),
        "should be a syntax error: {accepted:#?}"
    );
}

/// #120: search clauses and comments.
#[test]
fn search_clauses_parse() {
    assert_parses(&[
        "index=a TERM(EventID=4688)",
        "`m` TERM(user=)",
        "index=a TERM(TERMSRV/*)",
        "index=a (TERM(N1*) OR TERM(N2*)) CASE(Admin)",
        "| tstats count where index=a by PREFIX(src=)",
        "| tstats count where index=a by _time PREFIX(dst=) span=1s",
        "index=a TERM(EventID=4688",
        "index=a TERM(\"a-b\"\n| stats count",
        "index=a TERM(\"a b\") TERM(x",
        "index=a \"http_request.user_agent\"=x",
        "index=a | search \"{}.Id\"=\"x\"",
        "index=a earliest=-1h@h latest=now",
        "index=a earliest=-15m@m latest=now()",
        "_index_earliest=-7m@m _index_latest=@m",
        "index=a app IN (\"a\" \"b\")",
        "index=a app IN (\"a\", \"b\")",
        "index=a version=2.0.0",
        "index=a host=S-RC*",
        "index=a domain_rank=-1",
        "index=a user=svc-x",
        "index=a alert.attack-time=x",
        "index=a severity >= 2 AND x!=y",
        "\"Accepted\" index=a",
        "NOT `m` index=a",
        "`m` NOT title=\"a - *\" status=new",
        "| tstats count as c, values(tag) as tag where index=a earliest=-1h by _time span=1h",
        "index=a [| inputlookup t.csv | fields x]",
        "index=a and or not",
    ]);
}

#[test]
fn search_clause_faults_are_rejected() {
    assert_rejected(&[
        "index=a (TERM(EventID=4688)",
        "index=a app IN (\"a\" \"b\"",
        "index=a OR",
        "OR index=a",
        "index=a AND OR b=1",
        "index=a NOT",
        "index=a (x=1",
        "index=a x=1)",
        // Splunk: "Comparator '=' is missing a term on the right hand side".
        "| tstats count where index=a PREFIX(src=) by host",
    ]);
}

#[test]
fn comments_span_lines_and_take_any_backtick_run() {
    assert_parses(&[
        "index=a\n``` multi\nline ```\n| stats count",
        "index=a ```` four ```\n| stats count",
        "index=a ``````\n| stats count",
        "index=a | join host ``` why ``` [| search index=b]",
        "index=a ``` `m` is not expanded here ```",
    ]);
    // The comment ends at the first run of three backticks.
    assert_rejected(&[
        "index=a ``` unclosed\n| stats count",
        "index=a (\n``` multi\nline ```\n| stats count",
    ]);
}

/// Reserving `AND`, `OR` and `NOT` must not break commands that take them.
#[test]
fn reserved_booleans_are_arguments() {
    assert_parses(&[
        "| metasearch index=a OR index=b",
        "| metasearch NOT index=a",
        "| metasearch index=a AND sourcetype=b",
        "| mpreview index=a OR index=b",
        "| eventcount index=a OR index=b",
        "| metadata type=hosts index=a OR index=b",
        "| searchtxn t max_terms=10 a OR b",
        "index=a | bogus a OR b",
        "index=a | bogus NOT b",
    ]);
}

/// #135: with no leading `|`, Splunk runs the text as `search <text>`, so a
/// leading word is a search term. After a `|` it is a command.
#[test]
fn leading_bare_word_is_a_search_term_and_piped_word_a_command() {
    for src in [
        "index=main | bogus foo=bar",
        "| bogus foo=bar",
        "index=a [bogus x]",
    ] {
        let r = analyze(src);
        assert!(
            r.diagnostics
                .iter()
                .any(|d| d.code == codes::SPL_UNKNOWN_COMMAND),
            "{src}: {:?}",
            r.diagnostics
        );
    }
    for src in [
        "bogus foo=bar",
        "error",
        "index",
        "tstats",
        "makeresults count=5",
    ] {
        let r = analyze(src);
        assert!(
            !r.diagnostics
                .iter()
                .any(|d| d.code == codes::SPL_UNKNOWN_COMMAND || d.code == codes::SPL_PARSE_ERROR),
            "{src}: {:?}",
            r.diagnostics
        );
    }
    // Splunk: "Unknown search command 'index'".
    assert_rejected(&["| index=a", "| index=a sourcetype=b | stats count"]);
}

/// #135: what Splunk 10.6.1's parser accepts with no arguments, and the
/// trailing empty stage it ignores.
#[test]
fn argumentless_commands_and_a_trailing_pipe_parse() {
    assert_parses(&[
        "index=a | where",
        "index=a | search",
        "index=a | fields",
        "index=a | fields -",
        "index=a | eventstats",
        "index=a | streamstats",
        "index=a | sistats",
        "index=a | stats",
        "index=a | lookup",
        "| inputlookup",
        "index=a [| inputlookup]",
        "index=a | head",
        "index=a | spath",
        "index=a | fillnull",
        "index=a | tojson",
        "index=a | where | stats count",
        "index=a | stats count |",
        "index=a ```c``` |",
        "search |",
        "| makeresults |",
        "tstats count where index=a by sourcetype",
    ]);
}

/// #135: what Splunk 10.6.1's parser rejects with no arguments, and an empty
/// stage anywhere but last.
#[test]
fn argumentless_commands_splunk_rejects() {
    let commands = [
        "chart",
        "timechart",
        "sichart",
        "sitimechart",
        "geostats",
        "foreach",
        "outputlookup",
        "sort",
        "rename",
        "dedup",
        "table",
        "eval",
        "rex",
        "mvexpand",
        "join",
        "append",
        "top",
        "rare",
        "transaction",
        "bin",
        "tstats",
        "makemv",
    ];
    let faults: Vec<String> = commands.iter().map(|c| format!("index=a | {c}")).collect();
    assert_rejected(&faults.iter().map(String::as_str).collect::<Vec<_>>());
    // Catalog commands without a rule of their own that Splunk rejects bare.
    let catalog = [
        "metadata",
        "from",
        "rest",
        "inputcsv",
        "gentimes",
        "mstats",
        "savedsearch",
        "multisearch",
        "set",
        "xyseries",
        "contingency",
        "mvcombine",
        "sitop",
        "sirare",
        "timewrap",
        "regex",
        "replace",
        "setfields",
        "fieldformat",
        "nomv",
        "strcat",
        "bucket",
        "rangemap",
        "iplocation",
        "fromjson",
        "appendcols",
        "appendpipe",
        "selfjoin",
        "return",
        "map",
        "concurrency",
        "script",
        "mcollect",
        "accum",
        "analyzefields",
        "arules",
        "autoregress",
        "cofilter",
        "delta",
        "gauge",
        "trendline",
        "typeahead",
    ];
    let faults: Vec<String> = catalog.iter().map(|c| format!("index=a | {c}")).collect();
    assert_rejected(&faults.iter().map(String::as_str).collect::<Vec<_>>());
    // ... and the ones it runs with defaults.
    assert_parses(&[
        "index=a | reverse",
        "index=a | addtotals",
        "index=a | transpose",
        "index=a | filldown",
        "index=a | tail",
        "| makeresults",
        "| eventcount",
        "index=a | append [search b]",
        "index=a | top user",
        "index=a | bin _time",
        "index=a | geostats count",
    ]);
    assert_rejected(&[
        // Splunk: "At least one data field must be specified."
        "index=a | geostats by x",
        "| geostats latfield=lat longfield=lon by x",
        "index=a | | stats count",
        "| | stats count",
        "index=a [search b |]",
        "| makeresults | inputlookup",
        "index=a TERM(a)) AND b",
        "index=a (a OR b",
    ]);
}

/// #121: eval and where expressions.
#[test]
fn eval_expressions_parse() {
    assert_parses(&[
        "index=a | eval k=a.\"-\".b",
        "index=a | eval k = \"x\" . b",
        "index=a | eval s=case(x>1, 1, true(), 0)",
        "index=a | eval s=if(x, false(), null())",
        "index=a | eval s=if(x like \"a%\", 1, 0)",
        "index=a | where x like \"a%\"",
        "index=a | where like(x, \"a%\") OR x LIKE \"b%\"",
        "index=a | eval \"a.b\"='c.d'",
        "index=a | eval {f}=v",
        "index=a | eval x=mvindex('a{}.b', 0)",
        "index=a | eval x=a*2, y=-abs(z), w=a%2",
        "index=a | eval x=Processes.user",
        "index=a | eval s=case(\n    x>1, 1,\n    true(), 0)",
        "index=a | eval x=if(!match(a, \"-\") AND isnotnull(b), 1, 0)",
        "index=a | where isnull(x) AND NOT y!=2",
        "index=a | where n > $threshold$",
        "index=a | where NOT [| inputlookup t.csv | fields x]",
        "index=a | join x [| eval <<FIELD>>=mvdedup('<<FIELD>>')]",
        "index=a | join x [| eval r<<MATCHSTR>>=lower('<<FIELD>>')]",
        "index=a | join x [| eval y=\"<<FIELD>>=\".mvjoin('<<FIELD>>', \" | \")]",
    ]);
}

#[test]
fn eval_expression_faults_are_rejected() {
    assert_rejected(&[
        "index=a | eval k=a.",
        "index=a | eval k=.a",
        "index=a | eval x=a*",
        "index=a | eval x=*",
        "index=a | eval {f=v",
        "index=a | eval x=true(",
        "index=a | where x like",
        "index=a | eval \"a.b\"=",
        "index=a | eval x=!",
    ]);
}

/// #122: field names, wildcards and command arguments.
#[test]
fn command_arguments_parse() {
    assert_parses(&[
        "index=a | rename a as b",
        "index=a | rename DNS.* as *",
        "index=a | rename a AS b, c As d,\n| eval x=1",
        "index=a | rename IsOutlier(x) as o, f, as g",
        "| tstats count where index=a by PREFIX(dst=) | rename dst= as dest, *= as *",
        "index=a | rename a.$date as d",
        "index=a | stats values(*) as * by user",
        "index=a | stats earliest(_time) as \"earliest\"",
        "index=a | stats count, dc(x) as y BY a, , b",
        "index=a | stats values(*) as *,\n| eval x=1",
        "index=a | lookup t ip as src OUTPUT x",
        "index=a | lookup t ip AS src OUTPUTNEW x AS y, z",
        "index=a | lookup t-include.csv ip OUTPUT x",
        "index=a | lookup local=t t a as b OUTPUTNEW\n| stats count",
        "index=a | eventstats dc(src) as c by user",
        "index=a | eventstats values(dns_*) as dns_* by dest",
        "index=a | eventstats min(eval(if(t==\"a\", _time, null()))) as e",
        "index=a | fillnull value=\"-\" a, b",
        "index=a | fillnull a value=-1",
        "index=a | fillnull",
        "index=a | foreach * [ eval <<FIELD>>=mvdedup(<<FIELD>>) ]",
        "index=a | foreach user* [| eval r<<MATCHSTR>>=lower('<<FIELD>>') ]",
        "index=a | foreach a, b mode=multifield [ eval <<FIELD>>=1 ]",
        "| tstats count, values(a) as a\n    values(b) as b fillnull_value=\"-\" from datamodel=X.Y where index=a by _time host span=1h",
        "| tstats count from datamodel=\"Web\" by _time PREFIX(dst=) span=1s",
        "index=a | sort -lt limit=0",
        "index=a | sort 0 host _time",
        "index=a | sort limit=0 + src, _time",
        "index=a | sort - et limit=0",
        "index=a | sort num(x) desc",
        "index=a | tojson * output_field=j",
        "index=a | tojson fill_null=true a, b* output_field=j",
        "index=a | spath a{}",
        "index=a | spath input=x path=a{}.b output=y",
        "index=a | spath path={}",
        "index=a | rex mode=sed field=x \"s/a/b/g\"",
        "index=a | rex field=x max_match=0 \"(?<y>.)\"",
        "index=a | rex field=x, \"(?<y>.)\"",
        "index=a | streamstats window=1 current=f values(_time) as t by user",
        "index=a | streamstats count by user reset_on_change=true",
        "index=a | streamstats time_window=3h count by user",
        "index=a | streamstats count by src reset_after=\"(\"action==\\\"success\\\"\")\"",
        "index=a | fields a{}.b",
        "index=a | fields InsightData{}.Details{}.Name",
        "index=a | fields alert.attack-time",
        "index=a | fields a, , b",
        "index=a | table a, \"b c\", d*",
        "index=a | join type=left k [ search index=b | fields k ]",
        "index=a | join type=left a, b [ search index=b ]",
        "index=a | mvexpand a{}",
        "index=a | mvexpand x limit=10",
        "index=a | mvexpand(x)",
        "| inputlookup append=t t where (x=\"a\" OR x=\"b\") AND y <= 60",
        "index=a | outputlookup append=true t-x.csv",
        "| rest /services/data/indexes count=0",
        "index=a | convert timeformat=\"%Y\" ctime(_time) AS t",
        "index=a | fromjson x prefix=y_",
        "index=a | timechart span=1h count by host limit=0 useother=f",
        "index=a | chart count over a by b",
        "index=a | stats values(PREFIX(dpt=)) as p",
        "index=a | dedup host user keepempty=true sortby -_time",
        "index=a | bin _time span=1h",
        "index=a | top limit=10 x by y showperc=f",
        "index=a | regex _raw!=\"a\"",
        "index=a | strcat a \"-\" b c",
        "index=a | makemv delim=\",\" allowempty=t x",
        "index=a | iplocation src",
    ]);
}

#[test]
fn command_argument_faults_are_rejected() {
    assert_rejected(&[
        "index=a | rename a as",
        "index=a | rename a b",
        "index=a | lookup t",
        "index=a | lookup t a OUTPUT x AS",
        "index=a | stats values(",
        "index=a | stats count by",
        "index=a | eventstats dc(src as c",
        "index=a | foreach * eval x=1",
        "index=a | sort",
        "index=a | rex field=x",
        "index=a | join type=left k",
        "index=a | mvexpand",
        "| makeresults | inputlookup",
        "index=a | lookup local=t",
    ]);
}

#[test]
fn known_command_arguments_never_make_an_unknown_command() {
    let r = analyze(
        "index=a | bin _time span=1h | xyseries a b c | metasearch index=a OR index=b NOT c | notacommand x",
    );
    let unknown: Vec<&str> = r
        .diagnostics
        .iter()
        .filter(|d| d.code == codes::SPL_UNKNOWN_COMMAND)
        .map(|d| d.message.as_str())
        .collect();
    assert_eq!(
        unknown,
        [
            "'notacommand' is not a command opentide knows; if an app on the search head provides it, set `spl_unknown_command = \"info\"` under `[queries.codes]` in lint.toml"
        ],
        "{r:?}",
        r = r.diagnostics
    );
}

#[test]
fn keywords_highlight_whatever_their_case() {
    let src = "index=a | lookup t ip AS src OUTPUT x | rename a as b | stats count BY h";
    let r = analyze(src);
    let keywords: Vec<&str> = r
        .tokens
        .iter()
        .filter(|t| t.capture == "keyword")
        .map(|t| &src[t.span.start..t.span.end])
        .collect();
    for word in ["lookup", "AS", "OUTPUT", "rename", "as", "stats", "BY"] {
        assert!(
            keywords.contains(&word),
            "{word} not a keyword: {keywords:?}"
        );
    }
}

/// chart and timechart end in an optional `where` clause.
#[test]
fn chart_where_clause_parses() {
    assert_parses(&[
        "index=a | timechart count by host where count > 10",
        "index=a | timechart span=1h count by host where count < 5",
        "index=a | chart count by host where count > 10",
        "index=a | timechart count by host where max in top5",
        "index=a | timechart count by host where sum(x) notin bottom10",
    ]);
    // Splunk's parser accepts a dangling comparison (`where count >`), so
    // only a clause with nothing after `where` is a fault here.
    assert_rejected(&[
        "index=a | timechart count by host where",
        "index=a | stats count by host where count > 10",
    ]);
}

/// A macro may stand for a field, table or aggregate, and a quoted name
/// for a by-field, wherever a dedicated rule replaced argument_list.
#[test]
fn macros_and_quoted_names_in_command_rules() {
    assert_parses(&[
        "index=a | spath `m`",
        "index=a | fillnull value=0 `m`",
        "index=a | tojson `m`",
        "| inputlookup `m` where x=1",
        "index=a | outputlookup `m`",
        "index=a | foreach `m` [eval x=1]",
        "index=a | eventstats count by `m`",
        "index=a | timechart `m` count",
        "index=a | timechart count by \"Source IP\"",
        "index=a | eventstats count by \"Source IP\"",
        "index=a | chart count over \"a b\"",
        "index=a | stats count by x `m`",
        "index=a | table `m`",
        "index=a | fields `m`",
        "index=a | dedup `m`",
        "index=a | lookup `m` x",
        "| tstats `m` count where index=a by host",
        "index=a | spath input=x [search a]",
        "index=a | timechart count by x [search a]",
        "index=a | outputlookup t x=(a,b)",
    ]);
}

#[test]
fn inputlookup_options_and_geostats_without_aggregates() {
    assert_parses(&[
        "| inputlookup t.csv max=10",
        "| inputlookup t start=0 max=10",
        "| inputlookup t append=true",
        "| inputlookup t [search a]",
        "| geostats latfield=lat longfield=lon",
        "index=a | geostats count by x",
    ]);
}

/// PREFIX() is valid in tstats aggregates and `by`, not in `where`.
#[test]
fn prefix_belongs_to_aggregates_and_by() {
    assert_parses(&[
        "| tstats count values(PREFIX(x=)) as p where index=a by _time PREFIX(dst=) span=1s",
    ]);
    assert_rejected(&["| tstats count where index=a PREFIX(src=) by host"]);
}

/// #136: Splunk 10.6.1 parses `==`, `<>`, `=>`, `=<` and `!~` in a search
/// (they never match; that is a lint, not a syntax error), and rejects them
/// in `tstats ... where`.
#[test]
fn loose_comparisons_parse_in_searches() {
    assert_parses(&[
        "index=a status==200",
        "index=a status==\"200\" code<>404 bytes=>10 bytes=<99 user!~admin",
        "index=a status == 200 NOT code <> 404",
        "index=a dGVzdA==",
        "index=a ==200",
        "index=a x=a==b",
        "index=a *==*",
        "index=a | search status==200 OR code<>404",
        "index=a [search status!~200 | fields status]",
        "| inputlookup t.csv where a==1 b<>2",
        "| tstats count where index=a sourcetype=~x by host",
        "index=a | where status==200",
    ]);
    assert_rejected(&[
        "| tstats count where index=a sourcetype==x by host",
        "| tstats count where index=a sourcetype <> x by host",
        "| tstats count where index=a sourcetype=>x",
        "| tstats count where index=a sourcetype=<x",
        "| tstats count where index=a sourcetype!~x",
    ]);
}

/// Splunk ends a stage at a `|` outside quotes, comments, macros and `[ ]`,
/// whatever parentheses are open.
#[test]
fn a_pipe_ends_the_stage_inside_open_parentheses() {
    assert_parses(&[
        "index=a TERM(\"x\" | eval y=1",
        "index=a TERM(x | stats count",
        "index=a TERM(x|stats count",
        "index=a TERM(\"x|y\") | stats count",
        "index=a ([search b | fields x] OR c)",
        "index=a x=\"a|b\" ```c|d``` `m(\"e|f\")` | stats count",
    ]);
    // Splunk: "Unknown search command 'y'".
    assert_rejected(&["index=a TERM(x|y)", "index=a CASE(x|y) | stats count"]);
}

/// #4030: forms of ESCU's detection searches that Splunk 10.6.1.1's own
/// parser accepts (`search/parser`, `parse_only=t`), and the faults next to
/// them.
#[test]
fn escu_forms_splunk_parses() {
    assert_parses(&[
        // mstats has tstats's shape: metric globs, `as` globs, `where`, `by`.
        "| mstats avg(tcp.*) as tcp.* avg(udp.*) as udp.* where `kubernetes_metrics` AND earliest=-1h by k8s.cluster.name span=10s",
        "index=a | join type=left key [ mstats avg(tcp.*) as avg_tcp.* where `m` by key span=10s ]",
        "| mstats prestats=t avg(_value) WHERE metric_name=\"cpu.*\" AND index=m span=1m",
        "| mstats rate(_value) prestats=t WHERE index=m by host",
        // A `-` glued to an eval's field name is part of it, and a stats
        // argument reads that field.
        "| eval -time = _time",
        "| eval a=1, -time = _time, b=2",
        "| stats min(-time) as firstTime max(-time) as lastTime",
        "| stats min(-a_b1) as lo",
        // A parenthesis glued to an alias is part of its name.
        "| stats values(aceFlags) as aceFlags(inheritance) values(x) as y by user",
        "| stats values(eval(if(OperationType==\"%%14675\",AttributeValue,null))) as old_value",
        // A search's `IN` list may end in a comma.
        "index=a x IN (\"a*\", \"b*\", )",
        "index=a x IN (\"a*\",\n  \"b*\",\n)",
        // transaction's start and end filters.
        "| transaction host startswith=event=\"post_request\" endswith=event=\"create_user\"",
        "| transaction ObjectDN startswith=(EventCode=5137) endswith=(EventCode=5141) maxspan=1h",
        "| transaction host startswith=\"login\" endswith=eval(x>1)",
    ]);
    assert_rejected(&[
        "| mstats",
        "| mstats avg(tcp.*) as",
        "| eval - time = _time",
        "| eval -time == _time",
        "| stats values(a) as a (b)",
        "| stats values(a) as a(b",
        "index=a x IN (\"a\",,)",
        "index=a x IN (,)",
        "| where x IN (\"a\",)",
        "| transaction host startswith=",
        "| transaction host startswith=(EventCode=5137",
    ]);
}

/// #4030, the rest of ESCU's forms: each was run through Splunk 10.6.1's own
/// parser (`POST /services/search/parser`, `parse_only=true`), and the ones
/// here are the ones it accepts. The faults beside them are what it refuses
/// (its message in the comment), which the grammar still refuses.
#[test]
fn escu_forms_splunk_parses_the_rest() {
    assert_parses(&[
        // A quote that a backslash escapes belongs to its word; the word goes on.
        r#"index=a kubernetes.io/last-applied-configuration=*\"privileged\":true*"#,
        r#"index=a a=\"x"#,
        r#"index=a \"x\" b"#,
        r#"index=a a=x\\\"y"#,
        r#"index=a (a=x\"y OR b=z)"#,
        r#"index=a a=x\"y | stats count by a"#,
        r#"| tstats count where index=a a=x\"y by host"#,
        // A field name with a `/` in it, in a `by` clause and elsewhere.
        "index=a | stats count by userAgent verb requestObject.metadata.kubectl.kubernetes.io/last-applied",
        "index=a | stats count by a/b, c",
        "index=a | stats values(a/b) as x by c",
        "index=a | table a/b c",
        "index=a | sort - a/b",
        "index=a | rename a/b as c/d",
        "index=a | timechart count by a/b",
        // A search's `IN` list may start with a comma, as it may end in one.
        r#"index=a ScriptBlockText IN (,"*auth *","*req *",) AND b=c"#,
        // A number with no digit before its point, where an operand starts.
        "| where a >= 10 AND .25 > (success/failure)",
        "| where a < .25",
        "| eval x=.25+1, y=round(.5, 1), z=-.5",
        "| eval x=a.25",
        // tstats's options may come before its first `by` field.
        "| tstats count where index=a by span=1h _time",
        "| tstats count where index=a by span=1h _time host",
        "| tstats count where index=a by span=1h, _time",
        "| tstats count where index=a by prestats=t _time",
        // convert's key is a wildcard pattern.
        "index=a | convert ctime(*ttime)",
        "index=a | convert ctime(*)",
        "index=a | convert ctime(a*) none(foo*bar) num(_time)",
        // A `*` after the key's `)` is not the key's: a quoted key is an expression.
        "index=a | convert ctime(\"_time\") num(a*)",
        "index=a | convert timeformat=\"%H\" ctime(*time)",
        // Empty parentheses glued to a wildcard are part of the term.
        "index=a Processes.process=*GetCurrent()*",
        "index=a a=*GetCurrent()",
        "index=a *GetCurrent()*",
        "index=a a=*foo()bar* b=c",
        "| tstats count where index=a (x=*System* OR x=*GetCurrent()*) by host",
        // stats reads a name that starts with a point.
        "index=a | stats values(.process_hash) as process_hash",
        "index=a | stats values(.a.b) dc(.c) by d",
        // A comma between the terms of a group.
        r#"index=a (x = "defaults" y = "* read *", z = "*/Library*",)"#,
        r#"index=a ((a=b, c=d) OR e=f)"#,
        "| tstats count where index=a (a=b, c=d) by host",
        // A single quote that closes nothing is part of the field name.
        "| makeresults | fields - count'",
        "| makeresults | fields count' x",
        "| makeresults | table a'",
    ]);
    assert_rejected(&[
        // "Unbalanced quotes": `\\` is a pair, and the `"` after it opens a string.
        r#"index=a a=x\\"y"#,
        r#"index=a \\""#,
        // Splunk's `where` and `eval` take no `\"` outside a string ("The operator
        // at '\"y' is invalid", "The expression is malformed").
        r#"| where a=x\"y"#,
        r#"| eval z=a\"b"#,
        // "The number . is invalid", "The number 0.25.5 is invalid".
        "| eval x=.",
        "| eval x=.a",
        "| eval x=.25.5",
        "| eval x=..5",
        // `stats` takes no option before its by fields ("The argument 'span=1h' is
        // invalid"), and tstats's `span` wants a field after it.
        "| stats count by span=1h _time",
        "| tstats count where index=a by span=1h",
        // "unbalanced parentheses": a parenthesis with something in it is a group.
        "index=a a=*Get(*",
        "index=a a=*x(y*",
        "index=a a=*x)y*",
        "index=a a=*(*",
        // "Comparator '=' has an invalid term on the left hand side: a=x,b".
        "index=a a=x,b=y",
        "index=a (a=b,",
        // `where` and `eval` take a list with no leading or trailing comma.
        r#"| where a IN (,"x")"#,
        r#"| where a IN ("x",)"#,
        r#"| eval b=if(a IN (,"x"),1,0)"#,
        r#"| where (a="x",)"#,
        r#"| eval z=(a="x",)"#,
        // "The conversion specifier is invalid. It must be convert_type(key)."
        "index=a | convert ctime(a b)",
        "index=a | convert ctime(*time as x",
    ]);
}

/// What `TERM(` and `CASE(` hold goes on to the first `)`, as Splunk 10.6.1 reads it (#5313).
#[test]
fn a_directive_holds_its_text_to_the_first_parenthesis() {
    assert_parses(&[
        "index=a TERM(a b)",
        "index=a TERM(a, b) c",
        "index=a CASE(a \"b) c\" d) e",
        "index=a TERM(a ( b)",
        "index=a TERM(a\\)b)",
        "index=a TERM(a\\\"b)",
        "index=a TERM(a `m` b)",
        "index=a TERM([search b] c)",
        "index=a TERM( [ search b ] )",
        "index=a (TERM(a b c))",
        "index=a TERM(a b",
        "index=a TERM(a b | stats count",
        "index=a x=TERM(a b) c",
        "index=a x=CASE(a",
        "index=a x!=TERM(a)",
        "index=a x IN (TERM(a), CASE(b c), d)",
        "| tstats count where TERM(a b) by PREFIX(c d)",
    ]);
    assert_rejected(&[
        "index=a TERM(a (b))",
        "index=a TERM(a f() b)",
        "index=a TERM(a] b)",
        "index=a TERM(a [search b)",
        "index=a (TERM(a b c)",
        "index=a x IN (TERM(a)",
    ]);
}

/// With no parenthesis that touches it `TERM` is a word like another, and `TERM (a)` is it and a
/// group.
#[test]
fn a_directive_touches_its_parenthesis() {
    assert_parses(&[
        "index=a TERM",
        "index=a CASE, b",
        "index=a TERM=5",
        "index=a TERM IN (5)",
        "index=a TERM OR b",
        "index=a TERM (a b)",
        "index=a x=TERM (a)",
        "index=a x=TERM",
    ]);
    assert_rejected(&["index=a x IN (TERM (a))", "index=a TERM (a"]);
}

/// Splunk refuses a list as the value of a comparison: "has an invalid term on the right hand
/// side" (#5313). After a loose operator the list is a group of its own.
#[test]
fn a_list_is_no_value_of_a_comparison() {
    let queries = [
        "index=a x=(b)",
        "index=a x!=(\"b\", \"c\")",
        "index=a x>=(5) d=1",
        "| search x=(b)",
        "| tstats count where x=(b) by d",
    ];
    for query in queries {
        let found: Vec<String> = analyze(query)
            .diagnostics
            .into_iter()
            .filter(|d| d.code == codes::SPL_PARSE_ERROR)
            .map(|d| d.message)
            .collect();
        assert!(
            matches!(found.as_slice(), [m] if m.contains("write `field IN (a, b)`")),
            "{query}: {found:#?}"
        );
    }
    assert_parses(&["index=a x IN (b)", "index=a x==(b)"]);
}

/// The first error of each shape a search refuses.
#[test]
fn a_search_says_what_is_missing() {
    for (query, says) in [
        ("AND a", "unexpected 'AND'"),
        ("a NOT", "expected a search term after `NOT`"),
        ("a NOT NOT AND b", "unexpected 'AND'"),
        ("a OR", "expected a search term"),
        ("a OR AND b", "unexpected 'AND'"),
        ("a ()", "expected a search term"),
        ("a (b", "never closed"),
        ("a IN b", "expected `(` after `IN`"),
        ("a IN ()", "expected a value"),
        ("a IN (b,, c)", "before ','"),
        ("IN (a)", "expected a field"),
        ("a=", "missing the value of the comparison"),
        ("a=IN", "missing the value of the comparison"),
        ("a=OR b", "missing the value of the comparison"),
        ("a=b,c", "a comma makes no list"),
        ("f()=1", "is no field"),
        ("a IN (f())", "a list takes no word"),
        ("a==b,c", "a comma makes no list"),
    ] {
        let found = analyze(query).diagnostics;
        let first = found
            .iter()
            .find(|d| d.code == codes::SPL_PARSE_ERROR)
            .map(|d| d.message.as_str());
        assert!(
            first.is_some_and(|m| m.contains(says)),
            "{query}: {first:?}"
        );
    }
    assert_parses(&[
        "a,b",
        "a=\"b\",\"c\"",
        "a=b, c",
        "a=b ,c",
        "(a=b,c)",
        "a IN (, b, c d,)",
        "| tstats count where by=1 by d",
    ]);
}

/// `index=[search ... | return $x]`: a subsearch is a value, and one of a list (#5313).
#[test]
fn a_subsearch_is_a_value() {
    assert_parses(&[
        "index=[search b | return $x]",
        "index=a x!=[search b] c",
        "index=a x>[search b],c=d",
        "index=a x==[search b]",
        "index=a x IN ([search b], c [search d],)",
        "| tstats count where a=[search b] by d",
    ]);
    assert_rejected(&["index=a x IN [search b]", "index=a x=[search b"]);
    let (root, _) = parse("x=[search b] y IN ([search c])");
    let values: Vec<_> = root
        .descendants()
        .filter(|n| n.kind() == K::SUBSEARCH)
        .filter_map(|n| n.parent())
        .map(|n| n.kind())
        .collect();
    assert_eq!(values, [K::FIELD_VALUE_RHS, K::VALUE_LIST]);
}

/// Empty parentheses that touch a word are part of it, and make it no field and no value of a list.
#[test]
fn a_word_may_end_in_empty_parentheses() {
    assert_parses(&[
        "f()",
        "a.b() c",
        "x=a-b()",
        "x=\"a\"()",
        "x=*f()5",
        "*f()*=5",
        "a.b()c=5",
        "f()==5",
        "x=f(),b=c",
        "x IN (a*b)",
    ]);
    assert_rejected(&[
        "f()=5",
        "f() IN (b)",
        "*f()!=5",
        "a.b()=5",
        "x IN (f())",
        "x IN (*f())",
        "x=f(),b",
        "x=*f(),b",
        "a.b(c)=d)",
    ]);
}

/// A comma that touches a value: a list where the value is a word, no matter after a value that ends
/// by itself.
#[test]
fn a_comma_after_a_value() {
    assert_parses(&[
        "x=TERM(a),b",
        "x==CASE(a),b",
        "x=[search a],b",
        "x=\"a\",y=\"b\"",
        "x=\"a\",y IN (b)",
        "x=\"a\",y==b",
        "(x='a',y='b')",
        "x='a' y='b'",
        "x='a', y='b'",
    ]);
    assert_rejected(&[
        "x=a,y=b",
        "x=\"a\",b",
        "x='a',y='b'",
        "x='a',y IN (b)",
        "a=x,f()",
        "x=TERM(a) y=b,c",
    ]);
}

/// `IN` is no value.
#[test]
fn in_is_no_value() {
    assert_parses(&["a=in", "a IN (in)", "a=\"IN\""]);
    assert_rejected(&[
        "a==IN",
        "==IN b",
        "a IN (IN)",
        "a IN (b, IN)",
        "a IN (IN, b)",
    ]);
}

/// The `by` of a `tstats` ends its terms, and is never an operand; before an operator it is a field.
#[test]
fn a_by_ends_the_where_of_a_tstats() {
    for terms in [
        "a=1 by d",
        "a=1 BY d",
        "a=1 by by d",
        "a=1 by=1 by d",
        "a=1 by IN (1) by d",
        "a=1 by<1 by d",
        "a=1 AND by=1 by d",
        "by=1 by d",
        "a=by by d",
        "(by) by d",
        "a==\"b\" by d",
    ] {
        let query = format!("| tstats count where {terms}");
        let (root, parsed) = parse(&query);
        assert!(parsed.errors.is_empty(), "{query}: {:?}", parsed.errors);
        assert_eq!(
            root.descendants()
                .filter(|n| n.kind() == K::BY_CLAUSE)
                .count(),
            1,
            "{query}"
        );
    }
    // After a loose operator too it is the clause, no value.
    let (root, _) = parse("| tstats count where a== by d");
    assert!(root.descendants().any(|n| n.kind() == K::BY_CLAUSE));
    assert_rejected(&[
        "| tstats count where by d",
        "| tstats count where a OR by d",
        "| tstats count where a AND BY d",
        "| tstats count where a NOT by d",
        "| tstats count where a= by d",
        "| tstats count where a OR by by d",
        "| tstats count where (a by b) by d",
    ]);
}

/// Splunk ends a directive at the first `)`, one of a search nested in it too.
#[test]
fn a_nested_search_with_parentheses_ends_a_directive() {
    let found = |query: &str| {
        analyze(query)
            .diagnostics
            .into_iter()
            .filter(|d| d.code == codes::SPL_PARSE_ERROR)
            .map(|d| d.message)
            .collect::<Vec<_>>()
    };
    for query in [
        "index=i TERM([search b IN (c)])",
        "index=i CASE(a [search f()] c)",
        "index=i TERM([search TERM(a)])",
        "index=i TERM([search b | eval x=lower(y)])",
    ] {
        let errors = found(query);
        assert!(
            matches!(errors.as_slice(), [m] if m.contains("the first `)`")),
            "{query}: {errors:?}"
        );
    }
    for query in [
        "index=i TERM([search b] c)",
        "index=i TERM([search \"b)\"] c)",
        "index=i TERM([search b\\)] c)",
        "index=i ([search b IN (c)])",
    ] {
        assert_eq!(found(query), [""; 0], "{query}");
    }
}

/// A list where a value should be is one error, whatever is in it.
#[test]
fn a_list_after_a_comparison_is_one_error() {
    for query in [
        "a=(b",
        "a=(b OR c)",
        "a=((b)) c",
        "a=(b=c)",
        "a=()",
        "a=(b [search c | head 1]) d",
        "[search a=(b] c",
    ] {
        let (_, parsed) = parse(query);
        assert_eq!(parsed.errors.len(), 1, "{query}: {:?}", parsed.errors);
        assert!(
            parsed.errors[0].message.contains("one value"),
            "{query}: {:?}",
            parsed.errors
        );
    }
}

/// The text of a directive is one node up to a macro or a search, and `IN` is a keyword.
#[test]
fn the_nodes_of_a_directive_and_of_in() {
    let texts = |query: &str| -> Vec<String> {
        let (root, _) = parse(query);
        root.descendants()
            .filter(|n| n.kind() == K::TERM_TEXT)
            .map(|n| n.text().to_string())
            .collect()
    };
    assert_eq!(texts("CASE(alpha beta \"c d\")"), ["alpha beta \"c d\""]);
    assert_eq!(texts("TERM(a b[search d]e)"), ["a b", "e"]);
    assert_eq!(texts("TERM(`m`)"), [""; 0]);
    let (root, _) = parse("a IN (b)");
    assert!(root.descendants_with_tokens().any(|e| e.kind() == K::IN_KW));
}

/// A group may be as deep as the limit says, and no deeper.
#[test]
fn a_group_is_as_deep_as_the_limit() {
    let nested = |n: usize| format!("{}a{}", "(".repeat(n), ")".repeat(n));
    let limit = MAX_DEPTH as usize;
    for (deep, parses) in [(limit, true), (limit + 1, false)] {
        assert_eq!(parse(&nested(deep)).1.errors.is_empty(), parses, "{deep}");
    }
}

/// `[ a==b ]` searches, as `[ a=b ]` does: neither word is a command.
#[test]
fn a_loose_comparison_starts_a_nested_search() {
    for query in ["x [ a==b ]", "x [ a=b ]", "x [ a<>b ]"] {
        let (root, _) = parse(query);
        let searches = root.descendants().filter(|n| n.kind() == K::BARE_SEARCH);
        assert_eq!(searches.count(), 2, "{query}");
    }
}

/// An escaped `)` does not end a directive, so the parenthesis before it is the one left open.
#[test]
fn an_escaped_parenthesis_closes_nothing() {
    let query = "index=a (TERM(a\\)b) c";
    let found = analyze(query).diagnostics;
    let error = found.iter().find(|d| d.code == codes::SPL_PARSE_ERROR);
    let error = error.expect("an error");
    assert!(error.message.contains("never closed"), "{error:?}");
    assert_eq!(error.range.start.character, 8, "{error:?}");
}

/// The errors the analysis gives for the syntax of a query.
fn syntax_errors(query: &str) -> Vec<String> {
    analyze(query)
        .diagnostics
        .into_iter()
        .filter(|d| d.code == codes::SPL_PARSE_ERROR)
        .map(|d| d.message)
        .collect()
}

/// In the `where` of a command a comma is a blank to Splunk 10.6.1, but not in a subsearch.
#[test]
fn a_comma_in_the_where_of_a_command() {
    for query in [
        "| tstats count where index=a,sourcetype=b by c",
        "| tstats count where a=1,x IN (b) by c",
        "| tstats count where a=1,by c",
        "| tstats count where a=1,,b=2 by c",
        "| tstats count where a=1,TERM(=b) by c",
        "| tstats count where a='x',b='y' by c",
        "| mstats avg(x) where index=a,b=c by d",
        "| inputlookup x where a=1,b=2",
        "| inputlookup x where a='1',b=2",
        "index=i [| tstats count where a=1,b by c]",
        "index=i [| tstats count where a=1, b=2 by c]",
        "index=i [| tstats count where a=\"1\",b=\"2\" by c]",
        "index=i [| tstats count where (a=1,b=2) by c]",
        "index=i [| tstats count where a=f(),b=2 by c]",
        "index=i [| tstats count where a=1,\"b\"=2 by c]",
        "index=i [| tstats count where a=1,,\"b\" IN (c) by d]",
    ] {
        assert_eq!(syntax_errors(query), [""; 0], "{query}");
    }
    for query in [
        "index=i [| tstats count where a=1,b=2 by c]",
        "index=i [| tstats count where a=1,x IN (b) by c]",
        "index=i [| tstats count where a=1,,b=2 by c]",
        "index=i [| tstats count where a='1',b=2 by c]",
        "index=i [| tstats count where a=x\\),b=2 by c]",
        "index=i [| inputlookup x where a=1,b=2]",
        "index=i a='x',,b='y'",
    ] {
        let errors = syntax_errors(query);
        assert!(
            matches!(errors.as_slice(), [m] if m.contains("a comma makes no list")),
            "{query}: {errors:?}"
        );
    }
}

/// Splunk 10.6.1 reads `,TERM(` as a word and a group, but in parentheses and in the `where` of a
/// command.
#[test]
fn a_directive_after_a_comma() {
    for query in [
        "index=i TERM(a),TERM(=b)",
        "index=i a ,TERM(=b)",
        "index=i ,TERM(=b)",
        "index=i a,CASE(a OR)",
        "index=i a,CASE(IN)",
        "index=i a,TERM(b",
        "index=i [search a,TERM(=b)]",
        "index=i [| tstats count where index=i,TERM(=b) by c]",
    ] {
        assert!(!syntax_errors(query).is_empty(), "{query}");
    }
    for query in [
        "index=i a,CASE(a (b))",
        "index=i a, TERM(=b)",
        "index=i (a,TERM(=b))",
        "index=i x IN (a,TERM(=c))",
        "index=i a,TERM(b),CASE(c)",
        "index=i a,TERM()",
        "index=i a,TERM=5",
        "| tstats count where a,TERM(=b) by c",
    ] {
        assert_eq!(syntax_errors(query), [""; 0], "{query}");
    }
    let (root, _) = parse("index=i TERM(a),TERM(b=c)");
    let count = |kind| root.descendants().filter(|n| n.kind() == kind).count();
    assert_eq!((count(K::TERM_CLAUSE), count(K::SEARCH_GROUP)), (1, 1));
}

/// The parenthesis a message names is the one Splunk means, where a directive hides it or not.
#[test]
fn a_parenthesis_after_a_comma_is_told() {
    let at = |query: &str| {
        analyze(query)
            .diagnostics
            .iter()
            .find(|d| d.message.contains("unbalanced"))
            .map(|d| d.range.start.character)
    };
    assert_eq!(at("index=i a,TERM(b"), Some(14));
    assert_eq!(at("index=i (a,TERM(b (c))) d)"), Some(22));
    assert_eq!(at("| tstats count where a,TERM(b (c)) d"), Some(33));
    assert_eq!(at("index=a TERM(a\\)b) (c"), Some(19));
    // A comment before the command's name, and a name no command starts with.
    assert_eq!(at("| ```c``` tstats count where a,TERM(b (c)) d"), Some(41));
    assert_eq!(at("tstats count where a,TERM(b"), Some(25));
    // In a subsearch the `where` around it says nothing.
    let nested = "| tstats count where [search a,TERM(b (c)) d) ] by e";
    assert_eq!(at(nested), Some(44));
}

/// `transaction` takes a search in parentheses, with all a search has.
#[test]
fn the_filter_of_a_transaction_is_a_search() {
    for query in [
        "index=i | transaction x startswith=(TERM(a.b))",
        "index=i | transaction x startswith=(a=TERM(b))",
        "index=i | transaction x startswith=(TERM(=b)) maxspan=5m",
        "index=i | transaction x endswith=(CASE(a b)) maxspan=5m",
        "index=i | transaction x STARTSWITH = (a OR TERM(=b))",
        "index=i | transaction x startswith=(x IN (a,b)) endswith=(\"c\")",
        "index=i | transaction x startswith=(a (b)) y | stats count by y",
        // Its `)` ends the search: what comes after is lexed as an option again.
        "index=i | transaction x startswith=(a) endswith=eval(b+c>1)",
    ] {
        assert_eq!(syntax_errors(query), [""; 0], "{query}");
    }
}

/// Nothing is said of a directive or a quoted list in a query that has a syntax error already.
#[test]
fn a_broken_query_has_its_own_error_alone() {
    for query in [
        "index=i TERM([search b IN (c)]) d=",
        "index=i a='x',b='y' d=",
    ] {
        let errors = syntax_errors(query);
        assert!(
            !errors
                .iter()
                .any(|m| m.contains("single quotes") || m.contains("the first `)`")),
            "{query}: {errors:?}"
        );
    }
}

/// Nested directives are read once, not once for each level, and a parenthesis is told once.
#[test]
fn nested_directives_are_told_once() {
    let query = format!(
        "index=i {}b IN (c){}",
        "TERM([search ".repeat(20),
        "])".repeat(20)
    );
    let errors = syntax_errors(&query);
    let early = errors.iter().filter(|m| m.contains("the first `)`"));
    assert_eq!(early.count(), 1, "{errors:?}");
}

/// Outside a search a name after an operator is a value, `PREFIX` too, and its parenthesis no
/// directive's.
#[test]
fn a_prefix_that_is_a_value_is_no_directive() {
    let (root, _) = parse("| tstats count x=PREFIX(a b)");
    assert!(!root.descendants().any(|n| n.kind() == K::TERM_TEXT));
}

/// Each of `faults` is one syntax error, at the text it names, which says what it should.
fn assert_one_error(faults: &[(&str, &str, &str)]) {
    for (query, at, says) in faults {
        let found: Vec<_> = analyze(query)
            .diagnostics
            .into_iter()
            .filter(|d| d.code == codes::SPL_PARSE_ERROR)
            .collect();
        let [error] = found.as_slice() else {
            panic!("{query}: {found:?}");
        };
        let (start, end) = (error.range.start, error.range.end);
        assert_eq!((start.line, end.line), (0, 0), "{query}");
        let span = query.get(start.character as usize..end.character as usize);
        assert_eq!(span, Some(*at), "{query}: {}", error.message);
        assert!(error.message.contains(says), "{query}: {}", error.message);
    }
}

/// Where an operand starts, Splunk reads one number as far as it goes (#5291).
#[test]
fn a_number_is_read_as_splunk_reads_it() {
    assert_parses(&[
        "| where a=1e5 OR b=1E+5 OR c=1.5e-3",
        "| where a=1. OR b=1.e5 OR c=.5 OR d=.5e3",
        "| where a=1e-400 AND b=1.7976931348623157e308",
        "| eval x=5.*2, y=5./2, z=5.+2, w=if(b=1.,1.,2.)",
        "| where a=5 .b OR a=5 . b OR a=5. .b OR a=1.5 .b OR a=(5).b",
        "| eval x=b.5, y=\"x\".5.5, z=\"x\"..5, w=b.5e3",
        "| where 5.=a",
        "| head 1. > 0",
        // No expression to Splunk, so it takes any of them.
        "| stats sum(abs(1.2.3)) count(len(5.b)) by host",
        "| stats count by host | rename count AS 1e",
    ]);
}

/// A number that is none is one token and one error, which names it (#5291).
#[test]
fn a_malformed_number_is_one_error() {
    let faults: Vec<(String, &str)> = [
        "1.2.3", "1..2", "5..", "1e", "1e+", "1ex", "1e5.5", "1e5e5", "5.e", "5.eb", ".5.5",
    ]
    .iter()
    .map(|number| (format!("| where a={number}"), *number))
    .collect();
    for (query, number) in &faults {
        let says = format!("`{number}` is no number: Splunk refuses the search");
        assert_one_error(&[(query, number, &says)]);
    }
    assert_one_error(&[
        (
            "| where a=1e309",
            "1e309",
            "`1e309` is too large for a number",
        ),
        ("| where a=1.8e308", "1.8e308", "is too large for a number"),
        (
            "| eval x=len(1.2.3)",
            "1.2.3",
            "The number 1.2.3 is invalid",
        ),
    ]);
}

/// Right after a number a point joins only what an operator may come before (#5291).
#[test]
fn a_join_right_after_a_number_says_how_to_write_it() {
    assert_one_error(&[
        ("| where a=5.b", "5", "write `5 . b` to join them"),
        ("| where a=5.\"x\"", "5", "write `5 . \"x\"` to join them"),
        ("| where a=5. b", "5", "write `5 . b` to join them"),
        ("| where a=5.(b)", "5", "write `5 . (...)` to join them"),
        (
            "| where a=5.len(b)",
            "5",
            "write `5 . len(...)` to join them",
        ),
        ("| where a=1.5.b", "1.5", "write `1.5 . b` to join them"),
        ("| where a=1e5.b", "1e5", "write `1e5 . b` to join them"),
    ]);
}

/// In an expression a name takes no `:`, and after a point only a whole number (#5291).
#[test]
fn a_name_splunk_refuses_in_an_expression() {
    // The name after a join is told how to be written too.
    let joined = analyze("| where a=5.b.0.c");
    let joined: Vec<_> = joined.diagnostics.iter().map(|d| &d.message).collect();
    assert!(
        joined.iter().any(|m| m.contains("write `5 . 'b.0.c'`")),
        "{joined:?}"
    );
    assert_one_error(&[
        ("| where a:b=1", "a:b", "write `'a:b'` for the field"),
        ("| eval a=b:c", "b:c", "write `'b:c'` for the field"),
        ("| where b.5.c=1", "b.5.c", "write `'b.5.c'` for the field"),
        ("| where b.1e=1", "b.1e", "`1e` is no number"),
        (
            "| where properties.targetResources.0.displayName.longer=1",
            "properties.targetResources.0.displayName.longer",
            "write `'properties.targetResources.0.displayName.longer'`",
        ),
        ("| stats count(eval(a:b=1))", "a:b", "write `'a:b'`"),
        (
            "| transaction a startswith=eval(a:b=1)",
            "a:b",
            "write `'a:b'`",
        ),
        ("| fieldformat a=tostring(a:b)", "a:b", "write `'a:b'`"),
    ]);
    assert_parses(&[
        "| where 'a:b'=1 OR a=\"b:c\"",
        "| eval a:b=1",
        "| stats sum(a:b) count(len(a:b)) max(abs(a:b)) by c",
        // `eval` is one in lower case alone.
        "| stats count(EVAL(a:b=1)) sum(Eval(1.2.3))",
        "| transaction a startswith=EVAL(a:b=1)",
        "| rename count(a:b) AS c",
        "| transaction a startswith=(a:b=1)",
        "| head a.b.5.6>1",
        "| where a.5 .c=1 OR a._5.c=1 OR a.00.5=1",
    ]);
}
