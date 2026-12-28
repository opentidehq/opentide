//! `join`, the lookups, `foreach`, `spath`, `tojson` and the commands of the catalog that have no
//! rule of their own: the verdict, the message and the place, each as Splunk 10.6.1 gives the
//! verdict, and the nodes that the grammar's proof does not speak of.

#![expect(clippy::expect_used, reason = "a test: a query is small")]

use opentide_spl::analyze;
use opentide_spl::syntax::parse;

/// The errors of `query`: each code, its message, and the text it marks.
fn errors(query: &str) -> Vec<(String, String, String)> {
    analyze(query)
        .diagnostics
        .into_iter()
        .filter(|d| d.severity == opentide_core::Severity::Error)
        .map(|d| {
            let at = |c: u32| usize::try_from(c).expect("a small query");
            let marked = query
                .get(at(d.range.start.character)..at(d.range.end.character))
                .expect("a range of the query");
            (d.code.clone(), d.message.clone(), marked.to_owned())
        })
        .collect()
}

fn assert_clean(queries: &[&str]) {
    for query in queries {
        assert_eq!(errors(query), [], "{query}");
    }
}

/// One error each: its code, a part of its message, and what it marks.
fn assert_refused(cases: &[(&str, &str, &str, &str)]) {
    for (query, code, message, marked) in cases {
        let found = errors(query);
        let first = found.first();
        assert!(
            first.is_some_and(|(c, m, at)| c == code && m.contains(message) && at == marked),
            "{query}: {found:#?}"
        );
    }
}

const PARSE: &str = "spl_parse_error";
const ARGUMENTS: &str = "spl_command_arguments";
const TYPES: &str = "spl_type_mismatch";
const OPERATOR: &str = "spl_search_operator";

/// The nodes of `query`, which parses clean: each kind and its text, without the blanks around it.
fn nodes(query: &str) -> Vec<(String, String)> {
    let (root, parsed) = parse(query);
    assert!(parsed.errors.is_empty(), "{query}: {:?}", parsed.errors);
    root.descendants()
        .map(|n| {
            (
                format!("{:?}", n.kind()),
                n.text().to_string().trim().to_owned(),
            )
        })
        .collect()
}

/// The texts of the nodes of `kind` in `query`.
fn texts(query: &str, kind: &str) -> Vec<String> {
    nodes(query)
        .into_iter()
        .filter(|(k, _)| k == kind)
        .map(|(_, text)| text)
        .collect()
}

#[test]
fn a_join_takes_a_dataset_for_its_subsearch() {
    for (query, dataset) in [
        ("index=a | join a lookup:users", "lookup:users"),
        ("index=a | join a inputlookup:t.csv", "inputlookup:t.csv"),
        ("index=a | join a savedsearch:x", "savedsearch:x"),
        ("index=a | join a datamodel:A.B", "datamodel:A.B"),
        // A string that touches the word is the dataset's name.
        ("index=a | join a datamodel:\"A.B\"", "datamodel:\"A.B\""),
        ("index=a | join a \"lookup:users\"", "\"lookup:users\""),
        ("index=a | join a \"savedsearch:x\"", "\"savedsearch:x\""),
        ("index=a | join lookup:users", "lookup:users"),
        ("index=a | join a lookup:users | head 1", "lookup:users"),
        ("index=a | join a `m` lookup:users", "lookup:users"),
    ] {
        assert_clean(&[query]);
        assert_eq!(texts(query, "JOIN_DATASET"), [dataset], "{query}");
    }
    assert_refused(&[
        // The type is in lower case, and one of four.
        (
            "index=a | join a LOOKUP:users",
            PARSE,
            "expected a subsearch",
            "",
        ),
        (
            "index=a | join a other:users",
            PARSE,
            "expected a subsearch",
            "",
        ),
        (
            "index=a | join a datamodel: \"A.B\"",
            PARSE,
            "unexpected '\"A.B\"'",
            "\"A.B\"",
        ),
        (
            "index=a | join a lookup:users b",
            PARSE,
            "unexpected 'b'",
            "b",
        ),
    ]);
}

#[test]
fn a_join_has_fields_before_its_source() {
    assert_clean(&[
        "| join true [search b]",
        "index=a | join false, true type=inner [search b]",
        "index=a | join type=left a, b [search index=b]",
        "index=a | join a, [search b]",
        "index=a | join \"a b\" c [search b]",
        "index=a | join max=0 sum(x) [search b]",
        "index=a | join a `m` [search b]",
    ]);
    // A parenthesis that touches a field's name is part of it.
    assert_eq!(
        texts(
            "index=a | join sum(x), count(y) [search b]",
            "FUNCTION_CALL"
        ),
        ["sum(x)", "count(y)"]
    );
    assert_eq!(
        texts("index=a | join \"a b\" [search b]", "STR"),
        ["\"a b\""]
    );
    // A macro may stand for the dataset too.
    for query in [
        "index=a | join `m`",
        "index=a | join a `m`",
        "index=a | join `m` a",
        "index=a | join `m` a, `n`",
    ] {
        assert_clean(&[query]);
        assert!(!texts(query, "MACRO_CALL").is_empty(), "{query}");
    }
    assert_refused(&[
        ("index=a | join", PARSE, "expected a subsearch", ""),
        ("index=a | join a", PARSE, "expected a subsearch", ""),
        (
            "index=a | join type=inner",
            PARSE,
            "expected a subsearch",
            "",
        ),
        // Splunk takes several subsearches.
        (
            "index=a | join a [search b] [search c]",
            PARSE,
            "unexpected '['",
            "[",
        ),
    ]);
}

#[test]
fn a_lookup_takes_commas_options_and_macros_anywhere() {
    assert_clean(&[
        "| lookup",
        "index=a | lookup | head 1",
        "index=a | lookup local=t, t a",
        "index=a | lookup , t, a, local=t",
        "index=a | lookup t , a",
        "index=a | lookup t, a, , b",
        "index=a | lookup t a, local=t, b output c, update=t d",
        "index=a | lookup t a output , b ,",
        "index=a | lookup t a output update=t b",
        "index=a | lookup t a outputnew b, c as d",
        "index=a | lookup t \"a b\" as c",
        "index=a | lookup \"t x\" a",
        "index=a | lookup t true as false output true",
        "index=a | lookup t a output",
        "index=a | lookup t a outputnew",
        // After `output` a field may be called so.
        "index=a | lookup t a output output",
        "index=a | lookup t a output outputnew",
    ]);
    // A macro may stand for the table, for the fields or for both, and so may a subsearch.
    assert_clean(&[
        "index=a | lookup `t`",
        "index=a | lookup `t` a output b",
        "index=a | lookup `t` output b",
        "index=a | lookup t `m`",
        "index=a | lookup t `m` output x",
        "index=a | lookup [search b]",
        "index=a | lookup [search b] a",
        "index=a | lookup t [search b]",
        "index=a | lookup t [search b] output x",
        "index=a | lookup t a output b, `m`, [search b]",
    ]);
    assert_eq!(
        texts("index=a | lookup t , a, local=t", "COMMAND_OPTION"),
        ["local=t"]
    );
}

#[test]
fn a_lookups_field_and_its_alias() {
    let query = "index=a | lookup t sum(x) as sum(y), b as `m` output c as \"d e\"";
    assert_eq!(
        texts(query, "LOOKUP_FIELD"),
        ["sum(x) as sum(y)", "b as `m`", "c as \"d e\""]
    );
    assert_eq!(
        texts(query, "LOOKUP_ALIAS"),
        ["as sum(y)", "as `m`", "as \"d e\""]
    );
    assert_eq!(texts(query, "FUNCTION_CALL"), ["sum(x)", "sum(y)"]);
    assert_eq!(texts(query, "MACRO_CALL"), ["`m`"]);
}

#[test]
fn a_lookup_needs_a_table_and_a_field() {
    assert_refused(&[
        (
            "index=a | lookup local=t",
            PARSE,
            "expected a lookup table",
            "",
        ),
        ("index=a | lookup t", PARSE, "expected a lookup field", ""),
        (
            "index=a | lookup t, local=t",
            PARSE,
            "expected a lookup field",
            "",
        ),
        (
            "index=a | lookup t output a",
            PARSE,
            "expected a lookup field",
            "output",
        ),
        (
            "index=a | lookup t a as",
            PARSE,
            "expected a name after `as`",
            "",
        ),
        (
            "index=a | lookup t a as ,",
            PARSE,
            "expected a name after `as`",
            ",",
        ),
        ("index=a | lookup =", PARSE, "unexpected '='", "="),
    ]);
}

#[test]
fn an_inputlookup_takes_commas_options_and_a_subsearch() {
    assert_clean(&[
        "| inputlookup [search b]",
        "| inputlookup max=1, t, start=1",
        "| inputlookup , t ,",
        "| inputlookup t max=1 start=0",
        "| inputlookup t append=t",
        "| inputlookup t [search b] where a=1",
        "| inputlookup `m`",
        "| inputlookup `m` where a=1",
        "| inputlookup t, max=1, where a=1",
        "| inputlookup t where a=1 OR b=\"x y\"",
        "| inputlookup t where NOT a=1",
        "| inputlookup t where true=false",
        "| inputlookup t where a=1 [search b]",
        // In its `where` a comma is a blank.
        "| inputlookup t where a=1, b=2",
    ]);
    assert_eq!(
        texts("| inputlookup t [search b] where a=1", "SUBSEARCH"),
        ["[search b]"]
    );
    assert_eq!(
        texts("| inputlookup t, max=1 where a=1", "SEARCH_EXPRESSION"),
        ["a=1"]
    );
    // Alone, it starts a search: the parser takes it there, and nowhere else.
    let (_, parsed) = parse("| inputlookup");
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    assert_refused(&[
        (
            "index=a | inputlookup",
            PARSE,
            "expected a lookup table",
            "",
        ),
        ("| inputlookup t where", PARSE, "expected a search term", ""),
        (
            "| inputlookup t where |head 1",
            PARSE,
            "expected a search term",
            "|",
        ),
        ("| inputlookup , t , x", PARSE, "unexpected 'x'", "x"),
        // `where` is no option.
        ("| inputlookup t where=1", PARSE, "unexpected '='", "="),
    ]);
}

#[test]
fn an_outputlookup_has_one_table_among_its_options() {
    assert_clean(&[
        "index=a | outputlookup t, append=t",
        "index=a | outputlookup append=t, t",
        "index=a | outputlookup [search b]",
        "index=a | outputlookup `m`",
        "index=a | outputlookup true",
        "index=a | outputlookup t.csv key_field=a",
        "index=a | outputlookup t.csv max=1",
    ]);
    assert_refused(&[
        (
            "index=a | outputlookup",
            PARSE,
            "expected a lookup table",
            "",
        ),
        (
            "index=a | outputlookup append=t",
            PARSE,
            "expected a lookup table",
            "",
        ),
    ]);
}

#[test]
fn a_foreach_takes_fields_calls_and_wildcards() {
    assert_clean(&[
        "index=a | foreach * [eval b=1]",
        "index=a | foreach a, b [eval c=1]",
        "index=a | foreach \"a b\" [eval c=1]",
        "index=a | foreach true false [eval c=1]",
        "index=a | foreach mode=multifield, a, [eval c=1]",
    ]);
    assert_eq!(
        texts(
            "index=a | foreach sum(a) count(*) [eval b=1]",
            "FUNCTION_CALL"
        ),
        ["sum(a)", "count(*)"]
    );
    assert_eq!(
        texts("index=a | foreach a* b* [eval b=1]", "GLOB"),
        ["a*", "b*"]
    );
    // A macro may stand for the fields, for the body or for both.
    assert_clean(&[
        "index=a | foreach `m`",
        "index=a | foreach a `m`",
        "index=a | foreach `m` a",
        "index=a | foreach `m` [eval b=1]",
        "index=a | foreach `m` a [eval b=1]",
    ]);
    assert_refused(&[
        ("index=a | foreach", PARSE, "expected a field", ""),
        (
            "index=a | foreach mode=json_array",
            PARSE,
            "expected a field",
            "",
        ),
        (
            "index=a | foreach mode=json_array [eval c=1]",
            PARSE,
            "expected a field",
            "[",
        ),
        (
            "index=a | foreach [eval c=1]",
            PARSE,
            "expected a field",
            "[",
        ),
        ("index=a | foreach a", PARSE, "expected a subsearch", ""),
        ("index=a | foreach a b", PARSE, "expected a subsearch", ""),
        ("index=a | foreach *", PARSE, "expected a subsearch", ""),
        (
            "index=a | foreach a [eval c=1] b",
            PARSE,
            "unexpected 'b'",
            "b",
        ),
    ]);
}

#[test]
fn an_spath_reads_a_table_a_macro_or_a_subsearch_as_its_path() {
    assert_clean(&[
        "index=a | spath",
        "index=a | spath true",
        "index=a | spath \"a b\"",
        "index=a | spath `m`",
        "index=a | spath [search b]",
        "index=a | spath ,a",
        "index=a | spath input=x, path=y",
        "index=a | spath path=a input=b",
    ]);
    assert_eq!(texts("index=a | spath `m`", "MACRO_CALL"), ["`m`"]);
    assert_refused(&[
        ("index=a | spath a, b", ARGUMENTS, "reads one path", "b"),
        ("index=a | spath =a", PARSE, "unexpected '='", "="),
    ]);
}

#[test]
fn a_tojson_writes_fields_and_their_types() {
    assert_clean(&[
        "index=a | tojson",
        "index=a | tojson true, false",
        "index=a | tojson auto()",
        "index=a | tojson auto(a), auto(b)",
        "index=a | tojson bool(true)",
        "index=a | tojson auto(\"a\") num(`m`)",
        "index=a | tojson fill_null=t default_type=num a, true(b)",
    ]);
    let query = "index=a | tojson auto(user*), num(`m`) str(\"a b\") auto(sum(x)) c*, \"d e\" `n`";
    assert_eq!(
        texts(query, "FUNCTION_CALL"),
        [
            "auto(user*)",
            "num(`m`)",
            "str(\"a b\")",
            "auto(sum(x))",
            "sum(x)"
        ]
    );
    assert_eq!(texts(query, "GLOB"), ["user*", "c*"]);
    assert_eq!(texts(query, "STR"), ["\"a b\"", "\"d e\""]);
    assert_eq!(texts(query, "MACRO_CALL"), ["`m`", "`n`"]);
    assert_refused(&[
        ("index=a | tojson auto(a b)", PARSE, "missing `)`", "b"),
        ("index=a | tojson auto(a", PARSE, "is never closed", "("),
        ("index=a | tojson (a)", PARSE, "unexpected '('", "("),
    ]);
}

#[test]
fn a_metasearch_reads_the_terms_of_a_search() {
    assert_clean(&[
        "| metasearch",
        "| metasearch | head 1",
        "| metasearch true",
        "| metasearch index=a OR (sourcetype=b NOT host=c)",
        "| metasearch TERM(a.b) \"x y\" a*",
        "| metasearch index=a [search b]",
    ]);
    let query = "| metasearch index=a OR (sourcetype=b NOT host=c)";
    assert_eq!(
        texts(query, "ARGUMENT_LIST"),
        ["index=a OR (sourcetype=b NOT host=c)"]
    );
    assert!(!texts(query, "SEARCH_EXPRESSION").is_empty());
    assert!(texts("| metasearch", "ARGUMENT_LIST").is_empty());
    assert_refused(&[
        ("| metasearch AND", PARSE, "unexpected 'AND'", "AND"),
        ("| metasearch a AND", PARSE, "expected a search term", ""),
        (
            "| metasearch NOT",
            PARSE,
            "expected a search term after `NOT`",
            "",
        ),
        // Its loose operators are a search's.
        (
            "| metasearch index=a a<>b",
            OPERATOR,
            "'<>' is not a search operator",
            "<>",
        ),
    ]);
}

#[test]
fn an_inputcsv_has_a_where_with_the_terms_of_a_search() {
    assert_clean(&[
        "| inputcsv t",
        "| inputcsv t where a=1",
        "| inputcsv t where a=1 b=2",
        "| inputcsv t where (a=1 OR b=2) c",
        "| inputcsv t max=1 where NOT a=1 OR b=2",
        "| inputcsv t where TERM(a.b) x=a*",
        // In its `where` a comma is a blank, as in `tstats`'.
        "| inputcsv t where a=1, b=2",
        "| inputcsv t where a=x,b=y",
        "index=a [| inputcsv t where a=x b=y]",
    ]);
    let query = "| inputcsv t where a=1 b=2";
    assert_eq!(texts(query, "SEARCH_EXPRESSION"), ["a=1 b=2"]);
    assert_eq!(texts(query, "ARGUMENT_LIST"), ["t where a=1 b=2"]);
    assert_refused(&[
        ("| inputcsv", PARSE, "needs arguments", ""),
        ("| inputcsv where a=1", PARSE, "unexpected 'where'", "where"),
        ("| inputcsv t where", PARSE, "expected a search term", ""),
        (
            "| inputcsv t where a==1",
            OPERATOR,
            "'==' is not a search operator",
            "==",
        ),
    ]);
    // In a subsearch the comma is in the value again.
    assert_refused(&[(
        "index=a [| inputcsv t where a=x,b=y]",
        PARSE,
        "in a subsearch a comma makes no list",
        ",",
    )]);
}

#[test]
fn a_fieldformat_has_one_assignment() {
    // What `eval` takes is read as `eval`'s.
    for query in [
        "index=a | fieldformat a=b",
        "index=a | fieldformat a=b+1",
        "index=a | fieldformat a.b=1",
        "index=a | fieldformat \"a b\"=1",
        "index=a | fieldformat <<FIELD>>=1",
        "index=a | fieldformat true=1",
        // It shows a condition as `True` or `False`: `eval` refuses one.
        "index=a | fieldformat a=b>1",
    ] {
        assert_clean(&[query]);
        assert_eq!(texts(query, "ASSIGNMENT").len(), 1, "{query}");
        assert!(texts(query, "FORMAT_ASSIGNMENT").is_empty(), "{query}");
    }
    // Else all that is before the `=` is one name.
    for (query, name) in [
        (
            "index=a | fieldformat sum(bytes)=tostring('sum(bytes)',\"commas\")",
            "sum(bytes)",
        ),
        ("index=a | fieldformat a-b=1", "a-b"),
        ("index=a | fieldformat my field=1", "my field"),
        ("index=a | fieldformat a b c=d", "a b c"),
        ("index=a | fieldformat a*=1", "a*"),
        ("index=a | fieldformat sum(a)=a>1", "sum(a)"),
        ("index=a | fieldformat $a$=1", "$a$"),
    ] {
        assert_clean(&[query]);
        assert_eq!(texts(query, "FORMAT_NAME"), [name], "{query}");
        assert_eq!(texts(query, "FORMAT_ASSIGNMENT").len(), 1, "{query}");
    }
    // A macro may lead it, and stand for any part of it.
    assert_clean(&[
        "index=a | fieldformat `m`",
        "index=a | fieldformat `m`=1",
        "index=a | fieldformat a=1 | head 1",
    ]);
    assert!(texts("index=a | fieldformat `m`", "FORMAT_ASSIGNMENT").is_empty());
}

#[test]
fn a_fieldformat_that_is_no_assignment_is_refused() {
    assert_refused(&[
        ("| fieldformat", PARSE, "expected a field name", ""),
        (
            "| fieldformat | head 1",
            PARSE,
            "expected a field name",
            "|",
        ),
        (
            "index=a | fieldformat =1",
            PARSE,
            "expected a field name",
            "=",
        ),
        ("index=a | fieldformat a", PARSE, "expected `=`", ""),
        ("index=a | fieldformat a b", PARSE, "expected `=`", ""),
        (
            "index=a | fieldformat a=",
            PARSE,
            "expected an expression",
            "",
        ),
        (
            "index=a | fieldformat a=1 b=2",
            PARSE,
            "unexpected 'b'",
            "b",
        ),
        (
            "index=a | fieldformat a=1, b=2",
            PARSE,
            "unexpected ','",
            ",",
        ),
        // The name ends at a bracket.
        ("index=a | fieldformat ] =1", PARSE, "unexpected ']'", "]"),
        (
            "index=a | fieldformat a [search b]",
            PARSE,
            "unexpected '['",
            "[",
        ),
    ]);
}

/// The value of `fieldformat` and the `eval` of a filter are lexed as `eval`'s: the parser takes
/// `NOT(`, and the analysis says what Splunk does, that there is no such function.
#[test]
fn a_call_of_not_is_a_call_in_fieldformat_and_in_a_filter() {
    for query in [
        "index=a | fieldformat a=NOT(b=1)",
        "index=a | fieldformat a=if(NOT(b=1),1,2)",
        "index=a | transaction x startswith=eval(NOT(a=1))",
    ] {
        let (_, parsed) = parse(query);
        assert!(parsed.errors.is_empty(), "{query}: {:?}", parsed.errors);
        assert_refused(&[(
            query,
            "spl_unknown_function",
            "put a space after `NOT`",
            "NOT",
        )]);
    }
}

#[test]
fn a_fieldformats_value_is_checked_as_evals() {
    assert_refused(&[
        (
            "index=a | fieldformat a=len(1)",
            TYPES,
            "argument 1 of `len` must be a text",
            "1",
        ),
        (
            "index=a | fieldformat sum(x)=len(1)",
            TYPES,
            "argument 1 of `len` must be a text",
            "1",
        ),
        (
            "index=a | fieldformat a=len(1,2)",
            "spl_function_arguments",
            "`len` takes 1 argument",
            "len(1,2)",
        ),
        (
            "index=a | fieldformat a=x:y",
            PARSE,
            "a `:` is no part of a name",
            "x:y",
        ),
        (
            "index=a | fieldformat sum(x)=1.2.3",
            PARSE,
            "is no number",
            "1.2.3",
        ),
    ]);
}

#[test]
fn a_filter_of_a_transaction_has_one_condition() {
    assert_clean(&[
        "index=a | transaction x startswith=eval(a=1)",
        "index=a | transaction x startswith=eval(NOT (a=1))",
        "index=a | transaction x startswith=eval(isnull(a))",
        "index=a | transaction x startswith=eval(true())",
        // A macro may give the condition.
        "index=a | transaction x startswith=eval(`m`, a=1)",
        // A text in quotes does not end the condition.
        "index=a | transaction x startswith=eval(like(a,\"b%\") AND c=1)",
        "index=a | transaction x endswith=eval((match(a,\"b\")) OR match(a,\"c\"))",
        // A text to Splunk, and no `eval`.
        "index=a | transaction x startswith=EVAL(1)",
        "index=a | transaction x startswith=eval (\"x\")",
        "index=a | transaction x startswith=(a=1)",
        "index=a | transaction x startswith=\"a\" endswith=event=\"x\"",
        "index=a | transaction x startswith=status!=1",
        "| transaction x startswith=(EventCode=4781 OR EventCode=2)",
        "| transaction x startswith=eval(a=1 AND b=2) endswith=(c)",
        // No filter: any option's value.
        "index=a | transaction x maxspan=eval(1)",
        // Nor a filter of `transaction`.
        "index=a | highlight startswith=eval(1)",
    ]);
    assert_refused(&[
        (
            "index=a | transaction x startswith=eval(1)",
            TYPES,
            "needs one condition, and `1` is a number",
            "eval(1)",
        ),
        (
            "index=a | transaction x endswith=eval(a+1)",
            TYPES,
            "needs one condition, and `a+1` is a number",
            "eval(a+1)",
        ),
        (
            "index=a | transaction x startswith=eval(a)",
            TYPES,
            "needs one condition, and `a` is a value",
            "eval(a)",
        ),
        (
            "index=a | transaction x startswith=eval(a=1, b=2)",
            TYPES,
            "needs one condition, and it has 2 arguments",
            "eval(a=1, b=2)",
        ),
        (
            "index=a | transaction x startswith=eval( )",
            TYPES,
            "needs one condition, and it has 0 arguments",
            "eval( )",
        ),
        (
            "index=a | transaction x startswith=",
            PARSE,
            "missing the value of the option",
            "",
        ),
    ]);
}

/// Another command than `transaction` reads `startswith=` as any option: a filter is none.
#[test]
fn a_search_filter_is_an_option_of_transaction_alone() {
    let query = "index=a | transaction x startswith=(a=1)";
    assert_eq!(texts(query, "SEARCH_GROUP"), ["(a=1)"]);
    assert_refused(&[(
        "index=a | collect startswith=(a=1)",
        PARSE,
        "unexpected '='",
        "=",
    )]);
}

#[test]
fn what_looks_like_a_call_holds_fields_in_the_commands_of_fields() {
    assert_clean(&[
        "index=a | convert auto(*)",
        "index=a | convert ctime(*time) as *_at",
        "index=a | convert ctime(*time), mktime(\"a b\")",
        "index=a | convert ctime(`m`)",
        "index=a | convert ctime(a) as `m`",
        "index=a | convert timeformat=\"%Y\" ctime(a)",
        "index=a | convert none(a) num(b*)",
        "index=a | addtotals sum(*)",
        "index=a | addcoltotals sum(*)",
        "index=a | filldown sum(*)",
        "index=a | fieldsummary sum(*)",
        "index=a | addtotals row=t col=t labelfield=a label=b sum(*) a",
    ]);
    assert_eq!(texts("index=a | convert ctime(`m`)", "MACRO_CALL"), ["`m`"]);
    // A name with a `<<FIELD>>` is one name.
    for (query, name) in [
        (
            "index=a | foreach a* [ convert ctime(<<FIELD>>) ]",
            "<<FIELD>>",
        ),
        (
            "index=a | foreach a* [ convert ctime(<<FIELD>>) as x num(b) ]",
            "<<FIELD>>",
        ),
        (
            "index=a | foreach a* [ convert ctime(x_<<MATCHSTR>>) ]",
            "x_<<MATCHSTR>>",
        ),
    ] {
        assert_clean(&[query]);
        assert!(
            texts(query, "IDENTIFIER").iter().any(|n| n == name),
            "{query}"
        );
    }
    assert_refused(&[
        ("index=a | convert ctime(`m` x)", PARSE, "missing `)`", "x"),
        ("index=a | convert ctime(a b)", PARSE, "missing `)`", "b"),
        ("index=a | convert ctime(`m`", PARSE, "is never closed", "("),
        (
            "index=a | convert ctime(<<FIELD>>,b)",
            PARSE,
            "missing `)`",
            ",",
        ),
        // Elsewhere a call is an expression's.
        ("index=a | foo sum(*)", PARSE, "unexpected '*'", "*"),
        ("index=a | collect sum(*)", PARSE, "unexpected '*'", "*"),
    ]);
}

#[test]
fn a_quoted_field_may_stand_before_any_comparison() {
    for operator in ["!=", "<", ">", "<=", ">="] {
        for name in ["\"a b\"", "a"] {
            let query = format!("index=a | highlight {name}{operator}1");
            assert_clean(&[&query]);
            assert_eq!(
                texts(&query, "COMPARISON"),
                [format!("{name}{operator}1")],
                "{query}"
            );
        }
    }
    let query = "index=a | highlight \"a b\"=1";
    assert_eq!(texts(query, "COMMAND_OPTION"), ["\"a b\"=1"]);
    assert_refused(&[
        (
            "index=a | highlight a>",
            PARSE,
            "missing the value of the comparison",
            "",
        ),
        (
            "index=a | highlight a!=",
            PARSE,
            "missing the value of the comparison",
            "",
        ),
    ]);
}

#[test]
fn an_argument_of_the_catalog_takes_any_loose_form() {
    let query = "index=a | highlight x y=1 \"z\" 5 a* [search b] `m`, sum(a) AND true";
    assert_eq!(texts(query, "COMMAND_OPTION"), ["y=1"]);
    assert_eq!(texts(query, "STR"), ["\"z\""]);
    assert_eq!(
        texts(query, "NUMBER").first().map(String::as_str),
        Some("1")
    );
    assert!(texts(query, "NUMBER").contains(&"5".to_owned()));
    assert_eq!(texts(query, "GLOB"), ["a*"]);
    assert_eq!(texts(query, "SUBSEARCH"), ["[search b]"]);
    assert_eq!(texts(query, "MACRO_CALL"), ["`m`"]);
    assert_eq!(texts(query, "FUNCTION_CALL"), ["sum(a)"]);
    assert_eq!(texts(query, "SEARCH_BOOLEAN"), ["AND"]);
    assert_clean(&[
        "index=a | selfjoin true",
        "index=a | bin true",
        "index=a | strcat true false x",
        "index=a | regex true=\"x\"",
        "index=a | rangemap field=true",
        "index=a | nomv false",
    ]);
    assert_refused(&[
        ("| selfjoin", PARSE, "needs arguments", ""),
        ("| transaction", PARSE, "needs arguments", ""),
    ]);
}

/// Words that the lexer tells apart keep their kind in an argument.
#[test]
fn a_word_of_the_catalog_keeps_its_kind() {
    let kinds = |query: &str| {
        let (root, _) = parse(query);
        root.descendants_with_tokens()
            .filter_map(|t| t.into_token())
            .map(|t| format!("{:?} {}", t.kind(), t.text()))
            .collect::<Vec<_>>()
    };
    let words = kinds("index=a | rest a OR b AND now()");
    for word in ["OR_KW OR", "AND_KW AND", "CALL_WORD now()"] {
        assert!(words.iter().any(|w| w == word), "{word}: {words:?}");
    }
}

#[test]
fn a_metasearch_may_have_no_argument() {
    let query = "| metasearch | stats count";
    assert_clean(&[query]);
    assert!(texts(query, "ARGUMENT_LIST").is_empty());
}

/// The name of a command starts a subsearch's command, and is no term of a search.
#[test]
fn a_subsearch_knows_the_commands_of_the_catalog() {
    let query = "index=a [ rest /services/a ]";
    assert_clean(&[query]);
    assert_eq!(texts(query, "CATALOG_COMMAND"), ["rest /services/a"]);
    // `rest` with a wrong argument, as Splunk reads it, and not a comparison.
    assert_refused(&[("index=a [ rest=1 ]", PARSE, "unexpected '='", "=")]);
}
