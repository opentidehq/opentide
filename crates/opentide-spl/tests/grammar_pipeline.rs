//! The pipeline: stages between pipes in a query and in a subsearch, what the first stage is, and a
//! macro that stands for a stage or for its start. Verdicts as Splunk 10.6.1 gives them, but for
//! those said to be kept on purpose.

use opentide_spl::syntax::parse;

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

/// The stages of `query`, of every pipeline, in the order of the text: kind and text.
fn stages(query: &str) -> Vec<(String, String)> {
    let (root, parsed) = parse(query);
    assert!(parsed.errors.is_empty(), "{query}: {:?}", parsed.errors);
    root.descendants()
        .filter(|n| {
            n.parent()
                .is_some_and(|p| format!("{:?}", p.kind()) == "PIPELINE")
        })
        .map(|n| {
            (
                format!("{:?}", n.kind()),
                n.text().to_string().trim().to_owned(),
            )
        })
        .collect()
}

/// The kinds of the stages of `query`.
fn kinds(query: &str) -> Vec<String> {
    stages(query).into_iter().map(|(kind, _)| kind).collect()
}

fn assert_refused(queries: &[&str]) {
    for query in queries {
        let (_, parsed) = parse(query);
        assert!(!parsed.errors.is_empty(), "{query}");
    }
}

#[test]
fn a_macro_that_more_follows_is_a_stage_of_its_own() {
    for (query, stage) in [
        ("x=1 | `m` by host", "`m` by host"),
        ("| `m` a=1", "`m` a=1"),
        ("[ `m` a=1 ]", "`m` a=1"),
        ("x=1 [ | `m` a=1 ]", "`m` a=1"),
        ("index=a | append [ `m` a=1 ]", "`m` a=1"),
        ("x=1 | `m` a=1 | head 5", "`m` a=1"),
    ] {
        assert_eq!(texts(query, "MACRO_STAGE"), [stage], "{query}");
        assert_eq!(texts(query, "MACRO_CALL"), ["`m`"], "{query}");
    }
}

#[test]
fn whatever_follows_the_macro_is_part_of_its_stage() {
    for after in [
        "a",
        "a=1",
        "\"s\"",
        "5",
        "x*",
        "AND b",
        "OR b",
        "NOT b",
        ", a",
        ",",
        "(a)",
        "[ search b ]",
        "`n`",
    ] {
        for query in [format!("x=1 | `m` {after}"), format!("| `m` {after}")] {
            assert_eq!(
                texts(&query, "MACRO_STAGE"),
                [format!("`m` {after}")],
                "{query}"
            );
        }
    }
}

#[test]
fn a_macro_alone_is_a_call_and_one_that_starts_a_query_starts_its_search() {
    for query in [
        "x=1 | `m`",
        "| `m`",
        "[ `m` ]",
        "`m`",
        "x=1 | `m` | head 5",
        "| `m` |",
    ] {
        assert_eq!(texts(query, "MACRO_STAGE"), [] as [&str; 0], "{query}");
        assert!(kinds(query).contains(&"MACRO_CALL".to_owned()), "{query}");
    }
    // With no pipe before it Splunk puts `search` there.
    for query in ["`m` a=1", "`m`, a", "`m` `n`", "`m` a | head 5"] {
        assert_eq!(texts(query, "MACRO_STAGE"), [] as [&str; 0], "{query}");
    }
    assert_eq!(kinds("`m` a=1"), ["BARE_SEARCH"]);
}

#[test]
fn a_field_called_search_at_the_head_is_a_term() {
    for query in ["search=5", "search!=5", "search IN (1, 2)", "search<5"] {
        assert_eq!(
            stages(query),
            [("BARE_SEARCH".to_owned(), query.to_owned())],
            "{query}"
        );
    }
    for query in ["search", "search a", "SEARCH a", "search search=5"] {
        assert_eq!(kinds(query), ["SEARCH_COMMAND"], "{query}");
    }
    // Kept on purpose: Splunk takes these.
    assert_refused(&["search OR b", "search AND b", "search, a"]);
}

#[test]
fn pipes_part_the_stages_and_an_empty_one_ends_a_query_only() {
    assert_eq!(kinds("| head 5"), ["HEAD_COMMAND"]);
    assert_eq!(kinds("a | head 5 |"), ["BARE_SEARCH", "HEAD_COMMAND"]);
    assert_eq!(
        kinds("x=1 [ search a ] |"),
        ["BARE_SEARCH", "SEARCH_COMMAND"]
    );
    assert_refused(&[
        "|",
        "a | | head 5",
        "a || head 5",
        "x=1 [ search a | ]",
        "x=1 [ search a | | head 5 ]",
        "a | head 5 )",
        "a | head 5 ]",
        "a )",
        "a | ) | head 5",
        "a | = | head 5",
    ]);
    // What cannot go on a stage is skipped to the next pipe, and the stage after it is read.
    for query in [
        "a | head 5 x | tail 1",
        "x=1 [ search a | head 5 x ] | tail 1",
    ] {
        let (root, parsed) = parse(query);
        assert_eq!(parsed.errors.len(), 1, "{query}: {:?}", parsed.errors);
        assert!(
            root.descendants()
                .any(|n| format!("{:?}", n.kind()) == "TAIL_COMMAND"),
            "{query}"
        );
    }
}

#[test]
fn a_subsearch_starts_with_a_command_a_macro_or_terms() {
    for (head, kind) in [
        ("head 5", "HEAD_COMMAND"),
        ("foo", "UNKNOWN_COMMAND"),
        ("`m`", "MACRO_CALL"),
        ("`m` a", "MACRO_STAGE"),
        ("a=1", "BARE_SEARCH"),
        ("(a)", "BARE_SEARCH"),
        ("\"a\"", "BARE_SEARCH"),
        ("NOT a", "BARE_SEARCH"),
        ("TERM(x)", "BARE_SEARCH"),
        ("foo IN (1)", "BARE_SEARCH"),
        ("search a", "SEARCH_COMMAND"),
    ] {
        let query = format!("x=1 [ {head} ]");
        assert_eq!(
            stages(&query).get(1),
            Some(&(kind.to_owned(), head.to_owned())),
            "{query}"
        );
    }
    // A command's name is the command, however it is compared.
    for query in ["x=1 [ head=1 ]", "x=1 [ eval IN (1) ]"] {
        assert_refused(&[query]);
    }
    // Kept on purpose: Splunk takes the first two.
    assert_refused(&["x=1 [ ]", "x=1 [ | ]", "x=1 [ a | ]"]);
}

#[test]
fn a_command_is_read_by_its_name_in_any_case_and_by_no_other() {
    for (stage, kind) in [
        ("search a", "SEARCH_COMMAND"),
        ("where a=1", "WHERE_COMMAND"),
        ("eval a=1", "EVAL_COMMAND"),
        ("tstats count", "TSTATS_COMMAND"),
        ("mstats count(a) WHERE index=m", "TSTATS_COMMAND"),
        ("stats count", "STATS_COMMAND"),
        ("eventstats count", "STATS_COMMAND"),
        ("streamstats count", "STATS_COMMAND"),
        ("sistats count", "STATS_COMMAND"),
        ("chart count", "STATS_COMMAND"),
        ("timechart count", "STATS_COMMAND"),
        ("sichart count", "STATS_COMMAND"),
        ("sitimechart count", "STATS_COMMAND"),
        ("geostats count", "STATS_COMMAND"),
        ("table a", "TABLE_COMMAND"),
        ("fields a", "FIELDS_COMMAND"),
        ("rename a as b", "RENAME_COMMAND"),
        ("sort a", "SORT_COMMAND"),
        ("head 5", "HEAD_COMMAND"),
        ("tail 5", "TAIL_COMMAND"),
        ("dedup a", "DEDUP_COMMAND"),
        ("rex \"(?<a>.)\"", "REX_COMMAND"),
        ("join a [ search b ]", "JOIN_COMMAND"),
        ("lookup t a", "LOOKUP_COMMAND"),
        ("makemv a", "MAKEMV_COMMAND"),
        ("mvexpand a", "MVEXPAND_COMMAND"),
        ("fillnull a", "FILLNULL_COMMAND"),
        ("foreach a [ eval b=1 ]", "FOREACH_COMMAND"),
        ("spath a", "SPATH_COMMAND"),
        ("tojson a", "TOJSON_COMMAND"),
        ("outputlookup t", "OUTPUTLOOKUP_COMMAND"),
        ("makeresults", "CATALOG_COMMAND"),
        ("nosuchcommand a", "UNKNOWN_COMMAND"),
    ] {
        let (name, rest) = stage.split_once(' ').unwrap_or((stage, ""));
        for name in [name.to_owned(), name.to_ascii_uppercase()] {
            let written = format!("{name} {rest}");
            let query = format!("a | {written}");
            assert_eq!(
                kinds(&query).get(1).map(String::as_str),
                Some(kind),
                "{query}"
            );
        }
    }
}

/// The codes of the errors of `query`.
fn codes(query: &str) -> Vec<String> {
    opentide_spl::analyze(query)
        .diagnostics
        .into_iter()
        .filter(|d| d.severity == opentide_core::Severity::Error)
        .map(|d| d.code)
        .collect()
}

#[test]
fn a_macro_stage_is_a_command_nobody_knows() {
    // It may stand for a command that generates, or for nothing at all, so nothing is said of a
    // command that has to start a search.
    for query in [
        "| `m` a=1 | inputlookup t",
        "| `m` | inputlookup t",
        "x=1 [ `m` a=1 ]",
        "index=a | append [ | `m` a=1 | inputlookup t ]",
    ] {
        assert_eq!(codes(query), [] as [&str; 0], "{query}");
    }
    for query in [
        "index=a | inputlookup t",
        "| `m` a=1 | head 5 | inputlookup t",
    ] {
        assert_eq!(codes(query), ["spl_command_arguments"], "{query}");
    }
}

/// An empty stage is one error on the pipe that ends it, with no node of its own:
/// nothing in the tree stands for what is not written.
#[test]
fn an_empty_stage_is_an_error_without_an_error_node() {
    for query in [
        "index=a | | stats count",
        "index=a [search b | | head]",
        "index=a | stats count | |",
    ] {
        let (root, parsed) = parse(query);
        let messages: Vec<&str> = parsed.errors.iter().map(|e| e.message.as_str()).collect();
        assert_eq!(messages, ["expected a command"], "{query}");
        let kinds: Vec<String> = root
            .descendants()
            .map(|n| format!("{:?}", n.kind()))
            .collect();
        assert!(!kinds.contains(&"ERROR".to_owned()), "{query}: {kinds:?}");
    }
    // A token that is no command is an error node over what it skips.
    let (root, parsed) = parse("index=a | 5 b | stats count");
    assert_eq!(parsed.errors.len(), 1);
    let error = root
        .descendants()
        .find(|n| format!("{:?}", n.kind()) == "ERROR")
        .expect("an error node");
    assert_eq!(error.text().to_string().trim(), "5 b");
}
