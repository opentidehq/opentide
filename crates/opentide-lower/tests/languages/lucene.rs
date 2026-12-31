//! Lucene's query syntax as Elastic Security, Graylog and Carbon Black Cloud
//! take it: `src/lucene/`.

use opentide_core::ByteSpan;
use opentide_lower::lucene::{Context, lower, profile};
use opentide_lower::session::LeftOut;
use opentide_lucene::Dialect;
use serde::Deserialize;

use crate::common::{blind_boxes, boxes_of, cases, census, corpus};

/// What a case gives beside its query.
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, default)]
struct With {
    /// The indices; ECS documents are in `logs-*`.
    indices: Vec<String>,
    /// The platform that takes the query; Elastic Security when left out.
    platform: String,
}

const DIALECTS: [Dialect; 3] = [Dialect::Elastic, Dialect::Graylog, Dialect::CarbonBlack];

/// The operators of the grammar: the language has no catalogue, for it has no
/// functions.
const OPERATORS: [&str; 20] = [
    "AND",
    "OR",
    "NOT",
    "+",
    "-",
    "side by side",
    "field:text",
    "\"phrase\"",
    "*",
    "?",
    "/regexp/",
    "~",
    "^",
    "[ TO ]",
    "{ TO }",
    ">",
    ">=",
    "<",
    "<=",
    "_exists_",
];

#[test]
fn every_entry_has_a_row() {
    for dialect in DIALECTS {
        let operators = OPERATORS.iter().chain(&["text"]);
        let operators = operators.map(|&name| ("operator", name.to_owned()));
        census(profile(dialect), operators, &[]);
    }
}

#[test]
fn a_query_gives_what_the_product_gives() {
    cases(profile(Dialect::Elastic), |case| {
        let with: Option<With> = serde_json::from_value(case.with.clone()).unwrap();
        let with = with.unwrap_or_default();
        let indices: Vec<&str> = with.indices.iter().map(String::as_str).collect();
        let context = Context {
            indices: &indices,
            dialect: Dialect::for_platform(&with.platform),
        };
        lower(&case.query, context)
    });
}

#[test]
fn every_query_lowers() {
    let queries = crate::corpus_of("lucene", opentide_lucene::parses);
    corpus(profile(Dialect::Elastic), &queries, |query| {
        lower(query, Context::default())
    });
    for dialect in [Dialect::Graylog, Dialect::CarbonBlack] {
        for (name, query) in &queries {
            let context = Context {
                dialect,
                ..Context::default()
            };
            let lowered = lower(query, context).unwrap();
            assert_eq!(lowered.gave_up, None, "{name}");
        }
    }
}

/// Elastic's public rules: see `elastic_rules`.
#[test]
#[ignore = "needs an elastic/detection-rules checkout (OPENTIDE_DETECTION_RULES)"]
fn every_public_rule_lowers() {
    crate::elastic_rules("lucene", profile(Dialect::Elastic), |rule| {
        let indices: Vec<&str> = rule.indices.iter().map(String::as_str).collect();
        let context = Context {
            indices: &indices,
            ..Context::default()
        };
        lower(&rule.query, context)
    });
}

/// A query that nests deeply keeps its connectives, as deep as a module can be
/// (see `a_query_nested_past_a_module_is_one_box`).
#[test]
fn a_deep_query_lowers() {
    for deep in [
        format!("{}a:1{}", "NOT (".repeat(12), ")".repeat(12)),
        format!("{}a:1{}", "b:2 OR (c:3 AND (".repeat(6), "))".repeat(6)),
        format!(
            "{}a:\"-\"{}",
            "b:_ OR (c:\"-\" AND (".repeat(6),
            "))".repeat(6)
        ),
        ["a:1"; 400].join(" OR "),
    ] {
        for dialect in DIALECTS {
            let context = Context {
                dialect,
                ..Context::default()
            };
            let lowered = lower(&deep, context).unwrap();
            assert_eq!(lowered.gave_up, None, "{deep}");
        }
    }
}

/// Past the depth a module can have, the whole query is one box, and the lowering
/// says so: then it is not as drafted.
#[test]
fn a_query_nested_past_a_module_is_one_box() {
    let deep = format!("{}a:1{}", "NOT (".repeat(40), ")".repeat(40));
    let lowered = lower(&deep, Context::default()).unwrap();
    assert!(!lowered.as_drafted);
    assert!(lowered.gave_up.is_some());
}

/// Groups of clauses of a text without a word, each within the one before: under
/// an open mapping each may be no clause, which what stands around it goes by.
fn wordless_groups(groups: usize) -> String {
    let mut query = String::from("b:\"-\"");
    for n in 0..groups {
        let (field, operator) = if n % 2 == 0 {
            ("c", "AND")
        } else {
            ("b", "OR")
        };
        query = format!("{field}:\"-\" {operator} ({query})");
    }
    query
}

/// Whether a group is a clause is worked out once, so ten times the groups take
/// about ten times as long, not a hundred. The shorter query is lowered ten
/// times, so that both sides run as long and a busy machine interrupts them
/// alike, and the two take turns: they take about the same, and a quadratic
/// lowering would take ten times as long.
#[test]
fn nesting_is_linear() {
    let takes = |query: &str, times: usize| {
        let start = std::time::Instant::now();
        for _ in 0..times {
            lower(query, Context::default()).unwrap();
        }
        start.elapsed()
    };
    // Both past what a module holds, and on a stack that holds the longer one.
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(scope, || {
                let (short, long) = (wordless_groups(40), wordless_groups(400));
                let (short, long) = (0..3)
                    .map(|_| (takes(&short, 10), takes(&long, 1)))
                    .reduce(|a, b| (a.0.min(b.0), a.1.min(b.1)))
                    .unwrap();
                assert!(
                    long < short * 4,
                    "ten of 40: {short:?}, one of 400: {long:?}"
                );
            })
            .unwrap()
            .join()
            .unwrap();
    });
}

/// And it is not written out again for each group around it, so a module grows as
/// its query does.
#[test]
fn a_module_of_nested_groups_is_linear() {
    let size = |groups: usize| {
        let lowered = lower(&wordless_groups(groups), Context::default()).unwrap();
        assert!(lowered.as_drafted, "{groups}");
        lowered.module.write().len()
    };
    let (short, long) = (size(6), size(24));
    assert!(long < short * 5, "6: {short}, 24: {long}");
}

/// A list in which more than eight fields have a clause that may be none is one
/// box. It is the fields that count, not the clauses.
#[test]
fn a_list_of_more_than_eight_fields_without_a_word_is_a_box() {
    let of = |fields: usize, clauses: usize| {
        let all: Vec<String> = (0..clauses)
            .map(|n| format!("f{}:\"-\"", n % fields))
            .collect();
        lower(&all.join(" OR "), Context::default())
            .unwrap()
            .module
            .write()
    };
    for (fields, clauses) in [(1, 20), (8, 8), (8, 20)] {
        let module = of(fields, clauses);
        assert!(!module.contains("\"AND, OR\""), "{fields}: {module}");
    }
    let module = of(9, 9);
    assert!(module.contains("\"AND, OR\""), "{module}");
    // Also where the ninth is in a group within the list.
    let within = "f0:\"-\" OR f1:\"-\" OR f2:\"-\" OR f3:\"-\" OR f4:\"-\" \
         OR f5:\"-\" OR f6:\"-\" OR f7:\"-\" OR (f8:\"-\" AND x:1)";
    let module = lower(within, Context::default()).unwrap().module.write();
    assert!(module.contains("\"AND, OR\""), "{module}");
}

/// A clause that changes only the score is named, with its place and why, also
/// in a query within ES|QL's. Carbon Black's reading of the list is one box,
/// which has every clause.
#[test]
fn a_clause_that_is_left_out_is_named_with_why() {
    let query = "a:1 OR b:2 AND c:3";
    let idle = |at| LeftOut {
        at,
        because: "beside a required clause it changes only the score",
    };
    let elastic = lower(query, Context::default()).unwrap();
    assert_eq!(elastic.gave_up, None);
    assert_eq!(elastic.left_out, [idle(ByteSpan::new(0, 3))]);
    let carbon_black = Context {
        dialect: Dialect::CarbonBlack,
        ..Context::default()
    };
    let boxed = lower(query, carbon_black).unwrap();
    assert_eq!(boxed.gave_up, None);
    assert_eq!(boxed.left_out, []);
    let outer = format!("FROM t | WHERE QSTR(\"{query}\")");
    let within = opentide_lower::esql::lower(&outer, opentide_lower::esql::Context::default());
    let within = within.unwrap();
    assert_eq!(within.gave_up, None);
    assert_eq!(within.left_out, [idle(ByteSpan::new(21, 24))]);
}

/// `QSTR` reads the fields of ECS where every index of the query holds its
/// documents.
#[test]
fn a_query_within_esql_knows_the_fields_of_ecs() {
    let within = |indices: &str| {
        let query = format!("FROM {indices} | WHERE QSTR(\"process.pid:12\")");
        let context = opentide_lower::esql::Context::default();
        let of = opentide_lower::esql::lower(&query, context)
            .unwrap_or_else(|e| panic!("{query}: {e:?}"));
        of.module.write()
    };
    let typed = within("logs-*");
    assert!(!typed.contains("lucene:mapping"), "{typed}");
    let open = within("t");
    assert!(open.contains("lucene:mapping:process.pid"), "{open}");
}

/// A module of Lucene, of ECS documents, so that a field has the type ECS gives
/// it.
fn written(query: &str, platform: &str) -> String {
    // With ECS documents, so that a field has the type ECS gives it.
    let context = Context {
        indices: &["logs-*"],
        dialect: Dialect::for_platform(platform),
    };
    let lowered = lower(query, context).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    assert_eq!(lowered.gave_up, None, "{query}");
    lowered.module.write()
}

/// Two queries that ask different things never have the same box: a box of one
/// A box that one name with the same arguments answers alike is given the event
/// or a column of it: without either, one answer would do for every event.
#[test]
fn a_box_is_given_the_event() {
    // Each a query with a box, without a column where there is none to give.
    let queries = [
        ("", "x"),
        ("", r#""a b""#),
        ("", "a*:x"),
        ("", "_exists_:a*"),
        ("", "_id:x"),
        ("", "_id:x*"),
        ("", "_id:*"),
        ("", "_id:/x/"),
        ("", "_id:x~1"),
        ("", r#"_id:"a b""#),
        ("", "_id:[a TO b]"),
        ("", "_exists_:_id"),
        ("", "process:x"),
        ("", r#"message:"-" AND message:"+" OR a:1"#),
        ("graylog", "streams:x"),
        ("graylog", "x"),
        ("carbon_black_cloud", "x"),
        ("carbon_black_cloud", "a*:x"),
        ("carbon_black_cloud", "a:1 AND b:2 OR c:3"),
        ("carbon_black_cloud", "process_name:a*"),
    ];
    for (platform, query) in queries {
        let module = written(query, platform);
        assert!(!boxes_of(&module).is_empty(), "no box: {query}");
        assert_eq!(blind_boxes(&module), Vec::<String>::new(), "{query}");
    }
}

/// name and one set of arguments has one answer.
#[test]
fn a_box_shows_all_that_is_asked() {
    // Each platform, and two queries of it.
    let pairs = [
        // The distance of a phrase, in a field cut into words.
        ("", r#"message:"a b"~5"#, r#"message:"a b"~1"#),
        ("", r#"message:"µ §"~5"#, r#"message:"µ §""#),
        // A phrase, a text and a distance, in a field that holds others.
        ("", r#"_id:"a b""#, r"_id:a\ b"),
        ("", r#"_id:"a b""#, r#"_id:"a b"~3"#),
        ("", r#"_id:"a b"~3"#, r#"_id:"a b"~4"#),
        // A text and a pattern.
        ("graylog", r#"source:"µ*""#, "source:µ*"),
        (
            "",
            r#"data_stream.dataset:"a*""#,
            r"data_stream.dataset:a\**",
        ),
        ("", r#"_id:"a*""#, "_id:a*"),
        // Without a field, by the kind of query.
        ("", r#""a""#, "a"),
        ("", r#""a b"~5"#, r#""a b"~1"#),
        ("", r#""a b"~5"#, r#""a b""#),
        ("", "a~1", "a~2"),
        ("", "a~1", r"a\~1"),
        ("", "a*", r"a\*"),
        ("", "/a/", r"\/a\/"),
        ("", "[a TO b]", "{a TO b}"),
        ("", "[a TO b]", "[a TO b}"),
        ("", "[a TO b]", "{a TO b]"),
        ("", "[a TO b]", r"a\ TO\ b"),
        ("", r#"["a TO b" TO c]"#, r#"[a TO "b TO c"]"#),
        // A name with a `*`, and `_exists_`.
        ("", r#"a*:"x""#, "a*:x"),
        ("", "a*:x*", r"a*:x\*"),
        ("", "a*:[a TO b]", "a*:{a TO b}"),
        ("", "a*:x", "b*:x"),
        ("", "_exists_:a*", r"_exists_:a\*"),
        ("", "_exists_:[a TO b]", "_exists_:{a TO b}"),
        // A field that the event has no column for: its name.
        ("", "_id:x", "_index:x"),
        ("", "process:x", "user:x"),
        ("", "_id:x*", "_index:x*"),
        ("", "_id:x~1", "_index:x~1"),
        ("", "_id:/x/", "_index:/x/"),
        ("", "_id:[a TO b]", "_index:[a TO b]"),
        ("", "_exists_:_id", "_exists_:_index"),
        ("graylog", "streams:x", "gl2_source_input:x"),
        // A range in a field: its ends and its brackets.
        ("", "_id:[a TO b]", "_id:{a TO b}"),
        ("", "_id:[a TO b]", "_id:[a TO b}"),
        ("", "_id:[a TO b]", "_id:[b TO a]"),
        ("", "_id:[a TO *]", "_id:[* TO a]"),
        // A list that nobody states.
        (
            "",
            r#"message:"-" AND message:"+" OR a:1"#,
            r#"message:"-" AND message:"+" OR a:2"#,
        ),
        (
            "",
            r#"message:"-" AND message:"+" OR a:1"#,
            r#"message:"-" AND message:"+" OR b:1"#,
        ),
        (
            "carbon_black_cloud",
            "a:1 AND b:2 OR c:3",
            "d:4 AND e:5 OR f:6",
        ),
        (
            "carbon_black_cloud",
            "a:1 AND b:2 OR c:3",
            "a:1 OR b:2 AND c:3",
        ),
        // Carbon Black's own fields.
        (
            "carbon_black_cloud",
            r#"process_name:"a""#,
            "process_name:a",
        ),
        (
            "carbon_black_cloud",
            r#"process_name:"a b"~5"#,
            r#"process_name:"a b"~1"#,
        ),
        ("carbon_black_cloud", "process_name:a*", r"process_name:a\*"),
        (
            "carbon_black_cloud",
            "process_start_time:[a TO b]",
            "process_start_time:{a TO b}",
        ),
        (
            "carbon_black_cloud",
            r#"process_hash:"a""#,
            "process_hash:a*",
        ),
    ];
    let mut wrong = Vec::new();
    for (platform, one, other) in pairs {
        let (a, b) = (
            boxes_of(&written(one, platform)),
            boxes_of(&written(other, platform)),
        );
        if a.is_empty() || b.is_empty() {
            wrong.push(format!("no box: {one} {a:?} / {other} {b:?}"));
        } else if a == b {
            wrong.push(format!("{one} / {other}: {a:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
