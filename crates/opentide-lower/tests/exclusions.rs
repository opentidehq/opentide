//! The exclusions that deploy writes beside a rule's query:
//! `opentide_lower::exclusions::filtered` and `excepted`.
#![expect(
    clippy::unwrap_used,
    clippy::panic,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_core::json::Json;
use opentide_lower::exclusions::{Entry, excepted, filtered};
use opentide_lower::explain::text;
use opentide_lower::falco::{self, Definitions, Exception, Item, Strs};
use opentide_lower::{eql, kuery, lucene};

/// Indices whose documents are all of ECS, and one that may hold any.
const ECS: &[&str] = &["logs-*"];
const OWN: &[&str] = &["own"];

fn entry(name: &str) -> Entry {
    Entry {
        name: name.to_owned(),
        home: "rule".to_owned(),
    }
}

fn kql(indices: &[&str], clause: &str) -> Result<String, String> {
    let context = kuery::Context {
        indices,
        ..Default::default()
    };
    let lowered = kuery::lower("event.code: 1", context).unwrap();
    let clause = Json::parse(clause).unwrap();
    filtered(lowered, &[(entry("x"), clause)], indices).map(|of| text(of.module.json()))
}

/// The condition that the exclusion's filter negates, on one line.
fn taken(indices: &[&str], clause: &str) -> String {
    let page = kql(indices, clause).unwrap_or_else(|why| panic!("{clause}: {why}"));
    let (_, after) = page.split_once("where, by the exclusion x\n").unwrap();
    let (condition, _) = after.split_once("\nwhere\n").unwrap();
    condition.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// A condition on an ECS field, as the text has it.
fn not(condition: &str) -> String {
    format!("not (({condition}, else false))")
}

/// The same of one that stands in parentheses of its own.
fn not_of(condition: &str) -> String {
    format!("not ({condition}, else false)")
}

/// A condition on a field whose mapping nobody gave.
fn either(field: &str, condition: &str) -> String {
    format!("not (<not known, kuery:mapping:{field}: {condition}>, else false)")
}

fn term(field: &str, asked: &str) -> String {
    format!(r#"{{"term":{{"{field}":{{{asked}}}}}}}"#)
}

fn like(field: &str, asked: &str) -> String {
    format!(r#"{{"wildcard":{{"{field}":{{{asked}}}}}}}"#)
}

fn caseless(value: &str) -> String {
    format!(r#""value":"{value}","case_insensitive":true"#)
}

/// Where a value has a character that the analyzer lowers otherwise than a module folds
/// it, or a word that it cuts at 255 characters, only the index says (#5712).
const UNLIKE: &str = r"[\x{b5}\x{130}\x{17f}\x{345}\x{3c2}\x{3d0}-\x{3d1}\x{3d5}-\x{3d6}\x{3f0}-\x{3f1}\x{3f5}\x{13a0}-\x{13f5}\x{13f8}-\x{13fd}\x{1c80}-\x{1c89}\x{1e9b}\x{1fbe}\x{1fd3}\x{1fe3}\x{24c2}\x{a7cb}-\x{a7cc}\x{a7ce}\x{a7d2}\x{a7d4}\x{a7da}\x{a7dc}\x{ab70}-\x{abbf}\x{fb05}\x{10d50}-\x{10d65}\x{16ea0}-\x{16eb8}]|[^\t-\r !#-&(-+\-/<-@\[-^`{-~]{255}|(?=[^\t-\r !#-&(-+\-/<-@\[-^`{-~]{128})[^\t-\r !#-&(-+\-/<-@\[-^`{-~]*[\x{10000}-\x{10ffff}]";

/// A test of words on a field, which is the index's where its tokens may be other than
/// the module's words.
fn worded(field: &str, then: &str, name: &str, asked: &str) -> String {
    let unlike = UNLIKE.replace('\\', r"\\");
    format!(
        r#"(if {field} matches "{unlike}" (dialect: pcre) then <{name}({field}, "{asked}"), not computed>, if {then} then true, else false)"#
    )
}

#[test]
fn a_term_takes_away_what_elasticsearch_would_match() {
    for (clause, expected) in [
        (
            term("process.name", &caseless("Cmd.exe")),
            not(r#"process.name = "Cmd.exe" (any case of a to z)"#),
        ),
        // No `case_insensitive`: the keyword is compared with its case.
        (
            term("process.name", r#""value":2"#),
            not(r#"process.name = "2""#),
        ),
        (
            term("source.port", r#""value":22"#),
            not("source.port = 22"),
        ),
        (
            term("source.port", r#""value":"99999999999999999999""#),
            not("false"),
        ),
        (
            term("source.ip", r#""value":"10.0.0.0/8""#),
            // A document may write an IPv4 address as the IPv6 one it maps to.
            not(r#"source.ip is in the network any of ["10.0.0.0/8", "::ffff:a00:0/104"]"#),
        ),
        (
            term("@timestamp", r#""value":"2026-01-01""#),
            "not (({some: $time, as: t, where: {element: t} >= 2026-01-01T00:00:00Z and \
             {element: t} < 2026-01-02T00:00:00Z}, else false), else false)"
                .to_owned(),
        ),
        (
            term("message", &caseless("cmd")),
            not_of(&worded(
                "message",
                r#"message has the word "cmd" (any case)"#,
                "match",
                "cmd",
            )),
        ),
    ] {
        assert_eq!(taken(ECS, &clause), expected, "{clause}");
    }
    // Where an index may hold anything, the mapping of an ECS name is not known.
    assert_eq!(
        taken(OWN, &term("source.port", r#""value":22"#)),
        either(
            "source.port",
            &format!(
                r#"source.port is any of ["22", 22] or {}"#,
                worded(
                    "source.port",
                    r#"source.port has the word "22" (any case)"#,
                    "match",
                    "22"
                )
            )
        )
    );
}

#[test]
fn a_pattern_and_a_bool_take_away_what_elasticsearch_would_match() {
    for (clause, expected) in [
        (
            like("process.name", &caseless(r"*a\\**")),
            not(r#"process.name is like "*a\\**" (any case of a to z, wildcards: *?)"#),
        ),
        (
            like("process.name", r#""value":"a*""#),
            not(r#"process.name is like "a*" (wildcards: *?)"#),
        ),
        (
            like("message", &caseless("*cmd*")),
            not_of(&worded(
                "message",
                r#"message contains "cmd" (any case)"#,
                "word_like",
                "*cmd*",
            )),
        ),
        (
            like("source.ip", &caseless("10*")),
            not(r#"(<wildcard(source.ip, "10*"), not computed>, else false)"#),
        ),
        (
            like("my.field", &caseless("cmd*")),
            either(
                "my.field",
                &format!(
                    r#"my.field is like "cmd*" (any case of a to z, wildcards: *?) or {}"#,
                    worded(
                        "my.field",
                        r#"my.field has the word "cmd" (any case, part: prefix)"#,
                        "word_like",
                        "cmd*",
                    )
                ),
            ),
        ),
        (
            term("my.field", &caseless("cmd")),
            either(
                "my.field",
                &format!(
                    r#"my.field = "cmd" (any case of a to z) or {}"#,
                    worded(
                        "my.field",
                        r#"my.field has the word "cmd" (any case)"#,
                        "match",
                        "cmd",
                    )
                ),
            ),
        ),
        (
            format!(
                r#"{{"bool":{{"filter":[{}]}}}}"#,
                term("process.name", r#""value":"a""#)
            ),
            not(r#"process.name = "a""#),
        ),
        (
            format!(
                r#"{{"bool":{{"filter":[{},{}]}}}}"#,
                term("process.name", r#""value":"a""#),
                term("user.name", r#""value":"b""#)
            ),
            not(r#"process.name = "a" and user.name = "b""#),
        ),
        (
            format!(
                r#"{{"bool":{{"should":[{},{}],"minimum_should_match":1}}}}"#,
                term("process.name", r#""value":"a""#),
                term("user.name", r#""value":"b""#)
            ),
            not(r#"process.name = "a" or user.name = "b""#),
        ),
    ] {
        assert_eq!(taken(ECS, &clause), expected, "{clause}");
    }
}

#[test]
fn a_clause_that_deploy_does_not_write_is_an_error() {
    let one = r#"{"term":{"user.name":{"value":"a"}}}"#;
    for clause in [
        format!(r#"{{"bool":{{"should":[{one}],"minimum_should_match":2}}}}"#),
        format!(r#"{{"bool":{{"must":[{one}]}}}}"#),
        r#"{"range":{"source.port":{"value":1}}}"#.to_owned(),
        r#"{"wildcard":{"user.name":{"value":"a?"}}}"#.to_owned(),
    ] {
        assert_eq!(
            kql(ECS, &clause),
            Err("an exclusion's filter is not one that deploy writes".to_owned()),
            "{clause}"
        );
    }
}

#[test]
fn every_event_of_a_sequence_is_filtered() {
    let query = "sequence by host.id with maxspan=1m [process where process.name == \"a\"] \
                 ![network where true] [file where true]";
    let context = eql::Context {
        indices: ECS,
        ..Default::default()
    };
    let lowered = eql::lower(query, context).unwrap();
    let sources = lowered.module.write().matches(r#""node":"source""#).count();
    let clause = Json::parse(r#"{"term":{"user.name":{"value":"a"}}}"#).unwrap();
    let filtered = filtered(lowered, &[(entry("x"), clause)], ECS).unwrap();
    let page = text(filtered.module.json());
    assert_eq!(sources, 3, "{page}");
    assert_eq!(page.matches("by the exclusion x").count(), 3, "{page}");
}

/// The open value of a mapping is the query's own: the two are answered at once.
#[test]
fn a_lucene_exclusion_shares_the_mapping_that_the_query_does_not_know() {
    let context = lucene::Context {
        indices: OWN,
        dialect: opentide_lucene::Dialect::Elastic,
    };
    let lowered = lucene::lower("my.field:x", context).unwrap();
    let clause = Json::parse(r#"{"term":{"my.field":{"value":"a"}}}"#).unwrap();
    let module = filtered(lowered, &[(entry("x"), clause)], OWN).unwrap();
    let module = module.module.write();
    assert_eq!(
        module.matches(r#""id":"lucene:mapping:my.field""#).count(),
        2,
        "{module}"
    );
}

/// The exception's own places are into no text of the query's.
#[test]
fn a_falco_exception_has_no_place_in_the_query() {
    let definitions = Definitions::default();
    let lowered = falco::lower("evt.type = open", &definitions).unwrap();
    let places = lowered.module.write().matches(r#""at":"#).count();
    let exception = Exception {
        name: "known".to_owned(),
        fields: Some(Strs::Many(vec!["proc.name".into(), "fd.name".into()])),
        comps: None,
        values: vec![
            Item::List(vec![Item::Scalar("a".into()), Item::Scalar("b".into())]),
            Item::List(vec![Item::Scalar("c".into()), Item::Scalar("d".into())]),
        ],
    };
    let made = excepted(lowered, &[(entry("x"), exception)], &definitions).unwrap();
    let module = made.module.write();
    assert_eq!(module.matches(r#""at":"#).count(), places, "{module}");
    let page = text(made.module.json());
    assert!(page.contains("by the exclusion x"), "{page}");
    assert!(page.contains("fd.name"), "{page}");
}

/// What is proved of a lowering is not said of a module with a filter it did not draft.
#[test]
fn a_module_with_a_filter_is_not_as_drafted() {
    let context = kuery::Context {
        indices: ECS,
        ..Default::default()
    };
    let lower = || kuery::lower("event.code: 1", context).unwrap();
    let drafted = lower().module.write();
    assert!(lower().as_drafted);

    let clause = Json::parse(&term("user.name", r#""value":"a""#)).unwrap();
    let made = filtered(lower(), &[(entry("x"), clause)], ECS).unwrap();
    assert!(!made.as_drafted);

    let none = filtered(lower(), &[], ECS).unwrap();
    assert!(none.as_drafted);
    assert_eq!(none.module.write(), drafted);
}

/// The same of a Falco condition and its exceptions. One without values adds nothing.
#[test]
fn a_falco_module_with_an_exception_is_not_as_drafted() {
    let definitions = Definitions::default();
    let lower = || falco::lower("evt.type = open", &definitions).unwrap();
    let drafted = lower().module.write();
    assert!(lower().as_drafted);

    let exception = |values: Vec<Item>| Exception {
        name: "known".to_owned(),
        fields: Some(Strs::Many(vec!["proc.name".into()])),
        comps: None,
        values,
    };
    let one = exception(vec![Item::List(vec![Item::Scalar("a".into())])]);
    let made = excepted(lower(), &[(entry("x"), one)], &definitions).unwrap();
    assert!(!made.as_drafted);

    let empty = [(entry("x"), exception(Vec::new()))];
    for entries in [&empty[..], &[]] {
        let none = excepted(lower(), entries, &definitions).unwrap();
        assert!(none.as_drafted);
        assert_eq!(none.module.write(), drafted);
    }
}

/// Measured on Elasticsearch 9.5.6 with `term` on a `long` field.
#[test]
fn a_term_of_a_large_number_takes_away_what_elasticsearch_would_match() {
    let pid = |value: &str| term("process.pid", &format!(r#""value":{value}"#));
    for (value, expected) in [
        // A fraction puts the number past an end of 64 bits: none is taken away.
        (r#""9223372036854775807.5""#, "false"),
        (r#""-9223372036854775808.5""#, "false"),
        // It does not: the end itself.
        (
            r#""9223372036854775807e0""#,
            "process.pid = 9223372036854775807",
        ),
        (r#""9007199254740993.0""#, "process.pid = 9007199254740993"),
        // A JSON number is read as its double, written as briefly as it can be.
        ("9007199254740993.0", "process.pid = 9007199254740992"),
    ] {
        assert_eq!(taken(ECS, &pid(value)), not(expected), "{value}");
    }
    // Past 2 to the 53rd, Java's writing of it decides: only the index says.
    assert_eq!(
        taken(ECS, &pid("1.152921504606847e+18")),
        r#"not ((<term(process.pid, "1.152921504606847E18"), not computed>, else false), else false)"#
    );
    // Where the mapping is not known, a `double` field may read it as another number.
    assert_eq!(
        taken(OWN, &pid(r#""9007199254740993.0""#)),
        either(
            "process.pid",
            &format!(
                r#"(<term(process.pid, "9007199254740993.0"), not computed>, else false) or {}"#,
                worded(
                    "process.pid",
                    r#"process.pid has the word "9007199254740993.0" (any case)"#,
                    "match",
                    "9007199254740993.0"
                )
            )
        )
    );
}

/// Measured on Elasticsearch 9.5.6: the clauses that a comparison would get wrong.
#[test]
fn a_star_of_a_term_is_left_to_a_constant_keyword_field() {
    let clause = term("data_stream.dataset", r#""value":"ng*nx""#);
    let asked = r#"(<term(data_stream.dataset, "ng*nx"), not computed>, else false)"#;
    assert_eq!(taken(ECS, &clause), not(asked), "{clause}");
}

#[test]
fn a_caseless_pattern_of_a_constant_keyword_field_lowers_both_texts_whole() {
    let clause = like("data_stream.dataset", &caseless("Ng*"));
    let lowered = r#"not (({some: data_stream.dataset, as: t, where: {element: t} is like "*" (wildcards: *?) and lower({element: t}) (case: full) is like "ng*" (wildcards: *?}, else false), else false)"#;
    assert_eq!(taken(ECS, &clause), lowered, "{clause}");
}

#[test]
fn a_term_of_an_unknown_mapping_finds_a_boolean_or_asks_the_index() {
    for (clause, expected) in [
        (
            term("my.field", &caseless("true")),
            format!(
                r#"my.field = "true" (any case of a to z) or my.field = true or {}"#,
                worded(
                    "my.field",
                    r#"my.field has the word "true" (any case)"#,
                    "match",
                    "true",
                )
            ),
        ),
        // Written like an IPv6 address that is none: only the index reads it.
        (
            term("my.field", r#""value":"::ffff:1.2.3""#),
            r#"(<term(my.field, "::ffff:1.2.3"), not computed>, else false) or false"#.to_owned(),
        ),
    ] {
        assert_eq!(
            taken(OWN, &clause),
            either("my.field", &expected),
            "{clause}"
        );
    }
}

#[test]
fn a_term_that_a_typed_field_reads_its_own_way_is_left_to_the_index() {
    for (clause, field, value) in [
        (term("source.port", &caseless("22")), "source.port", "22"),
        (term("@timestamp", r#""value":1.5"#), "$time", "1.5"),
        (term("@timestamp", r#""value":"now-1d""#), "$time", "now-1d"),
        (
            term("event.risk_score", r#""value":"1.2345678""#),
            "event.risk_score",
            "1.2345678",
        ),
    ] {
        let asked = format!(r#"(<term({field}, "{value}"), not computed>, else false)"#);
        assert_eq!(taken(ECS, &clause), not(&asked), "{clause}");
    }
}

#[test]
fn a_field_cut_into_words_has_no_token_of_two_words_or_of_a_capital() {
    for clause in [
        term("message", &caseless("a b")),
        term("message", r#""value":"Cmd""#),
    ] {
        assert_eq!(taken(ECS, &clause), not("false"), "{clause}");
    }
}

#[test]
fn a_field_that_the_event_has_no_column_for_is_asked_of_the_event() {
    for (clause, asked) in [
        (
            term("_id", r#""value":"a""#),
            r#"term({row: true}, "_id", "a")"#,
        ),
        (
            like("_id", r#""value":"a*""#),
            r#"wildcard({row: true}, "_id", "a*")"#,
        ),
    ] {
        let asked = format!("(<{asked}, not computed>, else false)");
        assert_eq!(taken(ECS, &clause), not(&asked), "{clause}");
    }
}

#[test]
fn an_empty_should_takes_every_event_and_an_empty_pattern_none() {
    let should = r#"{"bool":{"should":[],"minimum_should_match":1}}"#;
    assert_eq!(taken(ECS, should), not("true"));
    let clause = like("process.name", r#""value":"""#);
    assert_eq!(taken(ECS, &clause), not("false"));
}

/// Java's `Double.toString`, as Elasticsearch writes a number into a text field.
#[test]
fn a_fraction_is_compared_as_java_writes_it() {
    for (value, text) in [
        ("1e7", "1.0E7"),
        ("1e2", "100.0"),
        ("1e-4", "1.0E-4"),
        ("1e-3", "0.001"),
    ] {
        let clause = term("process.name", &format!(r#""value":{value}"#));
        let expected = format!(r#"process.name = "{text}""#);
        assert_eq!(taken(ECS, &clause), not(&expected), "{clause}");
    }
}

#[test]
fn a_large_number_that_a_field_may_read_as_another_is_left_to_the_index() {
    // Past the least of 64 bits, and past 2 to the 53rd and not written whole.
    for value in [r#""-9223372036854775809""#, "1e19", "-9007199254740994.0"] {
        let clause = term("my.field", &format!(r#""value":{value}"#));
        let page = taken(OWN, &clause);
        assert!(page.contains("<term(my.field, "), "{clause}: {page}");
        assert!(!page.contains("my.field = "), "{clause}: {page}");
    }
    for value in ["1e19", "-9007199254740994.0"] {
        let clause = term("process.pid", &format!(r#""value":{value}"#));
        let page = taken(ECS, &clause);
        assert!(page.contains("<term(process.pid, "), "{clause}: {page}");
    }
}

#[test]
fn a_letter_of_two_forms_is_left_to_the_index_in_a_field_cut_into_words() {
    for clause in [
        term("message", r#""value":"ſ""#),
        like("message", r#""value":"*ς*""#),
    ] {
        let page = taken(ECS, &clause);
        assert!(page.contains("not computed"), "{clause}: {page}");
    }
}

#[test]
fn a_field_cut_into_words_has_no_token_past_255_characters() {
    let long = "a".repeat(256);
    for clause in [
        term("message", &format!(r#""value":"{long}""#)),
        like("message", &format!(r#""value":"*{long}*""#)),
    ] {
        assert_eq!(taken(ECS, &clause), not("false"), "{clause}");
    }
}

/// A module holds no whole number past 64 signed bits, so none is compared.
#[test]
fn a_whole_number_past_64_signed_bits_is_not_compared() {
    let huge = r#""value":18446744073709551615"#;
    let page = taken(OWN, &term("my.field", huge));
    assert!(page.contains("<term(my.field, "), "{page}");
    assert!(!page.contains("my.field = "), "{page}");
    assert_eq!(taken(ECS, &term("process.pid", huge)), not("false"));
    for field in [
        "@timestamp",
        "source.ip",
        "event.risk_score",
        "dll.code_signature.exists",
    ] {
        let page = taken(ECS, &term(field, huge));
        assert!(page.contains("not computed"), "{page}");
    }
}

/// Elasticsearch reads "1000" as the year 1000, which no module can write.
#[test]
fn a_time_past_what_a_module_writes_is_left_to_the_index() {
    let clause = term("@timestamp", r#""value":"1000""#);
    let asked = r#"(<term($time, "1000"), not computed>, else false)"#;
    assert_eq!(taken(ECS, &clause), not(asked), "{clause}");
}

/// `日本` has a token, which a test of a word does not see.
#[test]
fn a_star_alone_of_a_field_cut_into_words_is_left_to_the_index() {
    for value in ["*", "**"] {
        let clause = like("message", &format!(r#""value":"{value}""#));
        let asked = format!(r#"(<wildcard(message, "{value}"), not computed>, else false)"#);
        assert_eq!(taken(ECS, &clause), not(&asked), "{clause}");
    }
}

/// Each `via` of a module, as the names and definitions in it, and what it stands on.
fn named(of: &Json, into: &mut Vec<(Vec<String>, String)>) {
    match of {
        Json::Object(members) => {
            if let Some(Json::Array(steps)) = members.get("via") {
                let steps = steps.iter().map(Json::to_compact).collect();
                into.push((steps, of.to_compact()));
            }
            for (_, one) in members {
                named(one, into);
            }
        }
        Json::Array(all) => all.iter().for_each(|one| named(one, into)),
        _ => {}
    }
}

/// Of two exclusions, each test names its own, with its home, and the filter both.
fn holds_the_names_of_two(module: &str) {
    let step =
        |name: &str, home: &str| format!(r#"{{"name":"exclusion::{name}","definition":"{home}"}}"#);
    let (one, other) = (step("one", "rule"), step("other", "shared.toml"));
    let mut found = Vec::new();
    named(&Json::parse(module).unwrap(), &mut found);
    let on = |via: &[&String]| -> Vec<&str> {
        let is = |steps: &Vec<String>| steps.iter().eq(via.iter().copied());
        let found = found.iter().filter(|(steps, _)| is(steps));
        found.map(|(_, of)| of.as_str()).collect()
    };
    assert_eq!(on(&[&one, &other]).len(), 1, "{module}");
    for (step, value, not) in [(&one, "\"aa\"", "\"bb\""), (&other, "\"bb\"", "\"aa\"")] {
        let [test] = on(&[step])[..] else {
            panic!("{step} is not on one test: {module}");
        };
        assert!(test.contains(value) && !test.contains(not), "{test}");
    }
}

#[test]
fn each_of_two_exclusions_is_named_by_its_own_test() {
    let entries = || {
        let shared = Entry {
            name: "other".to_owned(),
            home: "shared.toml".to_owned(),
        };
        [entry("one"), shared]
    };

    let context = kuery::Context {
        indices: ECS,
        ..Default::default()
    };
    let lowered = kuery::lower("event.code: 1", context).unwrap();
    let clause =
        |value: &str| Json::parse(&term("user.name", &format!(r#""value":"{value}""#))).unwrap();
    let [one, other] = entries();
    let beside = [(one, clause("aa")), (other, clause("bb"))];
    holds_the_names_of_two(&filtered(lowered, &beside, ECS).unwrap().module.write());

    let definitions = Definitions::default();
    let lowered = falco::lower("evt.type = open", &definitions).unwrap();
    let exception = |values: Vec<Item>| Exception {
        name: "known".to_owned(),
        fields: Some(Strs::Many(vec!["proc.name".into()])),
        comps: None,
        values,
    };
    let of = |value: &str| exception(vec![Item::List(vec![Item::Scalar(value.into())])]);
    let [one, other] = entries();
    // The first has no values, so it excludes nothing and is named nowhere.
    let beside = [
        (entry("none"), exception(Vec::new())),
        (one, of("aa")),
        (other, of("bb")),
    ];
    let made = excepted(lowered, &beside, &definitions).unwrap();
    holds_the_names_of_two(&made.module.write());
}
