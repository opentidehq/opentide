//! Every diagnostic code with a query that triggers it, the catalogue (generator, loader and
//! sync, with made-up schemas) and the single walk.

use crate::catalog::{CATALOG_FILE, Catalog, CatalogError, KeyType, Lookup};
use crate::sync::{EVENT_TYPES, SyncError, generate, schema_url, sync};
use crate::{Context, Engine, Finding, Profile, analyze_with, check, findings};
use opentide_core::{Severity, codes};

fn catalog() -> Catalog {
    let schemas = [
        (
            "door_entry",
            include_str!("../tests/schemas/door_entry.schema.json"),
        ),
        (
            "printer_job",
            include_str!("../tests/schemas/printer_job.schema.json"),
        ),
    ]
    .map(|(name, text)| (name.to_owned(), text.as_bytes().to_vec()));
    generate("2026-01-02", &schemas).expect("the test schemas")
}

fn run(source: &str, profile: Profile) -> Vec<Finding> {
    let catalog = catalog();
    findings(
        source,
        &Context {
            profile,
            catalog: Some(&catalog),
            event_types: &[],
        },
    )
}

fn found(source: &str, profile: Profile) -> Vec<&'static str> {
    run(source, profile).iter().map(|f| f.code).collect()
}

/// The codes of a query read with no catalogue, but for the note that says so.
fn plain(source: &str, profile: Profile) -> Vec<&'static str> {
    findings(
        source,
        &Context {
            profile,
            ..Context::default()
        },
    )
    .iter()
    .map(|f| f.code)
    .filter(|&c| c != codes::LEQL_CATALOGUE_NOT_SYNCED)
    .collect()
}

/// A rule over `door_entry` with `condition`.
fn rule(condition: &str) -> Vec<&'static str> {
    found(
        &format!("from(event_type = door_entry) where({condition})"),
        Profile::Rule,
    )
}

#[test]
fn a_parse_error_is_the_only_finding() {
    for source in [
        "where(a = )",
        "where(a",
        "where(a))",
        "where(\"x)",
        "where(a IN b)",
        "where(a CONTAINS [b])",
        "where(a > [1])",
        "where(NOT NOT a)",
        "where(a ! 1)",
        "a = 1",
        "",
        "from(event_type = x) where(a)",
        "where(a) calculate(median:b)",
        "where(a) where(b)",
        "where(a) from(event_type = x)",
        "select(a) select(b)",
        "where(a) having(count > x)",
        "where(a) having(count IN [1])",
        "where(a) limit(x)",
        "where(a) calculate(percentile(101):b)",
    ] {
        assert_eq!(
            plain(source, Profile::Search),
            [codes::LEQL_PARSE_ERROR],
            "{source}"
        );
    }
}

#[test]
fn a_rule_needs_from_and_where() {
    assert_eq!(
        found("where(forced=true)", Profile::Rule),
        [codes::LEQL_RULE_NEEDS_FROM]
    );
    assert_eq!(
        found("from(event_type = door_entry)", Profile::Rule),
        [codes::LEQL_RULE_NEEDS_WHERE]
    );
    assert_eq!(
        found("", Profile::Exception),
        [codes::LEQL_RULE_NEEDS_WHERE]
    );
    // A `where` that tests no key.
    assert_eq!(
        found("from(event_type = door_entry) where(/x/)", Profile::Rule),
        [codes::LEQL_RULE_NEEDS_WHERE, codes::LEQL_KEYWORD_IN_RULE]
    );
}

#[test]
fn a_rule_has_no_other_clause() {
    for clause in [
        "select(note)",
        "groupby(note)",
        "calculate(count)",
        "having(count > 1)",
        "sort(asc)",
        "limit(1)",
        "timeslice(1)",
    ] {
        assert_eq!(
            found(
                &format!("from(event_type = door_entry) where(forced=true) {clause}"),
                Profile::Rule
            ),
            [codes::LEQL_CLAUSE_IN_RULE],
            "{clause}"
        );
    }
    assert!(
        found(
            "from(event_type = door_entry) where(forced=true)",
            Profile::Exception
        )
        .contains(&codes::LEQL_CLAUSE_IN_RULE)
    );
}

#[test]
fn a_rule_writes_its_and() {
    assert_eq!(rule("forced=true note=x"), [codes::LEQL_IMPLICIT_AND]);
    assert_eq!(rule("forced=true (note=x)"), [codes::LEQL_IMPLICIT_AND]);
    assert!(rule("forced=true AND note=x OR NOT note=y").is_empty());
    // Rapid7's `expr1 NOT expr2`.
    assert!(rule("forced=true NOT note=x").is_empty());
    assert!(found("where(a b)", Profile::Search).is_empty());
}

#[test]
fn clauses_come_in_order() {
    for source in [
        "calculate(count) where(a)",
        "where(a) limit(1) sort(asc)",
        "where(a) limit(1) limit(2)",
    ] {
        assert_eq!(
            plain(source, Profile::Search),
            [codes::LEQL_CLAUSE_ORDER],
            "{source}"
        );
    }
    assert_eq!(
        plain(
            "where(forced=true) from(event_type = door_entry)",
            Profile::Rule
        ),
        [codes::LEQL_PARSE_ERROR]
    );
}

#[test]
fn negations() {
    for source in [
        "where(a !CONTAINS b)",
        "where(a ! IN [b])",
        "where(a NOT = b)",
        "where(a NOT > 1)",
        "where(a NOT != b)",
    ] {
        assert_eq!(
            plain(source, Profile::Search),
            [codes::LEQL_BAD_NEGATION],
            "{source}"
        );
    }
    assert!(
        plain(
            "where(a != b AND a !== c AND a !>= 1 AND a NOT IIN [b])",
            Profile::Search
        )
        .is_empty()
    );
}

#[test]
fn cidr_blocks() {
    for block in [
        "10.0.0.0/0",
        "10.0.0.0/33",
        "10.0.0.0",
        "10.0.0/8",
        "fc00::/7",
        "10.0.0.0/+8",
        "99999999999999999999.0.0.0/8",
    ] {
        assert_eq!(
            plain(&format!("where(a = IP({block}))"), Profile::Search),
            [codes::LEQL_BAD_CIDR],
            "{block}"
        );
    }
    assert!(
        plain(
            "where(a = IP(10.0.0.0/32) OR a IN [IP(\"10.0.0.0/1\")])",
            Profile::Search
        )
        .is_empty()
    );
}

#[test]
fn regular_expressions() {
    for regex in [
        "/(?=a)/",
        "/a(/",
        r"/(a)\1/",
        "/a/g",
        "/a{1001}/",
        "/[b-a]/",
    ] {
        assert_eq!(
            plain(&format!("where(a = {regex})"), Profile::Search),
            [codes::LEQL_BAD_REGEX],
            "{regex}"
        );
        assert_eq!(
            plain(&format!("where({regex})"), Profile::Search),
            [codes::LEQL_BAD_REGEX],
            "{regex}"
        );
    }
    assert!(plain(r"where(a = /(?P<x>\d+)\/b/i)", Profile::Search).is_empty());
}

#[test]
fn groupby_takes_five_keys() {
    assert_eq!(
        found("groupby(a, b, c, d, e, f)", Profile::Search)
            .iter()
            .filter(|c| **c == codes::LEQL_GROUPBY_KEYS)
            .count(),
        1
    );
    assert!(
        !found(
            "groupby(note, forced, attempts, tags, result)",
            Profile::Search
        )
        .contains(&codes::LEQL_GROUPBY_KEYS)
    );
}

#[test]
fn unknown_event_type_suggests_the_nearest() {
    let out = run(
        "from(event_type = door_entri) where(nothing = 1)",
        Profile::Rule,
    );
    assert_eq!(out.len(), 1, "{out:?}");
    assert_eq!(
        (out[0].code, out[0].severity),
        (codes::LEQL_UNKNOWN_EVENT_TYPE, Severity::Warning)
    );
    assert_eq!(out[0].suggestion.as_deref(), Some("door_entry"));
}

#[test]
fn unknown_keys() {
    let out = run(
        "from(event_type = door_entry) where(badge_holdr = x)",
        Profile::Rule,
    );
    assert_eq!(out[0].code, codes::LEQL_UNKNOWN_KEY);
    assert_eq!(out[0].severity, Severity::Warning);
    assert_eq!(out[0].suggestion.as_deref(), Some("badge_holder"));
    for condition in [
        "nope/",
        "a == note",
        "ALL(note, nope) = x",
        "note.deeper = x",
        "page_count = 1",
    ] {
        assert_eq!(rule(condition), [codes::LEQL_UNKNOWN_KEY], "{condition}");
    }
    for condition in [
        "holder = x",
        "who = x",
        "door.name = x",
        "door.* = x",
        "door/",
        "tags = x",
        "tags.0 = x",
        "visitors.name = x",
        "visitors.3.name = x",
        "source_json.anything.at.all = x",
        "custom_data.x = 1",
        "\"badge_holder\" = x",
    ] {
        assert!(
            rule(condition).is_empty(),
            "{condition}: {:?}",
            rule(condition)
        );
    }
}

#[test]
fn keys_beside_the_query_are_read_against_its_event_type() {
    let catalog = catalog();
    let ctx = Context {
        profile: Profile::Rule,
        catalog: Some(&catalog),
        event_types: &[],
    };
    let query = "from(event_type = door_entry) where(badge_holder = /(?P<who_cap>.*)/)";
    let keys = [
        "badge_holder",
        "badge_holdr",
        "#log",
        "who_cap",
        "source_json.x",
        "\"badge_holder\"",
        "nope",
    ];
    let out = crate::unknown_keys(query, &keys, &ctx);
    let places: Vec<usize> = out.iter().map(|(place, _)| *place).collect();
    assert_eq!(places, [1, 6], "{out:?}");
    assert_eq!(out[0].1.code, codes::LEQL_UNKNOWN_KEY);
    assert_eq!(out[0].1.severity, Severity::Warning);
    assert_eq!(out[0].1.suggestion.as_deref(), Some("badge_holder"));
    // No catalogue, no event type or no query: nothing to read them against.
    assert!(crate::unknown_keys(query, &keys, &Context::default()).is_empty());
    let other = "from(event_type = nothing) where(a = 1)";
    assert!(crate::unknown_keys(other, &keys, &ctx).is_empty());
    assert!(crate::unknown_keys("where(", &keys, &ctx).is_empty());
}

#[test]
fn a_search_reads_keys_against_its_log_sets_as_a_warning() {
    let out = run("where(page_count > 1 AND nope = 1)", Profile::Search);
    assert_eq!(out.len(), 1, "{out:?}");
    assert_eq!(
        (out[0].code, out[0].severity),
        (codes::LEQL_UNKNOWN_KEY, Severity::Warning)
    );
    let catalog = catalog();
    let context = Context {
        profile: Profile::Search,
        catalog: Some(&catalog),
        event_types: &["door_entry"],
    };
    assert_eq!(
        findings("where(page_count > 1)", &context)[0].code,
        codes::LEQL_UNKNOWN_KEY
    );
    // Log Search's own `#log`, and the keys a regex extracts.
    assert!(
        findings(
            "where(/sale (?P<total>\\d+)/) groupby(#log) calculate(sum:total)",
            &context
        )
        .is_empty()
    );
}

#[test]
fn unknown_values() {
    for condition in [
        "result = GRANTD",
        "result != NOPE",
        "result IN [GRANTED, NOPE]",
        "result STARTS-WITH denied",
        "result ICONTAINS xyz",
        "result ICONTAINS-ANY [bad, xyz]",
        "door.zone = ROOF",
    ] {
        assert_eq!(rule(condition), [codes::LEQL_UNKNOWN_VALUE], "{condition}");
    }
    for condition in [
        "result = GRANTED",
        "result = 'DENIED_EXPIRED'",
        "result IIN [granted]",
        "result CONTAINS-ALL [PIN, EXPIRED]",
        "result = NOCASE(granted)",
        "result ISTARTS-WITH \"denied\"",
        "result CONTAINS BAD",
        "result CONTAINS-ALL [DENIED, PIN]",
        "result = /x/",
        "result IN ${list}",
        "result = null",
    ] {
        assert!(
            rule(condition).is_empty(),
            "{condition}: {:?}",
            rule(condition)
        );
    }
}

#[test]
fn type_mismatches() {
    for condition in [
        "note > 1",
        "result <= 1",
        "reader_ip > 1",
        "note = IP(10.0.0.0/8)",
        "attempts = IP(10.0.0.0/8)",
    ] {
        assert_eq!(rule(condition), [codes::LEQL_TYPE_MISMATCH], "{condition}");
    }
    for condition in [
        "attempts > 3",
        "attempts = many",
        "attempts = \"3\"",
        "timestamp > 1700000000000",
        "reader_ip = IP(10.0.0.0/8)",
        "source_json.x > 1",
    ] {
        assert!(
            rule(condition).is_empty(),
            "{condition}: {:?}",
            rule(condition)
        );
    }
}

#[test]
fn without_a_catalogue_the_checks_say_they_did_not_run() {
    let context = Context {
        profile: Profile::Rule,
        ..Context::default()
    };
    let out = findings("from(event_type = door_entry) where(nope = 1)", &context);
    assert_eq!(out.len(), 1);
    assert_eq!(
        (out[0].code, out[0].severity),
        (codes::LEQL_CATALOGUE_NOT_SYNCED, Severity::Information)
    );
    // Nothing to check, nothing to say.
    assert!(findings("where(word)", &Context::default()).is_empty());
    let catalog = catalog();
    let exception = Context {
        profile: Profile::Exception,
        catalog: Some(&catalog),
        event_types: &[],
    };
    assert_eq!(
        findings("where(nope = 1)", &exception)[0].code,
        codes::LEQL_CATALOGUE_NOT_SYNCED
    );
}

#[test]
fn the_engine_reads_a_setting() {
    use opentide_highlight::{QueryEngine as _, Setting};
    let result = Engine.analyze_for("where(a)", &Setting::default());
    assert!(result.diagnostics.is_empty() && !result.tokens.is_empty());
    assert_eq!(Engine.language().as_str(), "leql");
    let result = analyze_with("where(a)", &Context::default());
    assert!(result.diagnostics.is_empty());
}

#[test]
fn the_walk_visits_each_element_once() {
    let source = "from(event_type = door_entry) where(result = GRANTED AND (a OR NOT b))";
    let (root, _) = crate::debug_syntax(source);
    check::VISITS.with(|v| v.set(0));
    let _ = run(source, Profile::Rule);
    assert_eq!(
        check::VISITS.with(std::cell::Cell::get),
        root.descendants_with_tokens().count()
    );
}

#[test]
fn a_list_beside_an_open_alternative_is_not_closed() {
    let schema = br#"{"properties":{
        "open":{"anyOf":[{"enum":["A"]},{"type":"string"}]},
        "either":{"oneOf":[{"enum":["A"]},{"const":"B"},{"type":"null"}]},
        "both":{"allOf":[{"type":"string"},{"enum":["A"]}]}
    }}"#;
    let catalog = generate("d", &[("x".to_owned(), schema.to_vec())]).expect("the schema");
    let values = |path: &str| match catalog
        .event_type("x")
        .expect("x")
        .keys
        .iter()
        .find(|k| k.path == path)
    {
        Some(key) => key.values.clone(),
        None => panic!("no key {path}"),
    };
    assert!(values("open").is_empty());
    assert_eq!(values("either"), ["A", "B"]);
    assert_eq!(values("both"), ["A"]);
}

#[test]
fn the_generator_reads_a_schema() {
    let catalog = catalog();
    let door = catalog.event_type("door_entry").expect("door_entry");
    let key = |path: &str| match door.lookup(path) {
        Lookup::Known(keys) => keys[0].clone(),
        other => panic!("{path}: {other:?}"),
    };
    assert_eq!(key("timestamp").kind, KeyType::Datetime);
    assert_eq!(key("reader_ip").kind, KeyType::Address);
    assert_eq!(key("reader_ip").format, "ipv4,ipv6");
    assert_eq!(key("timestamp").format, "date-time");
    assert_eq!(key("note").format, "");
    assert_eq!(key("attempts").kind, KeyType::Number);
    assert_eq!(key("forced").kind, KeyType::Boolean);
    assert_eq!(key("visitors.badge").kind, KeyType::Number);
    assert_eq!(key("result").values.len(), 4);
    assert_eq!(key("who").path, "badge_holder");
    assert!(key("badge_holder").attributed);
    assert!(key("source_json").open);
    assert_eq!(door.sha256.len(), 64);
    // `reader_ip` has no format in `printer_job`: inferred from the other schema.
    let printer = catalog.event_type("printer_job").expect("printer_job");
    assert!(matches!(
        printer.lookup("reader_ip"),
        Lookup::Known(k) if k[0].kind == KeyType::Address
    ));
    assert!(matches!(
        generate("d", &[("x".to_owned(), b"nope".to_vec())]),
        Err(SyncError::Schema { .. })
    ));
    assert!(matches!(
        generate("d", &[("x".to_owned(), b"{}".to_vec())]),
        Err(SyncError::Schema { .. })
    ));
}

#[test]
fn the_loader_reads_what_was_written() {
    let text = catalog().to_toml().expect("TOML");
    let loaded = Catalog::load(|name| {
        assert_eq!(name, CATALOG_FILE);
        Ok(text.clone())
    })
    .expect("loads")
    .expect("there");
    assert_eq!(loaded.data(), catalog().data());
    assert!(
        Catalog::load(|_| Err(std::io::ErrorKind::NotFound.into()))
            .expect("no catalogue is no error")
            .is_none()
    );
    assert!(matches!(
        Catalog::load(|_| Err(std::io::ErrorKind::PermissionDenied.into())),
        Err(CatalogError::Read(_))
    ));
    assert!(matches!(
        Catalog::parse("format = 9\nfetched = \"d\""),
        Err(CatalogError::Format(9))
    ));
    assert!(matches!(Catalog::parse("{"), Err(CatalogError::Parse(_))));
}

#[test]
fn sync_fetches_every_schema_and_records_date_and_hash() {
    let mut asked = Vec::new();
    let catalog = sync("2026-12-24", |url| {
        asked.push(url.to_owned());
        Ok(br#"{"properties":{"k":{"type":"string"}}}"#.to_vec())
    })
    .expect("syncs");
    assert_eq!(asked.len(), EVENT_TYPES.len());
    assert_eq!(asked[0], schema_url("ad_admin"));
    assert_eq!(catalog.data().fetched, "2026-12-24");
    let expected = crate::sync::sha256(br#"{"properties":{"k":{"type":"string"}}}"#);
    assert!(
        catalog
            .data()
            .event_types
            .iter()
            .all(|e| e.sha256 == expected)
    );
    let failed = sync("d", |_| Err("offline".to_owned()));
    assert!(matches!(failed, Err(SyncError::Fetch { .. })));
}

#[test]
fn timeslices() {
    for slice in ["0", "201", "1w", "10M", "0s", "1h30m", "-5"] {
        assert_eq!(
            plain(&format!("where(a) timeslice({slice})"), Profile::Search),
            [codes::LEQL_TIMESLICE],
            "{slice}"
        );
    }
    for slice in ["1", "200", "10m", "90s", "2h", "1d"] {
        assert!(
            plain(&format!("where(a) timeslice({slice})"), Profile::Search).is_empty(),
            "{slice}"
        );
    }
}

#[test]
fn a_rule_searches_no_keyword() {
    for term in ["evil.exe", "\"evil\"", "/evil/i"] {
        assert_eq!(
            rule(&format!("forced=true AND {term}")),
            [codes::LEQL_KEYWORD_IN_RULE],
            "{term}"
        );
        assert_eq!(
            plain(&format!("where(forced=true OR {term})"), Profile::Exception),
            [codes::LEQL_KEYWORD_IN_RULE],
            "{term}"
        );
        assert!(plain(&format!("where({term})"), Profile::Search).is_empty());
    }
}

/// The Custom Detection Rules FAQ's own refused example.
#[test]
fn the_faq_example_is_refused() {
    let source = "from(event_type = ingress_auth)\nwhere(\"result\" = \"FAILED_BAD_PASSWORD\" \
                  \"geoip_country_name\" != \"United States\")";
    assert_eq!(plain(source, Profile::Rule), [codes::LEQL_IMPLICIT_AND]);
    let fixed = source.replace("\" \"geoip", "\" AND \"geoip");
    assert!(plain(&fixed, Profile::Rule).is_empty());
    assert_eq!(
        plain("where(a=1 b=2)", Profile::Exception),
        [codes::LEQL_IMPLICIT_AND]
    );
}

#[test]
fn not_before_an_open_or_is_a_warning() {
    for source in [
        "where(NOT a=1 OR b=2)",
        "where(a=1 NOT b=2 OR c=3)",
        "where(c=3 OR NOT (a=1) OR b=2)",
    ] {
        let out = findings(source, &Context::default());
        let found: Vec<_> = out
            .iter()
            .filter(|f| f.code == codes::LEQL_NOT_PRECEDENCE)
            .collect();
        assert_eq!(found.len(), 1, "{source}: {out:?}");
        assert_eq!(found[0].severity, Severity::Warning);
    }
    for source in [
        "where(a=1 OR NOT b=2)",
        "where((NOT a=1) OR b=2)",
        "where(a=1 NOT (b=2 OR c=3))",
        "where(a=1 AND NOT b=2)",
    ] {
        assert!(plain(source, Profile::Search).is_empty(), "{source}");
    }
}

#[test]
fn loose_in_a_rule_is_a_warning() {
    let out = run(
        "from(event_type = door_entry) where(note = x, loose)",
        Profile::Rule,
    );
    assert_eq!(out.len(), 1, "{out:?}");
    assert_eq!(
        (out[0].code, out[0].severity),
        (codes::LEQL_LOOSE_IN_RULE, Severity::Warning)
    );
    assert!(plain("where(a = x, loose)", Profile::Search).is_empty());
}

#[test]
fn select_is_first_and_alone() {
    for source in [
        "where(a) select(b)",
        "select(a) groupby(b)",
        "select(a) calculate(count)",
    ] {
        assert_eq!(
            plain(source, Profile::Search),
            [codes::LEQL_SELECT],
            "{source}"
        );
    }
    assert!(plain("select(a) where(b) limit(2)", Profile::Search).is_empty());
}

#[test]
fn having_names_what_is_calculated() {
    for source in [
        "groupby(a) calculate(unique:b) having(unique:c > 1)",
        "groupby(a) calculate(unique:b) having(sum:b > 1)",
        "groupby(a) having(sum:b > 1)",
        "groupby(a) calculate(percentile(95):b) having(percentile(99):b > 1)",
    ] {
        assert_eq!(
            plain(source, Profile::Search),
            [codes::LEQL_HAVING],
            "{source}"
        );
    }
    for source in [
        "groupby(a) calculate(unique:b) having(unique:b > 1)",
        "groupby(a) having(count > 15)",
        "groupby(a) calculate(COUNT) having(count > 15)",
        "groupby(a) calculate(unique:b) having(count > 1)",
        "groupby(a) calculate(pctl(95):b) having(percentile(95.0):b > 1)",
        "groupby(a) calculate(sd:\"b\") having(standarddeviation:b > 1)",
    ] {
        assert!(plain(source, Profile::Search).is_empty(), "{source}");
    }
}

#[test]
fn an_ip_on_its_own_is_one_finding() {
    for source in ["where(IP(10.0.0.0/8))", "where(a=1 AND ip (10.0.0.0/8))"] {
        assert_eq!(
            plain(source, Profile::Search),
            [codes::LEQL_BAD_CIDR],
            "{source}"
        );
    }
    assert_eq!(
        plain("where(IP(10.0.0.0/8))", Profile::Exception),
        [codes::LEQL_RULE_NEEDS_WHERE, codes::LEQL_BAD_CIDR]
    );
}

#[test]
fn a_value_is_an_error_in_every_profile() {
    for (source, profile) in [
        ("where(result = NOPE)", Profile::Search),
        (
            "from(event_type = door_entry) where(result = NOPE)",
            Profile::Rule,
        ),
    ] {
        let out = run(source, profile);
        assert_eq!(
            (out[0].code, out[0].severity),
            (codes::LEQL_UNKNOWN_VALUE, Severity::Error),
            "{source}"
        );
    }
}

/// Each operator's test and case rule against the closed list (`GRANTED`, `DENIED_*`).
#[test]
fn each_operator_reads_a_closed_list_by_its_rule() {
    // `loose` is partial and in any case (and a warning in a rule).
    assert_eq!(rule("result = grant, loose"), [codes::LEQL_LOOSE_IN_RULE]);
    // Another letter case: a warning for `=` and `IN`, whose case rule is not documented.
    for condition in ["result = granted", "result IN [granted]"] {
        assert_eq!(rule(condition), [codes::LEQL_VALUE_CASE], "{condition}");
    }
    for (condition, unknown) in [
        ("result != granted", false),
        ("result != grunted", true),
        ("result = grunted", true),
        ("result NOT IIN [granted]", false),
        ("result CONTAINS RANT", false),
        ("result CONTAINS rant", true),
        ("result ICONTAINS RaNt", false),
        ("result ICONTAINS-ALL [rant, zzz]", true),
        ("result STARTS-WITH GRAN", false),
        ("result STARTS-WITH RANT", true),
        ("result STARTS-WITH-ANY [GRAN, DEN]", false),
        ("result ISTARTS-WITH gran", false),
        ("result ISTARTS-WITH-ANY [rant]", true),
    ] {
        let expected: &[&str] = if unknown {
            &[codes::LEQL_UNKNOWN_VALUE]
        } else {
            &[]
        };
        assert_eq!(rule(condition), expected, "{condition}");
    }
}

#[test]
fn a_search_over_unknown_log_sets_says_so() {
    let catalog = catalog();
    let context = Context {
        profile: Profile::Search,
        catalog: Some(&catalog),
        event_types: &["nothing"],
    };
    assert_eq!(
        findings("where(a = 1)", &context)[0].code,
        codes::LEQL_CATALOGUE_NOT_SYNCED
    );
}

#[test]
fn same_query_reads_tokens() {
    for (a, b) in [
        (
            "from(event_type = \"process_start_event\")where(osType = \"example\")",
            "from(event_type=process_start_event) where(osType=\"example\")",
        ),
        (
            "from(event_type = '''x''') where(a=1)",
            "from(event_type = x)\nwhere( a = 1 )",
        ),
        ("where(a", "where(a"),
        ("where(a = 1 AND b = 2)", "WHERE(a = 1 and b = 2)"),
        ("where(a = 1 Or NOT b = 2)", "where(a = 1 OR not b = 2)"),
        ("where(a in [x])", "where(a IN [x])"),
        (
            "where(a = 1) groupby(b) calculate(count)",
            "where(a = 1) GroupBy(b) CALCULATE(COUNT)",
        ),
    ] {
        assert!(crate::same_query(a, b), "{a} / {b}");
        assert!(crate::same_query(b, a), "{b} / {a}");
    }
    for (a, b) in [
        ("where(a = 1)", "where(a = \"1\")"),
        // Keys, values and strings keep their case, a word used as one too.
        ("where(a = x)", "where(A = x)"),
        ("where(a = x)", "where(a = X)"),
        ("where(a = \"and\")", "where(a = \"AND\")"),
        ("where(sort = 1)", "where(SORT = 1)"),
        ("where(a = in)", "where(a = IN)"),
        ("where(a = 1)", "where(a = 1) limit(1)"),
        ("where(a b)", "where(ab)"),
        ("where(a", "where( a"),
        ("where(a)", "where(a"),
        (
            "from(event_type = x) where(a)",
            "from(event_type = X) where(a)",
        ),
        ("where(event_type = \"x\")", "where(event_type = x)"),
    ] {
        assert!(!crate::same_query(a, b), "{a} / {b}");
    }
}
