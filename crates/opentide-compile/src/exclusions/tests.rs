use opentide_schema::configuration::exclusions::WorkspaceExclusions;

use super::*;

const DAY: jiff::civil::Date = jiff::civil::date(2026, 6, 30);

fn list(yaml: &str) -> Json {
    let document = opentide_schema::node::load(yaml).unwrap();
    Json::from_node(document.root_node().unwrap())
}

/// A block whose form takes every entry: a Sentinel rule with no `trigger`.
fn sentinel() -> Target {
    Target::of(
        PlatformId::Sentinel,
        Some(&Json::object(Vec::<(String, Json)>::new())),
        "r",
    )
}

fn run(base: &str, yaml: &str, tenant: &str) -> Result<String, Vec<Finding>> {
    compile_written(base, Some(&list(yaml)), &sentinel(), tenant, DAY)
}

fn ok(yaml: &str) -> String {
    run("SecurityEvent", yaml, "lab").unwrap()
}

/// The `| where not(...)` line of one entry with these conditions.
fn matched(conditions: &str) -> String {
    let query = ok(&format!(
        "- {{name: a, reason: r, owner: o, match: {conditions}}}\n"
    ));
    query.strip_prefix("SecurityEvent\n").unwrap().to_owned()
}

fn codes_of(found: Result<String, Vec<Finding>>) -> Vec<&'static str> {
    found
        .unwrap_err()
        .iter()
        .map(|finding| finding.code)
        .collect()
}

#[test]
fn each_operator() {
    for (condition, written) in [
        ("{field: Computer, is: a}", "Computer =~ \"a\""),
        (
            "{field: Computer, is: [a, b]}",
            "Computer in~ (\"a\", \"b\")",
        ),
        (
            "{field: EventID, is: 4688}",
            "coalesce(EventID == 4688, false)",
        ),
        (
            "{field: EventID, is: [1, 2]}",
            "coalesce(EventID in (1, 2), false)",
        ),
        (
            "{field: EventID, is: 1.5}",
            "coalesce(EventID == 1.5, false)",
        ),
        (
            "{field: EventID, is: true}",
            "coalesce(EventID == true, false)",
        ),
        (
            "{field: Custom, is: [a, b, 1, 2]}",
            "(Custom in~ (\"a\", \"b\") or coalesce(Custom in (1, 2), false))",
        ),
        (
            "{field: Custom, is: [a, false]}",
            "(Custom =~ \"a\" or coalesce(Custom == false, false))",
        ),
        (
            "{field: Account, contains: svc}",
            "Account contains \"svc\"",
        ),
        (
            "{field: Account, starts_with: svc}",
            "Account startswith \"svc\"",
        ),
        (
            "{field: Account, ends_with: svc}",
            "Account endswith \"svc\"",
        ),
        (
            "{field: IpAddress, cidr: 10.0.0.0/24}",
            "coalesce(ipv4_is_in_any_range(IpAddress, \"10.0.0.0/24\"), false)",
        ),
        (
            "{field: IpAddress, cidr: [10.0.0.0/24, 192.168.0.1]}",
            "coalesce(ipv4_is_in_any_range(IpAddress, \"10.0.0.0/24\", \"192.168.0.1\"), false)",
        ),
        (
            "{field: IpAddress, cidr: '2001:db8::/32'}",
            "coalesce(ipv6_is_in_any_range(IpAddress, \"2001:db8::/32\"), false)",
        ),
        (
            "{field: IpAddress, cidr: ['2001:db8::/32', 10.0.0.0/8, 'fe80::1']}",
            "(coalesce(ipv4_is_in_any_range(IpAddress, \"10.0.0.0/8\"), false) or \
             coalesce(ipv6_is_in_any_range(IpAddress, \"2001:db8::/32\", \"fe80::1\"), false))",
        ),
        ("{field: a.b, is: x}", "tostring(a.b) =~ \"x\""),
        ("{field: a.b, is: 1}", "coalesce(a.b == 1, false)"),
        (
            "{field: a.where.c, contains: x}",
            "tostring(a['where'].c) contains \"x\"",
        ),
        (
            "{field: a.b, cidr: 10.0.0.0/8}",
            "coalesce(ipv4_is_in_any_range(tostring(a.b), \"10.0.0.0/8\"), false)",
        ),
        ("{field: where, is: x}", "['where'] =~ \"x\""),
    ] {
        assert_eq!(
            matched(&format!("[{condition}]")),
            format!("| where not(({written}))"),
            "{condition}"
        );
    }
}

#[test]
fn conditions_are_anded_and_entries_ored_in_name_order() {
    let query = ok(
        "- name: b\n  reason: r\n  owner: o\n  match: [{field: B, is: b}]\n\
         - name: a\n  reason: r\n  owner: o\n  match:\n    - {field: X, is: x}\n    \
         - {field: Y, contains: y}\n    - {field: Z, ends_with: z}\n",
    );
    assert_eq!(
        query,
        "SecurityEvent\n| where not((X =~ \"x\" and Y contains \"y\" and Z endswith \"z\") or (B =~ \"b\"))"
    );
}

#[test]
fn text_is_escaped() {
    assert_eq!(
        matched("[{field: C, is: \"q\\\"u\\\\onte\"}]"),
        "| where not((C =~ \"q\\\"u\\\\onte\"))"
    );
}

/// Name order everywhere: the `let`s of the applicable entries, the query,
/// the one line of the `match` entries, then each `raw` text.
#[test]
fn lets_then_query_then_match_then_raw() {
    let query = run(
        "SecurityEvent\n",
        "- {name: m, reason: r, owner: o, match: [{field: A, is: a}]}\n\
         - {name: z, reason: r, owner: o, raw: \"| where B != x\\n\", let: {x: \"y\"}}\n\
         - {name: c, reason: r, owner: o, raw: '| where C', let: {x: \"y\", n: 1}}\n",
        "lab",
    )
    .unwrap();
    assert_eq!(
        query,
        "let x = \"y\";\nlet n = 1;\nSecurityEvent\n| where not((A =~ \"a\"))\n| where C\n| where B != x"
    );
}

#[test]
fn the_last_day_applies_and_the_next_does_not() {
    let yaml = |expires: &str| {
        format!("- {{name: a, reason: r, owner: o, expires: {expires}, raw: '| where A'}}\n")
    };
    assert_eq!(ok(&yaml("2026-06-30")), "SecurityEvent\n| where A");
    assert_eq!(ok(&yaml("2026-06-29")), "SecurityEvent");
}

#[test]
fn tenants_and_enabled_select_entries() {
    let yaml = "- {name: a, reason: r, owner: o, tenants: [lab, dev], raw: '| where A'}\n\
                - {name: b, reason: r, owner: o, tenants: [prod], raw: '| where B'}\n\
                - {name: c, reason: r, owner: o, enabled: false, raw: '| where C'}\n";
    assert_eq!(ok(yaml), "SecurityEvent\n| where A");
    assert_eq!(
        run("SecurityEvent", yaml, "prod").unwrap(),
        "SecurityEvent\n| where B"
    );
    assert_eq!(
        run("SecurityEvent", yaml, "other").unwrap(),
        "SecurityEvent"
    );
}

/// A string `let` is one escaped literal, whatever it holds (#2799): the
/// analysis path wrote it unescaped.
#[test]
fn a_string_let_cannot_carry_a_statement() {
    let query = ok(
        "- name: a\n  reason: r\n  owner: o\n  raw: '| where A != x'\n  let:\n    \
                    x: '\"; .drop table T; let y = \"'\n",
    );
    assert_eq!(
        query,
        "let x = \"\\\"; .drop table T; let y = \\\"\";\nSecurityEvent\n| where A != x"
    );
}

#[test]
fn let_faults_are_refused() {
    for yaml in [
        "- {name: a, reason: r, owner: o, raw: '| where A', let: {x: [1]}}\n",
        "- {name: a, reason: r, owner: o, raw: '| where A', let: {x: null}}\n",
        "- {name: a, reason: r, owner: o, raw: '| where A', let: {'x = 1; let y': 1}}\n",
        "- {name: a, reason: r, owner: o, raw: '| where A', let: {where: 1}}\n",
        "- {name: a, reason: r, owner: o, raw: '| where A', let: {x: 1}}\n\
         - {name: b, reason: r, owner: o, raw: '| where B', let: {x: 2}}\n",
    ] {
        assert_eq!(
            codes_of(run("SecurityEvent", yaml, "lab")),
            ["exclusion_let"],
            "{yaml}"
        );
    }
    assert_eq!(
        codes_of(run(
            "let x = 1;\nSecurityEvent",
            "- {name: a, reason: r, owner: o, raw: '| where A', let: {x: 1}}\n",
            "lab"
        )),
        ["exclusion_let"]
    );
    // Two tenants' bindings never meet.
    let apart = "- {name: a, reason: r, owner: o, tenants: [lab], raw: '| where A', let: {x: 1}}\n\
                 - {name: b, reason: r, owner: o, tenants: [prod], raw: '| where B', let: {x: 2}}\n";
    assert!(run("SecurityEvent", apart, "lab").is_ok());
}

#[test]
fn a_raw_that_is_no_filter_is_refused() {
    for raw in [
        "| summarize count()",
        "| take 0",
        "| project-away A",
        "| join (W) on H",
        "or true",
    ] {
        let found = run(
            "SecurityEvent",
            &format!("- {{name: a, reason: r, owner: o, raw: '{raw}'}}\n"),
            "lab",
        );
        assert_eq!(codes_of(found), ["exclusion_not_a_filter"], "{raw}");
    }
}

#[test]
fn a_compiled_query_the_check_refuses_names_its_entry() {
    let found = run(
        "SecurityEvent",
        "- {name: fine, reason: r, owner: o, raw: '| where A'}\n\
         - {name: broken, reason: r, owner: o, raw: '| where ('}\n",
        "lab",
    )
    .unwrap_err();
    assert_eq!(found[0].code, "exclusion_query");
    assert_eq!(found[0].index, Some(1));
    assert!(found[0].message.contains("`broken`"), "{found:?}");
    // A query that fails alone is not the exclusion's fault.
    assert!(
        run(
            "SecurityEvent | where (",
            "- {name: a, reason: r, owner: o, raw: '| where A'}\n",
            "lab"
        )
        .is_ok()
    );
}

#[test]
fn a_shape_fault_compiles_nothing() {
    let found = run("SecurityEvent", "- {raw: '| where A', reason: r}\n", "lab");
    assert_eq!(codes_of(found), ["exclusion_invalid", "exclusion_invalid"]);
}

/// The form before exclusions 1.0 is not read as `raw`, whatever tenant or
/// date it is compiled for.
#[test]
fn the_legacy_form_does_not_compile() {
    for legacy in [
        "- {query: '| where A', reason: r, tenant: prod, let: {x: 1}}\n",
        "- {name: a, reason: r, owner: o, raw: '| where A', tenant: prod}\n",
    ] {
        let found = run("SecurityEvent", legacy, "lab").unwrap_err();
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].code, "exclusion_invalid");
        assert!(found[0].message.contains("opentide migrate"), "{found:?}");
    }
}

#[test]
fn a_field_that_is_no_name_is_refused() {
    let found = run(
        "SecurityEvent",
        "- {name: a, reason: r, owner: o, match: [{field: 'A or 1==1', is: x}]}\n",
        "lab",
    );
    assert_eq!(codes_of(found), ["exclusion_field"]);
}

/// Three entries for `fabrikam`: one that expires on `DAY`, one the day
/// before, one disabled; and one for another tenant.
const DATED: &str = "\
- {name: z-today, reason: r, owner: o, match: [{field: Computer, is: a}], tenants: [fabrikam], expires: 2026-06-30}
- {name: yesterday, reason: r, owner: o, match: [{field: Computer, is: b}], tenants: [fabrikam], expires: 2026-06-29}
- {name: off, reason: r, owner: o, match: [{field: Computer, is: c}], enabled: false, expires: 2020-01-01}
- {name: elsewhere, reason: r, owner: o, match: [{field: Computer, is: d}], tenants: [contoso], expires: 2026-12-31}
- {name: always, reason: why, owner: who, match: [{field: Computer, is: e}]}
";

fn rule(exclusions: &str) -> Json {
    let indented: String = exclusions
        .lines()
        .flat_map(|line| ["      ", line, "\n"])
        .collect();
    list(&format!(
        "configurations:\n  sentinel:\n    exclusions:\n{indented}"
    ))
}

#[test]
fn the_rows_say_what_each_entry_does_on_the_date_by_name() {
    let rows = listed(
        &rule(DATED),
        PlatformId::Sentinel,
        Some("fabrikam"),
        DAY,
        &WorkspaceExclusions::default(),
    );
    let said: Vec<(&str, &str)> = rows
        .iter()
        .map(|row| {
            let text = |key: &str| row.get(key).and_then(Json::as_str).unwrap();
            (text("name"), text("status"))
        })
        .collect();
    assert_eq!(
        said,
        [
            ("always", "applied"),
            ("off", "disabled"),
            ("yesterday", "expired"),
            ("z-today", "applied"),
        ]
    );
    assert_eq!(
        rows[0].to_compact(),
        r#"{"name":"always","source":"rule","mode":"inline","status":"applied","expires":null,"reason":"why","owner":"who"}"#
    );
    // With no tenant, the entries that name none.
    let rows = listed(
        &rule(DATED),
        PlatformId::Sentinel,
        None,
        DAY,
        &WorkspaceExclusions::default(),
    );
    let names: Vec<&str> = rows
        .iter()
        .filter_map(|row| row.get("name").and_then(Json::as_str))
        .collect();
    assert_eq!(names, ["always", "off"]);
    // A platform that compiles none lists none.
    assert!(
        listed(
            &rule(DATED),
            PlatformId::Splunk,
            Some("fabrikam"),
            DAY,
            &WorkspaceExclusions::default()
        )
        .is_empty()
    );
}

#[test]
fn a_plan_row_gains_its_entries_unless_it_deletes() {
    let mut rows = vec![
        list("{platform: sentinel, tenant: fabrikam, uuid: a, action: update}"),
        list("{platform: sentinel, tenant: fabrikam, uuid: a, action: delete}"),
        list("{platform: sentinel, tenant: fabrikam, uuid: none, action: update}"),
    ];
    let before = rows.clone();
    annotate(&mut rows, DAY, &WorkspaceExclusions::default(), &|uuid| {
        (uuid == "a").then(|| rule(DATED))
    });
    assert_eq!(
        rows[0].get("exclusions"),
        Some(&Json::Array(listed(
            &rule(DATED),
            PlatformId::Sentinel,
            Some("fabrikam"),
            DAY,
            &WorkspaceExclusions::default()
        )))
    );
    assert_eq!(rows[1..], before[1..]);
}

/// What a digest covers is the entry's `match` as written, keys sorted: these
/// are the two entries of the specification's record
/// (`fixtures/exclusions/state/valid/`), whose digests the command line's test
/// takes of these texts.
#[test]
fn the_applied_entries_carry_the_text_their_digest_covers() {
    let written = list(
        "\
- name: fabrikam-qualys-scanner
  reason: r
  owner: o
  expires: 2027-03-31
  match: [{field: SourceIP, cidr: 10.20.0.0/24}]
- name: build-agents
  reason: r
  owner: o
  expires: 2027-06-30
  match:
    - field: DeviceName
      is: [build-agent-01, build-agent-02]
- {name: gone, reason: r, owner: o, raw: '| where true', expires: 2026-01-01}
- {name: stages, reason: 'é', owner: o, raw: '| where Computer != V', let: {V: é}}
",
    );
    let found = compiled_entries(Some(&written), PlatformId::Sentinel, "fabrikam", DAY).unwrap();
    let text: Vec<(&str, Option<&str>, &str)> = found
        .iter()
        .map(|entry| {
            (
                entry.name.as_str(),
                entry.expires.as_deref(),
                entry.content.as_str(),
            )
        })
        .collect();
    assert_eq!(
        text,
        [
            (
                "build-agents",
                Some("2027-06-30"),
                r#"{"match":[{"field":"DeviceName","is":["build-agent-01","build-agent-02"]}]}"#,
            ),
            (
                "fabrikam-qualys-scanner",
                Some("2027-03-31"),
                r#"{"match":[{"cidr":"10.20.0.0/24","field":"SourceIP"}]}"#,
            ),
            (
                "stages",
                None,
                r#"{"let":{"V":"é"},"raw":"| where Computer != V"}"#,
            ),
        ]
    );
}

#[test]
fn two_entries_that_apply_under_one_name_are_refused() {
    let twice = "- {name: a, reason: r, owner: o, match: [{field: Computer, is: a}]}\n";
    let found = run("SecurityEvent", &format!("{twice}{twice}"), "lab");
    assert_eq!(codes_of(found), ["exclusion_duplicate"]);
    // One of them off: one name applies.
    let off =
        "- {name: a, reason: r, owner: o, match: [{field: Computer, is: b}], enabled: false}\n";
    assert!(run("SecurityEvent", &format!("{twice}{off}"), "lab").is_ok());
}

/// `exclusions.toml`: two entries for Sentinel by flag, one for Splunk only.
fn file(extra: &str) -> WorkspaceExclusions {
    let entry = |name: &str, platform: &str, field: &str| {
        format!(
            "[[exclusions]]\nname = \"{name}\"\nreason = \"why\"\nowner = \"soc\"\nexpires = \
             2026-12-31\n[exclusions.conditions]\nflags = [\"scan\"]\n{extra}\n[[exclusions.match.{platform}]]\n\
             field = \"{field}\"\nis = \"x\"\n"
        )
    };
    let text = [
        entry("z-file", "sentinel", "Z"),
        entry("b-file", "sentinel", "B"),
        entry("splunk-only", "splunk", "src_ip"),
    ]
    .join("\n");
    let read = opentide_schema::configuration::exclusions::read_layers([(
        "exclusions.toml",
        text.as_str(),
    )]);
    assert_eq!(read.issues, []);
    read
}

fn block(exclusions: &str) -> Json {
    list(&format!(
        "{{flags: [scan], status: PRODUCTION, exclusions: {exclusions}}}"
    ))
}

fn shared(file: &WorkspaceExclusions, block: &Json) -> Vec<Exclusion> {
    targeting(file, "a", Some(block), "sentinel")
        .unwrap()
        .into_iter()
        .map(|entry| entry.exclusion)
        .collect()
}

#[test]
fn the_files_targeting_entries_follow_the_rules_in_name_order() {
    let own = read(
        Some(&list(
            "- {name: y-rule, reason: r, owner: o, match: [{field: Y, is: y}]}",
        )),
        PlatformId::Sentinel,
    )
    .unwrap();
    let file = file("");
    let found = targeting(&file, "a", Some(&block("[]")), "sentinel").unwrap();
    let names: Vec<(&str, &str)> = found
        .iter()
        .map(|entry| (entry.exclusion.name.as_str(), entry.content.as_str()))
        .collect();
    assert_eq!(
        names,
        [
            ("b-file", r#"{"match":[{"field":"B","is":"x"}]}"#),
            ("z-file", r#"{"match":[{"field":"Z","is":"x"}]}"#),
        ]
    );
    let compiled = compile_with(
        "T",
        &own,
        &shared(&file, &block("[]")),
        &sentinel(),
        "lab",
        DAY,
    )
    .unwrap();
    assert_eq!(
        compiled,
        "T\n| where not((Y =~ \"y\") or (B =~ \"x\") or (Z =~ \"x\"))"
    );
    // No block, or a flag the block does not have: nothing.
    assert_eq!(targeting(&file, "a", None, "sentinel"), Ok(Vec::new()));
    assert_eq!(
        targeting(&file, "a", Some(&list("{flags: [other]}")), "sentinel"),
        Ok(Vec::new())
    );
}

#[test]
fn a_name_in_the_rule_and_in_a_targeting_entry_is_refused() {
    let own = read(
        Some(&list(
            "- {name: b-file, reason: r, owner: o, match: [{field: Y, is: y}], enabled: false}",
        )),
        PlatformId::Sentinel,
    )
    .unwrap();
    let found = compile_with(
        "T",
        &own,
        &shared(&file(""), &block("[]")),
        &sentinel(),
        "lab",
        DAY,
    )
    .unwrap_err();
    assert_eq!(found[0].code, "exclusion_duplicate");
    assert_eq!(found[0].index, Some(0));
}

#[test]
fn a_faulty_file_compiles_nothing() {
    let read = opentide_schema::configuration::exclusions::read_layers([(
        "exclusions.toml",
        "[[exclusions]]\nname = \"a\"\n",
    )]);
    let found = targeting(&read, "a", None, "sentinel").unwrap_err();
    assert_eq!(found[0].code, "exclusion_invalid");
    assert!(found[0].message.starts_with("exclusions.toml: "));
}

#[test]
fn a_row_says_an_entry_of_the_file_is_the_workspaces() {
    let rule = list("{metadata: {uuid: a}, configurations: {sentinel: {flags: [scan]}}}");
    let rows = listed(
        &rule,
        PlatformId::Sentinel,
        Some("lab"),
        DAY,
        &file("tenants = [\"lab\"]"),
    );
    assert_eq!(
        rows[0].to_compact(),
        r#"{"name":"b-file","source":"workspace","mode":"inline","status":"applied","expires":"2026-12-31","reason":"why","owner":"soc"}"#
    );
    assert_eq!(rows.len(), 2);
    // Another tenant: its `tenants` condition leaves the entry out.
    assert!(
        listed(
            &rule,
            PlatformId::Sentinel,
            Some("prod"),
            DAY,
            &file("tenants = [\"lab\"]")
        )
        .is_empty()
    );
}

fn one_entry(
    platform: PlatformId,
    kind: &str,
    base: &str,
    condition: &str,
) -> Result<String, Vec<Finding>> {
    let block = Json::object([("type", Json::str(kind))]);
    let target = Target::of(platform, Some(&block), "rule");
    let yaml = format!("- {{name: a, reason: r, owner: o, match: [{condition}]}}");
    compile_written(base, Some(&list(&yaml)), &target, "lab", DAY)
}

fn elastic(condition: &str) -> Result<String, Vec<Finding>> {
    one_entry(PlatformId::Elastic, "query", "", condition)
}

/// The test of the one clause of the deployed filter.
fn elastic_test(condition: &str) -> String {
    let filter = elastic(condition).unwrap();
    let filter: serde_json::Value = serde_json::from_str(&filter).unwrap();
    filter["query"]["bool"]["should"][0]["bool"]["filter"][0].to_string()
}

/// A field that is no keyword takes a plain `term`: Elasticsearch fails the
/// search on `case_insensitive` there.
#[test]
fn elastic_is_on_a_typed_field_is_a_plain_term() {
    for (condition, written) in [
        (
            "{field: source.ip, is: 10.20.0.7}",
            r#"{"term":{"source.ip":{"value":"10.20.0.7"}}}"#,
        ),
        (
            "{field: source.ip, is: '2001:db8::1'}",
            r#"{"term":{"source.ip":{"value":"2001:db8::1"}}}"#,
        ),
        (
            "{field: destination.port, is: 443}",
            r#"{"term":{"destination.port":{"value":443}}}"#,
        ),
        (
            "{field: destination.port, is: '443'}",
            r#"{"term":{"destination.port":{"value":"443"}}}"#,
        ),
        (
            "{field: event.created, is: '2026-01-31'}",
            r#"{"term":{"event.created":{"value":"2026-01-31"}}}"#,
        ),
        (
            "{field: dll.code_signature.trusted, is: 'TRUE'}",
            r#"{"term":{"dll.code_signature.trusted":{"value":"true"}}}"#,
        ),
        (
            "{field: custom.name, is: x}",
            r#"{"term":{"custom.name":{"case_insensitive":true,"value":"x"}}}"#,
        ),
        (
            "{field: custom.name, contains: x}",
            r#"{"wildcard":{"custom.name":{"case_insensitive":true,"value":"*x*"}}}"#,
        ),
    ] {
        assert_eq!(elastic_test(condition), written, "{condition}");
    }
}

#[test]
fn elastic_refuses_what_the_field_type_cannot_run() {
    for (condition, why) in [
        (
            r#"{field: source.ip, starts_with: "10.20."}"#,
            "`starts_with` on `source.ip`, a `ip` field: use `is` or `cidr`",
        ),
        ("{field: source.ip, contains: '20'}", "use `is` or `cidr`"),
        (
            "{field: destination.port, ends_with: '3'}",
            "a `long` field: use `is`",
        ),
        (
            "{field: event.created, starts_with: '2026'}",
            "a `date` field: use `is`",
        ),
        (
            "{field: dll.code_signature.trusted, contains: ru}",
            "a `boolean` field: use `is`",
        ),
        (
            "{field: host.name, cidr: 10.20.0.0/24}",
            "only on an `ip` field",
        ),
        (
            "{field: destination.port, cidr: 10.20.0.0/24}",
            "only on an `ip` field",
        ),
        (
            "{field: custom.address, cidr: 10.20.0.0/24}",
            "which ECS does not define",
        ),
        ("{field: source.ip, is: build-01}", "cannot hold that value"),
        (
            "{field: source.ip, is: 10.0.0.0/0}",
            "cannot hold that value",
        ),
        ("{field: destination.port, is: [443, https]}", "`is: https`"),
        (
            "{field: destination.port, is: true}",
            "cannot hold that value",
        ),
        (
            "{field: dll.code_signature.trusted, is: 1}",
            "cannot hold that value",
        ),
        (
            "{field: event.created, is: build-01}",
            "cannot hold that value",
        ),
        ("{field: labels, is: x}", "a `object` field"),
    ] {
        let found = elastic(condition).unwrap_err();
        assert_eq!(found.len(), 1, "{condition}: {found:?}");
        assert_eq!(
            found[0].code, "exclusion_operator_unsupported",
            "{condition}"
        );
        assert!(
            found[0].message.contains(why),
            "{condition}: {}",
            found[0].message
        );
    }
}

/// The filter reads the rows the query returns, so a removed column would fail
/// the whole query.
#[test]
fn esql_refuses_a_column_the_query_removed() {
    let esql =
        |base: &str, condition: &str| one_entry(PlatformId::Elastic, "esql", base, condition);
    let stats = "FROM logs-* | STATS c = COUNT(*) BY source.ip | WHERE c > 10";
    let found = esql(stats, "{field: user.name, is: svc_scan}").unwrap_err();
    assert_eq!(codes_of(Err(found.clone())), ["exclusion_field"]);
    assert_eq!(
        found[0].message,
        "exclusion `a`: `user.name` is no column after the query's `STATS`, so ES|QL would fail \
         with an unknown column: exclude on a column the query still has, one of `c`, \
         `source.ip`, or filter `user.name` in the query before `STATS`"
    );
    for (base, stage) in [
        ("FROM logs-* | KEEP host.name", "`KEEP`"),
        ("FROM logs-* | DROP user.* | LIMIT 5", "`DROP`"),
        ("FROM logs-* | RENAME user.name AS account", "`RENAME`"),
    ] {
        let found = esql(base, "{field: user.name, is: x}").unwrap_err();
        assert_eq!(found[0].code, "exclusion_field", "{base}");
        assert!(
            found[0].message.contains(stage),
            "{base}: {}",
            found[0].message
        );
    }
    for base in [stats, "FROM logs-* | KEEP source.*", "FROM logs-*"] {
        assert!(
            esql(base, "{field: source.ip, cidr: 10.0.0.0/8}").is_ok(),
            "{base}"
        );
    }
}

#[test]
fn a_negative_number_is_quoted_in_lucene() {
    use opentide_lucene::{Dialect, analyze_with};
    for (platform, dialect) in [
        (PlatformId::Graylog, Dialect::Graylog),
        (PlatformId::CarbonBlackCloud, Dialect::CarbonBlack),
    ] {
        for (condition, written) in [
            ("{field: event_code, is: -1}", r#"event_code:"-1""#),
            (
                "{field: event_code, is: [-1.5, 2]}",
                r#"(event_code:"-1.5" OR event_code:2)"#,
            ),
        ] {
            let query = one_entry(platform, "", "a:1", condition).unwrap();
            assert_eq!(query, format!("(a:1) AND NOT (({written}))"));
            let errors: Vec<_> = analyze_with(&query, dialect)
                .diagnostics
                .into_iter()
                .filter(|d| d.severity == opentide_core::Severity::Error)
                .collect();
            assert!(errors.is_empty(), "{query}: {errors:?}");
        }
    }
}

fn exabeam_target() -> Target {
    let block = Json::object([("sequences", Json::Array(Vec::new()))]);
    Target::of(PlatformId::Exabeam, Some(&block), "r")
}

fn exabeam(condition: &str) -> Result<String, Vec<Finding>> {
    let yaml = format!("- {{name: a, reason: r, owner: o, match: [{condition}]}}");
    compile_written(
        "user:\"a\"",
        Some(&list(&yaml)),
        &exabeam_target(),
        "lab",
        DAY,
    )
}

/// `:` matches a token of a text, so an unquoted value is written only on a
/// field that may hold its type, and a string only where one may be held.
#[test]
fn exabeam_writes_a_value_only_on_a_field_that_can_hold_it() {
    for (condition, written) in [
        ("{field: dest_port, is: -1}", "dest_port:-1"),
        (
            "{field: DEST_PORT, is: [1.5, 2]}",
            "(DEST_PORT:1.5 OR DEST_PORT:2)",
        ),
        ("{field: c_custom, is: 7}", "c_custom:7"),
        ("{field: c_custom, is: true}", "c_custom:true"),
        (
            "{field: event_code, is: '4625'}",
            "event_code:RGXi(\"^4625$\")",
        ),
        (
            "{field: src_ip, is: 10.0.0.7}",
            "src_ip:RGXi(\"^10\\.0\\.0\\.7$\")",
        ),
        ("{field: src_ip, cidr: 10.0.0.7}", "src_ip:[10.0.0.7/32]"),
        ("{field: c-uri.path, contains: a}", "c-uri.path:RGXi(\"a\")"),
        (
            "{field: user, is: \"it's `x` {1}\"}",
            "user:RGXi(\"^it's `x` \\{1\\}$\")",
        ),
    ] {
        assert_eq!(
            exabeam(condition).unwrap(),
            format!("(user:\"a\") AND NOT (({written}))"),
            "{condition}"
        );
    }
    for (condition, why) in [
        ("{field: event_code, is: 4625}", "write `\"4625\"`"),
        ("{field: user, is: true}", "write `\"true\"`"),
        ("{field: src_ip, is: 7}", "write `\"7\"`"),
        (
            "{field: dest_port, is: '443'}",
            "write the value without quotes",
        ),
        (
            "{field: dest_port, contains: '4'}",
            "write the value without quotes",
        ),
        ("{field: user, cidr: 10.0.0.0/8}", "holds no IP address"),
        ("{field: src_ip, cidr: '2001:db8::/32'}", "an IPv6 range"),
    ] {
        let findings = exabeam(condition).unwrap_err();
        assert_eq!(findings[0].code, codes::EXCLUSION_OPERATOR_UNSUPPORTED);
        assert!(
            findings[0].message.contains(why),
            "{condition}: {findings:?}"
        );
    }
    for field in ["1a", "a..b", "a b", "a:b", "-a", "a.1"] {
        let findings = exabeam(&format!("{{field: '{field}', is: x}}")).unwrap_err();
        assert_eq!(findings[0].code, codes::EXCLUSION_FIELD, "{field}");
    }
}

/// Exabeam joins a context table lookup by `AND` or `AND NOT` only, so it is
/// never in the group of the other entries.
#[test]
fn an_exabeam_context_table_lookup_is_a_group_of_its_own() {
    let target = exabeam_target();
    let compile = |entries: &[&str]| {
        let items: Vec<String> = entries
            .iter()
            .enumerate()
            .map(|(at, entry)| format!("- {{name: e{at}, reason: r, owner: o, {entry}}}\n"))
            .collect();
        let yaml = items.concat();
        compile_written(
            "a:\"b\" OR c:\"d\"",
            Some(&list(&yaml)),
            &target,
            "lab",
            DAY,
        )
    };
    let lookup = r#"raw: 'src_ip IN "Scanners"'"#;
    assert_eq!(
        compile(&[
            lookup,
            "match: [{field: user, is: svc}]",
            r#"raw: 'host:"x"'"#
        ])
        .unwrap(),
        "(a:\"b\" OR c:\"d\") AND NOT ((user:RGXi(\"^svc$\")) OR (host:\"x\")) \
         AND NOT ((src_ip IN \"Scanners\"))"
    );
    assert!(compile(&[lookup, lookup]).is_ok());
    // Exabeam takes at most two in a query.
    assert_eq!(
        codes_of(compile(&[lookup, lookup, lookup])),
        [codes::EXCLUSION_QUERY]
    );
}

#[test]
fn an_exabeam_raw_is_one_filter_expression() {
    let target = Target::of(PlatformId::Exabeam, None, "r");
    let fault = |raw| opentide_workspace::exclusions::raw_fault(&target, raw);
    for (raw, code) in [
        ("| SELECT user", codes::EXCLUSION_NOT_A_FILTER),
        (
            "SELECT user WHERE user:\"a\"",
            codes::EXCLUSION_NOT_A_FILTER,
        ),
        ("user:\"a\" | LIMIT 5", codes::EXCLUSION_NOT_A_FILTER),
        ("user:\"a\") OR (user:\"b\"", codes::EXCLUSION_QUERY),
        ("user:\"a", codes::EXCLUSION_QUERY),
    ] {
        assert_eq!(fault(raw).map(|(code, _)| code), Some(code), "{raw}");
    }
    assert_eq!(fault("user:\"a\" OR NOT host:null"), None);
}

/// Kusto rejects an unknown column in `where`, also on a table whose other
/// columns opentide does not know (#5016).
#[test]
fn kql_refuses_a_column_the_query_removed() {
    let kql = |base: &str, condition: &str| one_entry(PlatformId::Sentinel, "", base, condition);
    let account = "{field: Account, is: a}";
    let found = kql("Custom_CL | summarize c = count() by Computer", account).unwrap_err();
    assert_eq!(codes_of(Err(found.clone())), ["exclusion_field"]);
    assert_eq!(
        found[0].message,
        "exclusion `a`: `Account` is no column after the query's `summarize`, so KQL would fail \
         with an unknown column: exclude on a column the query still has, or filter `Account` \
         in the query before `summarize`"
    );
    let listed = kql("SecurityEvent | project Computer, EventID", account).unwrap_err();
    assert!(
        listed[0].message.contains("one of `Computer`, `EventID`"),
        "{}",
        listed[0].message
    );
    for (base, stage) in [
        ("Custom_CL | project Computer", "`project`"),
        ("Custom_CL | project Account = Computer, x = Account", ""),
        ("Custom_CL | project x = Account | take 5", "`project`"),
        (
            "Custom_CL | project-away Acc* | where x == 1",
            "`project-away`",
        ),
        ("Custom_CL | project-keep Comp*, x", "`project-keep`"),
        (
            "Custom_CL | project-rename User = Account",
            "`project-rename`",
        ),
        (
            "Custom_CL | summarize dcount(Computer) by bin(TimeGenerated, 1h)",
            "`summarize`",
        ),
        (
            "Custom_CL | summarize n = dcount(Account) by Computer",
            "`summarize`",
        ),
        ("Custom_CL | distinct Computer", "`distinct`"),
        ("Custom_CL | count", "`count`"),
        (
            "Custom_CL | summarize count() by Computer | extend y = 1",
            "`summarize`",
        ),
        (
            "let t = Custom_CL | project x; t | where x == 1",
            "`project`",
        ),
        ("(Custom_CL | project x) | where x == 1", "`project`"),
    ] {
        let found = kql(base, account);
        if stage.is_empty() {
            assert!(found.is_ok(), "{base}: {found:?}");
            continue;
        }
        let found = found.unwrap_err();
        assert_eq!(found[0].code, "exclusion_field", "{base}");
        assert!(
            found[0].message.contains(stage),
            "{base}: {}",
            found[0].message
        );
    }
}

/// A column the query still has, or may have, is taken.
#[test]
fn kql_takes_a_column_the_query_may_still_return() {
    for (base, field) in [
        ("Custom_CL", "Account"),
        ("Custom_CL | where x == 1 | project-reorder y", "Account"),
        ("Custom_CL | project Computer, Account", "Account"),
        ("Custom_CL | project tostring(Account)", "Account"),
        ("Custom_CL | project d.a", "d_a"),
        ("Custom_CL | project-away x*", "Account"),
        ("Custom_CL | project-keep Acc*", "Account"),
        ("Custom_CL | project-rename Account = User", "Account"),
        ("Custom_CL | summarize count() by Account", "Account"),
        ("Custom_CL | summarize count() by Computer", "count_"),
        ("Custom_CL | summarize make_set(x) by Computer", "set_x"),
        (
            "Custom_CL | summarize arg_max(TimeGenerated, *) by Computer",
            "Account",
        ),
        (
            "Custom_CL | summarize t = arg_max(TimeGenerated, Account) by Computer",
            "Account",
        ),
        (
            "Custom_CL | summarize take_any(Account) by Computer",
            "Account",
        ),
        (
            "Custom_CL | summarize count() by Computer | extend Account = Computer",
            "Account",
        ),
        ("Custom_CL | project x | join (Other_CL) on x", "Account"),
        ("Custom_CL | project x | union Other_CL", "Account"),
        ("Custom_CL | distinct *", "Account"),
        ("Custom_CL | count", "Count"),
        ("let t = Custom_CL | project x; Custom_CL", "Account"),
        ("Custom_CL | project x, d", "d.a"),
    ] {
        let found = one_entry(
            PlatformId::Sentinel,
            "",
            base,
            &format!("{{field: {field}, is: a}}"),
        );
        assert!(found.is_ok(), "{base}, {field}: {found:?}");
    }
}

#[test]
fn esql_refuses_what_the_ecs_type_cannot_run() {
    let esql =
        |base: &str, condition: &str| one_entry(PlatformId::Elastic, "esql", base, condition);
    for (condition, why) in [
        (
            "{field: host.name, cidr: 10.0.0.0/8}",
            "`CIDR_MATCH` takes an `ip` field only",
        ),
        ("{field: event.code, is: 4688}", "a string in quotes"),
        ("{field: source.ip, is: 1}", "a string in quotes"),
        ("{field: destination.port, is: true}", "a string in quotes"),
        ("{field: source.ip, is: build-01}", "would exclude nothing"),
        ("{field: destination.port, is: [443, https]}", "`is: https`"),
    ] {
        let found = esql("FROM logs-*", condition).unwrap_err();
        assert_eq!(found.len(), 1, "{condition}: {found:?}");
        assert_eq!(
            found[0].code, "exclusion_operator_unsupported",
            "{condition}"
        );
        assert!(
            found[0].message.contains(why),
            "{condition}: {}",
            found[0].message
        );
    }
    for (base, condition) in [
        ("FROM logs-*", "{field: source.ip, cidr: 10.0.0.0/8}"),
        ("FROM logs-*", "{field: source.ip, is: 10.0.0.1}"),
        (
            "FROM logs-*",
            "{field: destination.port, is: [443, '80', 1.5]}",
        ),
        ("FROM logs-*", "{field: event.code, is: '4688'}"),
        ("FROM logs-*", "{field: custom.address, cidr: 10.0.0.0/8}"),
        ("FROM logs-*", "{field: custom.id, is: 4688}"),
        // The query's own value has the query's type.
        (
            "FROM logs-* | EVAL host.name = TO_IP(x)",
            "{field: host.name, cidr: 10.0.0.0/8}",
        ),
        (
            "FROM logs-* | RENAME a AS event.code",
            "{field: event.code, is: 4688}",
        ),
    ] {
        let found = esql(base, condition);
        assert!(found.is_ok(), "{base}, {condition}: {found:?}");
    }
}

#[test]
fn esql_refuses_a_raw_stage_on_a_removed_column() {
    let block = Json::object([("type", Json::str("esql"))]);
    let target = Target::of(PlatformId::Elastic, Some(&block), "rule");
    let run = |base: &str, raw: &str| {
        let yaml = format!("- {{name: a, reason: r, owner: o, raw: '{raw}'}}");
        compile_written(base, Some(&list(&yaml)), &target, "lab", DAY)
    };
    let stats = "FROM logs-* | STATS c = COUNT(*) BY source.ip";
    let found = run(stats, r#"| WHERE c > 1 AND TO_LOWER(user.name) != "a""#).unwrap_err();
    assert_eq!(codes_of(Err(found.clone())), ["exclusion_field"]);
    assert!(
        found[0]
            .message
            .contains("`user.name` is no column after the query's `STATS`"),
        "{}",
        found[0].message
    );
    for raw in [
        "| WHERE c > 1",
        r#"| WHERE source.ip::STRING != "user.name""#,
    ] {
        let found = run(stats, raw);
        assert!(found.is_ok(), "{raw}: {found:?}");
    }
}

/// A value that starts with `-` excludes it in Datadog search syntax (#5016).
#[test]
fn a_negative_number_is_escaped_in_datadog() {
    use opentide_datadog::{Context, analyze_with};
    for (condition, written) in [
        ("{field: '@exit', is: -1}", r"@exit:\-1"),
        (
            "{field: '@exit', is: [-1.5, 2]}",
            r"(@exit:\-1.5 OR @exit:2)",
        ),
    ] {
        let block = list("{type: threshold, queries: [{name: a}], cases: [{condition: a > 1}]}");
        let target = Target::of(PlatformId::Datadog, Some(&block), "rule");
        let entry = format!("- {{name: a, reason: r, owner: o, match: [{condition}]}}");
        let query = compile_written("source:a", Some(&list(&entry)), &target, "lab", DAY).unwrap();
        assert_eq!(query, format!("(source:a) -(({written}))"));
        let errors: Vec<_> = analyze_with(&query, &Context::RULE)
            .diagnostics
            .into_iter()
            .filter(|d| d.severity == opentide_core::Severity::Error)
            .collect();
        assert!(errors.is_empty(), "{query}: {errors:?}");
    }
}

fn crowdstrike(query: &str, entries: &str) -> Result<String, Vec<Finding>> {
    let target = Target::of(PlatformId::Crowdstrike, None, "r");
    compile_written(query, Some(&list(entries)), &target, "lab", DAY)
}

#[test]
fn crowdstrike_writes_every_condition_as_logscale_reads_it() {
    for (condition, stage) in [
        ("{field: '#repo', is: base}", "!((#repo=/^base$/i))"),
        ("{field: 'a[0].b', is: x}", "!((a[0].b=/^x$/i))"),
        ("{field: '@host', contains: '//'}", "!((@host=/\\/\\//i))"),
        ("{field: n, is: -1}", "!((n=-1))"),
        ("{field: n, is: [1.5, true]}", "!(((n=1.5 or n=true)))"),
        (
            "{field: ip, cidr: [10.0.0.7, '2001:db8::1']}",
            "!cidr(ip, subnet=[\"10.0.0.7/32\", \"2001:db8::1/128\"])",
        ),
    ] {
        let entry = format!("- {{name: a, reason: r, owner: o, match: [{condition}]}}");
        assert_eq!(
            crowdstrike("x=1", &entry).unwrap(),
            format!("x=1\n| {stage}"),
            "{condition}"
        );
    }
    for field in ["a b", "a-b", "1a", "a[", "a[x]", "a[0", "a|b", "##a"] {
        let entry =
            format!("- {{name: a, reason: r, owner: o, match: [{{field: '{field}', is: x}}]}}");
        let findings = crowdstrike("x=1", &entry).unwrap_err();
        assert_eq!(findings[0].code, codes::EXCLUSION_FIELD, "{field}");
    }
}

/// A query may end with the `|` of the stage after it, or in a comment.
#[test]
fn a_crowdstrike_stage_follows_whatever_the_query_ends_with() {
    let entry = "- {name: a, reason: r, owner: o, match: [{field: h, is: x}]}";
    let network = "- {name: a, reason: r, owner: o, match: [{field: h, cidr: 10.0.0.0/8}]}";
    for (query, entry, compiled) in [
        ("a=1 |\n", entry, "a=1 |\n!((h=/^x$/i))"),
        ("a=1 | // next", entry, "a=1 | // next\n!((h=/^x$/i))"),
        ("a=1 // last", entry, "a=1 // last\n| !((h=/^x$/i))"),
        ("a=1 |", network, "a=1 |\n!cidr(h, subnet=[\"10.0.0.0/8\"])"),
        (
            "a=1 | groupBy(h)",
            entry,
            "a=1 | groupBy(h)\n| !((h=/^x$/i))",
        ),
    ] {
        assert_eq!(crowdstrike(query, entry).unwrap(), compiled, "{query}");
    }
    let raw = "- {name: a, reason: r, owner: o, raw: '| h!=x'}";
    assert_eq!(crowdstrike("a=1 |", raw).unwrap(), "a=1 |\nh!=x");
}

#[test]
fn a_crowdstrike_network_is_a_stage_before_the_raw_ones() {
    let entries = "- {name: a, reason: r, owner: o, raw: '| !in(h, values=[x])'}\n\
                   - {name: b, reason: r, owner: o, match: [{field: i, cidr: 10.0.0.0/8}]}\n\
                   - {name: c, reason: r, owner: o, match: [{field: h, is: y}]}\n";
    assert_eq!(
        crowdstrike("a=1", entries).unwrap(),
        "a=1\n| !((h=/^y$/i))\n| !cidr(i, subnet=[\"10.0.0.0/8\"])\n| !in(h, values=[x])"
    );
}

#[test]
fn a_crowdstrike_raw_only_removes_events() {
    let target = Target::of(PlatformId::Crowdstrike, None, "r");
    let fault = |raw| opentide_workspace::exclusions::raw_fault(&target, raw);
    for raw in [
        "| h!=x",
        "| h=x or not i=y",
        "| !(h=x and i=y) | !cidr(i, subnet=\"10.0.0.0/8\")",
        "| h =~ !in(values=[a, b])",
        "| not match(file=\"known.csv\", field=h)",
        "| !regex(\"x+\", field=h)",
        "| test(a < b)",
        "| !text:contains(h, substring=\"x\")",
    ] {
        assert_eq!(fault(raw), None, "{raw}");
    }
    for (raw, code) in [
        ("h!=x", codes::EXCLUSION_NOT_A_FILTER),
        ("|", codes::EXCLUSION_QUERY),
        ("| // note", codes::EXCLUSION_QUERY),
        ("| groupBy(h)", codes::EXCLUSION_NOT_A_FILTER),
        ("| h!=x | head(1)", codes::EXCLUSION_NOT_A_FILTER),
        ("| h := 1", codes::EXCLUSION_NOT_A_FILTER),
        ("| sample(percentage=1)", codes::EXCLUSION_NOT_A_FILTER),
        ("| $saved()", codes::EXCLUSION_NOT_A_FILTER),
        ("| case { h=x | i := 1; * }", codes::EXCLUSION_NOT_A_FILTER),
        ("| h =~ upper()", codes::EXCLUSION_NOT_A_FILTER),
        ("| (h=x", codes::EXCLUSION_QUERY),
    ] {
        assert_eq!(fault(raw).map(|(code, _)| code), Some(code), "{raw}");
    }
}

fn sentinel_one(query: &str, entries: &str) -> Result<String, Vec<Finding>> {
    let target = Target::of(PlatformId::SentinelOne, None, "r");
    compile_written(query, Some(&list(entries)), &target, "lab", DAY)
}

#[test]
fn sentinel_one_writes_every_condition_as_s1ql_reads_it() {
    for (condition, written) in [
        (
            "{field: a.b, is: [x, 1, 'y''z', true]}",
            "a.b = * AND (a.b in:anycase ('x', 'y\\'z') OR a.b = 1 OR a.b = true)",
        ),
        ("{field: a, is: [1, 2]}", "a = * AND (a = 1 OR a = 2)"),
        (
            "{field: 'resources[*].name', contains: 'a\\'}",
            "resources[*].name = * AND resources[*].name contains 'a\\\\'",
        ),
        (
            "{field: 'sca:note', starts_with: '//'}",
            "sca:note = * AND sca:note starts_with '//'",
        ),
        (
            "{field: src.ip.address, cidr: 10.0.0.7}",
            "src.ip.address = * AND net_ipsubnet(src.ip.address, '10.0.0.7/32')",
        ),
    ] {
        let entry = format!("- {{name: a, reason: r, owner: o, match: [{condition}]}}");
        assert_eq!(
            sentinel_one("x = 1", &entry).unwrap(),
            format!("(x = 1\n) AND !(({written}))"),
            "{condition}"
        );
    }
    for field in ["a b", "1a", "a[0].b", "a|b", "a\\ b", "#hash", "`a`", "-a"] {
        let entry =
            format!("- {{name: a, reason: r, owner: o, match: [{{field: '{field}', is: x}}]}}");
        let findings = sentinel_one("x = 1", &entry).unwrap_err();
        assert_eq!(findings[0].code, codes::EXCLUSION_FIELD, "{field}");
    }
}

/// S1QL is not documented to compare a string with a number, so the entry
/// could remove nothing: the refusal says how to write it.
#[test]
fn a_sentinel_one_string_is_refused_on_a_field_that_holds_none() {
    for (condition, hint) in [
        ("{field: dst.port.number, is: '443'}", "without quotes"),
        ("{field: dst.port.number, contains: '44'}", "without quotes"),
        (
            "{field: event.login.loginIsSuccessful, is: 'true'}",
            "`true` or `false`",
        ),
        (
            "{field: dst.port.number, cidr: 10.0.0.0/8}",
            "holds no IP address",
        ),
        ("{field: dst.ip.address, cidr: '2001:db8::/32'}", "IPv6"),
    ] {
        let entry = format!("- {{name: a, reason: r, owner: o, match: [{condition}]}}");
        let findings = sentinel_one("x = 1", &entry).unwrap_err();
        assert_eq!(findings[0].code, codes::EXCLUSION_OPERATOR_UNSUPPORTED);
        assert!(findings[0].message.contains(hint), "{}", findings[0]);
    }
}

/// A `//` comment that ends the query, or a `raw`, does not take the bracket.
#[test]
fn a_sentinel_one_comment_does_not_hide_what_follows_it() {
    let entries = "- {name: a, reason: r, owner: o, raw: 'h = 1 // known'}\n\
                   - {name: b, reason: r, owner: o, raw: \"h = 'http://x'\"}\n";
    assert_eq!(
        sentinel_one("x = 1 // last\n", entries).unwrap(),
        "(x = 1 // last\n) AND !((h = 1 // known\n) OR (h = 'http://x'))"
    );
}

#[test]
fn a_sentinel_one_raw_is_one_expression() {
    let target = Target::of(PlatformId::SentinelOne, None, "r");
    let fault = |raw| opentide_workspace::exclusions::raw_fault(&target, raw);
    assert_eq!(fault("h = 'x' OR !(i matches '^y')"), None);
    for (raw, code) in [
        ("| filter h = 'x'", codes::EXCLUSION_NOT_A_FILTER),
        ("h = 'x' | limit 1", codes::EXCLUSION_QUERY),
        ("h = 'x') OR (i = 'y'", codes::EXCLUSION_QUERY),
        ("// note", codes::EXCLUSION_QUERY),
        ("h = 'x", codes::EXCLUSION_QUERY),
    ] {
        assert_eq!(fault(raw).map(|(code, _)| code), Some(code), "{raw}");
    }
}

/// A sub-query is held to SentinelOne's 8,192 characters with its exclusions;
/// a single event's query has no such limit.
#[test]
fn a_sentinel_one_sub_query_keeps_its_length_limit() {
    let block = |kind: &str| {
        Json::Object(
            list(&format!("condition: {{type: {kind}}}"))
                .as_object()
                .unwrap()
                .clone(),
        )
    };
    let query = format!("a contains '{}'", "x".repeat(8150));
    let entry = "- {name: a, reason: r, owner: o, match: [{field: h, is: x}]}";
    let compiled = |kind: &str| {
        let target = Target::of(PlatformId::SentinelOne, Some(&block(kind)), "r");
        compile_written(&query, Some(&list(entry)), &target, "lab", DAY)
    };
    assert!(compiled("Single Event").is_ok());
    let findings = compiled("Correlation").unwrap_err();
    assert_eq!(findings[0].code, codes::EXCLUSION_QUERY);
    assert!(findings[0].message.contains("8192"), "{}", findings[0]);
}

/// A HarfangLab document as deploy writes it, its `detection` this YAML.
fn sigma_document(detection: &str) -> String {
    format!(
        "title: T\ndescription: |-\n    a\n    condition: none\nlogsource:\n    category: network_connection\n    \
         product: windows\ndetection:\n{detection}level: high\n"
    )
}

fn harfanglab(detection: &str, entries: &str) -> Result<Written, Vec<Finding>> {
    let target = Target::of(PlatformId::Harfanglab, None, "r");
    let entries = read(Some(&list(entries)), PlatformId::Harfanglab)?;
    written_with(
        &sigma_document(detection),
        &entries,
        &[],
        &target,
        "lab",
        DAY,
    )
}

const LAB: &str = "- {name: lab-host, reason: r, owner: o, match: [{field: Image, is: 'C:\\a*'}]}";

/// The rest of the document stays as it is, and the author's condition is
/// written whole, however YAML holds it.
#[test]
fn a_harfanglab_condition_keeps_the_author_s() {
    let own = "    a:\n        Image: x.exe\n    b:\n        Image: y.exe\n";
    let added = "    opentide_exclusion_lab_host:\n        Image: C:\\\\a\\*\n";
    let not = "and not 1 of opentide_exclusion_*";
    for (condition, compiled, pieces) in [
        ("a or b\n", format!("(a or b) {not}\n"), &["a or b"][..]),
        ("\"a or b\"\n", format!("(a or b) {not}\n"), &["a or b"]),
        (
            "|-\n        a\n        or b\n",
            format!("|-\n        (a\n        or b) {not}\n"),
            &["a", "or b"],
        ),
        // It ends in a line break: the bracket closes on a line of its own.
        (
            "|\n        a\n        or b\n",
            format!("|-\n        (a\n        or b\n        ) {not}\n"),
            &["a", "or b"],
        ),
    ] {
        let base = format!("{own}    condition: {condition}");
        let written = harfanglab(&base, LAB).unwrap();
        assert_eq!(
            written.query,
            sigma_document(&format!("{own}{added}    condition: {compiled}")),
            "{condition}"
        );
        let document = sigma_document(&base);
        let end = written.query.find("    opentide").unwrap();
        let of = |piece: &Piece| {
            written
                .query
                .get(piece.start..piece.end)
                .unwrap()
                .to_owned()
        };
        let texts: Vec<String> = written
            .pieces
            .iter()
            .filter(|piece| matches!(piece.of, Whose::Query(_)))
            .map(of)
            .collect();
        assert_eq!(
            texts.first().unwrap(),
            document.get(..end).unwrap(),
            "{condition}"
        );
        assert_eq!(texts.last().unwrap(), "level: high\n", "{condition}");
        assert_eq!(texts[1..texts.len() - 1], *pieces, "{condition}");
    }
}

/// `all of them` would ask for the exclusion's selection too: the rule would
/// alert on nothing, or, under a `not`, on more. `1 of them` stays true to the
/// rule, since an event the exclusion takes is dropped anyway.
#[test]
fn a_harfanglab_condition_that_asks_for_every_selection_takes_none() {
    let own = |condition: &str| {
        format!(
            "    a:\n        Image: x.exe\n    other:\n        Image: y.exe\n    condition: {condition}\n"
        )
    };
    for (condition, asks) in [
        ("all of them", "all of them"),
        ("not all of them", "all of them"),
        ("a or (other and not all of *)", "all of *"),
        ("all of o*", "all of o*"),
    ] {
        let findings = harfanglab(&own(condition), LAB).unwrap_err();
        assert_eq!(findings[0].code, codes::EXCLUSION_QUERY, "{condition}");
        assert_eq!(findings[0].index, Some(0), "{condition}");
        let message = &findings[0].message;
        assert!(message.contains(&format!("`{asks}`")), "{message}");
    }
    for condition in ["1 of them", "not 1 of them", "all of a*", "all of other*"] {
        harfanglab(&own(condition), LAB).unwrap();
    }
}

#[test]
fn harfanglab_refuses_what_a_selection_does_not_hold() {
    let own = "    a:\n        Image: x.exe\n    condition: a\n";
    let entry = |conditions: &str| {
        harfanglab(
            own,
            &format!("- {{name: x, reason: r, owner: o, match: [{conditions}]}}"),
        )
    };
    for (conditions, code) in [
        (
            "{field: Image, is: a}, {field: Image, is: b}",
            codes::EXCLUSION_INVALID,
        ),
        (
            "{field: Image, is: [true, a]}",
            codes::EXCLUSION_OPERATOR_UNSUPPORTED,
        ),
        ("{field: 'a b', is: x}", codes::EXCLUSION_FIELD),
        ("{field: 'Image|re', is: x}", codes::EXCLUSION_FIELD),
        // A field the product refuses on every log source.
        ("{field: Computer, is: x}", codes::EXCLUSION_QUERY),
    ] {
        assert_eq!(codes_of(entry(conditions).map(|w| w.query)), [code]);
    }
    // One field with two operators is two keys; an address alone is its network.
    let two = entry("{field: Image, contains: a}, {field: Image, is: true}").unwrap();
    assert!(
        two.query
            .contains("Image|contains: a\n        Image: true\n")
    );
    let alone = entry("{field: DestinationIp, cidr: [10.0.0.1, '2001:db8::1']}").unwrap();
    assert!(
        alone.query.contains("- 10.0.0.1/32\n") && alone.query.contains("2001:db8::1/128"),
        "{}",
        alone.query
    );
    let taken = own.replace("a:\n", "opentide_exclusion_y:\n");
    let findings = harfanglab(&taken.replace("n: a", "n: opentide_exclusion_y"), LAB).unwrap_err();
    assert_eq!(findings[0].code, codes::EXCLUSION_DUPLICATE);
    let message = &findings[0].message;
    assert!(message.contains("\"opentide_exclusion_y\""), "{message}");
}
