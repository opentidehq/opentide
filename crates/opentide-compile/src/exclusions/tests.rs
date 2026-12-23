use super::*;

const DAY: jiff::civil::Date = jiff::civil::date(2026, 6, 30);

fn list(yaml: &str) -> Json {
    let document = opentide_schema::node::load(yaml).unwrap();
    Json::from_node(document.root_node().unwrap())
}

fn run(base: &str, yaml: &str, tenant: &str) -> Result<String, Vec<Finding>> {
    compile_written(base, Some(&list(yaml)), PlatformId::Sentinel, tenant, DAY)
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
        ("{field: EventID, is: 4688}", "EventID == 4688"),
        ("{field: EventID, is: [1, 2]}", "EventID in (1, 2)"),
        ("{field: EventID, is: 1.5}", "EventID == 1.5"),
        ("{field: EventID, is: true}", "EventID == true"),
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
            "ipv4_is_in_any_range(IpAddress, \"10.0.0.0/24\")",
        ),
        (
            "{field: IpAddress, cidr: [10.0.0.0/24, 192.168.0.1]}",
            "ipv4_is_in_any_range(IpAddress, \"10.0.0.0/24\", \"192.168.0.1\")",
        ),
        ("{field: a.b, is: x}", "['a.b'] =~ \"x\""),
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
        matched("[{field: C, is: \"q\\\"u\\\\o\\nte\"}]"),
        "| where not((C =~ \"q\\\"u\\\\o\\nte\"))"
    );
}

/// Raw texts go where they did, before the one line of the `match` entries,
/// and the `let`s of the applicable ones before the query.
#[test]
fn lets_then_query_then_raw_then_match() {
    let query = ok(
        "- {name: m, reason: r, owner: o, match: [{field: A, is: a}]}\n\
         - {name: z, reason: r, owner: o, raw: '| where B != x', let: {x: \"y\"}}\n\
         - {name: c, reason: r, owner: o, raw: '| where C', let: {x: \"y\", n: 1}}\n",
    );
    assert_eq!(
        query,
        "let x = \"y\";\nlet n = 1;\nSecurityEvent\n| where B != x\n| where C\n| where not((A =~ \"a\"))"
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
                - {name: b, reason: r, owner: o, tenant: prod, raw: '| where B'}\n\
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
    let apart = "- {name: a, reason: r, owner: o, tenant: lab, raw: '| where A', let: {x: 1}}\n\
                 - {name: b, reason: r, owner: o, tenant: prod, raw: '| where B', let: {x: 2}}\n";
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
    let found = run(
        "SecurityEvent",
        "- {query: '| where A', reason: r}\n",
        "lab",
    );
    assert_eq!(codes_of(found), ["exclusion_invalid", "exclusion_invalid"]);
}
