//! Raw `.kql` and `.spl` documents are first-class: `analyze` uses an empty Tide
//! workspace and the same engines as Tide `query:` / `search:` injections.

use opentide_analysis::{AnalyzeRequest, AnalyzeResponse, MemoryWorkspace, analyze};
use opentide_core::{Diagnostic, LanguageId, codes};

fn analyze_doc(
    uri: &str,
    language: LanguageId,
    text: &str,
    host: &MemoryWorkspace,
) -> AnalyzeResponse {
    analyze(
        host,
        AnalyzeRequest {
            uri: uri.to_string(),
            language,
            text: text.to_string(),
        },
    )
}

/// Raw query files must ignore Tide objects that happen to sit in the host.
fn analyze_raw(uri: &str, language: LanguageId, text: &str) -> AnalyzeResponse {
    let alone = MemoryWorkspace {
        files: vec![(uri.to_string(), text.to_string())],
    };
    let with_tide = MemoryWorkspace {
        files: vec![
            (uri.to_string(), text.to_string()),
            (
                "objects/rules/unrelated.yaml".into(),
                tide_rule("sentinel", "query", "SecurityEvent | take 1"),
            ),
        ],
    };
    let raw = analyze_doc(uri, language, text, &alone);
    let beside_tide = analyze_doc(uri, language, text, &with_tide);
    assert_eq!(
        raw.diagnostics, beside_tide.diagnostics,
        "{uri} must be analyzed with an empty Tide workspace"
    );
    raw
}

fn tide_rule(platform: &str, key: &str, query: &str) -> String {
    let body = query
        .lines()
        .map(|line| format!("      {line}"))
        .collect::<Vec<_>>()
        .join("\n");
    format!(
        "\
name: Composability
metadata:
  uuid: 00000000-0000-4000-8003-000000000099
  schema: rule::1.0
configurations:
  {platform}:
    {key}: |
{body}
"
    )
}

fn operator<'a>(diagnostics: &'a [Diagnostic], code: &str) -> &'a Diagnostic {
    let matches: Vec<_> = diagnostics.iter().filter(|d| d.code == code).collect();
    assert_eq!(
        matches.len(),
        1,
        "expected one {code}, got {:?}",
        diagnostics
            .iter()
            .map(|d| d.code.as_str())
            .collect::<Vec<_>>()
    );
    matches[0]
}

fn assert_same_operator(raw: &Diagnostic, embedded: &Diagnostic) {
    assert_eq!(raw.code, embedded.code);
    assert_eq!(raw.severity, embedded.severity);
    assert_eq!(raw.message, embedded.message);
    assert_eq!(raw.suggestion, embedded.suggestion);
}

#[test]
fn standalone_kql_matches_tide_query_unknown_operator() {
    let query = "SecurityEvent\n| frobnicate x";
    let raw = analyze_raw("queries/broken.kql", LanguageId::Kql, query);
    let raw_op = operator(&raw.diagnostics, codes::KQL_UNKNOWN_OPERATOR);
    assert!(raw_op.message.contains("frobnicate"), "{}", raw_op.message);
    assert!(raw.diagnostics.iter().all(|d| d.code.starts_with("kql_")));

    let yaml = tide_rule("sentinel", "query", query);
    let host = MemoryWorkspace {
        files: vec![("objects/rules/composability-kql.yaml".into(), yaml.clone())],
    };
    let embedded = analyze_doc(
        "objects/rules/composability-kql.yaml",
        LanguageId::TideYaml,
        &yaml,
        &host,
    );
    let embedded_op = operator(&embedded.diagnostics, codes::KQL_UNKNOWN_OPERATOR);
    assert_same_operator(raw_op, embedded_op);
    assert_eq!(
        embedded_op.field_path.as_deref(),
        Some(
            [
                "configurations".to_string(),
                "sentinel".to_string(),
                "query".to_string(),
            ]
            .as_slice()
        )
    );
}

#[test]
fn standalone_spl_matches_tide_query_unknown_command() {
    let query = "index=main\n| notacommand foo=1";
    let raw = analyze_raw("queries/broken.spl", LanguageId::Spl, query);
    let raw_op = operator(&raw.diagnostics, codes::SPL_UNKNOWN_COMMAND);
    assert!(raw_op.message.contains("notacommand"), "{}", raw_op.message);
    // An app on the search head may provide it (#123).
    assert_eq!(raw_op.severity, opentide_core::Severity::Warning);
    assert!(raw.diagnostics.iter().all(|d| d.code.starts_with("spl_")));

    let yaml = tide_rule("splunk", "query", query);
    let host = MemoryWorkspace {
        files: vec![("objects/rules/composability-spl.yaml".into(), yaml.clone())],
    };
    let embedded = analyze_doc(
        "objects/rules/composability-spl.yaml",
        LanguageId::TideYaml,
        &yaml,
        &host,
    );
    let embedded_op = operator(&embedded.diagnostics, codes::SPL_UNKNOWN_COMMAND);
    assert_same_operator(raw_op, embedded_op);
    assert_eq!(
        embedded_op.field_path.as_deref(),
        Some(
            [
                "configurations".to_string(),
                "splunk".to_string(),
                "query".to_string(),
            ]
            .as_slice()
        )
    );
}

#[test]
fn standalone_falco_matches_tide_condition_unknown_field() {
    let query = "spawned_process and proc.nmae = bash";
    let raw = analyze_raw("queries/broken.falco", LanguageId::Falco, query);
    let raw_op = operator(&raw.diagnostics, codes::FALCO_UNKNOWN_FIELD);
    assert!(raw_op.message.contains("proc.nmae"), "{}", raw_op.message);
    assert!(raw.diagnostics.iter().all(|d| d.code.starts_with("falco_")));

    let yaml = tide_rule("sysdig", "condition", query);
    let host = MemoryWorkspace {
        files: vec![(
            "objects/rules/composability-falco.yaml".into(),
            yaml.clone(),
        )],
    };
    let embedded = analyze_doc(
        "objects/rules/composability-falco.yaml",
        LanguageId::TideYaml,
        &yaml,
        &host,
    );
    let embedded_op = operator(&embedded.diagnostics, codes::FALCO_UNKNOWN_FIELD);
    assert_same_operator(raw_op, embedded_op);
    assert_eq!(
        embedded_op.field_path.as_deref(),
        Some(
            [
                "configurations".to_string(),
                "sysdig".to_string(),
                "condition".to_string(),
            ]
            .as_slice()
        )
    );
}

#[test]
fn standalone_cql_matches_tide_crowdstrike_query_unknown_function() {
    let query = "#event_simpleName=ProcessRollup2\n| groupBi([aid, ComputerName])";
    let raw = analyze_raw("queries/broken.cql", LanguageId::Cql, query);
    let raw_op = operator(&raw.diagnostics, codes::CQL_UNKNOWN_FUNCTION);
    assert!(raw_op.message.contains("groupBi"), "{}", raw_op.message);
    assert!(raw.diagnostics.iter().all(|d| d.code.starts_with("cql_")));

    let yaml = tide_rule("crowdstrike", "query", query);
    let host = MemoryWorkspace {
        files: vec![("objects/rules/composability-cql.yaml".into(), yaml.clone())],
    };
    let embedded = analyze_doc(
        "objects/rules/composability-cql.yaml",
        LanguageId::TideYaml,
        &yaml,
        &host,
    );
    let embedded_op = operator(&embedded.diagnostics, codes::CQL_UNKNOWN_FUNCTION);
    assert_same_operator(raw_op, embedded_op);
    assert_eq!(
        embedded_op.field_path.as_deref(),
        Some(
            [
                "configurations".to_string(),
                "crowdstrike".to_string(),
                "query".to_string(),
            ]
            .as_slice()
        )
    );
}

#[test]
fn standalone_yara_matches_tide_harfanglab_signature() {
    let signature = "rule cmd {\n  meta:\n    context = \"file\"\n  strings:\n    $a = \"cmd.exe\"\n  condition:\n    $a and $b\n}";
    let raw = analyze_raw("signatures/broken.yar", LanguageId::Yara, signature);
    let raw_d = operator(&raw.diagnostics, codes::YARA_UNDEFINED_STRING);
    assert!(raw_d.message.contains("$b"), "{}", raw_d.message);

    let body = signature
        .lines()
        .map(|line| format!("        {line}"))
        .collect::<Vec<_>>()
        .join("\n");
    let yaml = format!(
        "name: Composability\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000099\n  schema: rule::1.0\nconfigurations:\n  harfanglab:\n    yara:\n      signature: |\n{body}\n"
    );
    let host = MemoryWorkspace {
        files: vec![("objects/rules/composability-yara.yaml".into(), yaml.clone())],
    };
    let embedded = analyze_doc(
        "objects/rules/composability-yara.yaml",
        LanguageId::TideYaml,
        &yaml,
        &host,
    );
    let embedded_d = operator(&embedded.diagnostics, codes::YARA_UNDEFINED_STRING);
    assert_same_operator(raw_d, embedded_d);
    assert_eq!(
        embedded_d.field_path.as_deref(),
        Some(
            [
                "configurations".to_string(),
                "harfanglab".to_string(),
                "yara".to_string(),
                "signature".to_string(),
            ]
            .as_slice()
        )
    );
}

#[test]
fn a_yaral_hunt_is_checked_as_a_search() {
    let query = "metadata.event_type = \"USER_LOGIN\"\n$user = target.user.userid\nmatch:\n  $user\noutcome:\n  $n = avg(metadata.id)\n";
    let raw = opentide_analysis::analyze_query(
        &opentide_analysis::QueryRequest::new(LanguageId::Yaral, query)
            .with_platform(Some("google_secops")),
    );
    assert!(
        !raw.iter()
            .any(|d| d.code == codes::YARAL_FUNCTION_UNAVAILABLE),
        "avg is a search aggregation: {raw:?}"
    );
}

/// A SentinelOne STAR rule with `single_event` and `correlation` bodies, the first sub-query
/// being `sub_query`.
fn sentinel_one_rule(single_event: &str, sub_query: &str) -> String {
    format!(
        "\
name: Composability
metadata:
  uuid: 00000000-0000-4000-8003-000000000098
  schema: rule::1.0
configurations:
  sentinel_one:
    condition:
      type: Single Event
      single_event:
        query: |
          {single_event}
      correlation:
        entity: host
        match_in_order: false
        time_window: 1h
        sub_queries:
          - query: |
              {sub_query}
            matches_required: 1
response:
  procedure:
    searches:
      - system: sentinel_one
        query: |
          event.type = 'Process Creation' | limit 10
"
    )
}

fn sentinel_one_findings(yaml: &str) -> Vec<(Vec<String>, Diagnostic)> {
    let host = MemoryWorkspace {
        files: vec![("objects/rules/composability-s1ql.yaml".into(), yaml.into())],
    };
    analyze_doc(
        "objects/rules/composability-s1ql.yaml",
        LanguageId::TideYaml,
        yaml,
        &host,
    )
    .diagnostics
    .into_iter()
    .filter(|d| d.code.starts_with("s1ql_"))
    .map(|d| (d.field_path.clone().unwrap_or_default(), d))
    .collect()
}

#[test]
fn standalone_s1ql_matches_tide_sentinel_one_condition() {
    let query = "event.type = 'Process Creation' AND src.process.name = null";
    let raw = analyze_raw("queries/broken.s1ql", LanguageId::S1ql, query);
    let raw_op = operator(&raw.diagnostics, codes::S1QL_NULL_COMPARISON);
    assert!(raw.diagnostics.iter().all(|d| d.code.starts_with("s1ql_")));

    let yaml = sentinel_one_rule(query, "event.type = 'Login'");
    let found = sentinel_one_findings(&yaml);
    let [(path, embedded_op)] = found.as_slice() else {
        panic!("one finding of the single-event body: {found:?}");
    };
    assert_same_operator(raw_op, embedded_op);
    assert_eq!(
        path.as_slice(),
        [
            "configurations",
            "sentinel_one",
            "condition",
            "single_event",
            "query"
        ]
    );
}

/// The two checks of a correlation sub-query apply there and only there, and a hunt's
/// pipe, which a rule body refuses, is no finding of the hunt.
#[test]
fn a_sub_query_has_its_two_checks_and_a_hunt_is_not_read_as_a_rule() {
    let leading_not = "!(event.type = 'Login')";
    let found = sentinel_one_findings(&sentinel_one_rule(leading_not, leading_not));
    assert_eq!(found.len(), 1, "{found:?}");
    let (path, diagnostic) = &found[0];
    assert_eq!(diagnostic.code, codes::S1QL_SUBQUERY_LEADING_NOT);
    assert_eq!(
        path.as_slice(),
        [
            "configurations",
            "sentinel_one",
            "condition",
            "correlation",
            "sub_queries",
            "0",
            "query"
        ]
    );
    // Nothing about the hunt: its pipe starts a stage.
    assert!(
        found.iter().all(|(path, _)| path[0] == "configurations"),
        "{found:?}"
    );
    // The same text as a single-event body or a file has no such advice.
    let alone = analyze_raw("queries/not.s1ql", LanguageId::S1ql, leading_not);
    assert!(alone.diagnostics.is_empty(), "{:?}", alone.diagnostics);
}

/// A SentinelOne rule whose one hunt is `hunt`, a block scalar.
fn sentinel_one_hunt(hunt: &str) -> String {
    let rule = sentinel_one_rule("event.type = 'Login'", "event.type = 'Login'");
    rule.replace("event.type = 'Process Creation' | limit 10", hunt)
}

/// A hunt of `system: sentinel_one` is read as a `PowerQuery` pipeline: its stages parse, a mistake
/// of one is a finding at its place in the file, and the same text as a rule body is refused.
#[test]
fn a_sentinel_one_hunt_is_checked_as_a_pipeline() {
    let clean = "event.type = 'Login' | group n = count() by src.process.user | sort -n";
    assert!(sentinel_one_findings(&sentinel_one_hunt(clean)).is_empty());
    let body = sentinel_one_findings(&sentinel_one_rule(clean, "event.type = 'Login'"));
    assert_eq!(body.len(), 1, "{body:?}");
    assert_eq!(body[0].1.code, codes::S1QL_PIPE_IN_RULE);

    let yaml = sentinel_one_hunt("event.type = 'Login' | sort event.time desc | head 5");
    let found = sentinel_one_findings(&yaml);
    let line = yaml
        .lines()
        .position(|l| l.contains("| head 5"))
        .expect("the hunt's line");
    let text = yaml.lines().nth(line).expect("the line");
    for ((path, diagnostic), (code, word)) in found.iter().zip([
        (codes::S1QL_SORT_DIRECTION, "desc"),
        (codes::S1QL_UNKNOWN_COMMAND, "head"),
    ]) {
        assert_eq!(diagnostic.code, code);
        assert_eq!(
            path.as_slice(),
            ["response", "procedure", "searches", "0", "query"]
        );
        let at = u32::try_from(text.find(word).expect("the word")).expect("a column");
        assert_eq!(diagnostic.range.start.line as usize, line);
        assert_eq!(diagnostic.range.start.character, at);
        assert_eq!(diagnostic.severity, opentide_analysis::Severity::Error);
    }
    assert_eq!(found.len(), 2, "{found:?}");
    // The two checks of a correlation sub-query are not a hunt's.
    assert!(sentinel_one_findings(&sentinel_one_hunt("!(event.type = 'Login')")).is_empty());
}

/// The editor reads a hunt as a pipeline too: its commands are completed and hovered, its tokens
/// coloured. In a rule body nothing of a pipeline is offered.
#[test]
fn the_editor_assists_a_sentinel_one_hunt() {
    let host = MemoryWorkspace::default();
    let query = "event.type = 'Login' | group count(event.id) by b";
    let hunt = sentinel_one_hunt(query);
    let body = sentinel_one_rule(query, "event.type = 'Login'");
    let offers = |yaml: &str, label: &str| {
        let at = yaml.find("group count").expect("the stage");
        opentide_analysis::completions(&host, LanguageId::TideYaml, yaml, at)
            .iter()
            .any(|item| item.label == label)
    };
    assert!(offers(&hunt, "columns"));
    assert!(!offers(&body, "columns"));
    let hover = |yaml: &str, word: &str| {
        let at = yaml.find(word).expect("the word");
        opentide_analysis::hover(&host, LanguageId::TideYaml, yaml, at)
    };
    let text = hover(&hunt, "count(").expect("a hover");
    assert!(text.starts_with("**count**("), "{text}");
    assert_eq!(hover(&body, "count("), None);
    let signature = |yaml: &str| {
        let at = yaml.find("event.id)").expect("the argument");
        opentide_analysis::signature_help(&host, LanguageId::TideYaml, yaml, at)
    };
    assert!(signature(&hunt).is_some());
    assert!(signature(&body).is_none());
    let result = analyze_doc(
        "objects/rules/hunt.yaml",
        LanguageId::TideYaml,
        &hunt,
        &host,
    );
    let at = hunt.find("group count").expect("the stage");
    assert!(
        result
            .tokens
            .iter()
            .any(|t| t.span.start == at && t.capture == "keyword"),
        "the command is a keyword"
    );
}

/// The same finding on a raw `.sigma` file (the standard dialect) and in the Tide HarfangLab
/// block, which is assembled into one document and checked under the HarfangLab dialect: a
/// condition names a search identifier the detection does not define.
#[test]
fn standalone_sigma_matches_tide_harfanglab_unknown_identifier() {
    let rule = "title: Whoami\nlogsource:\n    category: process_creation\n    product: windows\ndetection:\n    selection:\n        Image|endswith: '\\whoami.exe'\n    condition: selection and not filtr\n";
    let raw = analyze_raw("rules/broken.sigma", LanguageId::Sigma, rule);
    let raw_d = operator(&raw.diagnostics, codes::SIGMA_UNKNOWN_IDENTIFIER);
    assert!(raw_d.message.contains("filtr"), "{}", raw_d.message);
    assert!(raw.diagnostics.iter().all(|d| d.code.starts_with("sigma_")));

    let yaml = "name: Whoami\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000099\n  schema: rule::1.0\n  author: Me\ndescription: Runs whoami.\nresponse:\n  alert_severity: High\nconfigurations:\n  harfanglab:\n    status: STAGING\n    sigma:\n      logsource:\n        category: process_creation\n        product: windows\n      selections:\n        - name: selection\n          field: Image\n          modifiers: [endswith]\n          value: '\\whoami.exe'\n      condition: selection and not filtr\n";
    let host = MemoryWorkspace {
        files: vec![(
            "objects/rules/composability-sigma.yaml".into(),
            yaml.to_string(),
        )],
    };
    let embedded = analyze_doc(
        "objects/rules/composability-sigma.yaml",
        LanguageId::TideYaml,
        yaml,
        &host,
    );
    let embedded_d = operator(&embedded.diagnostics, codes::SIGMA_UNKNOWN_IDENTIFIER);
    assert_same_operator(raw_d, embedded_d);
    assert_eq!(
        embedded_d.field_path.as_deref(),
        Some(
            [
                "configurations".to_string(),
                "harfanglab".to_string(),
                "sigma".to_string(),
                "condition".to_string(),
            ]
            .as_slice()
        )
    );
}
