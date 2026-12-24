use super::{
    ByteSpan, InjectedQuery, LanguageId, ScalarStyle, ShownStyles, add_splunk_macro_findings,
    merged, overlaps, push_span, stack_targeted, with_splunk_macros,
};
use opentide_core::Diagnostic;
use opentide_core::splunk_macros::{Macro, MacroWorkspace, Origin, Sharing, Tenant};
use std::sync::Arc;

fn injected(language: LanguageId, platform: &str, search: &str) -> InjectedQuery {
    InjectedQuery {
        language,
        platform: platform.to_owned(),
        field_path: ["configurations", platform, "query"]
            .map(str::to_owned)
            .to_vec(),
        inner: search.to_owned(),
        host_map: (0..search.len()).collect(),
        escapes: Vec::new(),
        host_span: ByteSpan::new(0, search.len()),
        parts: Vec::new(),
        style: ScalarStyle::Plain,
        place: None,
    }
}

/// The Elastic stack's version is for ES|QL and the Elastic block's Kibana KQL alone.
#[test]
fn the_stack_version_targets_esql_and_the_elastic_blocks_kuery() {
    let targeted =
        |language, platform| stack_targeted(&injected(language, platform, "process.name : x"));
    assert!(targeted(LanguageId::Esql, "elastic"));
    assert!(targeted(LanguageId::Kuery, "elastic"));
    assert!(!targeted(LanguageId::Kuery, "splunk"));
    assert!(!targeted(LanguageId::Eql, "elastic"));
    assert!(!targeted(LanguageId::Lucene, "elastic"));
    assert!(!targeted(LanguageId::Kql, "sentinel"));
}

/// A workspace of one tenant with one macro, `known`.
fn macros() -> Arc<MacroWorkspace> {
    Arc::new(MacroWorkspace {
        macros: vec![Macro {
            name: "known".into(),
            args: Vec::new(),
            definition: "index=main".into(),
            iseval: false,
            validation: String::new(),
            description: String::new(),
            app: None,
            sharing: Sharing::App,
            tenants: vec!["prod".into()],
            origin: Origin::File(0),
        }]
        .into(),
        tenants: vec![Tenant {
            name: "prod".into(),
            app: "search".into(),
        }],
        snapshots: std::collections::BTreeMap::new(),
        path: "splunk.toml".into(),
    })
}

fn macro_findings(language: LanguageId, platform: &str, rule: bool) -> Vec<Diagnostic> {
    let inj = injected(language, platform, "`missing` | stats count");
    let mut found = Vec::new();
    with_splunk_macros(Some(macros()), || {
        add_splunk_macro_findings(None, &inj, rule, &mut found);
    });
    found
}

/// A Splunk rule's search, and only that, has its macro calls resolved:
/// not a hunt's search, not another language's query, not another
/// platform's block, each of which has a backtick call all the same.
#[test]
fn only_a_splunk_rules_spl_search_has_its_macro_calls_resolved() {
    let found = macro_findings(LanguageId::Spl, "splunk", true);
    let codes: Vec<&str> = found.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["splunk_macro_unknown"]);
    assert_eq!(found[0].range.start.character, 0);
    // A hunt's search.
    assert!(macro_findings(LanguageId::Spl, "splunk", false).is_empty());
    // Another language on the Splunk platform.
    assert!(macro_findings(LanguageId::Kql, "splunk", true).is_empty());
    // The same language of another platform's block.
    assert!(macro_findings(LanguageId::Spl, "sentinel", true).is_empty());
    // Neither: another platform's language, a rule or not.
    assert!(macro_findings(LanguageId::Kql, "sentinel", true).is_empty());
    assert!(macro_findings(LanguageId::Kql, "sentinel", false).is_empty());
}

/// #3489: the styles of a file's scalars are read when a suggestion is
/// shown, not when the file's findings are placed: `validate` and `lint`
/// build them for every rule file, most of which have no suggestion.
#[test]
fn shown_styles_read_the_source_only_when_a_suggestion_is_shown() {
    let source = "query: \"a\\tb\"\n";
    let styles = ShownStyles::new(source);
    assert!(styles.places.get().is_none());
    assert_eq!(styles.shown(10, "x\\ty"), "x\ty");
    assert!(styles.places.get().is_some());
}

/// #3220: `push_span` reads the neighbours of a span, not all of them;
/// it keeps what the scan of every span kept, whatever the order the
/// spans come in and whatever `skip` holds (empty, nested, touching).
#[test]
fn push_span_keeps_what_the_scan_of_every_span_kept() {
    let mut seed = 0x2545_f491_4f6c_dd1d_u64;
    let mut next = |below: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        usize::try_from(seed % below as u64).unwrap_or(0)
    };
    for _ in 0..2_000 {
        let skip: Vec<ByteSpan> = (0..next(6))
            .map(|_| {
                let start = next(40);
                ByteSpan::new(start, start + next(8))
            })
            .collect();
        let joined = merged(&skip);
        let mut fast: Vec<(ByteSpan, &'static str)> = Vec::new();
        let mut slow: Vec<(ByteSpan, &'static str)> = Vec::new();
        for _ in 0..next(30) {
            let start = next(48);
            let end = start + next(6);
            push_span(&mut fast, &joined, start, end, "string");
            let blocked = skip.iter().any(|s| start < s.end && end > s.start)
                || slow.iter().any(|(s, _)| start < s.end && end > s.start);
            if start < end && !blocked {
                slow.push((ByteSpan::new(start, end), "string"));
            }
        }
        slow.sort_by_key(|(span, _)| span.start);
        assert_eq!(fast, slow, "skip {skip:?}");
        for start in 0..50 {
            for end in start..start + 4 {
                assert_eq!(
                    overlaps(&joined, start, end),
                    skip.iter().any(|s| start < s.end && end > s.start),
                    "{start}..{end} in {skip:?}"
                );
            }
        }
    }
}

#[test]
fn push_span_takes_a_span_that_touches_its_neighbours() {
    let mut spans = vec![(ByteSpan::new(0, 2), "a"), (ByteSpan::new(8, 10), "c")];
    push_span(&mut spans, &[], 2, 8, "b");
    assert_eq!(
        spans,
        [
            (ByteSpan::new(0, 2), "a"),
            (ByteSpan::new(2, 8), "b"),
            (ByteSpan::new(8, 10), "c")
        ]
    );
    push_span(&mut spans, &[], 1, 3, "x");
    push_span(&mut spans, &[], 7, 9, "x");
    push_span(&mut spans, &[], 2, 8, "x");
    push_span(&mut spans, &[], 3, 3, "x");
    assert_eq!(spans.len(), 3);
}

#[test]
fn same_file_ignores_separators_and_drive_case() {
    assert!(super::same_file(
        "C:\\w\\objects/rules/x.yaml",
        "c:\\w\\objects\\rules\\x.yaml"
    ));
    assert!(super::same_file("/w/objects/x.yaml", "/w/objects/x.yaml"));
    assert!(!super::same_file("/w/objects/x.yaml", "/w/objects/y.yaml"));
}

#[test]
fn vocabularies_suggest_by_the_shared_rule() {
    let tlp = vocab_for_field("tlp").expect("the tlp vocabulary");
    assert_eq!(tlp.suggest("ambr").as_deref(), Some("amber"));
    assert_eq!(tlp.suggest("AMBER").as_deref(), Some("amber"));
    assert_eq!(tlp.suggest("whitish"), None);
}
use super::*;
use opentide_core::codes;

/// #2002: an index rebuilt from the entries it kept copies none of them;
/// each clone is the same entry, with the same fields.
#[test]
fn a_cloned_index_entry_is_the_same_entry() {
    let source = "name: Règle 😀\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.1\ndetection_model: 00000000-0000-4000-8002-000000000001\n";
    let entry = index_object("objects/rules/r.yaml", source).unwrap();
    let index: Arc<[IndexedObject]> = vec![entry.clone(), entry.clone()].into();
    assert!(index.iter().all(|kept| IndexedObject::ptr_eq(kept, &entry)));
    assert_eq!(index[0].name, "Règle 😀");
    assert!(index[1].names("00000000-0000-4000-8002-000000000001"));
    let twin = index_object("objects/rules/r.yaml", source).unwrap();
    assert!(!IndexedObject::ptr_eq(&twin, &entry));
}

/// The object checks are `opentide-workspace`'s `validate` (UC-2.6,
/// #821): an object with a broken UUID, an unknown TLP, a dangling
/// reference, a file name that is not its slug, no author, a duplicate
/// UUID and a deprecated key gets none of those findings here.
#[test]
fn the_object_checks_are_left_to_validate() {
    let broken = r#"
name: Some Rule
metadata:
  uuid: not-a-uuid
  schema: rule::1.0
  tlp: clearr
detection_model: 00000000-0000-4000-8002-00000000ffff
meta:
  tlp: clear
"#;
    assert!(index_object("objects/rules/twin.yaml", broken).is_some());
    let diagnostics = analyze(AnalyzeInput {
        path: "objects/rules/not-the-slug.yaml",
        source: broken,
        elastic_tenants: &[],
    })
    .diagnostics;
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    // A file that is not YAML is validate's `yaml_parse`, not a finding here.
    let unparsed = analyze(AnalyzeInput {
        path: "objects/rules/x.yaml",
        source: "name: [",
        elastic_tenants: &[],
    });
    assert!(unparsed.diagnostics.is_empty());
    assert!(!codes::ALL.contains(&"filename_slug"));
}

const RULE: &str = r#"
name: Sentinel KQL Rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
description: |
  test
status: STAGING
severity: High
detection_model: 00000000-0000-4000-8002-000000000001
response:
  alert_severity: High
configurations:
  sentinel:
    query: |
      SecurityEvent
      | where EventID == 4688
      | take 1
"#;

fn shape_findings(source: &str) -> Vec<(String, String, Range)> {
    analyze(AnalyzeInput {
        path: "objects/rules/rule.yaml",
        source,
        elastic_tenants: &[],
    })
    .diagnostics
    .into_iter()
    .filter(|d| d.code == codes::SCHEMA_VALIDATION)
    .map(|d| {
        (
            d.field_path.unwrap_or_default().join("."),
            d.message,
            d.range,
        )
    })
    .collect()
}

const VALID_RULE: &str = r#"name: Rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000002
  schema: rule::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: Someone
  #reviewed: YYYY-MM-DD
description: |
  test
detection_model: 00000000-0000-4000-8002-000000000001
response:
  alert_severity: High
configurations:
  splunk:
    status: DESIGN
    query: index=main
"#;

#[test]
fn a_valid_object_has_no_shape_finding() {
    assert_eq!(shape_findings(VALID_RULE), vec![]);
    let older = VALID_RULE.replace("rule::1.1", "rule::1.0");
    assert_eq!(shape_findings(&older), vec![]);
}

#[test]
fn a_merge_key_fills_the_fields_it_merges() {
    // YAML 1.2 leaves `<<` an ordinary key (crates/opentide-schema/YAML.md);
    // the object's shape is `validate`'s, so the engine reports none.
    let source = VALID_RULE.replace(
        "    status: DESIGN\n",
        "    <<: &base\n      status: DESIGN\n",
    );
    assert_eq!(shape_findings(&source), vec![]);
}

#[test]
fn a_quoted_query_key_is_still_the_query() {
    let source = VALID_RULE.replace("rule::1.1", "rule::1.0").replace(
        "    query: index=main\n",
        "    \"query\": |\n      index=main | statz\n",
    );
    let queries = extract_injections(&source);
    assert_eq!(queries.len(), 1, "{queries:?}");
    assert_eq!(queries[0].inner, "index=main | statz");
}

#[test]
fn an_indentation_indicator_with_a_shallower_line_does_not_panic() {
    // `|2`: the first line is indented further than a later one holding
    // a multi-byte character. Cutting that line at the first line's
    // indentation split the character.
    let source = "name: Rule\nmetadata:\n  schema: rule::1.1\nconfigurations:\n  sentinel:\n    query: |2\n        SecurityEvent\n      xé\n";
    let queries = extract_injections(source);
    assert_eq!(queries.len(), 1);
    assert!(queries[0].inner.ends_with("xé"), "{:?}", queries[0].inner);
}

#[test]
fn a_revision_the_catalog_does_not_know_reports_no_unknown_key() {
    let source = VALID_RULE.replace("rule::1.1", "rule::7.0").replace(
        "  author: Someone\n",
        "  author: Someone\n  future_field: 1\n",
    );
    assert!(
        shape_findings(&source)
            .iter()
            .all(|(path, _, _)| path != "metadata.future_field")
    );
}

#[test]
fn non_ascii_text_keeps_later_query_positions_exact() {
    // `🔥` is four bytes and two UTF-16 units; `é` is two bytes and one unit.
    for prefix in ["\"ab\"", "\"é\"", "\"🔥🔥\""] {
        let src = format!(
            "name: Rule\nmetadata:\n  schema: rule::1.0\nconfigurations:\n  sentinel:\n    query: |\n      SecurityEvent\n      | where Account == {prefix} | wher EventID == 1\n"
        );
        let (query,) = match extract_injections(&src).as_slice() {
            [query] => (query.clone(),),
            other => panic!("{other:?}"),
        };
        assert_eq!(query.host_map.len(), query.inner.len());
        assert_eq!(
            src.get(query.host_span.start..query.host_span.start + 13)
                .unwrap(),
            "SecurityEvent"
        );
        let r = analyze(AnalyzeInput {
            path: "objects/rules/rule.yaml",
            source: &src,
            elastic_tenants: &[],
        });
        let d = r
            .diagnostics
            .iter()
            .find(|d| d.code == codes::KQL_UNKNOWN_OPERATOR)
            .expect("wher");
        let line = src.lines().nth(d.range.start.line as usize).unwrap();
        let units: Vec<u16> = line.encode_utf16().collect();
        let at = String::from_utf16(&units[d.range.start.character as usize..]).unwrap();
        assert!(at.starts_with("wher"), "{prefix}: {at:?}");
        assert_eq!(d.range.start.line, d.range.end.line, "{prefix}");
    }
}

fn threat_src(threat_body: &str) -> String {
    format!(
        r#"
name: Simulated Actor
criticality: High
metadata:
  uuid: 00000000-0000-4000-8001-000000000001
  schema: threat::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
threat:
{threat_body}"#
    )
}

fn analyze_threat(threat_body: &str) -> TideAnalyzeResult {
    let src = threat_src(threat_body);
    analyze(AnalyzeInput {
        path: "objects/threats/t.yaml",
        source: &src,
        elastic_tenants: &[],
    })
}

#[test]
fn valid_threat_lists_are_not_schema_errors() {
    let r = analyze_threat(
        "  severity: Substantial incident\n  impact:\n    - Data Breach\n  leverage:\n    - Information Gathering\n  viability: Likely\n",
    );
    let bad = ["impact", "leverage", "severity", "viability"];
    assert!(
        !r.diagnostics.iter().any(|d| {
            matches!(
                d.code.as_str(),
                codes::SCHEMA_VALIDATION | codes::VOCAB_UNKNOWN
            ) && d.field_path.as_ref().is_some_and(|path| {
                path.len() == 2 && path[0] == "threat" && bad.contains(&path[1].as_str())
            })
        }),
        "{:?}",
        r.diagnostics
    );
}

#[test]
fn language_for_field_path_table() {
    assert_eq!(
        language_for_field_path(&["configurations", "sentinel", "query"]),
        Some(LanguageId::Kql)
    );
    assert_eq!(
        language_for_field_path(&["configurations", "splunk", "search"]),
        Some(LanguageId::Spl)
    );
    assert_eq!(
        language_for_field_path(&["configurations", "crowdstrike", "query"]),
        Some(LanguageId::Cql)
    );
    assert_eq!(
        language_for_field_path(&["configurations", "crowdstrike", "details"]),
        None
    );
    assert_eq!(
        language_for_field_path(&["configurations", "carbon_black_cloud", "query"]),
        Some(LanguageId::Lucene)
    );
    assert_eq!(
        language_for_field_path(&["configurations", "sysdig", "condition"]),
        Some(LanguageId::Falco)
    );
}

/// Every field of every built-in platform's block that holds a query,
/// and fields next to them that do not.
#[test]
fn every_platform_names_the_fields_that_hold_its_queries() {
    use opentide_schema::platforms::PlatformId;
    let accepted: &[(PlatformId, &[&str], LanguageId)] = &[
        (PlatformId::Sentinel, &["query"], LanguageId::Kql),
        (PlatformId::MicrosoftDefender, &["query"], LanguageId::Kql),
        (PlatformId::Splunk, &["query"], LanguageId::Spl),
        (PlatformId::Splunk, &["search"], LanguageId::Spl),
        (PlatformId::CarbonBlackCloud, &["query"], LanguageId::Lucene),
        (PlatformId::Graylog, &["query"], LanguageId::Lucene),
        (PlatformId::Sysdig, &["condition"], LanguageId::Falco),
        (PlatformId::Crowdstrike, &["query"], LanguageId::Cql),
        (
            PlatformId::Harfanglab,
            &["yara", "signature"],
            LanguageId::Yara,
        ),
        (
            PlatformId::Bitdefender,
            &["yara", "signature"],
            LanguageId::Yara,
        ),
        (PlatformId::GoogleSecops, &["setup"], LanguageId::Yaral),
        (PlatformId::GoogleSecops, &["events"], LanguageId::Yaral),
        (PlatformId::GoogleSecops, &["outcome"], LanguageId::Yaral),
        (PlatformId::GoogleSecops, &["condition"], LanguageId::Yaral),
        (PlatformId::GoogleSecops, &["export"], LanguageId::Yaral),
        (
            PlatformId::Exabeam,
            &["sequences", "0", "query"],
            LanguageId::Exabeam,
        ),
        (
            PlatformId::Exabeam,
            &["sequences", "12", "query"],
            LanguageId::Exabeam,
        ),
        (
            PlatformId::SentinelOne,
            &["condition", "single_event", "query"],
            LanguageId::S1ql,
        ),
        (
            PlatformId::SentinelOne,
            &["condition", "correlation", "sub_queries", "1", "query"],
            LanguageId::S1ql,
        ),
    ];
    for (platform, field, language) in accepted {
        assert_eq!(
            platform_field_language(*platform, field),
            Some(*language),
            "{platform:?} {field:?}"
        );
    }
    let refused: &[(PlatformId, &[&str])] = &[
        (PlatformId::Sentinel, &["search"]),
        (PlatformId::Sentinel, &["query", "x"]),
        (PlatformId::Sysdig, &["query"]),
        (PlatformId::Harfanglab, &["yara", "strings"]),
        (PlatformId::Bitdefender, &["yara"]),
        (PlatformId::GoogleSecops, &["query"]),
        (PlatformId::Exabeam, &["sequences", "", "query"]),
        (PlatformId::Exabeam, &["sequences", "x", "query"]),
        (PlatformId::Exabeam, &["query"]),
        (PlatformId::Elastic, &["query"]),
        (PlatformId::SentinelOne, &["query"]),
        (PlatformId::SentinelOne, &["condition", "query"]),
        (
            PlatformId::SentinelOne,
            &["condition", "single_event", "query", "x"],
        ),
        (
            PlatformId::SentinelOne,
            &["condition", "correlation", "sub_queries", "x", "query"],
        ),
        (
            PlatformId::SentinelOne,
            &["condition", "correlation", "sub_queries", "", "query"],
        ),
    ];
    for (platform, field) in refused {
        assert_eq!(
            platform_field_language(*platform, field),
            None,
            "{platform:?} {field:?}"
        );
    }
}

#[test]
fn a_google_secops_export_section_is_extracted() {
    let source = "configurations:\n  google_secops:\n    events: |\n      \
                  $e.metadata.event_type = \"PROCESS_LAUNCH\"\n    export: |\n      \
                  $ip = $e.principal.ip\n";
    let injected = extract_injections(source);
    let export = injected
        .iter()
        .find(|query| query.field_path == ["configurations", "google_secops", "export"])
        .unwrap_or_else(|| panic!("no export in {injected:?}"));
    assert_eq!(export.language, LanguageId::Yaral);
    assert_eq!(export.platform, "google_secops");
}

/// Every built-in platform's hunt language, and a key that is no
/// platform (a plugin's block, a typo) holding no query.
#[test]
fn every_platform_says_which_language_its_hunts_are() {
    use opentide_schema::platforms::PlatformId;
    let expected = |platform: PlatformId| match platform {
        PlatformId::Sentinel | PlatformId::MicrosoftDefender => Some(LanguageId::Kql),
        PlatformId::Splunk => Some(LanguageId::Spl),
        PlatformId::CarbonBlackCloud | PlatformId::Graylog => Some(LanguageId::Lucene),
        PlatformId::Crowdstrike => Some(LanguageId::Cql),
        PlatformId::GoogleSecops => Some(LanguageId::Yaral),
        PlatformId::Exabeam => Some(LanguageId::Exabeam),
        PlatformId::Datadog => Some(LanguageId::Datadog),
        PlatformId::Elastic => Some(LanguageId::Esql),
        // PowerQuery, the search profile of S1QL.
        PlatformId::SentinelOne => Some(LanguageId::S1ql),
        // Sysdig's query is a block's `condition`, never a hunt's.
        PlatformId::Sysdig | PlatformId::Harfanglab | PlatformId::Bitdefender => None,
    };
    for platform in PlatformId::ALL {
        assert_eq!(
            hunt_query_language(platform.as_str(), Some("esql")),
            expected(platform),
            "{platform:?}"
        );
    }
    assert_eq!(hunt_query_language("acme", None), None);
    assert_eq!(
        language_for_field_path(&["configurations", "acme", "query"]),
        None
    );
    assert_eq!(
        language_for_field_path(&["configurations", "sentinel", "query", "x"]),
        None
    );
    assert_eq!(
        language_for_field_path(&["configurations", "exabeam", "sequences", "3", "query"]),
        Some(LanguageId::Exabeam)
    );
    assert_eq!(
        language_for_field_path(&["configurations", "exabeam", "sequences", "x", "query"]),
        None
    );
}

#[test]
fn extracts_block_scalar_kql() {
    let inj = extract_injections(RULE);
    assert_eq!(inj.len(), 1);
    assert_eq!(inj[0].language, LanguageId::Kql);
    assert!(inj[0].inner.contains("SecurityEvent"));
    assert!(
        !inj[0].inner.contains("      SecurityEvent"),
        "indent should be stripped: {:?}",
        inj[0].inner
    );
}

#[test]
fn extracts_splunk_flow_search() {
    let src = "configurations:\n  splunk:\n    search: index=main | head 1\n";
    let inj = extract_injections(src);
    assert_eq!(inj.len(), 1);
    assert_eq!(inj[0].language, LanguageId::Spl);
    assert_eq!(inj[0].inner, "index=main | head 1");
}

#[test]
fn detection_model_absence_is_not_a_schema_error() {
    let src = RULE.replace(
        "detection_model: 00000000-0000-4000-8002-000000000001\n",
        "",
    );
    let r = analyze(AnalyzeInput {
        path: "objects/rules/sentinel-kql-rule.yaml",
        source: &src,
        elastic_tenants: &[],
    });
    assert!(
        !r.diagnostics.iter().any(|d| {
            d.message.contains("detection_model") && d.code == codes::SCHEMA_VALIDATION
        }),
        "{:?}",
        r.diagnostics
    );
}

/// The rule fixture with its `detection_model` naming `target`.
fn rule_naming(target: &str) -> String {
    RULE.replace("00000000-0000-4000-8002-000000000001", target)
}

fn invalid_refs(source: &str) -> Vec<Diagnostic> {
    analyze(AnalyzeInput {
        path: "objects/rules/sentinel-kql-rule.yaml",
        source,
        elastic_tenants: &[],
    })
    .diagnostics
    .into_iter()
    .filter(|d| d.code == codes::INVALID_REF)
    .collect()
}

#[test]
fn detection_model_naming_an_objective_is_valid() {
    let found = invalid_refs(&rule_naming("00000000-0000-4000-8002-000000000001"));
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn detection_model_naming_a_signal_is_valid() {
    // #213: a signal lives inside its objective; opentide accepts its UUID.
    for signal in [
        "00000000-0000-4000-8099-000000000001",
        "00000000-0000-4000-8099-000000000002",
    ] {
        let found = invalid_refs(&rule_naming(signal));
        assert!(found.is_empty(), "{signal}: {found:?}");
    }
}

#[test]
fn injected_kql_tokens_land_on_yaml() {
    let r = analyze(AnalyzeInput {
        path: "objects/rules/sentinel-kql-rule.yaml",
        source: RULE,
        elastic_tenants: &[],
    });
    assert!(
        r.tokens.iter().any(|t| t.capture == "tide.property"),
        "{:?}",
        r.tokens
            .iter()
            .map(|t| t.capture.as_str())
            .collect::<Vec<_>>()
    );
    assert!(
        r.tokens
            .iter()
            .any(|t| t.capture == "keyword" || t.capture == "function" || t.capture == "type"),
        "expected inner KQL tokens, got {:?}",
        r.tokens.iter().map(|t| &t.capture).collect::<Vec<_>>()
    );
}

fn token_text<'a>(source: &'a str, tokens: &'a [HighlightToken], capture: &str) -> Vec<&'a str> {
    tokens
        .iter()
        .filter(|t| t.capture == capture)
        .map(|t| source.get(t.span.start..t.span.end).unwrap())
        .collect()
}

#[test]
fn tide_values_use_legend_captures() {
    let r = analyze(AnalyzeInput {
        path: "objects/rules/sentinel-kql-rule.yaml",
        source: RULE,
        elastic_tenants: &[],
    });
    let uuid_vals = token_text(RULE, &r.tokens, "tide.uuid");
    assert!(
        uuid_vals.contains(&"00000000-0000-4000-8003-000000000001"),
        "{uuid_vals:?}"
    );
    let schema_vals = token_text(RULE, &r.tokens, "tide.schema");
    assert!(schema_vals.contains(&"rule::1.0"), "{schema_vals:?}");
    // A rule-level status has no enum and no default since opentide#745.
    assert!(!token_text(RULE, &r.tokens, "constant").contains(&"STAGING"));
    assert!(token_text(RULE, &r.tokens, "constant").contains(&"clear"));
    assert!(token_text(RULE, &r.tokens, "constant").contains(&"High"));
    let uuid_keys = token_text(RULE, &r.tokens, "tide.property");
    assert!(uuid_keys.contains(&"uuid"), "{uuid_keys:?}");
    let starts: Vec<usize> = r.tokens.iter().map(|t| t.span.start).collect();
    let mut sorted = starts.clone();
    sorted.sort_unstable();
    assert_eq!(starts, sorted, "semantic tokens must be in document order");
}

#[test]
fn carbon_black_query_is_lucene_in_its_dialect() {
    let src = r#"name: Carbon Black rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000019
  schema: rule::1.0
configurations:
  carbon_black_cloud:
    enabled: true
    schema: platform::carbon_black_cloud::1.0
    query: |
      process_name:cmd.exe AND _exists_:parent_name
      AND netconn_count:[1 TO
      5]
"#;
    let r = analyze(AnalyzeInput {
        path: "objects/rules/carbon-black-rule.yaml",
        source: src,
        elastic_tenants: &[],
    });
    let lucene: Vec<_> = r
        .diagnostics
        .iter()
        .filter(|d| d.code.starts_with("lucene_"))
        .collect();
    // `_exists_` is Elasticsearch-only; the newline inside the range is
    // fine because deploy joins lines with spaces.
    assert!(
        lucene
            .iter()
            .any(|d| d.code == codes::LUCENE_ELASTICSEARCH_ONLY
                && d.field_path.as_deref()
                    == Some(
                        &[
                            "configurations".to_string(),
                            "carbon_black_cloud".into(),
                            "query".into()
                        ][..]
                    )),
        "{lucene:?}"
    );
    assert!(
        lucene
            .iter()
            .all(|d| d.severity != opentide_core::Severity::Error),
        "{lucene:?}"
    );
}

#[test]
fn hunts_query_injects_from_system_field() {
    // Real objects put `system:` and `query:` as same-indent mapping siblings
    // under `- purpose:`, not as a nested child of `- system:`.
    let src = r#"
name: Hunt
metadata:
  uuid: 00000000-0000-4000-8003-000000000099
  schema: rule::1.0
response:
  procedure:
    searches:
    - purpose: Check for Shai-Hulud network IOC egress from the device
      system: microsoft_defender
      query: |-
        DeviceNetworkEvents
        | take 1
configurations:
  crowdstrike:
    query: index=main
"#;
    let r = analyze(AnalyzeInput {
        path: "objects/rules/hunt.yaml",
        source: src,
        elastic_tenants: &[],
    });
    assert!(
        r.tokens.iter().any(|t| t.capture == "type"
            && src.get(t.span.start..t.span.end).unwrap() == "DeviceNetworkEvents"),
        "{:?}",
        r.tokens
            .iter()
            .map(|t| (
                t.capture.as_str(),
                src.get(t.span.start..t.span.end).unwrap()
            ))
            .collect::<Vec<_>>()
    );
    let purpose_keys = token_text(src, &r.tokens, "tide.property");
    assert!(purpose_keys.contains(&"purpose"), "{purpose_keys:?}");
    // The CrowdStrike block's query is CQL: `index` is a field.
    assert!(
        r.tokens
            .iter()
            .any(|t| t.capture == "property"
                && src.get(t.span.start..t.span.end).unwrap() == "index"),
        "{:?}",
        r.tokens
    );
}

#[test]
fn snippet_matches_generate_templates() {
    // `tests/snippets.rs` compares each with opentide-schema's generator.
    assert!(snippet("rule").unwrap().contains("schema: rule::1.0"));
}

#[test]
fn crowdstrike_query_is_cql() {
    let rule = |query: &str| {
        format!(
            "name: X\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000099\n  schema: rule::1.0\nconfigurations:\n  crowdstrike:\n    query: |\n      {query}\n"
        )
    };
    let found = |src: &str| {
        analyze(AnalyzeInput {
            path: "objects/rules/x.yaml",
            source: src,
            elastic_tenants: &[],
        })
        .diagnostics
        .into_iter()
        .filter(|d| d.code.starts_with("cql_"))
        .collect::<Vec<_>>()
    };
    assert_eq!(
        found(&rule("#event_simpleName=ProcessRollup2 | groupBy(aid)")),
        vec![]
    );
    let src = rule("#event_simpleName=ProcessRollup2 | groupBi(aid)");
    let d = found(&src);
    assert_eq!(d.len(), 1, "{d:#?}");
    assert_eq!(d[0].code, codes::CQL_UNKNOWN_FUNCTION);
    assert_eq!(
        d[0].field_path.as_deref(),
        Some(
            &[
                "configurations".to_string(),
                "crowdstrike".into(),
                "query".into()
            ][..]
        )
    );
    // Placed on the YAML, where `groupBi` is written.
    let start = opentide_core::position_to_offset(&src, d[0].range.start);
    assert!(
        src.get(start..).unwrap().starts_with("groupBi"),
        "{:?}",
        src.get(start..)
    );
    // The rule block is a correlation rule: correlate() takes no other aggregate.
    let d = found(&rule(
        "correlate(A: { a=1 }, B: { b=1 | aid <=> A.aid }, within=5m) | count()",
    ));
    assert!(
        d.iter().any(|d| d.code == codes::CQL_CORRELATE_AGGREGATE),
        "{d:#?}"
    );
}

#[test]
fn markdown_description_uses_markdown_captures() {
    let src = r#"
name: Markdown Rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000099
  schema: rule::1.0
description: |-
  #### MDR Technical Details
  Aggregates `DeviceFileEvents` to flag hosts.
  - Threshold: `PathThreshold = 15`
  1. Review the sample paths
response:
  alert_severity: High
  procedure:
    analysis: |-
      1. Review the sample paths
configurations:
  microsoft_defender:
    enabled: true
    alert:
      title: Hello
      recommendation: |-
        Isolate the `host`
    schedule:
      frequency: 1H
"#;
    let r = analyze(AnalyzeInput {
        path: "objects/rules/markdown-rule.yaml",
        source: src,
        elastic_tenants: &[],
    });
    let pairs: Vec<(&str, &str)> = r
        .tokens
        .iter()
        .map(|t| {
            (
                t.capture.as_str(),
                src.get(t.span.start..t.span.end).unwrap(),
            )
        })
        .collect();
    assert!(
        pairs
            .iter()
            .any(|(c, t)| *c == "markdown.heading" && t.contains("####")),
        "{pairs:?}"
    );
    assert!(
        pairs
            .iter()
            .any(|(c, t)| *c == "markdown.code" && t.contains("DeviceFileEvents")),
        "{pairs:?}"
    );
    assert!(
        pairs.iter().any(|(c, _)| *c == "markdown.list"),
        "{pairs:?}"
    );
    assert!(
        pairs
            .iter()
            .any(|(c, t)| *c == "tide.property" && *t == "alert"),
        "alert should be a Tide property, got {pairs:?}"
    );
    assert!(
        pairs
            .iter()
            .any(|(c, t)| *c == "tide.property" && *t == "microsoft_defender"),
        "{pairs:?}"
    );
    assert!(
        pairs
            .iter()
            .any(|(c, t)| *c == "tide.property" && *t == "schedule"),
        "{pairs:?}"
    );
    assert!(
        pairs
            .iter()
            .any(|(c, t)| *c == "tide.property" && *t == "recommendation"),
        "{pairs:?}"
    );
    assert!(
        !pairs.iter().any(|(c, t)| *c == "property" && *t == "alert"),
        "alert must not fall through to generic property: {pairs:?}"
    );
}

#[test]
fn go_to_definition_and_refs() {
    let obj = index_object("objects/objectives/o.yaml", "name: Obj\nmetadata:\n  uuid: 00000000-0000-4000-8002-000000000001\n  schema: objective::1.0\n").unwrap();
    let ws = [obj];
    assert!(definition(&ws, "00000000-0000-4000-8002-000000000001").is_some());
    let rule = index_object("objects/rules/sentinel-kql-rule.yaml", RULE).unwrap();
    let ws = [ws[0].clone(), rule];
    assert!(!find_refs(&ws, "00000000-0000-4000-8002-000000000001").is_empty());
}

/// #850: the engine reads Tide YAML with the loader `validate` uses.
fn analyzed(source: &str) -> TideAnalyzeResult {
    analyze(AnalyzeInput {
        path: "objects/rules/r.yaml",
        source,
        elastic_tenants: &[],
    })
}

const WHER: &str = "name: R\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\nconfigurations:\n  sentinel:\n    query: |\n      SecurityEvent\n      | wher EventID == 1\n";

#[test]
fn a_field_read_as_text_keeps_a_scalar_as_written() {
    let source = WHER.replace("name: R", "name: 0x1F");
    let symbols = analyzed(&source).symbols;
    assert_eq!(symbols[0].name, "0x1F");
    let source = WHER.replace("schema: rule::1.0", "schema: 1.10");
    assert_eq!(analyzed(&source).symbols[0].kind, "1.10");
    let object = TideObject::parse(&WHER.replace("name: R", "name: &n !!int 12")).unwrap();
    assert_eq!(object.name.as_deref(), Some("12"));
    assert_eq!(
        TideObject::parse(&WHER.replace("name: R", "name: ~"))
            .unwrap()
            .name,
        None
    );
}

#[test]
fn an_object_of_another_shape_has_no_findings() {
    for shape in ["name: [R]", "name: {a: b}", "metadata: x\nname: R"] {
        let source = WHER.replacen("name: R", shape, 1);
        let result = analyzed(&source);
        assert!(
            result.diagnostics.is_empty(),
            "{shape}: {:?}",
            result.diagnostics
        );
        assert!(result.symbols.is_empty(), "{shape}");
    }
    assert!(TideObject::parse("- a\n").is_none());
    assert!(TideObject::parse("").is_none());
}

#[test]
fn a_text_the_loader_refuses_has_no_findings_and_a_deep_one_has_them() {
    let codes = |source: &str| -> Vec<String> {
        analyzed(source)
            .diagnostics
            .into_iter()
            .map(|d| d.code)
            .collect()
    };
    assert_eq!(codes(WHER), [codes::KQL_UNKNOWN_OPERATOR]);
    // `validate` reports these as `yaml_parse`: a tag outside the core
    // schema, a key written twice, an integer past 64 bits.
    for refused in [
        "extra: !Ref x\n",
        "name: S\n",
        "big: 18446744073709551615\n",
    ] {
        let source = format!("{WHER}{refused}");
        assert!(codes(&source).is_empty(), "{refused}");
        assert!(index_object("r.yaml", &source).is_none(), "{refused}");
    }
    // Nesting past serde_yaml's 128 levels loads, as `validate` loads it.
    let deep = format!("{WHER}deep: {}{}\n", "[".repeat(200), "]".repeat(200));
    assert_eq!(codes(&deep), [codes::KQL_UNKNOWN_OPERATOR]);
    assert!(index_object("r.yaml", &deep).is_some());
}

#[test]
fn a_cursor_inside_an_escape_lands_on_its_character_boundary() {
    // The escape decodes to `é`, two bytes that map onto its backslash
    // and its `u`: a cursor on the `u` once landed on the second byte.
    // Its hex digits map onto nothing and land on a boundary as well.
    let source = "name: R\nconfigurations:\n  sentinel:\n    query: \"T | where A == \\u00e9\"\n";
    let escape = source.find("\\u00e9").unwrap();
    for offset in escape..escape + "\\u00e9".len() {
        let (inj, inner) = injection_at_offset(source, offset).unwrap();
        assert!(inj.inner.is_char_boundary(inner), "{offset} -> {inner}");
    }
    for offset in [escape, escape + 1] {
        let (inj, inner) = injection_at_offset(source, offset).unwrap();
        assert_eq!(inj.inner.get(inner..).unwrap(), "\u{e9}", "{offset}");
    }
}

/// The end of a HarfangLab `yara.condition` line, where the cursor is
/// while it is typed, is in the assembled rule (#1685): no injection
/// covered it, so completion there offered nothing.
#[test]
fn a_cursor_at_the_end_of_a_decomposed_yara_line_is_in_the_rule() {
    let source = "name: R\nconfigurations:\n  harfanglab:\n    yara:\n      strings: |\n        $cmd = \"cmd.exe\" ascii\n      condition: |\n        $cmd and #cmd > 1\n";
    let end = source.find("> 1").unwrap() + "> 1".len();
    let (inj, inner) = injection_at_offset(source, end).unwrap();
    assert!(
        inj.inner
            .get(..inner)
            .unwrap()
            .ends_with("$cmd and #cmd > 1"),
        "{inner}"
    );
    assert!(!inj.is_synthetic(inner.saturating_sub(1)));
    // The end of the strings line, too; not a byte past the newline.
    let strings_end = source.find("ascii").unwrap() + "ascii".len();
    let (inj, inner) = injection_at_offset(source, strings_end).unwrap();
    assert!(
        inj.inner
            .get(..inner)
            .unwrap()
            .ends_with("\"cmd.exe\" ascii"),
        "{inner}"
    );
    assert!(injection_at_offset(source, end + 1).is_none());
}

/// What is typed after a decomposed line and not in the assembled text
/// (#1685 review): the blanks the block drops, and a new line of the
/// block at its indentation; not a line less indented, which is the
/// next key's. The end of the first of two lines, and of a line ending
/// in a character of several bytes, map too.
#[test]
fn completion_sees_what_is_typed_after_a_decomposed_line() {
    let head = "name: R\nconfigurations:\n  harfanglab:\n    yara:\n      strings: |\n        $cmd = \"cmd.exe\" ascii // café\n      condition: |\n";
    // Blanks after `$cmd`: the block keeps them, the assembled text not.
    let source = format!("{head}        $cmd \n");
    let at = source.rfind("$cmd ").unwrap() + "$cmd ".len();
    let (inj, inner, typed) = injection_typed_at(&source, at).unwrap();
    assert!(inj.inner.get(..inner).unwrap().ends_with("$cmd"), "{inner}");
    assert_eq!(typed, " ");
    // A new line in the block, indented as its lines are.
    let source = format!("{head}        $cmd and\n        ");
    let (inj, inner, typed) = injection_typed_at(&source, source.len()).unwrap();
    assert!(
        inj.inner.get(..inner).unwrap().ends_with("$cmd and"),
        "{inner}"
    );
    assert_eq!(typed, "\n        ");
    // Hover and definition do not take it: nothing is written there.
    assert!(injection_at_offset(&source, source.len()).is_none());
    // Less indented than the block: the next key's line, not the rule.
    let source = format!("{head}        $cmd and\n      ");
    assert!(injection_typed_at(&source, source.len()).is_none());
    // The end of the first of two lines.
    let source = format!("{head}        $cmd and\n        #cmd > 1\n");
    let at = source.find("$cmd and").unwrap() + "$cmd and".len();
    let (inj, inner, typed) = injection_typed_at(&source, at).unwrap();
    assert!(
        inj.inner.get(..inner).unwrap().ends_with("$cmd and"),
        "{inner}"
    );
    assert_eq!(typed, "");
    assert!(inj.inner.get(inner..).unwrap().starts_with('\n'));
    // A line ending in `é`, two bytes.
    let at = source.find("café").unwrap() + "café".len();
    let (inj, inner, typed) = injection_typed_at(&source, at).unwrap();
    assert!(
        inj.inner.get(..inner).unwrap().ends_with("// café"),
        "{inner}"
    );
    assert_eq!(typed, "");
}

#[test]
fn a_cursor_after_a_short_escape_of_a_long_character_lands_after_it() {
    // `\L` is two source bytes for U+2028's three: its last byte once
    // mapped onto `f` as well, and a cursor before `f` landed before
    // U+2028.
    let source = "name: R\nconfigurations:\n  sentinel:\n    query: \"T\\Lfoo\"\n";
    let f = source.find("foo").unwrap();
    let (inj, inner) = injection_at_offset(source, f).unwrap();
    assert_eq!(inj.inner.get(inner..).unwrap(), "foo");
    for offset in [f - 2, f - 1] {
        let (inj, inner) = injection_at_offset(source, offset).unwrap();
        assert_eq!(inj.inner.get(inner..).unwrap(), "\u{2028}foo", "{offset}");
    }
}

/// #1946: keys, drive letters and names among multi-byte text.
#[test]
fn keys_paths_and_names_with_multi_byte_text() {
    assert_eq!(super::line_key("  key: é😀\n"), Some(("key", 2, 5)));
    assert_eq!(super::line_key("  clé: 1"), None);
    assert!(super::same_file("C:\\w\\é😀.yaml", "c:/w/é😀.yaml"));
    assert!(!super::same_file("É:/w", "é:/w"));
    assert!(!super::same_file("😀:/w", "😀:/x"));
    let source = "# é😀\nname: \"Règle 😀\"\n";
    let range = super::name_range(source, "Règle 😀");
    assert_eq!((range.start.line, range.start.character), (1, 7));
    assert_eq!(range.end.character, 7 + 8);
}

/// #3359: what is typed after a decomposed line is read on lines ended by
/// a lone `\r`: the column of the block's lines and of the new line. The
/// injections come from the `\r` text itself (#3378).
#[test]
fn completion_sees_what_is_typed_on_lines_ending_in_cr() {
    let head = "name: R\nconfigurations:\n  harfanglab:\n    yara:\n      strings: |\n        $cmd = \"cmd.exe\" ascii\n      condition: |\n";
    let typed_at = |tail: &str| {
        let lf = format!("{head}{tail}");
        let cr = lf.replace('\n', "\r");
        let inj = extract_injections(&cr).into_iter().next().unwrap();
        assembled_line_end(&cr, &inj, cr.len(), true).map(|(_, typed)| typed.to_owned())
    };
    assert_eq!(
        typed_at("        $cmd and\n        ").as_deref(),
        Some("\r        ")
    );
    // Less indented than the block (by one column, and by two): the next
    // key's line, not the rule.
    assert_eq!(typed_at("        $cmd and\n       "), None);
    assert_eq!(typed_at("        $cmd and\n      "), None);
}

/// #3359: highlighting numbers the lines of a document as LSP 3.17 does:
/// the tokens are the same where the lines end in `\n`, `\r\n` or a
/// lone `\r` (a comment's end, a key's value, a block's lines).
#[test]
fn highlight_reads_lines_ending_in_cr() {
    let spec = HighlightSpec::shared().expect("spec");
    let lf = "# c\nname: R\nmetadata:\n  tlp: clear\n  uuid: 00000000-0000-4000-8003-000000000001\nconfigurations:\n  sentinel:\n    query: |\n      T\n";
    let want = highlight_tide(spec, lf, &[]);
    assert!(want.len() > 4, "{want:?}");
    for break_ in ["\r", "\r\n"] {
        let text = lf.replace('\n', break_);
        let got = highlight_tide(spec, &text, &[]);
        assert_eq!(got.len(), want.len(), "{break_:?}: {got:?}");
        let extra = break_.len() - 1;
        for (g, w) in got.iter().zip(&want) {
            let shift =
                |at: usize| at + lf.bytes().take(at).filter(|b| *b == b'\n').count() * extra;
            assert_eq!(
                g.span,
                ByteSpan::new(shift(w.span.start), shift(w.span.end))
            );
            assert_eq!(g.capture, w.capture, "{break_:?}");
            assert_eq!(g.range.start.line, w.range.start.line, "{break_:?}");
        }
    }
}

/// An indented comment is coloured from its `#`, not from its line's start.
#[test]
fn an_indented_comment_is_highlighted_from_its_hash() {
    let spec = HighlightSpec::shared().expect("spec");
    let source = "metadata:\n  # why\n  tlp: clear\n";
    let comments: Vec<ByteSpan> = highlight_tide(spec, source, &[])
        .into_iter()
        .filter(|token| token.capture == "comment")
        .map(|token| token.span)
        .collect();
    assert_eq!(comments, [ByteSpan::new(12, 17)]);
}

/// #3359: the `name` value is looked for on the key's own line, which a
/// lone `\r` ends.
#[test]
fn the_name_is_looked_for_on_the_keys_line_ending_in_cr() {
    let source = "name:\rdescription: Rule\r";
    let range = super::name_range(source, "Rule");
    assert_eq!(range, span_to_range(source, ByteSpan::new(0, 4)));
}

/// #3378: the same queries, at the same LSP positions, whether the lines
/// end in `\n`, `\r\n` or a lone `\r`: a literal, a folded, a plain, a
/// double-quoted and a single-quoted scalar, with empty lines, and a
/// HarfangLab rule assembled from several fields.
#[test]
fn injections_are_the_same_whatever_ends_the_lines() {
    let lf = "name: R\nconfigurations:\n  sentinel:\n    query: |\n      T\n\n      | where a == 1\n  splunk:\n    query: >-\n      index=a\n\n      | head 1\n  elastic:\n    type: query\n    language: kuery\n    query: \"message: a\n      b\n\n      c\"\n  crowdstrike:\n    query: 'x\n\n      y'\n  graylog:\n    query: a\n      b\n  harfanglab:\n    yara:\n      strings: |\n        $cmd = \"cmd.exe\" ascii\n      condition: |\n        $cmd\n";
    let want = extract_injections(lf);
    assert!(want.len() >= 5, "{want:?}");
    for break_ in ["\r\n", "\r"] {
        let text = lf.replace('\n', break_);
        let got = extract_injections(&text);
        assert_eq!(got.len(), want.len(), "{break_:?}");
        for (g, w) in got.iter().zip(&want) {
            assert_eq!(g.field_path, w.field_path, "{break_:?}");
            assert_eq!(g.inner, w.inner, "{break_:?}");
            assert_eq!(g.language, w.language, "{break_:?}");
            // Where each query is, as an editor counts it: the lines
            // and columns of its extent and of every byte it maps.
            let at = |text: &str, span: ByteSpan| span_to_range(text, span);
            assert_eq!(at(&text, g.host_span), at(lf, w.host_span), "{break_:?}");
            assert_eq!(g.host_map.len(), w.host_map.len(), "{break_:?}");
            for (gm, wm) in g.host_map.iter().zip(&w.host_map) {
                let (gr, wr) = (
                    at(&text, ByteSpan::new(*gm, *gm)),
                    at(lf, ByteSpan::new(*wm, *wm)),
                );
                // A folded line's break maps to a position on the line
                // it ends: the same line and column in every copy.
                assert_eq!(gr, wr, "{break_:?} {} {gm} {wm}", g.inner);
            }
        }
    }
}
