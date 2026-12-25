//! The HarfangLab compiler (#1951): the Sigma rule or YARA file a block
//! deploys to a tenant, and the refusals of a block the model `opentide
//! validate` checks it with (`HarfangLabConfig`) rejects.
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every workspace and fixture here opens"
)]

use std::path::PathBuf;
use std::sync::Arc;

use opentide_compile::{CompileCode, CompileError, Json, Owned, Rule, harfanglab};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

fn workspace(text: &str) -> Workspace {
    workspace_of(&[text.to_owned()])
}

/// A workspace holding each of `texts` as a rule file.
fn workspace_of(texts: &[String]) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.create_dir("/ws/objects/objectives");
    for (at, text) in texts.iter().enumerate() {
        fs.write(format!("/ws/objects/rules/r{at}.yaml"), text.clone());
    }
    Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap()
}

const TENANT: &str = r#"{"name":"t","setup":{"url":"https://hl.example/","source_id":"src-1"}}"#;

/// The writes of the rule `text` for `TENANT`, one line each: the method,
/// the URL and the compact body.
fn compiled(text: &str) -> Result<Vec<String>, CompileError> {
    compiled_for(text, TENANT)
}

/// [`compiled`] for the tenant `tenant` (its JSON table).
fn compiled_for(text: &str, tenant: &str) -> Result<Vec<String>, CompileError> {
    let workspace = workspace(text);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let uuid = text
        .lines()
        .find_map(|line| line.trim().strip_prefix("uuid: "))
        .unwrap();
    let object = index.get("rule", uuid).unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let tenant =
        opentide_compile::config::Tenant::from_json(&serde_json::from_str(tenant).unwrap())
            .unwrap();
    harfanglab::compile(&cx, &rule, &tenant).map(|writes| {
        writes
            .iter()
            .map(|write| format!("{} {} {}", write.method, write.url, write.body.to_compact()))
            .collect()
    })
}

/// A rule with the HarfangLab status `status`, the block `block` (indented
/// under `harfanglab:`) and the top-level text `top`.
fn rule(status: &str, top: &str, block: &str) -> String {
    format!(
        "name: HL Rule\nmetadata:\n  uuid: 00000000-0000-4000-8005-0000000007e1\n  schema: rule::1.0\n  \
         version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n  author: Team\n\
         description: A rule.\n{top}configurations:\n  harfanglab:\n    status: {status}\n{block}"
    )
}

const SIGMA: &str = r"    sigma:
      logsource:
        category: process_creation
        product: windows
      selections:
        - name: s
          field: Image
          value: x.exe
      condition: s
";

const YARA: &str = r#"    yara:
      meta:
        context: [file]
        os: Linux
      strings: '$a = "x"'
      condition: $a
"#;

const HIGH: &str = "response:\n  alert_severity: High\n";

/// The one write of `block` under `top` with `status`, or the refusal's text.
fn one(status: &str, top: &str, block: &str) -> String {
    match compiled(&rule(status, top, block)) {
        Ok(writes) => {
            assert_eq!(writes.len(), 1, "{writes:?}");
            writes[0].clone()
        }
        Err(error) => format!("ERR {error}"),
    }
}

/// Each case: its name, the status, the top-level text and the block.
fn cases() -> Vec<(&'static str, &'static str, String, String)> {
    let references =
        "references:\n  public:\n    1: https://example.org/a\n    2: https://example.org/b\n";
    vec![
        ("sigma_minimal", "STAGING", String::new(), SIGMA.to_owned()),
        (
            "sigma_full",
            "STAGING",
            HIGH.to_owned(),
            r"    maturity: Testing
    confidence: Weak
    action: Alert, Block & Quarantine
    tags: [attack.execution]
    sigma:
      logsource:
        category: process_creation
        product: windows
      selections:
        - name: a
          field: Image
          modifiers: [endswith]
          value: x.exe
        - name: a
          field: Flag
          value: true
        - name: b
          field: Count
          value: 3
        - name: b
          field: Ratio
          value: 1.50
        - name: c
          field: Cmd
          modifiers: [contains, all]
          value: [x, y]
      condition: a and b
      false_positives: [admins]
"
            .to_owned(),
        ),
        ("sigma_disabled", "DISABLED", String::new(), SIGMA.to_owned()),
        ("sigma_removed", "REMOVED", String::new(), SIGMA.to_owned()),
        ("yara_minimal", "STAGING", String::new(), YARA.to_owned()),
        (
            "yara_decomposed",
            "STAGING",
            format!("{HIGH}{references}"),
            r#"    tags: [loader, "x y"]
    yara:
      imports: [pe, math]
      meta:
        context: [file, memory]
        os: Windows
        arch: [x64, x86]
        score: Critical
        classification: Loader "family"
      strings: |
        $a = "loader" ascii
        $b = { 4D 5A }
      condition: |
        $a and $b
"#
            .to_owned(),
        ),
        (
            "yara_unknown_score",
            "STAGING",
            HIGH.to_owned(),
            r#"    yara:
      meta:
        context: [file]
        os: MacOS
        score: Huge
        classification: ''
      strings: '$a = "x"'
      condition: $a
"#
            .to_owned(),
        ),
        (
            "yara_signature",
            "STAGING",
            String::new(),
            "    yara:\n      signature: \"import \\\"pe\\\"\\r\\nrule a {\\r\\n  condition: pe.is_dll()\\r\\n}\"\n"
                .to_owned(),
        ),
    ]
}

/// What each case of [`cases`] writes, as `development` compiled it before the
/// typed read (#1951): its method, URL and body. No body sends `overwrite` (#4192),
/// a YARA file asks for both agent flags (#4195), and an override is sent only for a
/// severity or confidence the rule sets (#4210). The Sigma document carries the rule's
/// dates and public references (#4218). An unknown `meta.os` is refused (#4372), so the
/// unknown score's case names `MacOS`.
const EXPECTED: [(&str, &str); 8] = [
    (
        "sigma_minimal",
        r##"PUT https://hl.example/api/data/threat_intelligence/SigmaRule/00000000-0000-4000-8005-0000000007e1/ {"name":"HL Rule","content":"title: HL Rule\nid: 00000000-0000-4000-8005-0000000007e1\ndescription: A rule.\nauthor: Team\ndate: \"2026-01-01\"\nmodified: \"2026-01-02\"\nstatus: experimental\nlogsource:\n    category: process_creation\n    product: windows\ndetection:\n    s:\n        Image: x.exe\n    condition: s\nlevel: informational\n","source_id":"src-1","enabled":true,"global_state":"alert","hl_status":"experimental","block_on_agent":false,"quarantine_on_agent":false,"rule_confidence_override":null,"rule_level_override":null}"##,
    ),
    (
        "sigma_full",
        r##"PUT https://hl.example/api/data/threat_intelligence/SigmaRule/00000000-0000-4000-8005-0000000007e1/ {"name":"HL Rule","content":"title: HL Rule\nid: 00000000-0000-4000-8005-0000000007e1\ndescription: A rule.\nauthor: Team\ndate: \"2026-01-01\"\nmodified: \"2026-01-02\"\nstatus: testing\ntags:\n    - attack.execution\nlogsource:\n    category: process_creation\n    product: windows\ndetection:\n    a:\n        Image|endswith: x.exe\n        Flag: true\n    b:\n        Count: 3\n        Ratio: 1.5\n    c:\n        Cmd|contains|all:\n            - x\n            - \"y\"\n    condition: a and b\nfalsepositives:\n    - admins\nlevel: high\n","source_id":"src-1","enabled":true,"global_state":"quarantine","hl_status":"testing","block_on_agent":true,"quarantine_on_agent":true,"rule_confidence_override":"weak","rule_level_override":"high"}"##,
    ),
    (
        "sigma_disabled",
        r##"PUT https://hl.example/api/data/threat_intelligence/SigmaRule/00000000-0000-4000-8005-0000000007e1/ {"name":"HL Rule","content":"title: HL Rule\nid: 00000000-0000-4000-8005-0000000007e1\ndescription: A rule.\nauthor: Team\ndate: \"2026-01-01\"\nmodified: \"2026-01-02\"\nstatus: experimental\nlogsource:\n    category: process_creation\n    product: windows\ndetection:\n    s:\n        Image: x.exe\n    condition: s\nlevel: informational\n","source_id":"src-1","enabled":false,"global_state":"disabled","hl_status":"experimental","block_on_agent":false,"quarantine_on_agent":false,"rule_confidence_override":null,"rule_level_override":null}"##,
    ),
    (
        "sigma_removed",
        r##"DELETE https://hl.example/api/data/threat_intelligence/SigmaRule/00000000-0000-4000-8005-0000000007e1/ null"##,
    ),
    (
        "yara_minimal",
        r##"PUT https://hl.example/api/data/threat_intelligence/YaraFile/00000000-0000-4000-8005-0000000007e1/ {"id":"00000000-0000-4000-8005-0000000007e1","name":"HL Rule","content":"rule hl_rule {\n    meta:\n        id = \"00000000-0000-4000-8005-0000000007e1\"\n        title = \"HL Rule\"\n        description = \"A rule.\"\n        author = \"Team\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        context = \"file.elf\"\n        os = \"Linux\"\n        score = 10\n        confidence = \"moderate\"\n    strings:\n        $a = \"x\"\n    condition:\n        $a\n}","source_id":"src-1","global_state":"alert","hl_status":"experimental","block_on_agent":false,"quarantine_on_agent":false,"rule_confidence_override":null,"rule_level_override":null}"##,
    ),
    (
        "yara_decomposed",
        r##"PUT https://hl.example/api/data/threat_intelligence/YaraFile/00000000-0000-4000-8005-0000000007e1/ {"id":"00000000-0000-4000-8005-0000000007e1","name":"HL Rule","content":"import \"pe\"\nimport \"math\"\n\nrule hl_rule {\n    meta:\n        id = \"00000000-0000-4000-8005-0000000007e1\"\n        title = \"HL Rule\"\n        description = \"A rule.\"\n        author = \"Team\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        references = \"https://example.org/a\\nhttps://example.org/b\"\n        tags = \"loader;x y\"\n        context = \"file.pe,memory\"\n        os = \"Windows\"\n        arch = \"x64,x86\"\n        classification = \"Loader \\\"family\\\"\"\n        score = 90\n        confidence = \"moderate\"\n    strings:\n        $a = \"loader\" ascii\n        $b = { 4D 5A }\n    condition:\n        $a and $b\n}","source_id":"src-1","global_state":"alert","hl_status":"experimental","block_on_agent":false,"quarantine_on_agent":false,"rule_confidence_override":null,"rule_level_override":"high"}"##,
    ),
    (
        "yara_unknown_score",
        r##"PUT https://hl.example/api/data/threat_intelligence/YaraFile/00000000-0000-4000-8005-0000000007e1/ {"id":"00000000-0000-4000-8005-0000000007e1","name":"HL Rule","content":"rule hl_rule {\n    meta:\n        id = \"00000000-0000-4000-8005-0000000007e1\"\n        title = \"HL Rule\"\n        description = \"A rule.\"\n        author = \"Team\"\n        date = \"2026-01-01\"\n        modified = \"2026-01-02\"\n        context = \"file.macho\"\n        os = \"MacOS\"\n        score = 70\n        confidence = \"moderate\"\n    strings:\n        $a = \"x\"\n    condition:\n        $a\n}","source_id":"src-1","global_state":"alert","hl_status":"experimental","block_on_agent":false,"quarantine_on_agent":false,"rule_confidence_override":null,"rule_level_override":"high"}"##,
    ),
    (
        "yara_signature",
        r##"PUT https://hl.example/api/data/threat_intelligence/YaraFile/00000000-0000-4000-8005-0000000007e1/ {"id":"00000000-0000-4000-8005-0000000007e1","name":"HL Rule","content":"import \"pe\"\nrule a {\n  condition: pe.is_dll()\n}\n","source_id":"src-1","global_state":"alert","hl_status":"experimental","block_on_agent":false,"quarantine_on_agent":false,"rule_confidence_override":null,"rule_level_override":null}"##,
    ),
];

#[test]
fn every_block_compiles_to_the_body_it_always_has() {
    let all = cases();
    assert_eq!(all.len(), EXPECTED.len());
    for ((name, status, top, block), (expected_name, expected)) in all.iter().zip(EXPECTED) {
        assert_eq!(*name, expected_name);
        assert_eq!(one(status, top, block), expected, "{name}");
    }
}

#[test]
fn a_block_with_neither_kind_writes_nothing() {
    assert_eq!(
        compiled(&rule("STAGING", "", "")).unwrap(),
        Vec::<String>::new()
    );
    assert_eq!(
        compiled(&rule("STAGING", "", "    maturity: Stable\n")).unwrap(),
        Vec::<String>::new()
    );
}

#[test]
fn an_unknown_status_is_refused() {
    let error = compiled(&rule("NOPE", "", SIGMA)).unwrap_err();
    assert_eq!(error.code, CompileCode::Failed);
}

/// #1951: the block is read by `HarfangLabConfig`, the model `validate`
/// checks it with. A block whose shape the model refuses fails with
/// `compile_failed` at the field the rule got wrong, where it used to
/// deploy with the value dropped (an unknown key), defaulted (a selection
/// with no `name` became `selection`) or written as given (a `yara.meta.arch`
/// that is one string, not a list, which only the compile took).
#[test]
fn a_block_the_model_refuses_fails_at_its_field() {
    let nameless = SIGMA.replace("        - name: s\n          field", "        - field");
    let one_arch = YARA.replace(
        "        os: Linux\n",
        "        os: Linux\n        arch: x86\n",
    );
    let no_condition = SIGMA.replace("      condition: s\n", "");
    let bad_value = SIGMA.replace("value: x.exe", "value: [true]");
    for (block, field, reason) in [
        (
            format!("{SIGMA}    surprise: 1\n"),
            "surprise",
            "unknown field",
        ),
        (
            format!("{SIGMA}    tags: attack.execution\n"),
            "tags",
            "expected a list",
        ),
        (
            nameless,
            "sigma.selections.0.name",
            "missing required field",
        ),
        (no_condition, "sigma.condition", "missing required field"),
        (bad_value, "sigma.selections.0.value.0", "expected a string"),
        (one_arch, "yara.meta.arch", "expected a list"),
        (
            YARA.replace("        context: [file]\n", ""),
            "yara.meta.context",
            "missing required field",
        ),
    ] {
        let error = compiled(&rule("STAGING", "", &block)).unwrap_err();
        let at: Vec<&str> = ["configurations", "harfanglab"]
            .into_iter()
            .chain(field.split('.'))
            .collect();
        assert_eq!(error.code, CompileCode::Failed, "{field}: {error}");
        assert_eq!(error.field, at, "{field}: {error}");
        assert!(
            error
                .reason
                .contains(&format!("configurations.harfanglab.{field}: {reason}")),
            "{field}: {error}"
        );
        assert!(
            error
                .hint
                .as_deref()
                .is_some_and(|hint| hint.contains("opentide validate")),
            "{field}: {error}"
        );
    }
}

/// A value only a field's own check refuses still compiles, as before:
/// `validate` reports it.
#[test]
fn a_condition_naming_no_selection_still_compiles() {
    let block = SIGMA.replace("condition: s", "condition: nowhere");
    let write = one("STAGING", "", &block);
    assert!(write.contains("condition: nowhere"), "{write}");
}

/// A block with both kinds sends the Sigma rule, as before.
#[test]
fn a_block_with_both_kinds_sends_the_sigma_rule() {
    let write = one("STAGING", "", &format!("{SIGMA}{YARA}"));
    assert!(write.starts_with("PUT "), "{write}");
}

/// The rule of [`rule`] under `name`, with the uuid ending `last` (two hex digits).
fn named(name: &str, last: &str, status: &str, block: &str) -> String {
    rule(status, "", block)
        .replace("name: HL Rule", &format!("name: {name}"))
        .replace("7e1", &format!("7{last}"))
}

/// The refusals `harfanglab::yara_name_clashes` gives the rules `texts`, as
/// (uuid, reason).
fn clashes(texts: &[String]) -> Vec<(String, String)> {
    let workspace = workspace_of(texts);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let rules: Vec<Rule> = ["7e1", "7e2", "7e3"]
        .iter()
        .filter_map(|tail| index.get("rule", &format!("00000000-0000-4000-8005-000000000{tail}")))
        .map(|object| Rule::new(object.root().unwrap(), None))
        .collect();
    let mut found: Vec<(String, String)> = harfanglab::yara_name_clashes(&cx, &rules)
        .into_iter()
        .map(|(uuid, error)| {
            assert_eq!(error.code, CompileCode::Failed, "{error}");
            assert!(error.hint.is_some(), "{error}");
            (uuid, error.reason)
        })
        .collect();
    found.sort();
    found
}

/// Two YARA rules named `a b` and `a-b` are one YARA rule name: the compile
/// refuses both, each error naming the two rules and the name (#3267).
#[test]
fn two_rules_of_one_yara_name_are_refused_naming_both() {
    let found = clashes(&[
        named("a b", "e1", "STAGING", YARA),
        named("a-b", "e2", "STAGING", YARA),
    ]);
    assert_eq!(found.len(), 2, "{found:?}");
    for (_, reason) in &found {
        for part in [
            "\"a b\" (00000000-0000-4000-8005-0000000007e1)",
            "\"a-b\" (00000000-0000-4000-8005-0000000007e2)",
            "`a_b`",
        ] {
            assert!(reason.contains(part), "{part}: {reason}");
        }
    }
}

/// Only what is deployed under a name clashes: names that differ, a rule with
/// its own signature, a Sigma rule and a deleted rule do not (and a rule
/// listed twice is not its own clash).
#[test]
fn rules_that_do_not_share_a_yara_name_are_left_alone() {
    let signature =
        "    yara:\n      signature: \"rule x {\\r\\n  condition: true\\r\\n}\"\n".to_owned();
    for (label, second) in [
        ("another name", named("a c", "e2", "STAGING", YARA)),
        ("a signature", named("a-b", "e2", "STAGING", &signature)),
        ("a sigma rule", named("a-b", "e2", "STAGING", SIGMA)),
        ("a deletion", named("a-b", "e2", "REMOVED", YARA)),
    ] {
        let found = clashes(&[named("a b", "e1", "STAGING", YARA), second]);
        assert!(found.is_empty(), "{label}: {found:?}");
    }
    let one = named("a b", "e1", "STAGING", YARA);
    assert!(clashes(&[one]).is_empty());
}

/// Three rules of one name each name the other two.
#[test]
fn three_rules_of_one_yara_name_each_name_the_others() {
    let found = clashes(&[
        named("a b", "e1", "STAGING", YARA),
        named("a-b", "e2", "STAGING", YARA),
        named("A.B", "e3", "STAGING", YARA),
    ]);
    assert_eq!(found.len(), 3, "{found:?}");
    for (uuid, reason) in &found {
        let others = ["e1", "e2", "e3"]
            .iter()
            .filter(|tail| !uuid.ends_with(&format!("7{tail}")))
            .count();
        assert_eq!(others, 2, "{uuid}");
        assert_eq!(
            reason.matches("00000000-0000-4000-8005").count(),
            3,
            "{reason}"
        );
    }
}

/// The `source_id` member of the one write of `block` for the tenant whose setup is `setup`:
/// `None` when the body leaves it out (a Sigma body) or sends `null` (a YARA body).
fn source_sent(block: &str, setup: &str) -> Option<String> {
    let tenant = format!(r#"{{"name":"t","setup":{{"url":"https://hl.example/"{setup}}}}}"#);
    let writes = compiled_for(&rule("STAGING", "", block), &tenant).unwrap();
    assert_eq!(writes.len(), 1, "{writes:?}");
    let body = writes[0].splitn(3, ' ').nth(2).unwrap();
    let body: serde_json::Value = serde_json::from_str(body).unwrap();
    body.get("source_id")
        .filter(|id| !id.is_null())
        .map(|id| id.as_str().unwrap().to_owned())
}

/// A tenant with a source of each kind (#4207): the Sigma rule carries the Sigma source's id and
/// the YARA file the YARA source's, whichever the deprecated `source_id` holds.
#[test]
fn each_kind_is_sent_to_the_source_of_its_own_kind() {
    for extra in ["", r#","source_id":"old""#] {
        let setup = format!(r#","sigma_source_id":"sig-1","yara_source_id":"yar-1"{extra}"#);
        assert_eq!(
            source_sent(SIGMA, &setup).as_deref(),
            Some("sig-1"),
            "{extra}"
        );
        assert_eq!(
            source_sent(YARA, &setup).as_deref(),
            Some("yar-1"),
            "{extra}"
        );
    }
}

/// A kind never reads the other's key: a tenant with one source leaves the other kind's body
/// without one, and the deprecated `source_id` still serves a kind with no key of its own.
#[test]
fn a_kind_never_takes_the_other_kinds_source() {
    let only_yara = r#","yara_source_id":"yar-1""#;
    assert_eq!(source_sent(YARA, only_yara).as_deref(), Some("yar-1"));
    let only_sigma = r#","sigma_source_id":"sig-1""#;
    assert_eq!(source_sent(SIGMA, only_sigma).as_deref(), Some("sig-1"));
    // The fallback, and a kind's own key over it.
    let mixed = r#","source_id":"old","yara_source_id":"yar-1""#;
    assert_eq!(source_sent(SIGMA, mixed).as_deref(), Some("old"));
    assert_eq!(source_sent(YARA, mixed).as_deref(), Some("yar-1"));
}

/// The error a rule's kind with no source on the tenant fails with.
fn no_source(block: &str, setup: &str) -> CompileError {
    let tenant = format!(r#"{{"name":"t","setup":{{"url":"https://hl.example/"{setup}}}}}"#);
    compiled_for(&rule("STAGING", "", block), &tenant).unwrap_err()
}

/// A deletion needs no source: it addresses the rule by its id, so a tenant with no source for
/// the kind still deletes it (#4207).
#[test]
fn a_deletion_needs_no_source() {
    for block in [SIGMA, YARA] {
        let tenant = r#"{"name":"t","setup":{"url":"https://hl.example/"}}"#;
        let compiled = compiled_for(&rule("REMOVED", "", block), tenant);
        assert!(compiled.is_ok(), "{compiled:?}");
    }
}

/// A rule of a kind the tenant has no source for (neither the kind's key nor the deprecated
/// `source_id`, the other kind's key never counting) fails to compile, naming the key to set
/// (#4207): HarfangLab files a rule under a source.
#[test]
fn a_kind_with_no_source_on_the_tenant_fails_naming_its_key() {
    for (block, setup, key) in [
        (SIGMA, r#","yara_source_id":"yar-1""#, "sigma_source_id"),
        (SIGMA, "", "sigma_source_id"),
        (YARA, r#","sigma_source_id":"sig-1""#, "yara_source_id"),
        (YARA, r#","source_id":null"#, "yara_source_id"),
        // An empty or blank key is not set.
        (
            SIGMA,
            r#","sigma_source_id":"","source_id":"  ""#,
            "sigma_source_id",
        ),
        (YARA, r#","yara_source_id":" ""#, "yara_source_id"),
    ] {
        let error = no_source(block, setup);
        assert_eq!(error.code, CompileCode::MissingField, "{setup}");
        assert!(
            error.reason.contains(&format!("`{key}`")),
            "{}",
            error.reason
        );
        assert_eq!(
            error.hint.as_deref(),
            Some(format!("set `{key}` in the tenant's setup").as_str())
        );
    }
}

/// The `content` deploy sends for the Sigma selections `selections` (indented as [`SIGMA`]'s).
fn sigma_content(selections: &str) -> Result<String, CompileError> {
    let block = format!(
        "    sigma:\n      logsource:\n        category: process_creation\n        product: windows\n      \
         selections:\n{selections}      condition: s\n"
    );
    let writes = compiled(&rule("STAGING", "", &block))?;
    let body = writes[0]
        .split_once(" {")
        .map(|(_, rest)| format!("{{{rest}"))
        .unwrap();
    let body: serde_json::Value = serde_json::from_str(&body).unwrap();
    Ok(body["content"].as_str().unwrap().to_owned())
}

/// The detection of `content`, from `detection:` to the condition.
fn detection_of(content: &str) -> &str {
    let start = content.find("detection:\n").unwrap();
    let end = content.find("    condition:").unwrap();
    content.get(start..end).unwrap()
}

/// `group` (harfanglab-1.0 1.14, #4204): the entries of one name with a group become a list of
/// maps, one per group in the order each first appears, each with its entries in order; the
/// group names are not written, and a name without groups stays one map.
#[test]
fn grouped_entries_become_a_list_of_maps_in_first_appearance_order() {
    let content = sigma_content(
        "        - name: s\n          group: b\n          field: Image\n          value: a.exe\n\
         \x20       - name: t\n          field: User\n          value: u\n\
         \x20       - name: s\n          group: a\n          field: Image\n          value: b.exe\n\
         \x20       - name: s\n          group: b\n          field: CommandLine\n          \
         modifiers: [contains]\n          value: -x\n\
         \x20       - name: t\n          field: Host\n          value: h\n",
    )
    .unwrap();
    assert_eq!(
        detection_of(&content),
        "detection:\n    s:\n        - Image: a.exe\n          CommandLine|contains: -x\n        \
         - Image: b.exe\n    t:\n        User: u\n        Host: h\n",
        "{content}"
    );
    assert!(!content.contains("group"), "{content}");
}

/// A name whose entries all share one group is still a list, of one map: the shape follows
/// `group`, not how many groups the name ends up with.
#[test]
fn a_name_with_one_group_is_a_list_of_one_map() {
    let content = sigma_content(
        "        - name: s\n          group: a\n          field: Image\n          value: a.exe\n\
         \x20       - name: s\n          group: a\n          field: User\n          value: u\n",
    )
    .unwrap();
    assert_eq!(
        detection_of(&content),
        "detection:\n    s:\n        - Image: a.exe\n          User: u\n",
        "{content}"
    );
}

/// One key twice in one map is refused at the repeat's `field`, naming both entries; the same
/// key in another group, or in another selection, is not a repeat.
#[test]
fn a_key_repeated_in_one_map_is_refused() {
    let entry = |name: &str, group: Option<&str>, field: &str| {
        let group = group.map_or_else(String::new, |g| format!("          group: {g}\n"));
        format!("        - name: {name}\n{group}          field: {field}\n          value: v\n")
    };
    let error = sigma_content(&[entry("s", None, "Image"), entry("s", None, "Image")].concat())
        .unwrap_err();
    assert_eq!(error.code, CompileCode::InvalidValue, "{error}");
    assert_eq!(
        error.field,
        [
            "configurations",
            "harfanglab",
            "sigma",
            "selections",
            "1",
            "field"
        ]
    );
    assert!(
        error
            .reason
            .contains("selections[1] repeats the key `Image` of selections[0]"),
        "{error}"
    );
    let error = sigma_content(
        &[
            entry("s", Some("a"), "Image"),
            entry("s", Some("b"), "Image"),
            entry("s", Some("a"), "Image"),
        ]
        .concat(),
    )
    .unwrap_err();
    assert_eq!(
        error.field,
        [
            "configurations",
            "harfanglab",
            "sigma",
            "selections",
            "2",
            "field"
        ]
    );
    assert!(error.reason.contains("group `a`"), "{error}");
    let content = sigma_content(
        &[
            entry("s", Some("a"), "Image"),
            entry("s", Some("b"), "Image"),
            entry("t", None, "Image"),
        ]
        .concat(),
    )
    .unwrap();
    assert!(
        detection_of(&content).contains("    t:\n        Image: v\n"),
        "{content}"
    );
}

/// What deploy cannot write as the author meant is refused, not sent (#4204 review): a name
/// whose entries disagree on having a `group` (deploy would turn their AND into an OR), an
/// empty `group` (it names no map), and a selection named `condition` (the condition's key would
/// overwrite it). Each at the entry's field.
#[test]
fn a_mixed_or_empty_group_and_a_selection_named_condition_are_refused() {
    for (selections, field, said) in [
        (
            "        - name: s\n          field: Image\n          value: a\n        - name: s\n          \
             group: g\n          field: User\n          value: b\n",
            ["1", "group"],
            "harfanglab_sigma_group_mixed",
        ),
        (
            "        - name: s\n          group: g\n          field: Image\n          value: a\n        \
             - name: s\n          field: User\n          value: b\n",
            ["1", "name"],
            "harfanglab_sigma_group_mixed",
        ),
        (
            "        - name: s\n          group: ''\n          field: Image\n          value: a\n",
            ["0", "group"],
            "harfanglab_sigma_empty",
        ),
        (
            "        - name: s\n          field: Image\n          value: a\n        - name: condition\n          \
             field: User\n          value: b\n",
            ["1", "name"],
            "named `condition`",
        ),
    ] {
        let error = sigma_content(selections).unwrap_err();
        assert_eq!(error.code, CompileCode::InvalidValue, "{error}");
        assert_eq!(
            error.field,
            [
                "configurations",
                "harfanglab",
                "sigma",
                "selections",
                field[0],
                field[1]
            ],
            "{error}"
        );
        assert!(error.reason.contains(said), "{error}");
    }
}

/// A Sigma rule `name` over 100 characters has no body: it fails at `name` with
/// `harfanglab_sigma_name` (harfanglab-1.0 1.42). 100 characters, counted as
/// characters and not bytes, compile; a YARA file's name is not this check's.
#[test]
fn a_sigma_name_the_tenant_refuses_fails_at_name() {
    let named = |name: &str, block: &str| {
        compiled(&rule("STAGING", "", block).replacen(
            "name: HL Rule\n",
            &format!("name: {name}\n"),
            1,
        ))
    };
    let error = named(&"n".repeat(101), SIGMA).unwrap_err();
    assert_eq!(error.code, CompileCode::Failed, "{error}");
    assert_eq!(error.field, ["name"], "{error}");
    assert!(error.reason.contains("harfanglab_sigma_name"), "{error}");
    assert!(error.reason.contains("this one has 101"), "{error}");
    assert_eq!(
        error.hint.as_deref(),
        Some("shorten the rule's `name` to at most 100 characters")
    );
    assert_eq!(named(&"é".repeat(100), SIGMA).unwrap().len(), 1);
    assert_eq!(named(&"n".repeat(101), YARA).unwrap().len(), 1);
}

/// The body a rule's tenant check sends (#4608) is the specification's, whatever the rule's
/// status: a dry run of a disabled rule, under an id of its own.
#[test]
fn a_tenant_check_is_a_disabled_dry_run_under_its_own_id() {
    use opentide_compile::harfanglab::live_check::{SigmaCheck, check_id};
    let text = include_str!("../../../tests/fixtures/harfanglab/harfanglab-sigma-groups.yaml");
    let expected: serde_json::Value = serde_json::from_str(include_str!(
        "../../../tests/fixtures/harfanglab/rule-harfanglab-sigma-groups.check.api.json"
    ))
    .unwrap();
    let tenant = opentide_compile::config::Tenant::from_json(
        &serde_json::from_str(
            r#"{"name":"t","setup":{"url":"https://hl.example/","sigma_source_id":"11111111-2222-4333-8444-555555555555"}}"#,
        )
        .unwrap(),
    )
    .unwrap();
    let of = |text: &str| {
        let workspace = workspace(text);
        let owned = Owned::new(
            &Vocabularies::bundled(),
            &workspace.configuration().resolved,
        )
        .unwrap();
        let index = workspace.index().clone();
        let object = index
            .get("rule", "00000000-0000-4000-8003-000000000431")
            .unwrap();
        let rule = Rule::new(object.root().unwrap(), None);
        SigmaCheck::of_rule(&owned.context(&index), &rule, &tenant)
    };
    for status in ["STAGING", "PRODUCTION", "DISABLED"] {
        let check = of(&text.replace("status: STAGING", &format!("status: {status}"))).unwrap();
        let mut sent: serde_json::Value = serde_json::from_str(&check.body().to_compact()).unwrap();
        let mut expected = expected["body"].clone();
        // The specification does not fix how the document's lists are indented.
        for body in [&mut sent, &mut expected] {
            let content = body["content"].take();
            let document = opentide_schema::node::load(content.as_str().unwrap()).unwrap();
            body["content"] = Json::from_node(document.root_node().unwrap())
                .to_compact()
                .into();
        }
        assert_eq!(sent, expected, "{status}");
        assert_eq!(check.id(), "60997089-1269-5b8f-ace1-9db927e4bfec");
    }
    assert_eq!(check_id("not a uuid"), None);

    // A YARA rule has no such body.
    let yara = rule("STAGING", HIGH, YARA).replace(
        "00000000-0000-4000-8005-0000000007e1",
        "00000000-0000-4000-8003-000000000431",
    );
    let error = of(&yara).unwrap_err();
    assert_eq!(error.code, CompileCode::MissingField, "{error:?}");
}

/// A document of its own is checked under an id that is not its own, and says why it is none.
#[test]
fn a_document_is_checked_under_an_id_of_its_own() {
    use opentide_compile::harfanglab::live_check::{SigmaCheck, check_id};
    let id = "00000000-0000-4000-8003-000000000431";
    let base = "title: T\nlogsource: {product: windows}\ndetection: {a: {B: c}, condition: a}\n";
    let with = SigmaCheck::of_document(&format!("{base}id: {id}\n"), "src").unwrap();
    assert_eq!(Some(with.id().to_owned()), check_id(id));
    let content = with.body().get("content").unwrap().to_text();
    assert!(content.contains(&format!("id: {}", with.id())), "{content}");
    assert!(!content.contains(id), "{content}");
    let sent: serde_json::Value = serde_json::from_str(&with.body().to_compact()).unwrap();
    assert_eq!(sent["dry_run"], true);
    assert_eq!(sent["enabled"], false);
    assert_eq!(sent["global_state"], "disabled");
    assert_eq!(sent["source_id"], "src");

    let without = SigmaCheck::of_document(base, "src").unwrap();
    assert_ne!(without.id(), with.id());
    for (text, why) in [
        ("title: T\n", "it has no `logsource`"),
        ("- a\n", "it is not a YAML mapping"),
        ("", "it is not a YAML mapping"),
    ] {
        assert_eq!(SigmaCheck::of_document(text, "src").unwrap_err(), why);
    }
}

/// The document a tenant is sent, and the one its check is sent, have the
/// exclusions that apply there; a YARA file has none.
#[test]
fn a_tenant_s_document_has_its_exclusions() {
    use opentide_compile::harfanglab::live_check::SigmaCheck;
    let entries = "    exclusions:\n      - {name: lab, reason: r, owner: o, tenants: [t], \
                   expires: 2999-01-01, match: [{field: User, starts_with: 'svc_'}]}\n      \
                   - {name: gone, reason: r, owner: o, expires: 2020-01-01, \
                   match: [{field: User, is: x}]}\n";
    let text = rule("STAGING", "", &format!("{SIGMA}{entries}"));
    let added = "    opentide_exclusion_lab:\n        User|startswith: svc_\n    \
                 condition: (s) and not 1 of opentide_exclusion_*\n";
    let content = |line: &str| {
        let body: serde_json::Value = serde_json::from_str(line).unwrap();
        body["content"].as_str().unwrap().to_owned()
    };
    let sent = |tenant: &str| {
        let line = compiled_for(&text, tenant).unwrap().remove(0);
        content(
            line.split_once(" {")
                .map(|(_, body)| format!("{{{body}"))
                .unwrap()
                .as_str(),
        )
    };
    let mine = sent(TENANT);
    assert!(mine.contains(added), "{mine}");
    assert!(!mine.contains("gone"), "{mine}");
    let other = sent(&TENANT.replace("\"t\"", "\"other\""));
    assert!(other.contains("    condition: s\n"), "{other}");
    assert!(!other.contains("opentide_exclusion"), "{other}");

    let workspace = workspace(&text);
    let resolved = &workspace.configuration().resolved;
    let owned = Owned::new(&Vocabularies::bundled(), resolved).unwrap();
    let index = workspace.index().clone();
    let object = index.get("rule", "00000000-0000-4000-8005-0000000007e1");
    let rule_ = Rule::new(object.unwrap().root().unwrap(), None);
    let tenant =
        opentide_compile::config::Tenant::from_json(&serde_json::from_str(TENANT).unwrap())
            .unwrap();
    let check = SigmaCheck::of_rule(&owned.context(&index), &rule_, &tenant).unwrap();
    let asked = content(&check.body().to_compact());
    assert!(asked.contains(added), "{asked}");
    assert!(asked.contains(&format!("id: {}\n", check.id())), "{asked}");

    // What the platform cannot write fails the rule at its entry.
    let error = compiled(&text.replace("starts_with: 'svc_'", "is: [true, a]")).unwrap_err();
    assert_eq!(
        error.field,
        ["configurations", "harfanglab", "exclusions", "0"],
        "{error}"
    );
}
