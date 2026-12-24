//! Public Falco rules converted into opentide rules (`configurations.sysdig`,
//! sysdig-1.0), in `crates/testdata/workspaces/falco/`: the injected condition,
//! macro conditions, and output are checked as Falco, with the block's own
//! macros and lists and its event source; hover and completion work inside
//! them; a fault in any of them is reported on the source text that holds it.
//!
//! Each file names the public rule it is converted from. The Tide checks of
//! the object itself come from opentide's field catalog, which knows
//! `configurations.sysdig`: every converted rule is clean end to end.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_analysis::{
    AnalyzeRequest, LanguageId, MemoryWorkspace, Position, analyze, analyze_blocks,
    analyze_queries, codes, completions, hover,
};
use std::fs;
use std::path::PathBuf;

fn rules() -> Vec<(String, String)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/workspaces/falco/objects/rules");
    let mut out: Vec<(String, String)> = fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "yaml"))
        .map(|p| {
            (
                format!("objects/rules/{}", p.file_name().unwrap().to_string_lossy()),
                fs::read_to_string(&p).unwrap(),
            )
        })
        .collect();
    out.sort();
    out
}

fn rule(name: &str) -> String {
    rules()
        .into_iter()
        .find(|(path, _)| path.ends_with(name))
        .unwrap_or_else(|| panic!("no fixture {name}"))
        .1
}

/// Every `falco_*` finding of the object: its condition's, and the Sysdig
/// block's own ([`analyze_blocks`], which `lint` reports and the editor
/// leaves to it: UC-2.6, #821).
fn falco_codes(path: &str, text: &str) -> Vec<(String, String)> {
    let host = MemoryWorkspace {
        files: vec![(path.into(), text.into())],
    };
    analyze(
        &host,
        AnalyzeRequest {
            uri: path.into(),
            language: LanguageId::TideYaml,
            text: text.into(),
        },
    )
    .diagnostics
    .into_iter()
    .chain(analyze_blocks(&host, text))
    .filter(|d| d.code.starts_with("falco_"))
    .map(|d| {
        let line = text.lines().nth(d.range.start.line as usize).unwrap_or("");
        let at: String = line
            .chars()
            .skip(d.range.start.character as usize)
            .take((d.range.end.character - d.range.start.character) as usize)
            .collect();
        (d.code, at)
    })
    .collect()
}

#[test]
fn the_converted_rules_have_no_finding_of_any_kind() {
    for (path, text) in rules() {
        let host = MemoryWorkspace {
            files: vec![(path.clone(), text.clone())],
        };
        let found: Vec<String> = analyze(
            &host,
            AnalyzeRequest {
                uri: path.clone(),
                language: LanguageId::TideYaml,
                text,
            },
        )
        .diagnostics
        .into_iter()
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect();
        assert!(found.is_empty(), "{path}: {found:?}");
    }
}

fn position_of(text: &str, needle: &str) -> (usize, Position) {
    let offset = text.find(needle).unwrap_or_else(|| panic!("{needle}")) + 1;
    (offset, opentide_core::offset_to_position(text, offset))
}

#[test]
fn the_converted_rules_cover_the_sources_and_a_tuning() {
    let all = rules();
    assert!(all.len() >= 9, "{}", all.len());
    for needle in [
        "source: k8s_audit",
        "source: awscloudtrail",
        "append_to_rule:",
        "macros:",
        "lists:",
        "exceptions:",
    ] {
        assert!(
            all.iter().any(|(_, text)| text.contains(needle)),
            "no fixture with {needle}"
        );
    }
}

#[test]
fn every_converted_rule_is_clean() {
    let host = MemoryWorkspace::default();
    for (path, text) in rules() {
        let queries = analyze_queries(&host, &text);
        let falco: Vec<_> = queries
            .iter()
            .filter(|q| q.language == LanguageId::Falco)
            .collect();
        assert!(
            falco
                .iter()
                .any(|q| q.field_path == ["configurations", "sysdig", "condition"]),
            "{path}: the condition is not checked"
        );
        for q in &falco {
            assert_eq!(q.platform.as_str(), "sysdig");
            assert!(
                q.diagnostics.is_empty(),
                "{path} {}: {:?}",
                q.field_path.join("."),
                q.diagnostics
                    .iter()
                    .map(|d| (&d.code, &d.message))
                    .collect::<Vec<_>>()
            );
        }
        assert_eq!(falco_codes(&path, &text), vec![], "{path}");
    }
}

/// UC-2.6 (#821): an exception value the field's type cannot hold is a
/// fault of the condition Falco appends it to, so the condition's analysis
/// carries it: `opentide validate`'s queries check ([`analyze_queries`], as
/// an error) and the editor ([`analyze`]) report it, once each, and the
/// block's own findings ([`analyze_blocks`], `lint`'s) do not repeat it.
#[test]
fn an_exception_value_the_field_cannot_hold_is_the_conditions_fault() {
    let text = rule("terminal-shell-in-container.yaml").replacen(
        "fields: [proc.pname, container.image.repository]",
        "fields: [proc.pid, container.image.repository]",
        1,
    );
    let host = MemoryWorkspace::default();
    let condition = analyze_queries(&host, &text)
        .into_iter()
        .find(|q| q.field_path == ["configurations", "sysdig", "condition"])
        .unwrap_or_else(|| panic!("no condition query"));
    let errors: Vec<&str> = condition
        .diagnostics
        .iter()
        .filter(|d| d.severity == opentide_analysis::Severity::Error)
        .map(|d| d.code.as_str())
        .collect();
    assert_eq!(
        errors,
        [codes::FALCO_EXCEPTION],
        "{:?}",
        condition.diagnostics
    );
    let editor = analyze(
        &host,
        AnalyzeRequest {
            uri: "objects/rules/terminal-shell-in-container.yaml".into(),
            language: LanguageId::TideYaml,
            text: text.clone(),
        },
    )
    .diagnostics;
    let exceptions = |found: &[opentide_analysis::Diagnostic]| {
        found
            .iter()
            .filter(|d| d.code == codes::FALCO_EXCEPTION)
            .count()
    };
    assert_eq!(exceptions(&editor), 1, "{editor:?}");
    assert_eq!(exceptions(&analyze_blocks(&host, &text)), 0);
}

/// An exception whose shape the model refuses is `validate`'s
/// `sysdig_exception_shape` alone: the condition's analysis does not report
/// Falco's finding on it too (UC-2.6, #821). The fault corpus's two
/// exception kinds, the misaligned comps and a block list in a value.
#[test]
fn an_exception_the_model_refuses_is_not_reported_twice() {
    let rule = |block: &str| {
        format!(
            "name: Shape\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000085\n  \
             schema: rule::1.0\nconfigurations:\n  sysdig:\n    status: STAGING\n{block}"
        )
    };
    let errors = |text: &str| -> Vec<String> {
        analyze_queries(&MemoryWorkspace::default(), text)
            .into_iter()
            .flat_map(|q| q.diagnostics)
            .filter(|d| d.severity == opentide_analysis::Severity::Error)
            .map(|d| d.code)
            .collect()
    };
    let misaligned = rule(
        "    condition: spawned_process and proc.name = bash\n    exceptions:\n    \
         - name: e\n      fields: [proc.pname, proc.name]\n      comps: ['=']\n      \
         values: [[a, b]]\n",
    );
    assert_eq!(errors(&misaligned), Vec::<String>::new());
    let list_in_value = rule(
        "    condition: spawned_process and proc.pname in (corpus_parents)\n    lists:\n    \
         - name: corpus_parents\n      items: [sshd]\n    exceptions:\n    - name: e\n      \
         fields: [proc.name]\n      comps: ['=']\n      values: [[x corpus_parents]]\n",
    );
    assert_eq!(errors(&list_in_value), Vec::<String>::new());
    // An exception the model accepts keeps Falco's checks.
    let value_type = rule(
        "    condition: spawned_process and proc.name = bash\n    exceptions:\n    \
         - name: e\n      fields: [proc.pid]\n      comps: ['=']\n      values: [[abc]]\n",
    );
    assert_eq!(errors(&value_type), [codes::FALCO_EXCEPTION]);
}

/// A tuning that appends exceptions alone has no condition to carry them:
/// the block's own findings report them, and the editor does not.
#[test]
fn exceptions_without_a_condition_are_the_blocks() {
    let text = "name: Tuning\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000083\n  \
                schema: rule::1.0\nconfigurations:\n  sysdig:\n    status: STAGING\n    \
                append_to_rule: Terminal shell in container\n    exceptions:\n    - name: e\n      \
                fields: [proc.pname]\n      values: [[x]]\n    - name: e\n      \
                fields: [proc.pname]\n      values: [[y]]\n";
    let host = MemoryWorkspace::default();
    let codes_of = |found: Vec<opentide_analysis::Diagnostic>| -> Vec<String> {
        found.into_iter().map(|d| d.code).collect()
    };
    let blocks = codes_of(analyze_blocks(&host, text));
    assert!(
        blocks.iter().any(|c| c == codes::FALCO_EXCEPTION),
        "{blocks:?}"
    );
    let editor = codes_of(
        analyze(
            &host,
            AnalyzeRequest {
                uri: "objects/rules/tuning.yaml".into(),
                language: LanguageId::TideYaml,
                text: text.into(),
            },
        )
        .diagnostics,
    );
    assert!(
        !editor.iter().any(|c| c == codes::FALCO_EXCEPTION),
        "{editor:?}"
    );
}

#[test]
fn macro_conditions_and_outputs_are_checked_too() {
    let text = rule("read-sensitive-file-untrusted.yaml");
    let paths: Vec<String> = analyze_queries(&MemoryWorkspace::default(), &text)
        .into_iter()
        .filter(|q| q.language == LanguageId::Falco)
        .map(|q| q.field_path.join("."))
        .collect();
    assert_eq!(
        paths,
        vec![
            "configurations.sysdig.condition",
            "configurations.sysdig.output",
            "configurations.sysdig.macros.0.condition",
        ]
    );
}

#[test]
fn faults_are_reported_where_they_are_written() {
    let cases = [
        // A misspelt field in a folded condition.
        (
            "terminal-shell-in-container.yaml",
            "proc.tty != 0",
            "proc.ttty != 0",
            codes::FALCO_UNKNOWN_FIELD,
            "proc.ttty",
        ),
        // A syscall field in a k8s_audit rule.
        (
            "create-privileged-pod.yaml",
            "kevt and pod",
            "kevt and proc.name = x and pod",
            codes::FALCO_UNKNOWN_FIELD,
            "proc.name",
        ),
        // An output field that does not exist.
        (
            "console-login-without-mfa.yaml",
            "%ct.srcip",
            "%ct.sourceip",
            codes::FALCO_UNKNOWN_FIELD,
            "ct.sourceip",
        ),
        // The block's own macro, broken.
        (
            "read-sensitive-file-untrusted.yaml",
            "fd.name startswith /etc/vault",
            "fd.name startswith",
            codes::FALCO_PARSE_ERROR,
            "",
        ),
        // A misspelt macro of the default rules, in a literal block.
        (
            "netcat-remote-code-execution-in-container.yaml",
            "spawned_process and container and",
            "spawned_proces and container and",
            codes::FALCO_UNKNOWN_MACRO,
            "spawned_proces",
        ),
        // The block's list used as a macro.
        (
            "drop-and-execute-new-binary-in-container.yaml",
            "and not known_drop_and_execute_activities",
            "and not known_drop_and_execute_containers",
            codes::FALCO_MISPLACED_LIST,
            "known_drop_and_execute_containers",
        ),
        // A tuning that does not append.
        (
            "terminal-shell-in-container-ci-runners-excluded.yaml",
            "condition: and not proc.pname",
            "condition: not proc.pname",
            codes::FALCO_APPEND_CONDITION,
            "not proc.pname in (ci_runners)",
        ),
        // An unknown event type.
        (
            "contact-k8s-api-server-from-container.yaml",
            "evt.type=connect",
            "evt.type=conect",
            codes::FALCO_UNKNOWN_EVENT,
            "conect",
        ),
        // Two exceptions with one name (Falco's LOAD_EXCEPTION_NAME_NOT_UNIQUE).
        // A misaligned exception is the model's `sysdig_exception_shape`, not
        // Falco's here: `an_exception_the_model_refuses_is_not_reported_twice`.
        (
            "terminal-shell-in-container.yaml",
            "      - [kubectl, registry.example.com/ops/]\n",
            "      - [kubectl, registry.example.com/ops/]\n    - name: known_shell_parents\n      \
             fields: [proc.pname]\n      values: [[sudo]]\n",
            codes::FALCO_EXCEPTION,
            "name",
        ),
        // An exception value the field's type cannot hold, compiled as Falco
        // writes it into the condition.
        (
            "terminal-shell-in-container.yaml",
            "fields: [proc.pname, container.image.repository]",
            "fields: [proc.pid, container.image.repository]",
            codes::FALCO_EXCEPTION,
            "values",
        ),
        // A value the field's type cannot hold, in the condition.
        (
            "contact-k8s-api-server-from-container.yaml",
            "evt.type=connect",
            "evt.type=connect and proc.pid = abc",
            codes::FALCO_VALUE_TYPE,
            "abc",
        ),
        // Another Sysdig source: its catalogue does not hold the `ka.*` fields
        // the rule was written for (#3454).
        (
            "attach-or-exec-into-a-pod.yaml",
            "source: k8s_audit",
            "source: guardduty",
            codes::FALCO_UNKNOWN_FIELD,
            "",
        ),
    ];
    for (file, from, to, code, at) in cases {
        let text = rule(file).replacen(from, to, 1);
        let found = falco_codes(&format!("objects/rules/{file}"), &text);
        assert!(
            found
                .iter()
                .any(|(c, a)| c == code && (at.is_empty() || a == at)),
            "{file}: expected {code} on `{at}`, got {found:?}"
        );
    }
}

/// #3494: in a Sysdig `k8s_audit` rule, a list operator with a bare right
/// side is the error Sysdig's validator would give at deploy, on the word.
#[test]
fn a_bare_list_operand_in_a_k8s_audit_rule_is_an_error() {
    let file = "attach-or-exec-into-a-pod.yaml";
    let text = rule(file).replacen(
        "ka.target.subresource in (exec,attach)",
        "ka.target.subresource in exec",
        1,
    );
    let found = falco_codes(&format!("objects/rules/{file}"), &text);
    assert_eq!(
        found,
        [(codes::FALCO_BARE_LIST_OPERAND.to_owned(), "exec".to_owned())]
    );
    // In parentheses, as the fixture writes it, the rule is clean.
    assert!(falco_codes(&format!("objects/rules/{file}"), &rule(file)).is_empty());
}

/// #3494: the block's own macro is expanded into the condition Sysdig
/// validates, so a bare list operand in `macros[].condition` of a
/// `k8s_audit` block is the same error, on the macro's word.
#[test]
fn a_bare_list_operand_in_a_k8s_audit_macro_is_an_error() {
    let file = "attach-or-exec-into-a-pod.yaml";
    let text = rule(file).replacen(
        "    source: k8s_audit\n",
        "    source: k8s_audit\n    macros:\n    - name: exec_verbs\n      \
         condition: ka.verb in create\n",
        1,
    );
    let found = falco_codes(&format!("objects/rules/{file}"), &text);
    assert_eq!(
        found,
        [(
            codes::FALCO_BARE_LIST_OPERAND.to_owned(),
            "create".to_owned()
        )]
    );
}

/// #3494: a tuning is judged on the tuned rule's condition with it appended;
/// the finding still lands on the tuning's own word.
#[test]
fn a_bare_list_operand_in_a_k8s_audit_tuning_is_reported_on_the_tuning() {
    let file = "attach-or-exec-into-a-pod.yaml";
    let text = rule(file)
        .replacen(
            "    name: Attach/Exec Pod\n",
            "    append_to_rule: Attach/Exec Pod\n",
            1,
        )
        .replacen(
            "    condition: >\n      kevt_started and pod_subresource and (kcreate or kget)\n      \
             and ka.target.subresource in (exec,attach) and not user_known_exec_pod_activities\n",
            "    condition: and ka.verb in create\n",
            1,
        );
    assert!(text.contains("condition: and ka.verb in create"), "{text}");
    let found = falco_codes(&format!("objects/rules/{file}"), &text);
    assert!(
        found.contains(&(
            codes::FALCO_BARE_LIST_OPERAND.to_owned(),
            "create".to_owned()
        )),
        "{found:?}"
    );
    assert_eq!(
        found
            .iter()
            .filter(|(c, _)| c == codes::FALCO_BARE_LIST_OPERAND)
            .count(),
        1,
        "{found:?}"
    );
}

/// #3446: an `awscloudtrail` rule's fields are the ones Sysdig serves for
/// it, so a typo is reported where it is written.
#[test]
fn an_awscloudtrail_field_typo_is_reported() {
    let file = "console-login-without-mfa.yaml";
    let text = rule(file).replacen("ct.user.identitytype", "ct.user.identitytyp", 1);
    let found = falco_codes(&format!("objects/rules/{file}"), &text);
    assert!(
        found
            .iter()
            .any(|(c, a)| c == codes::FALCO_UNKNOWN_FIELD && a == "ct.user.identitytyp"),
        "{found:?}"
    );
    assert!(
        falco_codes(&format!("objects/rules/{file}"), &rule(file)).is_empty(),
        "the rule as written is clean"
    );
}

/// #3446 review: each field only Sysdig has for `awscloudtrail` is known in a
/// condition (where libsinsp's class order would let the plugin's shorter
/// `ct.request` swallow `ct.request.rolename`), in an exception's `fields`
/// and in `output`; the plugin's `ct.time`, which Sysdig does not serve, is
/// refused with Sysdig's name for the source.
#[test]
fn the_sysdig_only_awscloudtrail_fields_are_known_everywhere() {
    let file = "console-login-without-mfa.yaml";
    let base = rule(file);
    for field in ["ct.request.rolename", "ct.targetaccountid", "ct.db"] {
        let text = base
            .replacen(
                "ct.name=\"ConsoleLogin\"",
                &format!("ct.name=\"ConsoleLogin\" and {field} startswith adm"),
                1,
            )
            .replacen(
                "AWS region=%ct.region)",
                &format!("AWS region=%ct.region, x=%{field})\n    exceptions:\n    - name: e\n      fields: [{field}]\n      comps: [=]\n      values: [[adm]]"),
                1,
            );
        assert!(text.contains(&format!("fields: [{field}]")), "{text}");
        let found = falco_codes(&format!("objects/rules/{file}"), &text);
        assert!(found.is_empty(), "{field}: {found:?}");
    }
    let text = base.replacen("ct.name=", "ct.time exists and ct.name=", 1);
    let found = falco_codes(&format!("objects/rules/{file}"), &text);
    assert!(
        found
            .iter()
            .any(|(c, a)| c == codes::FALCO_UNKNOWN_FIELD && a == "ct.time"),
        "{found:?}"
    );
}

/// A Sysdig block's condition is judged as Sysdig's (`Context::sysdig`): a
/// field of the CloudTrail events in a `syscall` rule names the source as a
/// Sysdig rule writes it, `awscloudtrail`, not the plugin's `aws_cloudtrail`.
#[test]
fn a_sysdig_block_names_sources_as_sysdig_does() {
    let file = "contact-k8s-api-server-from-container.yaml";
    let path = format!("objects/rules/{file}");
    let text = rule(file).replacen(
        "evt.type=connect and",
        "evt.type=connect and ct.name = x and",
        1,
    );
    let host = MemoryWorkspace {
        files: vec![(path.clone(), text.clone())],
    };
    let messages: Vec<String> = analyze(
        &host,
        AnalyzeRequest {
            uri: path,
            language: LanguageId::TideYaml,
            text,
        },
    )
    .diagnostics
    .into_iter()
    .filter(|d| d.code == codes::FALCO_UNKNOWN_FIELD)
    .map(|d| d.message)
    .collect();
    assert!(
        messages
            .iter()
            .any(|m| m.contains("is a field of the `awscloudtrail` source")),
        "{messages:?}"
    );
}

/// Every source Sysdig runs has a field catalogue (#3454), so a Sysdig block
/// never gets `falco_unknown_source`, which is reserved: not for a custom
/// source, not for one only Sysdig-managed policies hold (the model's
/// `sysdig_source_managed_only`), and not for one Sysdig does not run (the
/// model's `sysdig_source_unknown`).
#[test]
fn no_sysdig_source_gets_falco_unknown_source() {
    let file = "attach-or-exec-into-a-pod.yaml";
    let unknown = |to: &str| {
        let text = rule(file).replacen("source: k8s_audit", to, 1);
        falco_codes(&format!("objects/rules/{file}"), &text)
            .iter()
            .any(|(c, _)| c == codes::FALCO_UNKNOWN_SOURCE)
    };
    assert!(!unknown("source: observation"));
    assert!(!unknown("source: my_plugin"));
    for source in &opentide_core::sysdig::SOURCES {
        assert!(
            !unknown(&format!("source: {}", source.name)),
            "{}",
            source.name
        );
    }
}

#[test]
fn hover_and_completion_inside_the_injected_condition() {
    let host = MemoryWorkspace::default();
    let text = rule("read-sensitive-file-untrusted.yaml");
    let (at, _) = position_of(&text, "proc_name_exists");
    let h = hover(&host, LanguageId::TideYaml, &text, at).unwrap();
    assert!(h.contains("Falco default rules"), "{h}");
    let (at, _) = position_of(&text, "and not user_known_read_sensitive_files_activities");
    let h = hover(&host, LanguageId::TideYaml, &text, at + 9).unwrap();
    assert!(h.contains("this block"), "{h}");
    assert!(h.contains("vault"), "{h}");
    let (at, _) = position_of(&text, "fd.name startswith /etc/vault");
    let h = hover(&host, LanguageId::TideYaml, &text, at).unwrap();
    assert!(h.contains("CHARBUF") || h.contains("FSPATH"), "{h}");

    let k8s = rule("create-privileged-pod.yaml");
    let offset = k8s.find("kevt and pod").unwrap();
    let labels: Vec<String> = completions(&host, LanguageId::TideYaml, &k8s, offset)
        .into_iter()
        .map(|i| i.label)
        .collect();
    assert!(labels.iter().any(|l| l == "ka.verb"), "k8s_audit fields");
    assert!(
        !labels.iter().any(|l| l == "proc.name"),
        "no syscall fields"
    );
}

#[test]
fn the_condition_is_highlighted_in_the_object() {
    let (path, text) = (
        "objects/rules/terminal-shell-in-container.yaml",
        rule("terminal-shell-in-container.yaml"),
    );
    let host = MemoryWorkspace::default();
    let tokens = analyze(
        &host,
        AnalyzeRequest {
            uri: path.into(),
            language: LanguageId::TideYaml,
            text: text.clone(),
        },
    )
    .tokens;
    let start = text.find("spawned_process").unwrap();
    let macro_token = tokens
        .iter()
        .find(|t| t.span.start == start)
        .expect("token on the macro");
    assert_eq!(macro_token.capture, "macro");
    let list = text.find("allowed_debug_images)").unwrap();
    let list_token = tokens.iter().find(|t| t.span.start == list).expect("list");
    assert_eq!(list_token.capture, "variable");
}

/// A host with the files of [`MemoryWorkspace`] and snapshotted Sysdig
/// tenants (#3493).
struct Snapshotted {
    files: MemoryWorkspace,
    tenants: std::sync::Arc<opentide_core::sysdig::Tenants>,
}

impl opentide_analysis::WorkspaceHost for Snapshotted {
    fn document(&self, uri: &str) -> Option<String> {
        opentide_analysis::WorkspaceHost::document(&self.files, uri)
    }
    fn documents(&self) -> Vec<(String, String)> {
        opentide_analysis::WorkspaceHost::documents(&self.files)
    }
    fn sysdig_tenants(&self) -> Option<std::sync::Arc<opentide_core::sysdig::Tenants>> {
        Some(std::sync::Arc::clone(&self.tenants))
    }
}

/// The `falco_*` findings with a level, through `analyze` and
/// `analyze_blocks`, of `text` on a host with `tenants`.
fn snapshotted_codes(
    text: &str,
    tenants: &[(&str, opentide_core::sysdig::TenantNames)],
) -> Vec<(String, opentide_analysis::Severity, String)> {
    let path = "objects/rules/r.yaml";
    let host = Snapshotted {
        files: MemoryWorkspace {
            files: vec![(path.into(), text.into())],
        },
        tenants: std::sync::Arc::new(
            tenants
                .iter()
                .map(|(t, n)| ((*t).to_owned(), std::sync::Arc::new(n.clone())))
                .collect(),
        ),
    };
    analyze(
        &host,
        AnalyzeRequest {
            uri: path.into(),
            language: LanguageId::TideYaml,
            text: text.into(),
        },
    )
    .diagnostics
    .into_iter()
    .chain(analyze_blocks(&host, text))
    .filter(|d| d.code.starts_with("falco_"))
    .map(|d| (d.code, d.severity, d.message))
    .collect()
}

/// #3493 (c), sysdig-1.1 1.7: with a committed snapshot, a Sysdig block's
/// names resolve against the snapshots of the tenants it deploys to (its
/// `tenants`, else every snapshotted one), never the bundled defaults.
#[test]
fn a_snapshot_resolves_a_blocks_names_against_its_tenants() {
    let names = |macros: &[&str], rules: &[&str]| opentide_core::sysdig::TenantNames {
        macros: macros
            .iter()
            .map(|m| ((*m).to_owned(), "evt.type = execve".to_owned()))
            .collect(),
        rules: rules.iter().map(|r| (*r).to_owned()).collect(),
        ..Default::default()
    };
    let file = "terminal-shell-in-container.yaml";
    let text = rule(file);
    // The converted rule names Falco default macros: on a tenant whose
    // snapshot has them it is clean, on one that lacks one it is an error.
    let all_macros: Vec<&str> = opentide_falco::Catalog::cached()
        .macros
        .keys()
        .map(String::as_str)
        .collect();
    assert!(snapshotted_codes(&text, &[("eu3", names(&all_macros, &[]))]).is_empty());
    let found = snapshotted_codes(&text, &[("eu3", names(&[], &[]))]);
    assert!(!found.is_empty());
    assert!(
        found.iter().all(
            |(code, severity, message)| code == codes::FALCO_UNKNOWN_MACRO
                && *severity == opentide_analysis::Severity::Error
                && message.contains("tenant `eu3`")
        ),
        "{found:?}"
    );
    // The block's `tenants` picks the snapshots: a tenant it does not
    // deploy to is not asked.
    let pinned = text.replacen("  sysdig:\n", "  sysdig:\n    tenants: [eu3]\n", 1);
    assert_ne!(pinned, text, "the fixture has a sysdig block");
    assert!(
        snapshotted_codes(
            &pinned,
            &[("eu3", names(&all_macros, &[])), ("us2", names(&[], &[]))]
        )
        .is_empty()
    );
    // A tuning's `append_to_rule` must be a rule of the snapshot.
    let tuning = rule("terminal-shell-in-container-ci-runners-excluded.yaml");
    let on = |rules: &[&str]| {
        snapshotted_codes(&tuning, &[("eu3", names(&all_macros, rules))])
            .into_iter()
            .filter(|(code, ..)| code == codes::FALCO_UNKNOWN_RULE)
            .collect::<Vec<_>>()
    };
    assert!(on(&["Terminal shell in container"]).is_empty());
    let missing = on(&["Terminal shell in containers"]);
    assert_eq!(missing.len(), 1, "{missing:?}");
    assert_eq!(missing[0].1, opentide_analysis::Severity::Error);
    assert!(missing[0].2.contains("tenant `eu3`"), "{}", missing[0].2);
    // Without a snapshot: unchanged.
    assert!(snapshotted_codes(&text, &[]).is_empty());
}

/// #3493 (c): hover and completion in a Sysdig block's condition read the
/// host's snapshots: a tenant macro shows its condition, and completion
/// offers the tenant's macros instead of the bundled defaults.
#[test]
fn hover_and_completion_read_the_hosts_snapshots() {
    let text = "name: R\nconfigurations:\n  sysdig:\n    source: syscall\n    condition: tenant_spawn and proc.name = bash\n";
    let mut names = opentide_core::sysdig::TenantNames::default();
    names
        .macros
        .insert("tenant_spawn".to_owned(), "evt.type = execve".to_owned());
    let host = Snapshotted {
        files: MemoryWorkspace { files: Vec::new() },
        tenants: std::sync::Arc::new(
            [("eu3".to_owned(), std::sync::Arc::new(names))]
                .into_iter()
                .collect(),
        ),
    };
    let none = MemoryWorkspace { files: Vec::new() };
    let at = text.find("tenant_spawn").unwrap() + 1;
    assert_eq!(
        opentide_analysis::hover(&host, LanguageId::TideYaml, text, at).as_deref(),
        Some(
            "**`tenant_spawn`** (macro, snapshot of tenant `eu3`)\n\n```falco\nevt.type = execve\n```"
        )
    );
    assert_eq!(
        opentide_analysis::hover(&none, LanguageId::TideYaml, text, at),
        None
    );
    // Completing a macro after `and `: the tenant's, not the defaults'.
    let typed = text.replacen(" and proc.name = bash", " and ", 1);
    let end = typed.trim_end_matches('\n').len();
    let macros = |host: &dyn opentide_analysis::WorkspaceHost| -> Vec<String> {
        opentide_analysis::completions(host, LanguageId::TideYaml, &typed, end)
            .into_iter()
            .filter(|item| item.kind == opentide_core::CompletionKind::Macro)
            .map(|item| item.label)
            .collect()
    };
    assert_eq!(macros(&host), ["tenant_spawn"]);
    let defaults = macros(&none);
    assert!(
        defaults.iter().any(|m| m == "spawned_process"),
        "{defaults:?}"
    );
    assert!(
        !defaults.iter().any(|m| m == "tenant_spawn"),
        "{defaults:?}"
    );
}

/// A host with workspace entries of `sysdig.toml` (#3493, #3560).
struct Defined(std::sync::Arc<opentide_core::sysdig::FalcoWorkspace>);

impl opentide_analysis::WorkspaceHost for Defined {
    fn document(&self, _uri: &str) -> Option<String> {
        None
    }
    fn documents(&self) -> Vec<(String, String)> {
        Vec::new()
    }
    fn falco_definitions(&self) -> Option<std::sync::Arc<opentide_core::sysdig::FalcoWorkspace>> {
        Some(std::sync::Arc::clone(&self.0))
    }
}

/// #3493, sysdig-1.1 1.13: hover and completion in a Sysdig condition read the
/// host's workspace definitions.
#[test]
fn hover_and_completion_read_the_hosts_definitions() {
    let text = "name: R\nconfigurations:\n  sysdig:\n    source: syscall\n    condition: ws_macro and proc.name = bash\n";
    let host = Defined(std::sync::Arc::new(opentide_core::sysdig::FalcoWorkspace {
        tenants: vec!["eu3".to_owned()],
        definitions: std::sync::Arc::from(vec![opentide_core::sysdig::Definition {
            kind: opentide_core::sysdig::DefinitionKind::Macro,
            name: "ws_macro".to_owned(),
            append: false,
            condition: "evt.type = execve".to_owned(),
            items: Vec::new(),
            tenants: vec!["eu3".to_owned()],
            path: ".opentide/configurations/platforms/sysdig.toml".to_owned(),
        }]),
    }));
    let at = text.find("ws_macro").unwrap() + 1;
    assert_eq!(
        opentide_analysis::hover(&host, LanguageId::TideYaml, text, at).as_deref(),
        Some(
            "**`ws_macro`** (macro, workspace definition)\n\n```falco\nevt.type = execve\n```\n\nDefined in `.opentide/configurations/platforms/sysdig.toml`."
        )
    );
    let typed = text.replacen("ws_macro and proc.name = bash", "proc.name = x and ws_", 1);
    let end = typed.trim_end_matches('\n').len();
    let macros: Vec<String> =
        opentide_analysis::completions(&host, LanguageId::TideYaml, &typed, end)
            .into_iter()
            .filter(|item| item.kind == opentide_core::CompletionKind::Macro)
            .map(|item| item.label)
            .collect();
    assert_eq!(macros, ["ws_macro"]);
    // And the diagnostics: the name is known.
    let found = opentide_analysis::analyze(
        &host,
        AnalyzeRequest {
            uri: "objects/rules/r.yaml".into(),
            language: LanguageId::TideYaml,
            text: text.into(),
        },
    )
    .diagnostics;
    assert!(
        !found.iter().any(|d| d.code.starts_with("falco_unknown")),
        "{found:?}"
    );
}
