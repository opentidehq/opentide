//! SigmaHQ's public rules (Detection Rule License 1.1), each kept as authored, plus a twin with
//! one injected fault.
//!
//! Sources and licence: `crates/testdata/conformance/external/SOURCES.md`. A public rule is a
//! file of `crates/testdata/conformance/external/sigma/` named `<rule>.sigma` (its file name in
//! the repository, with the extension this engine reads Sigma by); its twin is
//! `<rule>.broken.sigma`. The rules go through the standard dialect, the one a `.sigma` file
//! has: none may report an error, and each twin must report the fault it was given, on the line
//! it was given it.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_analysis::{AnalyzeRequest, MemoryWorkspace, analyze};
use opentide_core::{Diagnostic, LanguageId, Severity};
use std::fs;
use std::path::PathBuf;

/// The twins and the fault each was given: the code the engine must report. Every code is an
/// error, but `sigma_modifier_combination`'s (`all` on a single value: a warning).
const FAULTS: &[(&str, &str)] = &[
    (
        "aws_cloudtrail_bucket_block_public_access_weakened",
        "sigma_parse_error",
    ),
    ("aws_update_login_profile", "sigma_pattern_matches_none"),
    (
        "azure_aadhybridhealth_adfs_new_server",
        "sigma_attribute_type",
    ),
    ("azure_keyvault_modified_or_deleted", "sigma_attribute_type"),
    ("cisco_cli_disable_logging", "sigma_unknown_identifier"),
    ("dns_query_win_regsvr32_dns_query", "sigma_parse_error"),
    ("file_delete_win_delete_own_image", "sigma_attribute_type"),
    (
        "file_event_lnx_persistence_sudoers_files",
        "sigma_duplicate_key",
    ),
    (
        "file_event_win_python_path_configuration_files",
        "sigma_unknown_identifier",
    ),
    (
        "file_event_win_susp_legitimate_app_dropping_exe",
        "sigma_attribute_type",
    ),
    ("gcp_access_policy_deleted", "sigma_unknown_identifier"),
    ("github_delete_action_invoked", "sigma_attribute_type"),
    ("image_load_side_load_dbghelp", "sigma_attribute_type"),
    ("kubernetes_audit_hostpath_mount", "sigma_parse_error"),
    ("lnx_auditd_audio_capture", "sigma_missing_attribute"),
    ("microsoft365_disabling_mfa", "sigma_parse_error"),
    (
        "net_connection_lnx_back_connect_shell_dev",
        "sigma_unknown_identifier",
    ),
    (
        "net_connection_lnx_susp_malware_callback_port",
        "sigma_invalid_cidr",
    ),
    (
        "net_connection_win_domain_ngrok",
        "sigma_unknown_identifier",
    ),
    ("netflow_cleartext_protocols", "sigma_unknown_identifier"),
    ("okta_api_token_revoked", "sigma_attribute_type"),
    ("pipe_created_hktl_cobaltstrike", "sigma_unknown_identifier"),
    (
        "pipe_created_hktl_cobaltstrike_re",
        "sigma_unknown_identifier",
    ),
    (
        "proc_access_win_svchost_credential_dumping",
        "sigma_missing_attribute",
    ),
    ("proc_creation_lnx_awk_shell_spawn", "sigma_parse_error"),
    (
        "proc_creation_lnx_python_http_server_execution",
        "sigma_unknown_modifier",
    ),
    (
        "proc_creation_macos_applescript",
        "sigma_unknown_identifier",
    ),
    (
        "proc_creation_macos_gui_input_capture",
        "sigma_modifier_combination",
    ),
    ("proc_creation_win_csc_susp_parent", "sigma_invalid_regex"),
    (
        "proc_creation_win_curl_ntlm_hash_leak_attempt",
        "sigma_invalid_regex",
    ),
    (
        "proc_creation_win_exploit_cve_2025_53770_indicators",
        "sigma_missing_attribute",
    ),
    (
        "proc_creation_win_powershell_base64_iex",
        "sigma_parse_error",
    ),
    (
        "proc_creation_win_susp_cross_user_process_spawn",
        "sigma_pattern_matches_none",
    ),
    (
        "proc_creation_win_susp_etw_trace_evasion",
        "sigma_pattern_matches_none",
    ),
    (
        "proc_creation_win_susp_webserver_child_process_recon",
        "sigma_pattern_matches_none",
    ),
    ("proxy_susp_ipfs_cred_harvest", "sigma_invalid_regex"),
    ("proxy_webdav_external_execution", "sigma_invalid_cidr"),
    (
        "registry_event_silentprocessexit_lsass",
        "sigma_unknown_identifier",
    ),
    (
        "registry_set_disable_winevt_logging",
        "sigma_unknown_identifier",
    ),
    (
        "registry_set_powershell_in_run_keys",
        "sigma_unknown_identifier",
    ),
    ("web_java_payload_in_access_logs", "sigma_parse_error"),
    (
        "win_security_access_token_abuse",
        "sigma_unknown_identifier",
    ),
    (
        "win_security_adcs_certighost_cdc_chase_request",
        "sigma_duplicate_key",
    ),
    ("win_security_admin_logon", "sigma_attribute_type"),
    (
        "win_security_successful_external_remote_rdp_login",
        "sigma_invalid_cidr",
    ),
    ("zeek_rdp_public_listener", "sigma_missing_attribute"),
];

fn dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../testdata/conformance/external/sigma")
}

/// The public rules: (name, rule, twin), sorted by name.
fn corpus() -> Vec<(String, String, String)> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir()).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let Some(stem) = name.strip_suffix(".sigma") else {
            panic!("{name}: not a .sigma file");
        };
        if stem.ends_with(".broken") {
            continue;
        }
        let text = fs::read_to_string(&path).unwrap();
        let twin = fs::read_to_string(dir().join(format!("{stem}.broken.sigma")))
            .unwrap_or_else(|_| panic!("{name} has no broken twin"));
        out.push((stem.to_owned(), text, twin));
    }
    out.sort();
    out
}

fn diagnostics(uri: &str, text: &str) -> Vec<Diagnostic> {
    let host = MemoryWorkspace {
        files: vec![(uri.to_owned(), text.to_owned())],
    };
    analyze(
        &host,
        AnalyzeRequest {
            uri: uri.to_owned(),
            language: LanguageId::Sigma,
            text: text.to_owned(),
        },
    )
    .diagnostics
}

#[test]
fn the_corpus_is_what_it_says() {
    let corpus = corpus();
    assert!(corpus.len() >= 40, "{} public rules", corpus.len());
    assert_eq!(
        corpus.iter().map(|(n, ..)| n.as_str()).collect::<Vec<_>>(),
        FAULTS.iter().map(|(n, _)| *n).collect::<Vec<_>>(),
        "FAULTS names each public rule once, in order"
    );
    // What the rules between them cover: the features a Sigma engine has to read.
    let all: String = corpus.iter().map(|(_, text, _)| text.as_str()).collect();
    for feature in [
        "category: process_creation",
        "category: registry_set",
        "category: registry_event",
        "category: network_connection",
        "category: dns_query",
        "category: file_event",
        "category: image_load",
        "category: pipe_created",
        "product: linux",
        "product: macos",
        "product: aws",
        "product: azure",
        "product: gcp",
        "product: m365",
        "product: github",
        "product: okta",
        "product: zeek",
        "product: cisco",
        "service: auditd",
        "category: proxy",
        "category: webserver",
        "|re:",
        "|cidr:",
        "|base64offset|",
        "|base64|",
        "|wide|",
        "|windash",
        "|fieldref:",
        "|expand:",
        "|all:",
        "1 of ",
        "all of ",
        "keywords",
        "*",
    ] {
        assert!(all.contains(feature), "no public rule has `{feature}`");
    }
}

#[test]
fn every_public_sigma_rule_reports_no_error() {
    for (name, text, _) in corpus() {
        let errors: Vec<_> = diagnostics(&name, &text)
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| (d.code, d.message))
            .collect();
        assert!(errors.is_empty(), "{name}: {errors:?}");
    }
}

/// The first line in which the twin differs from the rule, and that the twin is the rule with
/// one line changed, added or removed: nothing else.
fn fault_line(name: &str, rule: &str, twin: &str) -> u32 {
    let (rule, twin): (Vec<&str>, Vec<&str>) = (rule.lines().collect(), twin.lines().collect());
    let prefix = rule.iter().zip(&twin).take_while(|(a, b)| a == b).count();
    let suffix = rule[prefix..]
        .iter()
        .rev()
        .zip(twin[prefix..].iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    let (removed, added) = (rule.len() - prefix - suffix, twin.len() - prefix - suffix);
    assert!(
        removed <= 1 && added <= 1 && removed + added >= 1,
        "{name}: the twin is not the rule with one line changed: -{removed} +{added}"
    );
    u32::try_from(prefix).unwrap()
}

#[test]
fn every_broken_twin_reports_its_fault() {
    for ((name, rule, twin), (fault_of, code)) in corpus().into_iter().zip(FAULTS) {
        assert_eq!(&name, fault_of);
        let line = fault_line(&name, &rule, &twin);
        let found = diagnostics(&name, &twin);
        let severity = if *code == "sigma_modifier_combination" {
            Severity::Warning
        } else {
            Severity::Error
        };
        let at: Vec<&Diagnostic> = found
            .iter()
            .filter(|d| d.code == *code && d.severity == severity)
            .collect();
        assert!(
            !at.is_empty(),
            "{name} broken twin: no {code}: {:?}",
            found.iter().map(|d| &d.code).collect::<Vec<_>>()
        );
        // A rule without a title has nowhere for a finding to stand but the top of the file.
        if *code != "sigma_missing_attribute" {
            assert!(
                at.iter()
                    .any(|d| d.range.start.line <= line && line <= d.range.end.line),
                "{name} broken twin: {code} is not on line {} (the fault): {:?}",
                line + 1,
                at.iter().map(|d| d.range).collect::<Vec<_>>()
            );
        }
    }
}
