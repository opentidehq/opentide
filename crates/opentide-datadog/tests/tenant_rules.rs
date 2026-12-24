//! Measurement over a Datadog organisation's detection rules: the default rules, the partner
//! rules and any custom ones, as `GET /api/v2/security_monitoring/rules` serves them.
//! They are proprietary (RFC §10), so nothing of them is in this repository: the test is
//! ignored and reads a dump `scripts/engine/oracles/datadog/tenant_rules.py fetch` wrote.
//!
//! ```text
//! DATADOG_RULES=/tmp/dd/rules.json DATADOG_RESULTS=/tmp/dd/engine.json \
//!   cargo test -p opentide-datadog --test tenant_rules -- --ignored --nocapture
//! ```
//!
//! Datadog took every one of these rules, so an error-severity finding under profile `rule`
//! is a false rejection: `opentide validate` would refuse a rule the platform runs. The test
//! prints them with the totals per code and fails when there is one, but for the errors the
//! engine reports on purpose on a query Datadog takes and never matches (`ON_PURPOSE`), which
//! it prints apart. With
//! `DATADOG_RESULTS` it writes every query's findings under both profiles, for a comparison
//! with the Logs Search verdicts `tenant_rules.py search` records.

use std::collections::BTreeMap;

use opentide_core::Severity;
use opentide_datadog::{Profile, findings};

/// The errors on a query Datadog takes, reported on purpose because it never matches:
/// `@attr>N` without its colon (#3411; `live_verdicts.rs`' `SILENT`).
const ON_PURPOSE: &[&str] = &["datadog_comparison_without_colon"];

#[test]
#[ignore = "needs a dump of a Datadog organisation's rules (DATADOG_RULES)"]
fn tenant_rules_get_no_error() {
    let path = std::env::var("DATADOG_RULES").expect("DATADOG_RULES names a rules dump");
    let text = std::fs::read_to_string(&path).expect("DATADOG_RULES");
    let rules: Vec<serde_json::Value> = serde_json::from_str(&text).expect("a JSON array");
    let mut totals: BTreeMap<(&str, &str), usize> = BTreeMap::new();
    let mut rejected = Vec::new();
    let mut never_match = Vec::new();
    let mut results = Vec::new();
    let mut checked = 0;
    for rule in &rules {
        let id = rule["id"].as_str().unwrap_or("?");
        for query in rule["queries"].as_array().into_iter().flatten() {
            let Some(text) = query["query"].as_str() else {
                continue;
            };
            if query["dataSource"].as_str().is_some_and(|s| s != "logs") {
                continue;
            }
            checked += 1;
            let found = findings(text, Profile::Rule);
            for f in &found {
                let severity = if f.severity == Severity::Error {
                    "error"
                } else {
                    "warning"
                };
                *totals.entry((f.code, severity)).or_default() += 1;
            }
            for f in found.iter().filter(|f| f.severity == Severity::Error) {
                let line = format!("{id}: {} on {text:?}: {}", f.code, f.message);
                if ON_PURPOSE.contains(&f.code) {
                    never_match.push(line);
                } else {
                    rejected.push(line);
                }
            }
            let search = findings(text, Profile::Search);
            results.push(serde_json::json!({
                "rule": id,
                "default": rule["isDefault"],
                "method": rule["options"]["detectionMethod"],
                "query": text,
                "rule_profile": found.iter().map(|f| serde_json::json!({
                    "code": f.code, "error": f.severity == Severity::Error, "message": f.message,
                })).collect::<Vec<_>>(),
                "search_profile": search.iter().map(|f| serde_json::json!({
                    "code": f.code, "error": f.severity == Severity::Error,
                })).collect::<Vec<_>>(),
            }));
        }
    }
    eprintln!("rules: {}, log queries: {checked}", rules.len());
    assert!(checked > 0, "the dump holds no log query");
    eprintln!("findings by code, profile rule: {totals:#?}");
    eprintln!(
        "{} errors on purpose (never matches):\n{}",
        never_match.len(),
        never_match.join("\n")
    );
    if let Ok(out) = std::env::var("DATADOG_RESULTS") {
        std::fs::write(out, serde_json::to_string(&results).expect("JSON")).expect("write");
    }
    assert!(
        rejected.is_empty(),
        "{} false rejections:\n{}",
        rejected.len(),
        rejected.join("\n")
    );
}
