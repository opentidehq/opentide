//! A deploy plan's modifiers (#3401): every rule as each tenant receives it,
//! through `modifiers::rule_for_tenant`, the one place a deploy and a dry run
//! apply a platform's `[[modifiers]]`.
//!
//!     cargo bench -p opentide-compile --bench modifiers
//!
//! The plan is 1 000 Sentinel rules, sent to 10 tenants, under 5 modifiers:
//! one per operation table (`set` and `prefix`, `fill`, `suffix`, `unset`)
//! and per kind of condition (status, `default`, tenants, flags, status and
//! tenants together), so a tenant takes none, one or several of them.
//!
//! With no argument it prints the median wall time of the pass over a few
//! rounds, release build. With `--count NAME` it runs the pass once inside
//! `counted`, for an instruction counter such as callgrind's
//! `--toggle-collect=modifiers::counted`: instructions are deterministic
//! where time is not (`cargo xtask throughput` holds the pass to
//! `tests/bench/instructions.toml`, `[modifiers]`). The rules and modifiers
//! are read before it, so the count is the plan's alone. `--list` prints the
//! cases, one a line.

#![expect(
    clippy::expect_used,
    reason = "a bench binary: a plan that cannot be built fails the run"
)]

use std::time::Instant;

use opentide_compile::{Json, Rule, modifiers};
use opentide_schema::configuration::modifiers::{Scope, read};
use opentide_schema::platforms::{PlatformId, PlatformKey};

/// The rules of the plan.
const RULES: usize = 1_000;

/// The tenants each rule is sent to.
const TENANTS: usize = 10;

/// The platform's `[[modifiers]]`, as the configuration holds them.
const MODIFIERS: &str = r#"[
  {"name": "staging", "conditions": {"status": ["STAGING"]},
   "set": {"alert": {"severity": "Informational"}},
   "prefix": {"alert": {"title": "[Staging] "}}},
  {"name": "defaults", "conditions": {"default": true},
   "fill": {"scheduling": {"lookback": "PT2H"}}},
  {"name": "lab", "conditions": {"tenants": ["tenant-0", "tenant-1", "tenant-2"]},
   "suffix": {"name": " (lab)"}},
  {"name": "quiet", "conditions": {"flags": ["noisy"]},
   "unset": {"grouping": true}},
  {"name": "eu production", "conditions": {"status": ["PRODUCTION"],
   "tenants": ["tenant-5", "tenant-6", "tenant-7", "tenant-8", "tenant-9"]},
   "set": {"scheduling": {"frequency": "PT30M"}}}
]"#;

/// Rule `index`: STAGING or PRODUCTION by turns, every fourth flagged noisy,
/// every third without a lookback for `defaults` to fill.
fn rule(index: usize) -> Rule {
    let status = if index.is_multiple_of(2) {
        "STAGING"
    } else {
        "PRODUCTION"
    };
    let flags = if index.is_multiple_of(4) {
        "    flags: [noisy]\n"
    } else {
        ""
    };
    let lookback = if index.is_multiple_of(3) {
        ""
    } else {
        "      lookback: PT1H\n"
    };
    let text = format!(
        "name: Rule {index}\nmetadata:\n  uuid: 00000000-0000-4000-8000-{index:012}\n  \
         schema: rule::1.0\ndescription: Rule {index}.\nconfigurations:\n  sentinel:\n    \
         status: {status}\n{flags}    name: Rule {index}\n    query: |\n      SecurityEvent\n      \
         | where EventID == {index}\n    scheduling:\n      frequency: PT1H\n{lookback}    \
         alert:\n      title: Rule {index}\n      severity: High\n    grouping:\n      \
         event: SingleAlert\n"
    );
    let document = opentide_schema::node::load(&text).expect("a rule's YAML");
    Rule::new(document.root_node().expect("a rule's root"), None)
}

/// What the pass reads: the rules, the tenants' names and the modifiers.
struct Plan {
    rules: Vec<Rule>,
    tenants: Vec<String>,
    modifiers: modifiers::Modifiers,
    platform: PlatformKey,
}

fn plan() -> Plan {
    let (read, findings) = read(
        &Json::parse(MODIFIERS).expect("the modifiers' JSON"),
        Scope {
            platform: Some(PlatformId::Sentinel),
            statuses: None,
            tenants: None,
        },
    );
    assert!(findings.is_empty(), "the bench's modifiers: {findings:?}");
    assert_eq!(read.len(), 5, "the bench's modifiers");
    Plan {
        rules: (0..RULES).map(rule).collect(),
        tenants: (0..TENANTS).map(|at| format!("tenant-{at}")).collect(),
        modifiers: modifiers::Modifiers::new(read),
        platform: PlatformKey::new("sentinel"),
    }
}

/// Every rule as each tenant receives it; how many were modified.
#[inline(never)]
fn counted(plan: &Plan) -> usize {
    let mut modified = 0;
    for rule in &plan.rules {
        for tenant in &plan.tenants {
            let sent = modifiers::rule_for_tenant(&plan.modifiers, &plan.platform, rule, tenant)
                .expect("every modifier applies");
            if matches!(sent, std::borrow::Cow::Owned(_)) {
                modified += 1;
            }
            std::hint::black_box(sent);
        }
    }
    modified
}

/// The one case: the deploy plan.
const CASE: &str = "deploy-plan";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("--list") => println!("{CASE}"),
        Some("--count") => {
            let name = args.get(1).map_or("", String::as_str);
            assert_eq!(name, CASE, "no case `{name}`: --list prints them");
            let plan = plan();
            std::hint::black_box(counted(&plan));
        }
        Some("--bench") | None => {
            let plan = plan();
            let mut times: Vec<f64> = (0..5)
                .map(|_| {
                    let start = Instant::now();
                    std::hint::black_box(counted(&plan));
                    start.elapsed().as_secs_f64() * 1e3
                })
                .collect();
            times.sort_by(f64::total_cmp);
            println!(
                "{CASE}: {RULES} rules x {TENANTS} tenants, {} modified, median {:.1} ms",
                counted(&plan),
                times[times.len() / 2]
            );
        }
        // cargo bench passes `--bench`; anything else is a typo.
        Some(other) => panic!("unknown argument `{other}`"),
    }
}
