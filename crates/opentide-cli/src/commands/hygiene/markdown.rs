//! `opentide hygiene --format markdown`: the report as an issue's body
//! (`gh issue create --body-file`, GitLab's issues API), headed by a marker
//! comment a pipeline finds the open issue by.

use indexmap::IndexMap;

use super::{Finding, STATES, counts};
use crate::json::Json;

/// The first line of every report: a pipeline that keeps one open issue
/// finds it by this marker.
pub const MARKER: &str = "<!-- opentide-hygiene -->";

/// The longest value a table cell shows, in characters.
const CELL_CHARS: usize = 120;

/// What a state is called in a heading.
fn heading(state: &str) -> &'static str {
    match state {
        "drifted" => "Changed on the tenant",
        "missing" => "Missing from the tenant",
        "lingering" => "Still on the tenant after its deletion",
        "not_deployed" => "Never recorded as deployed",
        "unreadable" => "Could not be read",
        "not_reached" => "Tenant not reached",
        "unsupported" => "Not supported yet",
        _ => "In sync",
    }
}

/// What to do about a state.
fn advice(state: &str) -> &'static str {
    match state {
        "drifted" => {
            "Someone changed the rule on the tenant. Either port the change into the rule file and \
             open a pull request, or redeploy to put the repository's version back."
        }
        "missing" => {
            "The rule is gone from the tenant. Redeploy it, or set its status to a DELETION \
             status if it was removed on purpose."
        }
        "lingering" => {
            "The repository deletes the rule, the tenant still runs it. Redeploy with the RELEASE \
             strategy, or delete it on the tenant."
        }
        "not_deployed" => {
            "Deployment state has no vendor id for the rule: a deploy would create it, possibly \
             beside a copy the tenant already has. Check the tenant before deploying."
        }
        "unreadable" | "not_reached" => {
            "Hygiene could not read these rules: check the tenant's credentials and network, \
             then run again. Nothing is known about their state."
        }
        "unsupported" => {
            "These platforms cannot be read back by opentide yet: their rules were not compared."
        }
        _ => "",
    }
}

/// A value as one table cell: compact JSON, cut, pipes and newlines escaped,
/// in a code span.
fn cell(value: Option<&Json>) -> String {
    let Some(value) = value else {
        return "—".to_owned();
    };
    let text = match value {
        Json::Str(text) => text.clone(),
        other => other.to_compact(),
    };
    let mut cut: String = text.chars().take(CELL_CHARS).collect();
    if text.chars().count() > CELL_CHARS {
        cut.push('…');
    }
    let escaped = cut
        .replace('\\', "\\\\")
        .replace('|', "\\|")
        .replace(['\r', '\n'], " ")
        .replace('`', "'");
    format!("`{escaped}`")
}

/// Plain text in a table cell or a heading: pipes escaped, one line.
fn plain(text: &str) -> String {
    text.replace('|', "\\|").replace(['\r', '\n'], " ")
}

/// The report's heading: drift first, then rules that could not be read
/// (never called in sync), then a run that compared nothing.
fn title(all: &IndexMap<&'static str, usize>, drift: usize) -> String {
    let count = |states: &[&str]| -> usize {
        states
            .iter()
            .map(|state| all.get(state).copied().unwrap_or_default())
            .sum()
    };
    let unread = count(&["unreadable", "not_reached"]);
    let rules = |n: usize| if n == 1 { "rule" } else { "rules" };
    if drift > 0 {
        format!(
            "# opentide hygiene: {drift} {} out of step\n\n",
            rules(drift)
        )
    } else if unread > 0 {
        format!(
            "# opentide hygiene: {unread} {} could not be read\n\n",
            rules(unread)
        )
    } else if count(&["in_sync"]) == 0 {
        "# opentide hygiene: nothing compared\n\n".to_owned()
    } else {
        "# opentide hygiene: tenants in sync\n\n".to_owned()
    }
}

/// The summary table: one row per tenant, one column per state seen.
fn summary(out: &mut String, findings: &[Finding], all: &IndexMap<&'static str, usize>) {
    let shown: Vec<&str> = STATES
        .iter()
        .copied()
        .filter(|state| all.get(state).copied().unwrap_or_default() > 0)
        .collect();
    if !shown.is_empty() {
        let mut by_tenant: IndexMap<(String, String), IndexMap<&str, usize>> = IndexMap::new();
        for finding in findings {
            *by_tenant
                .entry((
                    finding.expected.platform.clone(),
                    finding.expected.tenant.clone(),
                ))
                .or_default()
                .entry(finding.state)
                .or_default() += 1;
        }
        out.push_str("| Platform | Tenant |");
        for state in &shown {
            out.push_str(&format!(" {} |", state.replace('_', " ")));
        }
        out.push_str("\n|---|---|");
        for _ in &shown {
            out.push_str("--:|");
        }
        out.push('\n');
        for ((platform, tenant), states) in &by_tenant {
            out.push_str(&format!("| {} | {} |", plain(platform), plain(tenant)));
            for state in &shown {
                out.push_str(&format!(
                    " {} |",
                    states.get(state).copied().unwrap_or_default()
                ));
            }
            out.push('\n');
        }
        out.push('\n');
    }
}

/// One rule's section: its heading, identity, reason and differences.
fn rule_section(out: &mut String, finding: &Finding) {
    let rule = &finding.expected;
    out.push_str(&format!(
        "### {} — `{}/{}`\n\n",
        plain(&rule.name),
        rule.platform,
        rule.tenant
    ));
    out.push_str(&format!(
        "UUID `{}` · status `{}` · expected {}",
        rule.uuid,
        rule.status,
        super::expect_name(&rule.action)
    ));
    if let Some(id) = &finding.remote_id
        && id != &rule.uuid
    {
        out.push_str(&format!(" · remote id `{}`", plain(id)));
    }
    out.push_str("\n\n");
    if let Some(reason) = &finding.reason {
        out.push_str(&format!("> {}\n\n", plain(reason)));
    }
    if !finding.differences.is_empty() {
        out.push_str("| Field | Change | Repository | Tenant |\n|---|---|---|---|\n");
        for difference in &finding.differences {
            out.push_str(&format!(
                "| `{}` | {} | {} | {} |\n",
                plain(&difference.path),
                difference.kind.name(),
                cell(difference.expected.as_ref()),
                cell(difference.observed.as_ref()),
            ));
        }
        out.push('\n');
    }
}

/// The report: a summary table by tenant, then each rule that is not in
/// sync under its state, with the fields that differ.
pub fn render(findings: &[Finding], version: &str) -> String {
    let all = counts(findings);
    let drift: usize = ["drifted", "missing", "lingering", "not_deployed"]
        .iter()
        .map(|state| all.get(state).copied().unwrap_or_default())
        .sum();
    let mut out = String::new();
    out.push_str(MARKER);
    out.push('\n');
    out.push_str(&title(&all, drift));
    out.push_str(
        "Each rule the repository deploys was read back from its tenant and compared with \
         what `opentide deploy` would send. A rule is in sync when the next deploy would send \
         it nothing.\n\n",
    );
    summary(&mut out, findings, &all);
    // Each state's rules.
    for state in STATES.iter().copied().filter(|state| *state != "in_sync") {
        let rules: Vec<&Finding> = findings
            .iter()
            .filter(|finding| finding.state == state)
            .collect();
        if rules.is_empty() {
            continue;
        }
        out.push_str(&format!("## {} ({})\n\n", heading(state), rules.len()));
        out.push_str(advice(state));
        out.push_str("\n\n");
        if state == "unsupported" {
            let mut platforms: Vec<&str> = rules
                .iter()
                .map(|finding| finding.expected.platform.as_str())
                .collect();
            platforms.dedup();
            for platform in platforms {
                let count = rules
                    .iter()
                    .filter(|finding| finding.expected.platform == platform)
                    .count();
                out.push_str(&format!("- `{platform}`: {count} rule(s) not compared\n"));
            }
            out.push('\n');
            continue;
        }
        for finding in rules {
            rule_section(&mut out, finding);
        }
    }
    out.push_str(&format!(
        "---\n_Generated by `opentide hygiene` {version}. Nothing was written to any tenant._\n"
    ));
    out
}

#[cfg(test)]
mod tests {
    use super::super::{Expected, Finding};
    use super::*;
    use opentide_connectors::drift::{Difference, Kind};

    fn finding(state: &'static str, differences: Vec<Difference>) -> Finding {
        Finding {
            expected: Expected {
                platform: "sentinel".into(),
                tenant: "prod".into(),
                uuid: "00000000-0000-4000-8000-000000000001".into(),
                name: "Rule | one".into(),
                status: "PRODUCTION".into(),
                action: "update".into(),
                body: Json::Null,
            },
            remote_id: Some("00000000-0000-4000-8000-000000000001".into()),
            state,
            differences,
            reason: None,
        }
    }

    #[test]
    fn a_drifted_rule_lists_its_fields_with_pipes_escaped() {
        let text = render(
            &[
                finding(
                    "drifted",
                    vec![Difference {
                        path: "properties.query".into(),
                        kind: Kind::Changed,
                        expected: Some(Json::str("T | take 1")),
                        observed: Some(Json::str("T | take 2\n")),
                    }],
                ),
                finding("in_sync", Vec::new()),
            ],
            "9.9.9",
        );
        assert!(text.starts_with(MARKER), "{text}");
        assert!(
            text.contains("# opentide hygiene: 1 rule out of step"),
            "{text}"
        );
        assert!(text.contains("| sentinel | prod | 1 | 1 |"), "{text}");
        assert!(
            text.contains("### Rule \\| one — `sentinel/prod`"),
            "{text}"
        );
        assert!(
            text.contains("| `properties.query` | changed | `T \\| take 1` | `T \\| take 2 ` |"),
            "{text}"
        );
    }

    #[test]
    fn a_clean_run_says_so() {
        let text = render(&[finding("in_sync", Vec::new())], "9.9.9");
        assert!(
            text.contains("# opentide hygiene: tenants in sync"),
            "{text}"
        );
        assert!(!text.contains("## "), "{text}");
    }

    #[test]
    fn unread_rules_are_never_called_in_sync() {
        let text = render(
            &[
                finding("not_reached", Vec::new()),
                finding("in_sync", Vec::new()),
            ],
            "9.9.9",
        );
        assert!(
            text.contains("# opentide hygiene: 1 rule could not be read"),
            "{text}"
        );
        assert!(!text.contains("tenants in sync"), "{text}");
        let none = render(&[finding("unsupported", Vec::new())], "9.9.9");
        assert!(
            none.contains("# opentide hygiene: nothing compared"),
            "{none}"
        );
    }
}
