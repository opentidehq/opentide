//! `opentide drift --format markdown` (drift-1.0, Report): the report as an
//! issue's body (`gh issue create --body-file`, GitLab's issues API), headed
//! by a marker comment a pipeline finds the open issue by.

use std::fmt::Write as _;

use indexmap::IndexMap;

use super::{DRIFT_STATES, Finding, STATES, UNCHECKED_STATES, counts, cut};
use crate::json::Json;

/// The first line of every report: a pipeline that keeps one open issue
/// finds it by this marker.
pub const MARKER: &str = "<!-- opentide-drift -->";

/// What a state is called in a heading.
pub fn heading(state: &str) -> &'static str {
    match state {
        "inflight" => "Held as an open pull request's version",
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
pub fn advice(state: &str) -> &'static str {
    match state {
        "inflight" => {
            "A staging tenant holds the last pull request's version of these rules: not drift."
        }
        "drifted" => {
            "Someone changed the rule on the tenant. Either take the change into the rule file \
             and open a pull request, or redeploy to put the repository's version back."
        }
        "missing" => {
            "The rule is gone from the tenant. Redeploy it, or give it a DELETION status if it \
             was removed on purpose."
        }
        "lingering" => {
            "The repository deletes the rule; the tenant still runs it. Redeploy with the \
             RELEASE strategy, or delete it on the tenant."
        }
        "not_deployed" => {
            "Deployment state has no id for the rule: a deploy would create it, possibly beside \
             a copy the tenant already has. Check the tenant before deploying."
        }
        "unreadable" | "not_reached" => {
            "Drift could not read these rules: check the tenant's credentials and network, then \
             run again. Nothing is known about their state."
        }
        "unsupported" => {
            "opentide cannot read these platforms' rules back yet: their rules were not compared."
        }
        _ => "",
    }
}

/// A value as one table cell: compact JSON, [`cut`], pipes, backticks and
/// newlines escaped, in a code span; `—` when there is none.
pub fn cell(value: Option<&Json>) -> String {
    let Some(value) = value else {
        return "—".to_owned();
    };
    let text = match cut(value) {
        Json::Str(text) => text,
        other => other.to_compact(),
    };
    let escaped = text
        .replace('\\', "\\\\")
        .replace('|', "\\|")
        .replace(['\r', '\n'], " ")
        .replace('`', "'");
    format!("`{escaped}`")
}

/// Plain text in a table cell or a heading: pipes escaped, one line.
pub fn plain(text: &str) -> String {
    text.replace('|', "\\|").replace(['\r', '\n'], " ")
}

/// The sum of *states*' counts.
fn sum(all: &IndexMap<&'static str, usize>, states: &[&str]) -> usize {
    states
        .iter()
        .map(|state| all.get(state).copied().unwrap_or_default())
        .sum()
}

/// "1 rule" or "N rules".
fn rules(count: usize) -> String {
    format!("{count} {}", if count == 1 { "rule" } else { "rules" })
}

/// The report's title: drift first, then rules that could not be read
/// (never called in sync), then a run that compared nothing.
pub fn title(all: &IndexMap<&'static str, usize>) -> String {
    let drift = sum(all, &DRIFT_STATES);
    let unread = sum(all, &UNCHECKED_STATES);
    if drift > 0 {
        format!("# opentide drift: {} out of step", rules(drift))
    } else if unread > 0 {
        format!("# opentide drift: {} could not be read", rules(unread))
    } else if sum(all, &["in_sync", "inflight"]) == 0 {
        "# opentide drift: nothing compared".to_owned()
    } else {
        "# opentide drift: tenants in sync".to_owned()
    }
}

/// The summary table: one row per tenant, one column per state seen.
fn summary(out: &mut String, findings: &[Finding], all: &IndexMap<&'static str, usize>) {
    let shown: Vec<&str> = STATES
        .iter()
        .copied()
        .filter(|state| all.get(state).copied().unwrap_or_default() > 0)
        .collect();
    if shown.is_empty() {
        return;
    }
    let mut by_tenant: IndexMap<(&str, &str), IndexMap<&str, usize>> = IndexMap::new();
    for finding in findings {
        *by_tenant
            .entry((&finding.expected.platform, &finding.expected.tenant))
            .or_default()
            .entry(finding.state)
            .or_default() += 1;
    }
    out.push_str("| Platform | Tenant |");
    for state in &shown {
        let _ = write!(out, " {} |", state.replace('_', " "));
    }
    out.push_str("\n|---|---|");
    for _ in &shown {
        out.push_str("--:|");
    }
    out.push('\n');
    for ((platform, tenant), states) in &by_tenant {
        let _ = write!(out, "| {} | {} |", plain(platform), plain(tenant));
        for state in &shown {
            let _ = write!(out, " {} |", states.get(state).copied().unwrap_or_default());
        }
        out.push('\n');
    }
    out.push('\n');
}

/// One rule's section: its heading, identity, reason and differences.
fn rule_section(out: &mut String, finding: &Finding) {
    let rule = &finding.expected;
    let _ = write!(
        out,
        "### {} — `{}/{}`\n\nUUID `{}` · status `{}` · expected {}",
        plain(&rule.name),
        rule.platform,
        rule.tenant,
        rule.uuid,
        plain(&rule.status),
        rule.expect.name()
    );
    if let Some(id) = finding.remote_id.as_deref().filter(|id| *id != rule.uuid) {
        let _ = write!(out, " · remote id `{}`", plain(id));
    }
    out.push_str("\n\n");
    if let Some(reason) = &finding.reason {
        let _ = write!(out, "> {}\n\n", plain(reason));
    }
    if !finding.differences.is_empty() {
        out.push_str("| Path | Change | Repository | Tenant |\n|---|---|---|---|\n");
        for difference in &finding.differences {
            let _ = writeln!(
                out,
                "| `{}` | {} | {} | {} |",
                plain(&difference.path),
                difference.kind.name(),
                cell(difference.expected.as_ref()),
                cell(difference.observed.as_ref()),
            );
        }
        out.push('\n');
    }
}

/// The report: the marker, the title, a table by tenant, then each rule
/// that is not in sync under its state with the paths that differ, and a
/// footer saying nothing was written.
pub fn render(findings: &[Finding], version: &str) -> String {
    let all = counts(findings);
    let mut out = String::new();
    let _ = write!(
        out,
        "{MARKER}\n{}\n\nEach rule the repository deploys was read back from its tenant and \
         compared with what `opentide deploy` would send. A rule is in sync when the next deploy \
         would send it nothing.\n\n",
        title(&all)
    );
    summary(&mut out, findings, &all);
    for state in STATES.iter().copied().filter(|state| *state != "in_sync") {
        let listed: Vec<&Finding> = findings
            .iter()
            .filter(|finding| finding.state == state)
            .collect();
        if listed.is_empty() {
            continue;
        }
        let _ = write!(
            out,
            "## {} ({})\n\n{}\n\n",
            heading(state),
            listed.len(),
            advice(state)
        );
        if state == "unsupported" {
            let mut platforms: IndexMap<&str, usize> = IndexMap::new();
            for finding in &listed {
                *platforms.entry(&finding.expected.platform).or_default() += 1;
            }
            for (platform, count) in platforms {
                let _ = writeln!(out, "- `{platform}`: {} not compared", rules(count));
            }
            out.push('\n');
            continue;
        }
        for finding in listed {
            rule_section(&mut out, finding);
        }
    }
    let _ = writeln!(
        out,
        "---\n_Generated by `opentide drift` {version}. Nothing was written to any tenant._"
    );
    out
}
