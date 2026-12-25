//! `opentide drift --format markdown`: the report as an issue's body
//! (`gh issue create --body-file`, GitLab's issues API), headed by a marker
//! comment a pipeline finds the open issue by.

use indexmap::IndexMap;

use super::{Finding, STATES, counts};
use crate::json::Json;

/// The first line of every report: a pipeline that keeps one open issue
/// finds it by this marker.
pub const MARKER: &str = opentide_compile::ci::DRIFT_MARKER;

/// What a state is called in a heading.
fn heading(state: &str) -> &'static str {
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
fn advice(state: &str) -> &'static str {
    match state {
        "inflight" => {
            "The tenant holds the version an open pull request deployed with PREVIEW, not the \
             committed one. It is not drift: the rule settles when the pull request merges."
        }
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
            "Drift could not read these rules: check the tenant's credentials and network, \
             then run again. Nothing is known about their state."
        }
        "unsupported" => {
            "These platforms cannot be read back by opentide yet: their rules were not compared."
        }
        _ => "",
    }
}

/// `text` as a code span of one line, safe in a table cell: a tenant chooses
/// its keys and its values, so the span is fenced by more backticks than the
/// text holds in a row (a backtick cannot be escaped inside a span), its pipes
/// are escaped and its line breaks are spaces.
pub(crate) fn code(text: &str) -> String {
    let flat = text.replace(['\r', '\n'], " ");
    let mut longest = 0;
    let mut run = 0;
    for character in flat.chars() {
        run = if character == '`' { run + 1 } else { 0 };
        longest = longest.max(run);
    }
    let fence = "`".repeat(longest + 1);
    let flat = flat.replace('|', "\\|");
    if longest == 0 {
        format!("{fence}{flat}{fence}")
    } else {
        format!("{fence} {flat} {fence}")
    }
}

/// A value as one table cell: compact JSON, cut at the report's length
/// ([`opentide_connectors::drift::shorten`]), in a code span.
fn cell(value: Option<&Json>) -> String {
    let Some(value) = value else {
        return "—".to_owned();
    };
    let text = match value {
        Json::Str(text) => text.clone(),
        other => other.to_compact(),
    };
    code(&opentide_connectors::drift::shorten(&text))
}

/// Plain text in a table cell or a heading: pipes escaped, one line.
pub(crate) fn plain(text: &str) -> String {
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
    let objects = |n: usize| if n == 1 { "object" } else { "objects" };
    if drift > 0 {
        format!(
            "# opentide drift: {drift} {} out of step\n\n",
            objects(drift)
        )
    } else if unread > 0 {
        format!(
            "# opentide drift: {unread} {} could not be read\n\n",
            objects(unread)
        )
    } else if count(&["in_sync", "inflight"]) == 0 {
        "# opentide drift: nothing compared\n\n".to_owned()
    } else {
        "# opentide drift: tenants in sync\n\n".to_owned()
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
        "### {} — {}\n\n",
        plain(&rule.name),
        code(&format!("{}/{}", rule.platform, rule.tenant))
    ));
    if let Some(key) = &rule.key {
        // An object of another kind is named by its own key.
        out.push_str(&format!(
            "kind `{}` · key {}",
            rule.kind,
            code(&key.to_compact())
        ));
    } else {
        out.push_str(&format!(
            "kind `{}` · UUID {} · status {} · expected {}",
            rule.kind,
            code(&rule.uuid),
            code(&rule.status),
            super::expect_name(&rule.action)
        ));
    }
    if let Some(id) = &finding.remote_id
        && id != &rule.uuid
    {
        out.push_str(&format!(" · remote id {}", code(id)));
    }
    out.push_str("\n\n");
    if let Some(reason) = &finding.reason {
        out.push_str(&format!("> {}\n\n", plain(reason)));
    }
    if finding.notes().contains(&super::NO_FIELD_IDENTIFIED) {
        out.push_str("The next deploy would rewrite it; no differing field was identified.\n\n");
    }
    if finding
        .notes()
        .contains(&opentide_core::codes::EXCLUSION_EXPIRED)
    {
        out.push_str(
            "`exclusion_expired`: an exclusion it was last deployed with no longer applies, and \
             the tenant may still run it.\n\n",
        );
    }
    if let Some(change) = &finding.inflight {
        out.push_str(&format!(
            "Pull request {} ({}), shard written {}.\n\n",
            cell(Some(&change.number)),
            cell(Some(&change.url)),
            code(&change.written_at),
        ));
    }
    if finding.notes().contains(&super::inflight::STALE_INFLIGHT) {
        out.push_str(
            "Its inflight shard is older than `inflight_max_age`: it is not applied, and the rule \
             is compared with the committed object alone.\n\n",
        );
    }
    if !finding.differences.is_empty() {
        out.push_str("| Field | Change | Repository | Tenant |\n|---|---|---|---|\n");
        for difference in &finding.differences {
            out.push_str(&format!(
                "| {} | {} | {} | {} |\n",
                code(&difference.path),
                difference.kind.name(),
                cell(difference.expected.as_ref()),
                cell(difference.observed.as_ref()),
            ));
        }
        out.push('\n');
    }
    if let Some(shard) = finding
        .inflight
        .as_ref()
        .and_then(|change| change.differences.as_ref())
        .filter(|differences| !differences.is_empty())
    {
        out.push_str(
            "Against the pull request's version:\n\n| Field | Change | Pull request | Tenant |\n|---|---|---|---|\n",
        );
        for difference in shard {
            out.push_str(&format!(
                "| {} | {} | {} | {} |\n",
                code(&difference.path),
                difference.kind.name(),
                cell(difference.expected.as_ref()),
                cell(difference.observed.as_ref()),
            ));
        }
        out.push('\n');
    }
}

/// *text* in a code span that a backtick or a pipe of it cannot break: what
/// a report prints of a name a tenant chose.
pub fn code_span(text: &str) -> String {
    code(text)
}

/// The report: a summary table by tenant, then each rule that is not in
/// sync under its state, with the fields that differ.
pub fn render(findings: &[Finding], version: &str) -> String {
    render_with(
        findings,
        "",
        &format!("Generated by `opentide drift` {version}. Nothing was written to any tenant."),
    )
}

/// [`render`], with *section* (what `opentide drift fix` adds: its fixes)
/// after the states' sections, and closed by *footer*, which says what was
/// written.
pub fn render_with(findings: &[Finding], section: &str, footer: &str) -> String {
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
            platforms.sort_unstable();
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
    out.push_str(section);
    out.push_str(&format!("---\n_{footer}_\n"));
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
                compiled: None,
                kind: super::super::RULE,
                key: None,
                policies: None,
            },
            remote_id: Some("00000000-0000-4000-8000-000000000001".into()),
            state,
            differences,
            reason: None,
            info: Vec::new(),
            inflight: None,
            held: None,
            compiled_exclusions: false,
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
            text.contains("# opentide drift: 1 object out of step"),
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

    /// The remote id is shown when it is not the rule's own UUID: the tenant
    /// holds the rule under another id.
    #[test]
    fn a_remote_id_is_shown_only_when_it_is_not_the_rules_uuid() {
        let same = render(&[finding("missing", Vec::new())], "9.9.9");
        assert!(!same.contains("remote id"), "{same}");
        let mut other = finding("missing", Vec::new());
        other.remote_id = Some("00000000-0000-4000-8000-0000000000ff".into());
        let text = render(&[other], "9.9.9");
        assert!(
            text.contains(" · remote id `00000000-0000-4000-8000-0000000000ff`"),
            "{text}"
        );
    }

    #[test]
    fn each_state_has_its_own_heading() {
        for (state, heading) in [
            ("inflight", "Held as an open pull request's version"),
            ("drifted", "Changed on the tenant"),
            ("missing", "Missing from the tenant"),
            ("lingering", "Still on the tenant after its deletion"),
            ("not_deployed", "Never recorded as deployed"),
            ("unreadable", "Could not be read"),
            ("not_reached", "Tenant not reached"),
            ("unsupported", "Not supported yet"),
        ] {
            let text = render(&[finding(state, Vec::new())], "9.9.9");
            assert!(
                text.contains(&format!("## {heading} (1)\n")),
                "{state}: {text}"
            );
        }
    }

    /// Each state's section opens with its own advice, right under its
    /// heading; `in_sync`, which has no section, has none.
    #[test]
    fn each_state_has_its_own_advice() {
        for (state, opening) in [
            (
                "inflight",
                "The tenant holds the version an open pull request",
            ),
            ("drifted", "Someone changed the rule on the tenant."),
            ("missing", "The rule is gone from the tenant."),
            (
                "lingering",
                "The repository deletes the rule, the tenant still runs it.",
            ),
            (
                "not_deployed",
                "Deployment state has no vendor id for the rule",
            ),
            ("unreadable", "Drift could not read these rules"),
            ("not_reached", "Drift could not read these rules"),
            ("unsupported", "These platforms cannot be read back"),
        ] {
            let text = render(&[finding(state, Vec::new())], "9.9.9");
            let section = format!("## {} (1)\n\n{opening}", heading(state));
            assert!(text.contains(&section), "{state}: {text}");
        }
        assert_eq!(advice("in_sync"), "");
    }

    #[test]
    fn a_clean_run_says_so() {
        let text = render(&[finding("in_sync", Vec::new())], "9.9.9");
        assert!(text.contains("# opentide drift: tenants in sync"), "{text}");
        assert!(!text.contains("## "), "{text}");
    }

    /// A rule the tenant holds as an open pull request's version is under its
    /// own heading, with the advice that it is not drift, and is not counted
    /// as an object out of step.
    #[test]
    fn an_inflight_rule_is_explained_as_not_drift() {
        let text = render(&[finding("inflight", Vec::new())], "9.9.9");
        assert!(
            text.contains("## Held as an open pull request's version (1)\n\nThe tenant holds the version an open pull request deployed with PREVIEW, not the committed one. It is not drift: the rule settles when the pull request merges.\n\n"),
            "{text}"
        );
        assert!(text.contains("# opentide drift: tenants in sync"), "{text}");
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
            text.contains("# opentide drift: 1 object could not be read"),
            "{text}"
        );
        assert!(!text.contains("tenants in sync"), "{text}");
        let none = render(&[finding("unsupported", Vec::new())], "9.9.9");
        assert!(
            none.contains("# opentide drift: nothing compared"),
            "{none}"
        );
    }

    #[test]
    fn unsupported_platforms_are_listed_once_each_in_order_whatever_the_findings_order() {
        let on = |platform: &str| {
            let mut one = finding("unsupported", Vec::new());
            one.expected.platform = platform.to_owned();
            one
        };
        let text = render(
            &[on("zeta"), on("alpha"), on("zeta"), on("alpha"), on("zeta")],
            "9.9.9",
        );
        let alpha = text.find("- `alpha`: 2 rule(s) not compared").unwrap();
        let zeta = text.find("- `zeta`: 3 rule(s) not compared").unwrap();
        assert!(alpha < zeta, "{text}");
        assert_eq!(text.matches("- `alpha`").count(), 1, "{text}");
    }

    #[test]
    fn a_key_holding_backticks_and_pipes_stays_in_its_code_span() {
        let text = render(
            &[finding(
                "drifted",
                vec![Difference {
                    path: "a`b``c|d".into(),
                    kind: Kind::Changed,
                    expected: Some(Json::str("x`y")),
                    observed: Some(Json::str("z")),
                }],
            )],
            "9.9.9",
        );
        assert!(
            text.contains("| ``` a`b``c\\|d ``` | changed | `` x`y `` | `z` |"),
            "{text}"
        );
    }

    /// A drifted rule that matched neither the committed object nor an open
    /// pull request's shard lists the differences against the shard; a shard
    /// with none adds no empty table.
    #[test]
    fn the_differences_against_a_pull_requests_version_are_listed_only_when_there_are_some() {
        let change = |differences: Option<Vec<Difference>>| super::super::inflight::Change {
            number: Json::Int(7),
            url: Json::str("https://example.invalid/pull/7"),
            written_at: "2026-12-01T00:00:00Z".into(),
            differences,
        };
        let mut with = finding("drifted", Vec::new());
        with.inflight = Some(change(Some(vec![Difference {
            path: "properties.query".into(),
            kind: Kind::Changed,
            expected: Some(Json::str("from the pull request")),
            observed: Some(Json::str("from the tenant")),
        }])));
        let text = render(&[with], "9.9.9");
        assert!(
            text.contains(
                "Against the pull request's version:\n\n| Field | Change | Pull request | Tenant |\n|---|---|---|---|\n| `properties.query` | changed | `from the pull request` | `from the tenant` |\n"
            ),
            "{text}"
        );
        for none in [Some(Vec::new()), None] {
            let mut without = finding("drifted", Vec::new());
            without.inflight = Some(change(none));
            let text = render(&[without], "9.9.9");
            assert!(
                !text.contains("Against the pull request's version"),
                "{text}"
            );
        }
    }
}
