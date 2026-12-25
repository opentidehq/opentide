//! A Datadog rule's `system: datadog` hunts under `validate query --platform
//! datadog --live` (#3416): each hunt's query
//! (`response.procedure.searches[n].query`) checked by Logs Search on the
//! tenants the rule's own check reaches, as a `.datadog` file's search is
//! ([`super::searches`], [`opentide_connectors::datadog::check_query`]),
//! after the rule.
//!
//! A hunt's check is one of the rule's (`rule`, `name`), labelled `hunt <n>`
//! by its place in `searches` (1-based) and placed at its `query` key. A
//! `400` fails it (`query_rejected`, with Datadog's reasons); a refused key
//! fails the tenant, as the rule's own check does; a search that gets no
//! answer in time fails itself and counts toward the tenant's streak.

use opentide_connectors::ConnectorError;
use opentide_connectors::connector::{LiveCheck, QueryRequest};
use opentide_connectors::datadog::{Session, check_query, check_window};
use tokio_util::sync::CancellationToken;

use super::{
    CheckReport, Context, Early, Next, Place, Refused, RuleCheck, TenantRun, early, live_warnings,
    refuse, seconds, timed_out, watched,
};

/// The platform whose hunts are checked here.
pub(super) const PLATFORM: &str = opentide_connectors::datadog::PLATFORM;

/// One `system: datadog` hunt of a rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Hunt {
    /// Its place in `response.procedure.searches`, from 1.
    pub(super) position: usize,
    /// The search, trimmed.
    pub(super) query: String,
    /// The 1-based line of its `query` key.
    pub(super) line: usize,
}

impl Hunt {
    /// The label its checks take.
    fn label(&self) -> String {
        format!("hunt {}", self.position)
    }
}

/// The rule's `system: datadog` hunts that hold a query, in their order: not
/// one with no query, an empty one or `opentide new`'s `...` stand-in, which
/// the offline check does not count either.
pub(super) fn of(rule: &opentide_compile::Rule) -> Vec<Hunt> {
    let Some(searches) = rule
        .node
        .node()
        .get("response")
        .and_then(|response| response.get("procedure"))
        .and_then(|procedure| procedure.get("searches"))
        .and_then(opentide_schema::tree::Node::items)
    else {
        return Vec::new();
    };
    searches
        .iter()
        .enumerate()
        .filter(|(_, search)| {
            search
                .get("system")
                .and_then(opentide_schema::tree::Node::as_str)
                == Some(PLATFORM)
        })
        .filter_map(|(index, search)| {
            let entry = search.entry("query")?;
            let query = entry.value.as_str()?.trim();
            (!query.is_empty() && query != "...").then(|| Hunt {
                position: index + 1,
                query: query.to_owned(),
                line: entry.key.start().line(),
            })
        })
        .collect()
}

/// Each of `rule`'s hunts checked on the tenant of `run`, one after another:
/// [`Next::Tenant`] when the tenant refused the check, so that nothing more
/// is sent to it.
pub(super) async fn check(
    session: &Session<'_>,
    run: &mut TenantRun<'_>,
    rule: &opentide_compile::Rule,
    cx: &Context<'_>,
    cancel: &CancellationToken,
    report: &mut CheckReport,
) -> Result<Next, Early> {
    for hunt in of(rule) {
        tracing::info!(
            rule_name = rule.name.as_str(),
            uuid = rule.uuid.as_str(),
            hunt = hunt.position,
            tenant = run.tenant,
            "validating_query"
        );
        let mut request = QueryRequest::new(hunt.query.clone(), PLATFORM, check_window(cx.now));
        request.limit = 1;
        request.timeout = seconds(run.timeout);
        let found = watched(check_query(session, &request), cancel, cx.interrupted).await;
        if let Next::Tenant = outcome(run, rule, &hunt, found, report)? {
            return Ok(Next::Tenant);
        }
    }
    Ok(Next::Rule)
}

/// What one hunt's search got, recorded.
// unproved(pending #5282)
fn outcome(
    run: &mut TenantRun<'_>,
    rule: &opentide_compile::Rule,
    hunt: &Hunt,
    found: Result<(LiveCheck, Option<std::time::Duration>), ConnectorError>,
    report: &mut CheckReport,
) -> Result<Next, Early> {
    let place = Place {
        line: rule.file.as_ref().map(|_| hunt.line),
        file: rule.file.clone(),
    };
    let check = |errors: Vec<String>| RuleCheck {
        rule: rule.uuid.clone(),
        place: place.clone(),
        name: rule.name.clone(),
        tenant: run.tenant.to_owned(),
        label: Some(hunt.label()),
        errors,
        warnings: Vec::new(),
        code: None,
        ran: None,
    };
    match found {
        Ok((found, run_time)) => {
            run.streak.answered();
            let warnings = live_warnings(found.warnings, found.result.as_ref());
            for warning in &warnings {
                tracing::warn!(
                    detail = format!("{} ({}) on {}", rule.name, rule.uuid, run.tenant).as_str(),
                    warning = warning.as_str(),
                    "query_validation_warning"
                );
            }
            if warnings.is_empty() {
                tracing::info!(
                    rule_name = rule.name.as_str(),
                    hunt = hunt.position,
                    tenant = run.tenant,
                    "valid_query"
                );
            }
            let mut checked = check(Vec::new());
            checked.warnings = warnings;
            checked.ran = run_time.map(|time| super::Ran {
                time,
                of_rule: true,
                in_block: false,
            });
            report.checks.push(checked);
        }
        Err(answer @ ConnectorError::Inconclusive { .. }) => {
            run.streak.answered();
            let mut checked = super::unverified(
                PLATFORM,
                rule,
                run.tenant,
                Some(hunt.label()),
                &answer.text(),
            );
            checked.place = place;
            report.checks.push(checked);
        }
        Err(refused @ ConnectorError::Authentication { .. }) => {
            run.streak.answered();
            let text = refused.text();
            refuse(
                run.refusals,
                PLATFORM,
                Refused::with_message(
                    run.tenant,
                    run.host,
                    format!("{PLATFORM} tenant '{}': {text}", run.tenant),
                ),
                false,
            );
            return Ok(Next::Tenant);
        }
        Err(rejected @ ConnectorError::Refused { .. }) => {
            run.streak.answered();
            let error = rejected.text();
            super::log_rejected(PLATFORM, rule, run.tenant, &error);
            report.checks.push(check(vec![error]));
        }
        Err(ConnectorError::Timeout {
            address, seconds, ..
        }) => {
            let reason = super::read_timeout_text(&address, seconds);
            run.streak
                .timed_out(&reason, true)
                .map_err(Early::Unreachable)?;
            let mut timed = timed_out(
                PLATFORM,
                rule,
                run.tenant,
                Some(hunt.label()),
                &reason,
                run.timeout,
                Vec::new(),
            );
            timed.place = place;
            report.checks.push(timed);
        }
        Err(error) => return Err(early(PLATFORM, run.tenant, run.host, &error)),
    }
    Ok(Next::Rule)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rule(text: &str) -> opentide_compile::Rule {
        let document = opentide_schema::node::load(text).unwrap();
        opentide_compile::Rule::new(
            document.root_node().unwrap(),
            Some("objects/rules/r.yaml".to_owned()),
        )
    }

    /// #3416: the `system: datadog` hunts that hold a query, each with its
    /// place in `searches` and the line of its `query` key; another
    /// system's, one with no query, an empty one and the stand-in are not.
    #[test]
    fn a_rules_datadog_hunts_are_its_datadog_searches_with_a_query() {
        let found = of(&rule(
            "name: r\nresponse:\n  procedure:\n    searches:\n      - system: splunk\n        \
             query: index=main\n      - system: datadog\n        purpose: p\n        query: \
             '  service:web  '\n      - system: datadog\n      - system: datadog\n        \
             query: ''\n      - system: datadog\n        query: '...'\n      - query: \
             '@port:[443 TO *]'\n        system: datadog\n",
        ));
        assert_eq!(
            found,
            [
                Hunt {
                    position: 2,
                    query: "service:web".to_owned(),
                    line: 9,
                },
                Hunt {
                    position: 6,
                    query: "@port:[443 TO *]".to_owned(),
                    line: 15,
                },
            ]
        );
        assert_eq!(found[1].label(), "hunt 6");
        for none in [
            "name: r\n",
            "name: r\nresponse: {}\n",
            "name: r\nresponse:\n  procedure:\n    searches: none\n",
            "name: r\nresponse:\n  procedure:\n    searches:\n      - system: DATADOG\n        \
             query: a\n",
        ] {
            assert!(of(&rule(none)).is_empty(), "{none}");
        }
    }
}
