//! `validate query --platform datadog --live --file q.datadog` (#3416, RFC
//! rfc-datadog-cloud-siem §8.2): each `.datadog` file's search checked by
//! Logs Search on every Datadog tenant, as Log Explorer judges it, not
//! wrapped in a rule: `POST /logs/events/search` with the query, a
//! one-minute window and `page.limit: 1`
//! ([`opentide_connectors::datadog::check_query`]).
//!
//! A `400` fails the file's check (`query_rejected`, with Datadog's
//! reasons); a refused key fails the tenant (`authentication_failed`) and the
//! next tenant is checked; a search that gets no answer in time fails
//! itself, and three in a row report the tenant unreachable. The result has
//! the keys of a rule check's: a file's check names the file as its `rule`
//! and its `name`, at line 1.

use std::path::Path;
use std::time::{Duration, Instant};

use opentide_connectors::connector::{LiveCheck, QueryRequest, TenantContext};
use opentide_connectors::datadog::{Datadog, Failure, check_query, check_window};
use opentide_connectors::{ConnectorError, Environment};
use tokio_util::sync::CancellationToken;

use super::{
    Args, CheckReport, Context, Early, ExitCode, Live, Place, QUERY_UNVERIFIED, Reach, Refusals,
    Refused, RuleCheck, Step, StepStatus, Streak, check_timeout, checked_result,
    configured_tenants, connect, failed, live_warnings, log_unset, no_tenants, read_timeout_text,
    refuse, refused_result, seconds, stopped_result, system_name, tenant_host, timeout_text,
    watched,
};
use crate::json::Json;
use crate::render::diagnostic::{Diagnostic, Severity};

/// The platform whose tenants check searches.
const PLATFORM: &str = opentide_connectors::datadog::PLATFORM;

/// One query file: as `--file` names it, and its search.
struct Search {
    file: String,
    text: String,
}

/// The run: the files read, then each tenant's checks, and the result.
// unproved(pending #5282)
pub(super) fn run(
    args: &Args,
    config: &opentide_compile::config::Config,
    workspace: &opentide_workspace::Workspace,
    cx: &Context<'_>,
) -> Live {
    let searches = match read(&args.files, cx.cwd) {
        Ok(searches) => searches,
        Err(result) => return Live::of(*result),
    };
    let tables: Vec<&opentide_compile::config::Tenant> = opentide_compile::plan::tenants(
        config,
        &opentide_schema::platforms::PlatformKey::new(PLATFORM),
    )
    .iter()
    .collect();
    if tables.is_empty() {
        return Live::of(no_tenants(PLATFORM));
    }
    let tenants = configured_tenants(&tables);
    log_unset(&tenants, cx.env, "a live check");
    let timeout = check_timeout(args, cx.env);
    let runs = Vec::new();
    let reach = Reach {
        runs: &runs,
        tenants: tenants
            .iter()
            .map(|tenant| (tenant.name.clone(), searches.len()))
            .collect(),
    };
    let mut step = Step::new(&format!("{} searches", system_name(config, PLATFORM)));
    step.unit = "query".into();
    step.count = Some(searches.len());
    let started = Instant::now();
    let refusals: Refusals = std::sync::Mutex::new(Vec::new());
    let mut report = CheckReport::default();
    let dispatch = tracing::dispatcher::get_default(Clone::clone);
    let ran = opentide_connectors::runtime::sync_call(|| {
        tracing::dispatcher::with_default(&dispatch, || {
            opentide_connectors::runtime::block_on(check(
                &tenants,
                &searches,
                timeout,
                cx,
                &refusals,
                &mut report,
            ))
        })
    });
    let refused = refusals
        .into_inner()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let checked = match ran {
        Ok(Ok(result)) => result,
        Ok(Err(message)) => Err(Early::Crashed(message.to_string())),
        Err(_) => Err(Early::Crashed("the check stopped unexpectedly".to_owned())),
    };
    step.seconds = started.elapsed().as_secs_f64();
    let mut result = match checked {
        Err(early) => {
            step.status = StepStatus::Failed;
            stopped_result(PLATFORM, early, &report, &reach, &refused)
        }
        Ok(()) => {
            report.refused = refused;
            step.status = if !report.refused.is_empty()
                || report.checks.iter().any(|check| !check.errors.is_empty())
            {
                StepStatus::Failed
            } else {
                StepStatus::Ok
            };
            match report.refused.first() {
                Some(refused) => refused_result(PLATFORM, refused, &report, timeout),
                None => checked_result(PLATFORM, &report, &reach, timeout),
            }
        }
    };
    let slow = super::slow_queries(PLATFORM, &report, workspace);
    let mut findings = findings(&report, cx);
    findings.extend(super::report_slow(
        &mut result,
        &slow,
        cx.cwd,
        cx.cwd,
        cx.env,
    ));
    Live {
        result,
        step: Some(step),
        findings,
    }
}

/// Each file's search, or the failure that stops the run: a file that does
/// not exist (a usage error, exit 2, as offline), or one that cannot be read,
/// is not UTF-8 or holds no query (exit 1).
fn read(files: &[String], cwd: &Path) -> Result<Vec<Search>, Box<super::CommandResult>> {
    let missing: Vec<&str> = files
        .iter()
        .filter(|file| !cwd.join(file).is_file())
        .map(String::as_str)
        .collect();
    if !missing.is_empty() {
        let mut result = failed(
            Some(PLATFORM),
            &format!("No such query file: {}", missing.join(", ")),
            ExitCode::Usage,
        )
        .with_code(crate::envelope::code::USAGE_ERROR);
        result.data.insert(
            "unmatched".into(),
            Json::Array(missing.iter().copied().map(Json::str).collect()),
        );
        return Err(Box::new(result));
    }
    let mut searches = Vec::new();
    let mut problems = Vec::new();
    for file in files {
        let problem = match opentide_workspace::read_bounded(cwd.join(file)) {
            Err(error) => super::super::validate_query::read_problem(&error),
            Ok(bytes) => match crate::queries::decode(&bytes) {
                Err(error) => {
                    let body = bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(&bytes);
                    opentide_workspace::load::not_utf8_problem(body, error.valid_up_to())
                }
                Ok(text) if text.trim().is_empty() => "it holds no query".to_owned(),
                Ok(text) => {
                    // The search as written, without the file's surrounding
                    // blank lines.
                    searches.push(Search {
                        file: file.replace('\\', "/"),
                        text: text.trim().to_owned(),
                    });
                    continue;
                }
            },
        };
        problems.push(format!("{file}: {problem}"));
    }
    if problems.is_empty() {
        Ok(searches)
    } else {
        Err(Box::new(
            failed(
                Some(PLATFORM),
                &format!("Cannot read the query files: {}", problems.join("; ")),
                ExitCode::Failure,
            )
            .with_code(super::super::COMMAND_FAILED),
        ))
    }
}

/// Every search asked of every tenant, one tenant after another and one
/// search after another (Logs Search allows a few requests a second for the
/// whole organisation).
async fn check(
    tenants: &[super::Configured],
    searches: &[Search],
    timeout: f64,
    cx: &Context<'_>,
    refusals: &Refusals,
    report: &mut CheckReport,
) -> Result<(), Early> {
    let environment = Environment::from_pairs(cx.env.iter());
    let connector = Datadog::new();
    let cancel = CancellationToken::new();
    for tenant in tenants {
        let host = tenant_host(PLATFORM, tenant);
        let conn = connect(PLATFORM, tenant, timeout, cx, &environment).map_err(Early::from)?;
        let context = TenantContext {
            tenant: &conn.tenant,
            http: &conn.http,
            cancel: &cancel,
        };
        let session = match connector.session(context) {
            Ok(session) => session,
            Err(failure) => {
                let text = match failure {
                    Failure::Tenant(error) => error.to_string(),
                    Failure::NoAnswer(error) => error.text(),
                    other => format!("{other:?}"),
                };
                refuse(
                    refusals,
                    PLATFORM,
                    Refused::with_message(
                        &tenant.name,
                        &host,
                        format!("{PLATFORM} tenant '{}': {text}", tenant.name),
                    ),
                    false,
                );
                continue;
            }
        };
        let mut streak = Streak::new(PLATFORM, &tenant.name, &host, timeout);
        for search in searches {
            tracing::info!(
                file = search.file.as_str(),
                tenant = tenant.name.as_str(),
                "validating_query"
            );
            let mut request =
                QueryRequest::new(search.text.clone(), PLATFORM, check_window(cx.now));
            request.limit = 1;
            request.timeout = seconds(timeout);
            let found = watched(check_query(&session, &request), &cancel, cx.interrupted).await;
            let stop = outcome(
                search,
                &tenant.name,
                &host,
                found,
                timeout,
                &mut streak,
                refusals,
                report,
            )?;
            if stop {
                break;
            }
        }
        streak.finish().map_err(Early::Unreachable)?;
    }
    Ok(())
}

/// What one search got, recorded: `true` when the tenant refused the check,
/// so that its other searches are not sent.
// unproved(pending #5282)
#[expect(
    clippy::too_many_arguments,
    reason = "one search's check, its tenant and the run's records"
)]
fn outcome(
    search: &Search,
    tenant: &str,
    host: &str,
    found: Result<(LiveCheck, Option<Duration>), ConnectorError>,
    timeout: f64,
    streak: &mut Streak,
    refusals: &Refusals,
    report: &mut CheckReport,
) -> Result<bool, Early> {
    let check = |errors: Vec<String>, code: Option<&'static str>| RuleCheck {
        rule: search.file.clone(),
        place: Place {
            file: Some(search.file.clone()),
            line: Some(1),
        },
        name: search.file.clone(),
        tenant: tenant.to_owned(),
        label: None,
        errors,
        warnings: Vec::new(),
        code,
        ran: None,
    };
    match found {
        Ok((found, run_time)) => {
            streak.answered();
            let warnings = live_warnings(found.warnings, found.result.as_ref());
            for warning in &warnings {
                tracing::warn!(
                    detail = format!("{} on {PLATFORM} tenant {tenant}", search.file).as_str(),
                    warning = warning.as_str(),
                    "query_validation_warning"
                );
            }
            if warnings.is_empty() {
                tracing::info!(file = search.file.as_str(), tenant, "valid_query");
            }
            let mut checked = check(Vec::new(), None);
            checked.warnings = warnings;
            checked.ran = run_time.map(|time| super::Ran {
                time,
                of_rule: false,
                in_block: false,
            });
            report.checks.push(checked);
        }
        Err(answer @ ConnectorError::Inconclusive { .. }) => {
            streak.answered();
            let error = answer.text();
            tracing::warn!(
                detail = format!("{} on {PLATFORM} tenant {tenant}", search.file).as_str(),
                reason = error.as_str(),
                "query_unverified"
            );
            report
                .checks
                .push(check(vec![error], Some(QUERY_UNVERIFIED)));
        }
        Err(refused @ ConnectorError::Authentication { .. }) => {
            streak.answered();
            let text = refused.text();
            refuse(
                refusals,
                PLATFORM,
                Refused::with_message(
                    tenant,
                    host,
                    format!("{PLATFORM} tenant '{tenant}': {text}"),
                ),
                false,
            );
            return Ok(true);
        }
        Err(rejected @ ConnectorError::Refused { .. }) => {
            streak.answered();
            let error = rejected.text();
            tracing::error!(
                detail = format!("{} on {PLATFORM} tenant {tenant}", search.file).as_str(),
                reason = error.as_str(),
                critical = true,
                "query_rejected"
            );
            report.checks.push(check(vec![error], None));
        }
        Err(ConnectorError::Timeout {
            address, seconds, ..
        }) => {
            let reason = read_timeout_text(&address, seconds);
            streak
                .timed_out(&reason, true)
                .map_err(Early::Unreachable)?;
            let error = timeout_text(&reason, timeout);
            tracing::error!(
                detail = format!("{} on {PLATFORM} tenant {tenant}", search.file).as_str(),
                reason = error.as_str(),
                critical = true,
                "query_check_timeout"
            );
            report
                .checks
                .push(check(vec![error], Some(super::QUERY_CHECK_TIMEOUT)));
        }
        Err(error) => return Err(super::early(PLATFORM, tenant, host, &error)),
    }
    Ok(false)
}

/// A `query_rejected` finding on each file a tenant refused, at line 1, for
/// the CI annotations; redacted as the log lines are.
fn findings(report: &CheckReport, cx: &Context<'_>) -> Vec<Diagnostic> {
    let redactor = crate::redact::workspace_redactor(&[cx.cwd.to_path_buf()], cx.env);
    report
        .checks
        .iter()
        .filter(|check| check.is_rejected())
        .map(|check| {
            let mut finding = Diagnostic::new(
                super::QUERY_REJECTED,
                Severity::Error,
                &redactor.redact(&format!("{}: {}", check.name, check.errors.join("; "))),
            );
            finding.path.clone_from(&check.place.file);
            finding.file_path = check.place.file.as_ref().map(|file| cx.cwd.join(file));
            finding.line = check.place.line;
            finding
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_missing_query_file_is_a_usage_error_naming_it() {
        let dir = tempfile::tempdir().unwrap();
        let error = read(&["gone.datadog".to_owned()], dir.path())
            .err()
            .unwrap();
        assert_eq!(error.exit, ExitCode::Usage);
        assert_eq!(
            error.message.as_deref(),
            Some("No such query file: gone.datadog")
        );
        assert_eq!(
            error.data.get("unmatched"),
            Some(&Json::Array(vec![Json::str("gone.datadog")]))
        );
    }

    #[test]
    fn an_empty_query_file_cannot_be_checked() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("empty.datadog"), " \n").unwrap();
        std::fs::write(dir.path().join("ok.datadog"), "source:nginx\n").unwrap();
        let error = read(
            &["ok.datadog".to_owned(), "empty.datadog".to_owned()],
            dir.path(),
        )
        .err()
        .unwrap();
        assert_eq!(error.exit, ExitCode::Failure);
        assert_eq!(
            error.message.as_deref(),
            Some("Cannot read the query files: empty.datadog: it holds no query")
        );
        let read = read(&["ok.datadog".to_owned()], dir.path()).unwrap();
        assert_eq!(read.len(), 1);
        assert_eq!(read[0].text, "source:nginx");
    }
}
