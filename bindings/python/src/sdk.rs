//! The Python SDK's core (UC-5.2, #837): `opentide._native.sdk`, the
//! [`opentide`] facade bound one to one. `opentide.Workspace` (in
//! `src/opentide/sdk.py`) wraps [`Workspace`]; `opentide.run_json` wraps
//! [`run_json`]; `opentide.Connection` wraps [`tenants::Connection`], the
//! facade's tenant operations (UC-5.2b).
//!
//! A thin wrapper (ADR 0005): each method converts its arguments, calls one
//! facade function (with the GIL released) and returns its document as JSON
//! text, keys in the command line's order, which the Python side parses.
//! A tenant operation returns an awaitable instead, which resolves to that
//! text ([`tenants`]).
//! A failure raises [`SdkError`] with `(code, message, detail, scope,
//! status, fields, partial, more, jobs)`: the facade's stable [`opentide::Error::code`], or
//! `usage_invalid_choice` for an option the command line would refuse;
//! `detail` is the vendor's own words when a tenant gave a reason, else
//! `None`. A failed deploy's `scope` (`"rule"` or `"tenant"`), HTTP `status`
//! and `fields` (pairs, in order) say what it stops and locate it; any other
//! failure's are `None`, `None` and empty. A failed backtest's `jobs` are the
//! names of the jobs that may remain on the tenant (empty otherwise).

use pyo3::create_exception;
use pyo3::exceptions::PyException;
use pyo3::prelude::*;
use pyo3::types::PyType;
use serde::Serialize;

mod backtest;
mod tenants;

use opentide::lint::{
    AllowedFinding, LintCheck, LintFinding, LintReport, LintStatus, LintSummary, NextAction,
};
use opentide::validate::{Check, QueriesMode, Report, Summary, Validation};

create_exception!(
    opentide._native.sdk,
    SdkError,
    PyException,
    "A call the SDK could not run: `args` is `(code, message, detail, scope, status, fields, partial, more)`."
);

/// [`SdkError`]'s class, as `opentide._native.sdk` exports it.
///
/// PyO3's introspection cannot describe a `create_exception!` type, so the
/// module exports the class through this value, whose type hint
/// (`type[Exception]`) declares it in the generated stub, as
/// `opentide._native.models` does its `ValidationError`.
#[doc(hidden)]
pub struct SdkErrorClass;

impl<'py> IntoPyObject<'py> for SdkErrorClass {
    type Target = PyType;
    type Output = Bound<'py, PyType>;
    type Error = std::convert::Infallible;

    #[cfg(feature = "stubs")]
    const OUTPUT_TYPE: pyo3::inspect::PyStaticExpr = pyo3::type_hint_subscript!(
        pyo3::type_hint_identifier!("builtins", "type"),
        pyo3::type_hint_identifier!("builtins", "Exception")
    );

    fn into_pyobject(self, py: Python<'py>) -> Result<Self::Output, Self::Error> {
        Ok(py.get_type::<SdkError>())
    }
}

/// A failure as [`SdkError`]: its stable code and message, without a detail.
fn failure(code: &str, message: impl Into<String>) -> PyErr {
    SdkError::new_err((
        code.to_owned(),
        message.into(),
        None::<String>,
        None::<&str>,
        None::<u16>,
        Vec::<(String, String)>::new(),
        None::<String>,
        Vec::<Further>::new(),
        Vec::<String>::new(),
    ))
}

/// A further failure of the same deploy, as `SdkError`'s eighth item reads
/// it: its code, message, HTTP status and fields.
type Further = (String, String, Option<u16>, Vec<(String, String)>);

/// A failed deploy's further failures, in order, as [`Further`] items.
fn further(failed: &opentide::DeployFailed) -> Vec<Further> {
    failed
        .more_failures
        .iter()
        .map(|further| {
            (
                further.code.to_owned(),
                further.message.clone(),
                further.status,
                further.fields.clone(),
            )
        })
        .collect()
}

fn usage(message: String) -> PyErr {
    failure("usage_invalid_choice", message)
}

/// The facade's error as [`SdkError`]: its code, its message and, for a
/// tenant's refusal, the vendor's words. A failed deploy's also says what it stops
/// (`"rule"` or `"tenant"`), the HTTP status, its fields (pairs, in
/// order), what it did before failing, as the document a deploy returns, and
/// its further failures, in order; any other error's are `None`, `None`,
/// empty, `None` and empty.
fn from_facade(error: &opentide::Error) -> PyErr {
    let (detail, scope, status, fields, partial, more) = match error {
        opentide::Error::Connector { detail, .. } => {
            (detail.clone(), None, None, Vec::new(), None, Vec::new())
        }
        // A backtest that left a job: the failure's own detail, and the jobs.
        opentide::Error::Backtest(failed) => match &failed.cause {
            opentide::Error::Connector { detail, .. } => {
                (detail.clone(), None, None, Vec::new(), None, Vec::new())
            }
            _ => (None, None, None, Vec::new(), None, Vec::new()),
        },
        opentide::Error::Deploy(failed) => (
            failed.detail.clone(),
            Some(match failed.scope {
                opentide::FailureScope::Rule => "rule",
                _ => "tenant",
            }),
            failed.status,
            failed.fields.clone(),
            failed
                .partial
                .as_deref()
                .and_then(|done| serde_json::to_string(&tenants::DeployJson::from(done)).ok()),
            further(failed),
        ),
        _ => (None, None, None, Vec::new(), None, Vec::new()),
    };
    let jobs = match error {
        opentide::Error::Backtest(failed) => failed.jobs.clone(),
        _ => Vec::new(),
    };
    SdkError::new_err((
        error.code().to_owned(),
        error.to_string(),
        detail,
        scope,
        status,
        fields,
        partial,
        more,
        jobs,
    ))
}

fn to_json<T: Serialize>(value: &T) -> PyResult<String> {
    serde_json::to_string(value).map_err(|error| failure("internal_error", error.to_string()))
}

/// A Tide workspace: its configuration, resolved once, and every object file,
/// read and parsed once into one index. Each method reads that index.
#[pyclass(frozen, module = "opentide._native.sdk")]
pub struct Workspace {
    inner: opentide::Workspace,
}

#[pymethods]
impl Workspace {
    /// Opens the workspace at *path* on disk; paths in findings are shown
    /// from *cwd* (default: the workspace's own folder).
    #[staticmethod]
    #[pyo3(signature = (path, cwd=None))]
    fn open(py: Python<'_>, path: String, cwd: Option<String>) -> PyResult<Self> {
        let mut options = opentide::Options::default();
        if let Some(cwd) = cwd {
            options = options.cwd(cwd);
        }
        let inner = py
            .detach(|| opentide::Workspace::open(path, &options))
            .map_err(|error| from_facade(&error))?;
        Ok(Self { inner })
    }

    /// Opens a workspace held in memory, rooted at *root*: each of *files*
    /// is a path (relative to *root*, or absolute) and its text.
    #[staticmethod]
    fn from_files(py: Python<'_>, root: String, files: Vec<(String, String)>) -> PyResult<Self> {
        let inner = py
            .detach(|| opentide::Workspace::from_files(root, files))
            .map_err(|error| from_facade(&error))?;
        Ok(Self { inner })
    }

    /// The workspace folder: the one that holds `.opentide/` and `objects/`.
    #[getter]
    fn root(&self) -> String {
        self.inner.root().to_string_lossy().into_owned()
    }

    /// `opentide validate`: `{checks, report, summary, failed, warned,
    /// exit_code}`, as JSON.
    #[pyo3(signature = (*, check=None, files=Vec::new(), uuids=Vec::new(), types=Vec::new(), strict=false, queries=None))]
    #[expect(
        clippy::too_many_arguments,
        reason = "validate's options, one keyword each, as the command line has them"
    )]
    fn validate(
        &self,
        py: Python<'_>,
        check: Option<String>,
        files: Vec<String>,
        uuids: Vec<String>,
        types: Vec<String>,
        strict: bool,
        queries: Option<String>,
    ) -> PyResult<String> {
        let mut options = opentide::ValidateOptions::default()
            .strict(strict)
            .queries(queries_mode(queries.as_deref())?);
        if let Some(name) = check {
            let check = Check::parse(&name)
                .ok_or_else(|| usage(format!("check: unknown check `{name}`")))?;
            options = options.check(check);
        }
        for file in files {
            options = options.file(file);
        }
        for uuid in uuids {
            options = options.uuid(uuid);
        }
        for family in types {
            options = options.object_type(family);
        }
        // The platform plugins' own checks of their blocks, as the command
        // line's validate runs them (UC-4.5b).
        let validation = py.detach(|| match opentide::plugins::configurations() {
            Some(platforms) => self.inner.validate_with_platforms(&options, platforms),
            None => self.inner.validate(&options),
        });
        // An option the command line refuses (an unknown `types` entry):
        // raised with its usage code, as the other refused options are.
        if let Some(refusal) = &validation.refused {
            return Err(failure(refusal.code, refusal.message.clone()));
        }
        to_json(&ValidationJson::from(&validation))
    }

    /// `opentide lint` without `--fix`, as JSON.
    #[pyo3(signature = (*, checks=Vec::new(), files=Vec::new(), strict=false))]
    fn lint(
        &self,
        py: Python<'_>,
        checks: Vec<String>,
        files: Vec<String>,
        strict: bool,
    ) -> PyResult<String> {
        let mut options = opentide::LintOptions::default().strict(strict);
        for name in checks {
            let check = LintCheck::parse(&name)
                .ok_or_else(|| usage(format!("checks: unknown check `{name}`")))?;
            options = options.check(check);
        }
        for file in files {
            options = options.file(file);
        }
        let report = py.detach(|| self.inner.lint(&options));
        to_json(&LintJson::from(&report))
    }

    /// `opentide info`, as JSON: each tenant's variables looked up in
    /// `environment` (name, value pairs), else in the process's.
    #[pyo3(signature = (environment=None))]
    fn info(&self, py: Python<'_>, environment: Option<Vec<(String, String)>>) -> PyResult<String> {
        to_json(&py.detach(|| match environment {
            Some(vars) => self.inner.info_in(vars),
            None => self.inner.info(),
        }))
    }

    /// The detection rules: their rows of the catalogue, as JSON.
    fn rules(&self, py: Python<'_>) -> PyResult<String> {
        to_json(&py.detach(|| self.inner.rules()))
    }

    /// The detection objectives: their rows of the catalogue, as JSON.
    fn objectives(&self, py: Python<'_>) -> PyResult<String> {
        to_json(&py.detach(|| self.inner.objectives()))
    }

    /// The threat vectors: their rows of the catalogue, as JSON.
    fn threats(&self, py: Python<'_>) -> PyResult<String> {
        to_json(&py.detach(|| self.inner.threats()))
    }

    /// `opentide info catalog`, as JSON.
    fn catalog(&self, py: Python<'_>) -> PyResult<String> {
        to_json(&py.detach(|| self.inner.catalog()))
    }

    /// `opentide info coverage --technique <technique>`, as JSON.
    fn coverage(&self, py: Python<'_>, technique: String) -> PyResult<String> {
        to_json(&py.detach(|| self.inner.coverage(&technique)))
    }

    /// The tenants with a Sysdig snapshot in the workspace
    /// (`.opentide/catalogs/sysdig/<tenant>/`), sorted.
    fn sysdig_tenants(&self) -> Vec<String> {
        // A listing of one folder: too short to release the GIL for.
        self.inner.sysdig_tenants()
    }

    /// *tenant*'s Sysdig snapshot as JSON (`meta`, `policies`, `rules`,
    /// `macros`, `lists`), `None` when the workspace has none.
    fn sysdig_snapshot(&self, py: Python<'_>, tenant: String) -> PyResult<Option<String>> {
        py.detach(|| self.inner.sysdig_snapshot(&tenant))
            .map_err(|error| from_facade(&error))?
            .map(|snapshot| to_json(&snapshot))
            .transpose()
    }

    /// The tenants the workspace configures for *platform*, in file order;
    /// empty when it configures none. A *platform* that is neither built in
    /// nor a loaded plugin's is refused (`usage_invalid_choice`).
    fn tenants(&self, py: Python<'_>, platform: String) -> PyResult<Vec<tenants::TenantConfig>> {
        Ok(py
            .detach(|| self.inner.tenants(&platform))
            .map_err(|error| from_facade(&error))?
            .into_iter()
            .map(tenants::TenantConfig::from)
            .collect())
    }

    /// `opentide deploy --dry-run`: `(document, summary, ok)`, the documents
    /// as JSON. Nothing is sent and nothing is written.
    #[pyo3(signature = (*, strategies=None, uuids=Vec::new(), files=Vec::new(), platform=None, keep_deprecated=None, environment=None))]
    #[expect(
        clippy::too_many_arguments,
        reason = "the keyword arguments of `Workspace.deploy_plan`"
    )]
    fn deploy_plan(
        &self,
        py: Python<'_>,
        strategies: Option<Vec<String>>,
        uuids: Vec<String>,
        files: Vec<String>,
        platform: Option<String>,
        keep_deprecated: Option<bool>,
        environment: Option<Vec<(String, String)>>,
    ) -> PyResult<(String, Option<String>, bool)> {
        let mut options = opentide::DeployPlanOptions::default();
        for name in strategies.unwrap_or_else(|| vec!["RELEASE".to_owned()]) {
            options = options.strategy(match name.as_str() {
                "PREVIEW" => opentide::Strategy::Preview,
                "RELEASE" => opentide::Strategy::Release,
                other => {
                    return Err(usage(format!(
                        "strategies: `{other}` is not PREVIEW or RELEASE"
                    )));
                }
            });
        }
        for uuid in uuids {
            options = options.uuid(uuid);
        }
        for file in files {
            options = options.file(file);
        }
        if let Some(platform) = platform {
            options = options.platform(platform);
        }
        options.keep_deprecated = keep_deprecated;
        if let Some(vars) = environment {
            options = options.environment(vars);
        }
        let plan = py
            .detach(|| self.inner.deploy_plan(&options))
            .map_err(|error| from_facade(&error))?;
        Ok((
            plan.document().as_str().to_owned(),
            plan.summary().map(|summary| summary.as_str().to_owned()),
            plan.ok(),
        ))
    }

    fn __repr__(&self) -> String {
        format!("Workspace({:?})", self.inner.root().to_string_lossy())
    }
}

/// Runs `opentide --json <argv>` in this process and returns its document as
/// JSON text: the envelope or, for `commands`, the command tree. Raises
/// [`SdkError`] (`no_json_document`) when the command wrote no document.
#[pyfunction]
pub fn run_json(py: Python<'_>, argv: Vec<String>) -> PyResult<String> {
    py.detach(|| opentide::cli::run_json(argv))
        .map(|document| document.as_str().to_owned())
        .map_err(|error| from_facade(&error))
}

fn queries_mode(name: Option<&str>) -> PyResult<QueriesMode> {
    match name {
        None | Some("error") => Ok(QueriesMode::Error),
        Some("warn") => Ok(QueriesMode::Warn),
        Some("off") => Ok(QueriesMode::Off),
        Some(other) => Err(usage(format!(
            "queries: `{other}` is not error, warn or off"
        ))),
    }
}

/// `Workspace.validate`'s document, in this order.
#[derive(Serialize)]
struct ValidationJson<'a> {
    checks: Checks<'a>,
    report: &'a Report,
    summary: &'a Summary,
    failed: bool,
    warned: bool,
    exit_code: i32,
}

impl<'a> From<&'a Validation> for ValidationJson<'a> {
    fn from(validation: &'a Validation) -> Self {
        Self {
            checks: Checks(&validation.checks),
            report: &validation.report,
            summary: &validation.summary,
            failed: validation.failed,
            warned: validation.warned,
            exit_code: validation.exit_code(),
        }
    }
}

/// `checks` as `validate --json` writes it, in the order the checks ran.
struct Checks<'a>(&'a [(Check, &'static str)]);

impl Serialize for Checks<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap as _;
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (check, status) in self.0 {
            map.serialize_entry(
                check.name(),
                &CheckStatus {
                    check: check.name(),
                    status,
                },
            )?;
        }
        map.end()
    }
}

/// One entry of `checks`.
#[derive(Serialize)]
struct CheckStatus<'a> {
    check: &'a str,
    status: &'a str,
}

/// `Workspace.lint`'s document, in this order.
#[derive(Serialize)]
struct LintJson<'a> {
    path: String,
    checks: Vec<&'static str>,
    findings: &'a [LintFinding],
    allowed: &'a [AllowedFinding],
    status: LintStatus,
    message: &'a str,
    exit_code: i32,
    failure_code: Option<&'static str>,
    summary: Option<&'a LintSummary>,
    outcome: Option<&'a str>,
    unmatched: &'a [String],
    warnings: &'a [String],
    next_actions: &'a [NextAction],
}

impl<'a> From<&'a LintReport> for LintJson<'a> {
    fn from(report: &'a LintReport) -> Self {
        Self {
            path: report.path.to_string_lossy().into_owned(),
            checks: report.checks.iter().map(|check| check.name()).collect(),
            findings: &report.findings,
            allowed: &report.allowed,
            status: report.status,
            message: &report.message,
            exit_code: report.exit_code,
            failure_code: report.failure_code,
            summary: report.summary.as_ref(),
            outcome: report.outcome.as_deref(),
            unmatched: &report.unmatched,
            warnings: &report.warnings,
            next_actions: &report.next_actions,
        }
    }
}

/// `opentide._native.sdk`: the facade's `Workspace`, `run_json` and tenant
/// operations, and [`SdkError`].
#[pymodule(submodule, name = "sdk")]
pub mod module {
    #[pymodule_export]
    use super::backtest::{pending_jobs, plan};
    #[pymodule_export]
    use super::tenants::{
        BacktestCancel, Canceller, Connection, TenantConfig, capabilities, platforms,
    };
    #[pymodule_export]
    use super::{Workspace, run_json};

    /// The error every call raises: `args` is `(code, message, detail, scope,
    /// status, fields, partial, more)`.
    #[pymodule_export]
    #[allow(
        non_upper_case_globals,
        reason = "the exception's Python name; `expect` is never fulfilled inside the macro"
    )]
    const SdkError: super::SdkErrorClass = super::SdkErrorClass;
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `Workspace.sysdig_tenants` lists the tenants with a snapshot, sorted
    /// (#3452).
    #[test]
    fn sysdig_tenants_are_the_snapshots_folders() {
        let inner = opentide::Workspace::from_files(
            "/ws",
            [
                ("objects/.keep", ""),
                (".opentide/catalogs/sysdig/lab/meta.json", "{}"),
                (".opentide/catalogs/sysdig/eu3/meta.json", "{}"),
            ],
        )
        .expect("a workspace");
        assert_eq!(Workspace { inner }.sysdig_tenants(), ["eu3", "lab"]);
    }

    #[test]
    fn a_failed_deploys_further_failures_are_sdk_errors_eighth_item() {
        use opentide::connectors::{DeployError, DeployFailure};
        let error = opentide::Error::from(
            DeployError::rule(DeployFailure::new("google_secops_text_failed", "HTTP 400"))
                .with_more(vec![
                    DeployFailure::new("google_secops_deployment_failed", "HTTP 500")
                        .with_status(500)
                        .with_field("detail", "down"),
                ]),
        );
        let opentide::Error::Deploy(failed) = &error else {
            panic!("{error:?}")
        };
        assert_eq!(
            super::further(failed),
            [(
                "google_secops_deployment_failed".to_owned(),
                "HTTP 500".to_owned(),
                Some(500),
                vec![("detail".to_owned(), "down".to_owned())],
            )]
        );
    }

    #[test]
    fn queries_modes_are_the_command_lines() {
        assert!(matches!(queries_mode(None), Ok(QueriesMode::Error)));
        assert!(matches!(queries_mode(Some("warn")), Ok(QueriesMode::Warn)));
        assert!(matches!(queries_mode(Some("off")), Ok(QueriesMode::Off)));
    }

    /// A backtest that left a job on the tenant raises the failure's own code,
    /// message and vendor words, with the job names last (`jobs`).
    #[test]
    fn a_backtest_failure_with_a_job_that_may_remain_carries_the_jobs_and_the_detail() {
        let cause = opentide::Error::Connector {
            code: "tenant_refused",
            platform: "datadog".into(),
            tenant: "prod".into(),
            message: "datadog: the tenant refused".into(),
            detail: Some("vendor words".into()),
        };
        let error = opentide::Error::Backtest(Box::new(opentide::BacktestFailed::new(
            cause,
            vec!["opentide backtest: Rule [run-1]".into()],
        )));
        pyo3::Python::initialize();
        pyo3::Python::attach(|py| {
            let raised = from_facade(&error);
            let args = raised.value(py).getattr("args").unwrap();
            let item = |index: usize| args.get_item(index).unwrap();
            let code: String = item(0).extract().unwrap();
            let message: String = item(1).extract().unwrap();
            let detail: Option<String> = item(2).extract().unwrap();
            let jobs: Vec<String> = item(8).extract().unwrap();
            assert_eq!(code, "tenant_refused");
            assert_eq!(message, "datadog: the tenant refused");
            assert_eq!(detail.as_deref(), Some("vendor words"));
            assert_eq!(jobs, ["opentide backtest: Rule [run-1]"]);
            assert!(!message.contains("run-1"));
            // Any other error names none.
            let plain = from_facade(&opentide::Error::Usage {
                code: "usage_invalid_value",
                message: "x".into(),
            });
            let args = plain.value(py).getattr("args").unwrap();
            let none: Vec<String> = args.get_item(8).unwrap().extract().unwrap();
            assert!(none.is_empty());
        });
    }
}
