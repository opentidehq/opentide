//! `opentide backtest` (epic #3632, `specs/backtest.md`): the rules a change
//! touches (or the whole catalogue), each replayed on the tenants its release
//! would deploy it to over a past window, and the alerts counted, not the
//! rows. How a backtest reads is [`render`]; this module decides **which**
//! rules and tenants to measure.
//!
//! It runs the selection, the routing and the extraction of each rule's
//! schedule and alert model, then the planner and the executor measure each
//! rule on its tenants; `--plan` prints what would be measured with no tenant,
//! no credential and no network.
//!
//! | Module | Holds |
//! |---|---|
//! | [`select`] | `--changed`, `--all`, `--file`, `--uuid`: the rules to look at, with a changed rule's base |
//! | [`route`] | where each rule is measured: the tenants its release reaches, retired, inert, unrouted |
//! | [`config`] | `backtest.toml`, read and validated (exit 2 when it fails) |
//! | [`plan`] | the `--plan` document and its text |

use std::path::Path;

use opentide_compile::Owned;
use opentide_schema::configuration::backtest::BacktestConfig;
use opentide_schema::vocab::Vocabularies;

use super::result::ExitCode;
use super::slow_query::{self, Measured, SlowQuery};
use super::{Report, placement};
use crate::env::Env;
use crate::envelope::{Failure, code};

pub mod base;
pub mod cache;
pub mod calibrate;
pub mod config;
pub mod measure;
pub mod plan;
pub mod render;
pub mod report;
pub mod route;
pub mod select;
pub mod trusted;

/// The command path.
pub const COMMAND: &str = "backtest";

/// `--format`'s values.
pub const FORMATS: [&str; 4] = ["table", "json", "markdown", "sarif"];

/// `failure.code` of a run that could not measure yet.
pub const OPERATION_UNSUPPORTED: &str = "operation_unsupported";

/// The command's arguments, as the command line spells them.
#[derive(Clone, Debug, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each bool is one flag of the command line, as `--plan` and `--no-base` are"
)]
pub struct Args {
    /// `--platform`: only these platforms; every platform when empty.
    pub platforms: Vec<String>,
    /// `--tenant`: only these tenants (by name); never adds one.
    pub tenants: Vec<String>,
    /// `--changed`.
    pub changed: bool,
    /// `--all`.
    pub all: bool,
    /// `--file`.
    pub files: Vec<String>,
    /// `--uuid`.
    pub uuids: Vec<String>,
    /// `--window`: `14d`.
    pub window: Option<String>,
    /// `--from`: `YYYY-MM-DD`.
    pub from: Option<String>,
    /// `--to`: `YYYY-MM-DD`.
    pub to: Option<String>,
    /// `--phases`.
    pub phases: Option<String>,
    /// `--no-base`.
    pub no_base: bool,
    /// `--as-deployed`.
    pub as_deployed: bool,
    /// `--exclusions`: count what each exclusion of a rule removed.
    pub exclusions: bool,
    /// `--plan`.
    pub plan: bool,
    /// `--calibrate`.
    pub calibrate: bool,
    /// `--samples`.
    pub samples: Option<String>,
    /// `--format`.
    pub format: Option<String>,
    /// `--output`.
    pub output: Option<String>,
}

/// What the command reads besides its arguments.
pub struct Context<'a> {
    /// `--repo`.
    pub repo: Option<&'a str>,
    /// The environment.
    pub env: &'a Env,
    /// The working directory.
    pub cwd: &'a Path,
    /// `--proxy`.
    pub proxy: Option<&'a str>,
    /// The running opentide's version.
    pub version: &'a str,
    /// Whether Ctrl-C was pressed.
    pub interrupted: &'a (dyn Fn() -> bool + Sync),
    /// Now: the window ends at the last UTC midnight an hour before it, and an
    /// exception's expiry is read against its day. The host reads the clock
    /// once and passes it, so a test pins it.
    pub now: jiff::Timestamp,
}

/// Which rules a run looks at.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scope {
    /// `--changed`: the rules the change touches.
    Changed,
    /// `--all`: the whole catalogue.
    All,
    /// `--file` and `--uuid`: the rules they name.
    Named,
}

/// The arguments, checked: what the run does and over which window.
#[derive(Clone, Debug)]
pub struct Request {
    /// Which rules.
    pub scope: Scope,
    /// The window the run measures, or `None` for `[backtest] window`.
    pub window: WindowSpec,
    /// `--phases`.
    pub phases: u32,
    /// `--samples`.
    pub samples: u32,
    /// `--format`; `table` by default.
    pub format: render::Format,
}

pub use opentide_compile::backtest::{Window, WindowSpec};

/// A usage error: exit 2, naming the option.
fn usage(argument: &str, message: impl Into<String>, failure_code: &str) -> Report {
    let mut failure = Failure::new(failure_code, message);
    failure.argument = Some(argument.to_owned());
    Report::failed(COMMAND, ExitCode::Usage, failure)
}

/// `value` as a count of at least 1.
fn count(argument: &str, value: &str) -> Result<u32, Box<Report>> {
    match value.parse::<u32>() {
        Ok(count) if count >= 1 => Ok(count),
        _ => Err(Box::new(usage(
            argument,
            format!("{argument} must be a whole number of at least 1, not {value}"),
            code::USAGE_INVALID_VALUE,
        ))),
    }
}

/// The most grouping values `--samples` returns: the MCP tool's cap, so that
/// the command and the tool agree.
pub const MAX_SAMPLES: u32 = 20;

/// `value` as `--samples`: a count from 1 to [`MAX_SAMPLES`].
fn samples_count(value: &str) -> Result<u32, Box<Report>> {
    let samples = count("--samples", value)?;
    if samples > MAX_SAMPLES {
        return Err(Box::new(usage(
            "--samples",
            format!("--samples must be at most {MAX_SAMPLES}, not {value}"),
            code::USAGE_INVALID_VALUE,
        )));
    }
    Ok(samples)
}

/// `value` as a calendar day.
fn day(argument: &str, value: &str) -> Result<jiff::civil::Date, Box<Report>> {
    value.parse::<jiff::civil::Date>().map_err(|_| {
        Box::new(usage(
            argument,
            format!("{argument} must be a date as YYYY-MM-DD, not {value}"),
            code::USAGE_INVALID_VALUE,
        ))
    })
}

impl Args {
    /// The usage errors the arguments make on their own, before anything is
    /// read, and the request they are otherwise.
    ///
    /// # Errors
    ///
    /// The report of the usage error (exit 2).
    pub fn check(&self) -> Result<Request, Box<Report>> {
        let named = !self.files.is_empty() || !self.uuids.is_empty();
        if self.changed && named {
            return Err(Box::new(usage(
                "--changed",
                "--changed cannot be combined with --file or --uuid",
                code::USAGE_ERROR,
            )));
        }
        if self.all && (self.changed || named) {
            return Err(Box::new(usage(
                "--all",
                "--all cannot be combined with --changed, --file or --uuid",
                code::USAGE_ERROR,
            )));
        }
        if self.calibrate {
            self.check_calibrate()?;
        }
        let scope = if self.changed {
            Scope::Changed
        } else if self.all || (self.calibrate && !named) {
            Scope::All
        } else if named {
            Scope::Named
        } else {
            return Err(Box::new(usage(
                "--changed",
                "Name what to measure: --changed, --all, --file or --uuid",
                code::USAGE_MISSING_OPTION,
            )));
        };
        let format = match self.format.as_deref() {
            None => render::Format::Table,
            Some(text) => render::Format::parse(text).ok_or_else(|| {
                Box::new(Report::usage(
                    COMMAND,
                    format!("--format must be one of {}, not {text}", FORMATS.join(", ")),
                    code::USAGE_INVALID_CHOICE,
                    "--format",
                    Some(text),
                    &FORMATS,
                ))
            })?,
        };
        if self.calibrate
            && !matches!(
                format,
                render::Format::Table | render::Format::Json | render::Format::Markdown
            )
        {
            return Err(Box::new(usage(
                "--format",
                format!(
                    "--calibrate prints a table, json or markdown, not {}",
                    format.name()
                ),
                code::USAGE_INVALID_CHOICE,
            )));
        }
        if self.plan && !matches!(format, render::Format::Table | render::Format::Json) {
            return Err(Box::new(usage(
                "--format",
                format!("--plan prints a table or json, not {}", format.name()),
                code::USAGE_INVALID_CHOICE,
            )));
        }
        // Markdown and SARIF never carry the keys, so the run does not tally
        // them for those formats.
        let samples = self.samples.as_deref().map_or(Ok(0), samples_count)?;
        Ok(Request {
            scope,
            window: self.window_spec()?,
            phases: self
                .phases
                .as_deref()
                .map_or(Ok(1), |value| count("--phases", value))?,
            samples: if matches!(format, render::Format::Markdown | render::Format::Sarif) {
                0
            } else {
                samples
            },
            format,
        })
    }

    /// The usage errors of `--calibrate` with the other arguments: it is a
    /// report over the catalogue (or the rules named), so a change, a plan,
    /// a base, entity samples and a phase count have no meaning with it.
    fn check_calibrate(&self) -> Result<(), Box<Report>> {
        let refuse = |option: &str, with: &str| {
            Err(Box::new(usage(
                option,
                format!("{option} cannot be combined with {with}"),
                code::USAGE_ERROR,
            )))
        };
        if self.changed {
            return refuse(
                "--calibrate",
                "--changed: it reads the deployed rules, not a change",
            );
        }
        if self.plan {
            return refuse("--calibrate", "--plan");
        }
        if self.no_base {
            return refuse("--calibrate", "--no-base: it measures no base");
        }
        if self.samples.is_some() {
            return refuse(
                "--calibrate",
                "--samples: a calibration reports counts only",
            );
        }
        if self.exclusions {
            return refuse(
                "--calibrate",
                "--exclusions: a calibration compares the rule as deployed",
            );
        }
        if self.phases.is_some() {
            return refuse(
                "--calibrate",
                "--phases: it replays the deployed schedule once",
            );
        }
        Ok(())
    }

    /// `--window`, or `--from` with `--to`.
    fn window_spec(&self) -> Result<WindowSpec, Box<Report>> {
        match (&self.window, &self.from, &self.to) {
            (Some(_), Some(_), _) | (Some(_), _, Some(_)) => Err(Box::new(usage(
                "--window",
                "--window cannot be combined with --from or --to",
                code::USAGE_ERROR,
            ))),
            (None, Some(from), Some(to)) => {
                Ok(WindowSpec::Between(day("--from", from)?, day("--to", to)?))
            }
            (None, Some(_), None) => Err(Box::new(usage(
                "--from",
                "--from needs --to",
                code::USAGE_MISSING_OPTION,
            ))),
            (None, None, Some(_)) => Err(Box::new(usage(
                "--to",
                "--to needs --from",
                code::USAGE_MISSING_OPTION,
            ))),
            (Some(text), None, None) => {
                opentide_schema::configuration::backtest::Window::parse(text)
                    .map(|days| WindowSpec::Days(Some(days.0)))
                    .ok_or_else(|| {
                        Box::new(usage(
                            "--window",
                            format!(
                                "--window must be whole days from 1d to {}d, like 14d, not {text}",
                                opentide_schema::configuration::backtest::MAX_WINDOW_DAYS
                            ),
                            code::USAGE_INVALID_VALUE,
                        ))
                    })
            }
            (None, None, None) => Ok(WindowSpec::Days(None)),
        }
    }
}

/// Runs `opentide backtest`, each platform through the built-in backtesters.
pub fn run(args: &Args, cx: &Context<'_>) -> Report {
    let environment = opentide_connectors::Environment::from_pairs(cx.env.iter());
    run_with(args, cx, &opentide_connectors::builtin_with(&environment))
}

/// [`run`] with the platforms of `registry` (a test's scripted ones).
pub fn run_with(args: &Args, cx: &Context<'_>, registry: &opentide_connectors::Registry) -> Report {
    match run_inner(args, cx, registry) {
        Ok(report) | Err(report) => *report,
    }
}

fn run_inner(
    args: &Args,
    cx: &Context<'_>,
    registry: &opentide_connectors::Registry,
) -> Result<Box<Report>, Box<Report>> {
    let request = args.check()?;
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    let head = super::open_for(COMMAND, options.clone())?;
    let mut selected = match select::select(args, &request, &head, cx) {
        Ok(selected) => selected,
        Err(report) => {
            crate::app::release(head);
            return Err(report);
        }
    };
    // With `--changed`, the configuration is the base's: budgets, exceptions,
    // tenants and modifiers (`specs/backtest.md`, Layers and trust). The
    // rules stay the head's.
    let from_base = selected.trusted.is_some();
    let workspace = match selected.trusted.take() {
        Some(files) => {
            let view = trusted::Trusted::new(head.root(), files);
            let opened = super::open_for_fs(COMMAND, options, std::sync::Arc::new(view));
            crate::app::release(head);
            opened?
        }
        None => head,
    };
    let loaded = load(&workspace, from_base, cx);
    let result = loaded.and_then(|(owned, config)| {
        let window = request
            .window
            .window(cx.now, config.backtest.window_days)
            .map_err(|message| Box::new(usage("--from", message, code::USAGE_INVALID_VALUE)))?;
        route::check_tenants(args, &owned)?;
        if args.calibrate {
            let mut report = calibrate::run(
                args, &request, &window, &config, &workspace, &owned, &selected, registry, cx,
            )?;
            report.warnings.splice(0..0, selected.warnings.clone());
            return Ok(Box::new(report));
        }
        let routed = route::route(args, &workspace, &owned, &selected.rules);
        if args.plan {
            let mut report = plan::report(args, &request, &window, &selected, &routed, cx);
            report.warnings.splice(0..0, selected.warnings.clone());
            return Ok(Box::new(report));
        }
        let mut report = run_measure(
            args, &request, &window, &config, &workspace, &owned, &selected, &routed, registry, cx,
        )?;
        report.warnings.splice(0..0, selected.warnings.clone());
        Ok(Box::new(report))
    });
    crate::app::release(workspace);
    result
}

/// The budget of each entry and the measurements, as a report.
// unproved(pending #5281)
#[expect(
    clippy::too_many_arguments,
    reason = "what one run reads, each part once"
)]
fn run_measure(
    args: &Args,
    request: &Request,
    window: &Window,
    config: &BacktestConfig,
    workspace: &opentide_workspace::Workspace,
    owned: &Owned,
    selected: &select::Selected,
    routed: &route::Routed,
    registry: &opentide_connectors::Registry,
    cx: &Context<'_>,
) -> Result<Report, Box<Report>> {
    use opentide_compile::backtest::budget::resolve;
    let today = jiff::tz::Offset::UTC.to_datetime(cx.now).date();
    let mut budgets = Vec::new();
    for entry in &routed.entries {
        let facts = selected
            .rules
            .get(entry.candidate)
            .and_then(select::Candidate::rule)
            .map(|rule| measure::facts(entry, rule))
            .ok_or_else(|| Box::new(Report::error(COMMAND, "a selected rule has no document")))?;
        budgets.push(resolve(config, &facts, today));
    }
    let environment = opentide_connectors::Environment::from_pairs(cx.env.iter());
    let cache = cache::DirCache::of(workspace.root());
    let cancel = tokio_util::sync::CancellationToken::new();
    let shared = measure::Shared {
        args,
        request,
        window,
        config,
        owned,
        workspace,
        registry,
        environment: &environment,
        cache: &cache,
        selected,
        proxy: cx.proxy,
        now: cx.now,
        deadline: Some(std::time::Instant::now() + config.backtest.timeout),
        cancel: &cancel,
    };
    let work = async {
        Ok::<_, opentide_connectors::ConnectorError>(
            measure::all(&shared, &routed.entries, &budgets).await,
        )
    };
    // Not dropped on a press: the executors see the cancel and each runs its
    // platform's cleanup (a Datadog job's cancel and delete) before it answers.
    let ran = opentide_connectors::runtime::block_on(super::interrupt::watched_to_settle(
        work,
        &cancel,
        cx.interrupted,
    ));
    // A press of Ctrl-C cancels the executors, which answer with what they had:
    // that is no result to report, and the run is not a pass.
    if (cx.interrupted)() {
        return Err(Box::new(Report::failed(
            COMMAND,
            ExitCode::Usage,
            Failure::new("interrupted", "interrupted"),
        )));
    }
    let results = match ran {
        Ok(Ok(results)) => results,
        Ok(Err(_)) => {
            return Err(Box::new(Report::failed(
                COMMAND,
                ExitCode::Usage,
                Failure::new("interrupted", "interrupted"),
            )));
        }
        Err(error) => return Err(Box::new(Report::error(COMMAND, error.to_string()))),
    };
    let missing = samples_missing(request.samples, &results);
    let lints = slow_queries(workspace, selected, &routed.entries, &results);
    let mut report = report::report(
        args,
        request,
        window,
        results,
        lints,
        secrets(owned, routed, &environment),
        config.backtest.max_exception_days,
        cx,
    );
    report.warnings.extend(missing);
    Ok(report)
}

/// The `query_slow_measured` findings of `results`, which are those of
/// `entries` in their order: a run of the rule that the platform says took
/// longer than the team's `max_runtime`.
// unproved(pending #5281)
fn slow_queries(
    workspace: &opentide_workspace::Workspace,
    selected: &select::Selected,
    entries: &[route::Entry],
    results: &[opentide_compile::backtest::BacktestResult],
) -> Vec<SlowQuery> {
    let Some(budget) = slow_query::budget(workspace) else {
        return Vec::new();
    };
    entries
        .iter()
        .zip(results)
        .filter_map(|(entry, result)| {
            let platform = result.platform.as_str();
            let rule = selected.rules.get(entry.candidate)?.rule()?;
            budget.finding(&Measured {
                path: result.rule.path.clone(),
                line: super::validate_live::query_line(rule, platform),
                uuid: Some(result.rule.uuid.clone()),
                name: result.rule.name.clone(),
                platform: platform.to_owned(),
                in_block: true,
                tenant: result.tenant.clone(),
                run_time: result.measurement.slowest_run?,
            })
        })
        .collect()
}

/// The warnings of a run that asked for grouping keys (`--samples N`) and
/// measured a result that has none: `samples` stays absent from it, never an
/// empty list that reads as "no values", and this says why. A result that was
/// not measured (skipped, unsupported, unreachable) has no keys to give and
/// says nothing here.
pub fn samples_missing(
    samples: u32,
    results: &[opentide_compile::backtest::BacktestResult],
) -> Vec<String> {
    if samples == 0 {
        return Vec::new();
    }
    results
        .iter()
        .filter(|result| result.measurement.fidelity.is_some() && result.samples.is_empty())
        .filter_map(|result| {
            let why = match result.measurement.plan {
                Some(opentide_compile::backtest::PlanKind::Native) => {
                    "the platform's own backtest returns no grouping keys"
                }
                _ if result.measurement.interval.is_some() => {
                    "the result is extrapolated from a sample of runs"
                }
                _ if !result.measurement.grouped => "the rule's alerts are not grouped by a column",
                // A grouped rule that raised no alert has no value to list:
                // an empty list, which is the answer.
                _ => return None,
            };
            Some(format!(
                "--samples: no grouping keys for {} on {}: {why}",
                result.rule.name, result.tenant
            ))
        })
        .collect()
}

/// The values of the variables the measured tenants' setups name, which no
/// report may print.
fn secrets(
    owned: &Owned,
    routed: &route::Routed,
    environment: &opentide_connectors::Environment,
) -> Vec<String> {
    let mut values: Vec<String> = Vec::new();
    for entry in &routed.entries {
        let key = opentide_schema::platforms::PlatformKey::from(entry.platform);
        for table in opentide_compile::plan::tenants(&owned.config, &key) {
            if table.name != entry.tenant {
                continue;
            }
            for setup in [&table.setup, &table.backtest] {
                for value in setup
                    .as_object()
                    .into_iter()
                    .flat_map(|object| object.values())
                {
                    if let Some(variable) = value
                        .as_str()
                        .and_then(opentide_workspace::info::env_reference)
                        && let Some(secret) = environment.raw(variable)
                        && !secret.is_empty()
                        && !values.contains(&secret.to_owned())
                    {
                        values.push(secret.to_owned());
                    }
                }
            }
        }
    }
    values
}

/// What the workspace owns and its `backtest.toml`, or the report of why the
/// run cannot start (a configuration that does not load, a file that fails
/// validation: exit 2, before anything is read from a tenant).
fn load(
    workspace: &opentide_workspace::Workspace,
    from_base: bool,
    cx: &Context<'_>,
) -> Result<(Owned, BacktestConfig), Box<Report>> {
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .map_err(|error| {
        // The user may have corrected the file here already.
        let message = if from_base {
            format!(
                "the base commit's configuration, which --changed uses, has an error: {error}. \
                 Merge its correction first"
            )
        } else {
            error.to_string()
        };
        Box::new(Report::failed(
            COMMAND,
            ExitCode::Usage,
            Failure::new(error.code(), message),
        ))
    })?;
    // One date for the run: the plan's queries and the compiled rule leave out
    // the same expired exclusions.
    let owned = owned.with_today(opentide_compile::exclusions::day(cx.now));
    let config = config::load(workspace, cx.now)?;
    Ok((owned, config))
}
