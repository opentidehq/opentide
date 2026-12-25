//! `setup ci --exclusions` and its options: what the flags give over what the
//! existing pipeline records, and what is refused (configuration 1.0,
//! "Exclusions options").
//!
//! Verus: out of scope (rule 3): a handful of flags, checked and kept, held row by row by tests.

use opentide_compile::ci;
use opentide_schema::configuration::backtest::{MAX_WINDOW_DAYS, Window};

use super::{CiArgs, Report, bad_parameter, generated, repr};

/// The `--exclusions-*` options as the command line gave them: what is not
/// given keeps the existing pipeline's (its header records each).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ExclusionsFlags {
    /// `--exclusions-schedule`.
    pub schedule: Option<String>,
    /// `--exclusions-rearm/--no-exclusions-rearm`.
    pub rearm: Option<bool>,
    /// `--exclusions-pr/--no-exclusions-pr`.
    pub pr: Option<bool>,
    /// `--exclusions-issue/--no-exclusions-issue`.
    pub issue: Option<bool>,
    /// `--exclusions-unused`.
    pub unused: Option<String>,
}

impl ExclusionsFlags {
    /// The spellings of the flags that were given.
    pub(crate) fn given(&self) -> Vec<&'static str> {
        let mut given = Vec::new();
        if self.schedule.is_some() {
            given.push("--exclusions-schedule");
        }
        for (value, on, off) in [
            (self.rearm, "--exclusions-rearm", "--no-exclusions-rearm"),
            (self.pr, "--exclusions-pr", "--no-exclusions-pr"),
            (self.issue, "--exclusions-issue", "--no-exclusions-issue"),
        ] {
            match value {
                Some(true) => given.push(on),
                Some(false) => given.push(off),
                None => {}
            }
        }
        if self.unused.is_some() {
            given.push("--exclusions-unused");
        }
        given
    }
}

/// The usage error of a schedule that is not a five-field cron, or of a window
/// that is not one.
pub(super) fn check(flags: &ExclusionsFlags) -> Result<(), Box<Report>> {
    if let Some(cron) = &flags.schedule
        && let Err(reason) = ci::validate_cron(cron)
    {
        return Err(bad_parameter(
            &format!("{} is not a schedule: {reason}", repr(cron)),
            &["--exclusions-schedule"],
            Some("--exclusions-schedule"),
        ));
    }
    if let Some(window) = &flags.unused
        && Window::parse(window).is_none()
    {
        return Err(bad_parameter(
            &format!(
                "{} is not a window: give whole days from 1d to {MAX_WINDOW_DAYS}d, such as 30d",
                repr(window)
            ),
            &["--exclusions-unused"],
            Some("--exclusions-unused"),
        ));
    }
    Ok(())
}

/// Sets `options.exclusions` and its options from `args` over what the
/// existing pipeline records (`warnings` says what is kept). An
/// `--exclusions-*` option with no job is a usage error.
pub(super) fn apply(
    options: &mut ci::Options,
    args: &CiArgs,
    pipeline: &str,
    before: &Result<Option<String>, String>,
    warnings: &mut Vec<String>,
) -> Result<(), Box<Report>> {
    let old = match before {
        Ok(Some(old)) if generated(old) && ci::exclusions(old) => Some(old.as_str()),
        _ => None,
    };
    options.exclusions = args.exclusions.unwrap_or(old.is_some());
    let flags = &args.exclusions_flags;
    let given = flags.given();
    if !options.exclusions {
        if let Some(first) = given.first().copied() {
            return Err(bad_parameter(
                &format!("{first} sets the nightly exclusions job: give --exclusions with it"),
                &[first],
                Some(first),
            ));
        }
        return Ok(());
    }
    let recorded = old.map(ci::exclusions_options).unwrap_or_default();
    let mut job = recorded.clone();
    if let Some(cron) = &flags.schedule {
        job.schedule = ci::validate_cron(cron).unwrap_or_else(|_| cron.clone());
    }
    job.rearm = flags.rearm.unwrap_or(job.rearm);
    job.pr = flags.pr.unwrap_or(job.pr);
    job.issue = flags.issue.unwrap_or(job.issue);
    job.unused = flags.unused.clone().or(job.unused);
    if job.unused.is_some() && !job.rearm {
        let flag = if flags.unused.is_some() {
            "--exclusions-unused"
        } else {
            "--no-exclusions-rearm"
        };
        return Err(bad_parameter(
            "the job needs its tenant credentials to measure what the exclusions removed: give --exclusions-unused or --no-exclusions-rearm, not both (--no-exclusions and then --exclusions starts over)",
            &[flag],
            Some(flag),
        ));
    }
    if old.is_some() && args.exclusions.is_none() {
        warnings.push(format!(
            "keeping --exclusions from {pipeline}: the nightly exclusions job stays; pass --no-exclusions to turn it off"
        ));
    }
    // What stays from the pipeline and no flag named.
    let kept = ci::exclusions_flags(&ci::ExclusionsOptions {
        schedule: if flags.schedule.is_some() {
            ci::EXCLUSIONS_CRON.to_owned()
        } else {
            recorded.schedule.clone()
        },
        rearm: flags.rearm.is_some() || recorded.rearm,
        pr: flags.pr.is_some() || recorded.pr,
        issue: flags.issue.is_some() || recorded.issue,
        unused: recorded.unused.filter(|_| flags.unused.is_none()),
    });
    if !kept.is_empty() {
        warnings.push(format!(
            "keeping{kept} from {pipeline}: the nightly exclusions job keeps these options; pass the flag again to change one, or --no-exclusions and then --exclusions to start over"
        ));
    }
    if job.rearm {
        warnings.push(
            "a required reviewer on the production environment makes a person approve each run of the nightly exclusions job: an expired exclusion keeps applying until they do"
                .to_owned(),
        );
    }
    options.exclusions_options = job;
    Ok(())
}
