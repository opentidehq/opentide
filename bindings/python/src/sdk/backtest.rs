//! The facade's backtest (feature `connectors`; #3664): `plan`, offline, and
//! the options `Connection.backtest` takes. Both resolve to the document as
//! JSON text, which `opentide/backtest.py` parses into typed results; the
//! result model is the command's, never a PyO3 class per field (ADR 0018).

use opentide::backtest::{
    self, BacktestBudget, BacktestOptions, BacktestWindow, Date, Rule, Timestamp,
};
use pyo3::prelude::*;

use super::{failure, from_facade};

/// A value the facade cannot take: `usage_invalid_value`.
fn invalid(message: String) -> PyErr {
    failure("usage_invalid_value", message)
}

/// The rule *yaml* holds, read from the file *path* when it came from one.
pub fn rule(yaml: &str, path: Option<&str>) -> PyResult<Rule> {
    let rule = Rule::from_yaml(yaml).map_err(|error| from_facade(&error))?;
    Ok(match path {
        Some(path) => rule.with_path(path),
        None => rule,
    })
}

/// A count of at least 0 that fits `u32`: a negative or a huge one is
/// `usage_invalid_value`, never an `OverflowError`.
fn count(name: &str, value: i64) -> PyResult<u32> {
    u32::try_from(value)
        .map_err(|_| invalid(format!("{name}: {value} is not a whole number from 0 up")))
}

/// A calendar day, `YYYY-MM-DD`.
fn day(name: &str, text: &str) -> PyResult<Date> {
    text.parse::<Date>()
        .map_err(|_| invalid(format!("{name}: {text} is not a date as YYYY-MM-DD")))
}

/// The options the keywords of `plan` and `Connection.backtest` name.
#[expect(
    clippy::too_many_arguments,
    reason = "the options' fields, one keyword each, as the facade has them"
)]
pub fn options(
    window: Option<&str>,
    from_date: Option<&str>,
    to_date: Option<&str>,
    max_queries_per_rule: i64,
    phases: i64,
    timeout: Option<f64>,
    budget_daily_mean: Option<f64>,
    budget_daily_peak: Option<i64>,
    compiled: Option<String>,
    now: Option<&str>,
) -> PyResult<BacktestOptions> {
    let mut options = BacktestOptions::default()
        .max_queries_per_rule(count("max_queries_per_rule", max_queries_per_rule)?)
        .phases(count("phases", phases)?);
    options = match (window, from_date, to_date) {
        (Some(_), Some(_), _) | (Some(_), _, Some(_)) => {
            return Err(invalid(
                "window: cannot be combined with from_date or to_date".to_owned(),
            ));
        }
        (None, Some(from), Some(to)) => options.window(BacktestWindow::Between(
            day("from_date", from)?,
            day("to_date", to)?,
        )),
        (None, Some(_), None) => return Err(invalid("from_date: needs to_date".to_owned())),
        (None, None, Some(_)) => return Err(invalid("to_date: needs from_date".to_owned())),
        (Some(text), None, None) => {
            options.window(BacktestWindow::parse(text).map_err(|error| from_facade(&error))?)
        }
        (None, None, None) => options,
    };
    if let Some(seconds) = timeout {
        let duration = std::time::Duration::try_from_secs_f64(seconds)
            .map_err(|_| invalid(format!("timeout: {seconds} is not a number of seconds")))?;
        options = options.timeout(duration);
    }
    match (budget_daily_mean, budget_daily_peak) {
        (None, None) => {}
        (Some(mean), Some(peak)) => {
            let peak = u64::try_from(peak).map_err(|_| {
                invalid(format!(
                    "budget_daily_peak: {peak} is not a whole number from 0 up"
                ))
            })?;
            options = options.budget(BacktestBudget::new(mean, peak));
        }
        (Some(_), None) => {
            return Err(invalid(
                "budget_daily_peak: needs budget_daily_mean's partner".to_owned(),
            ));
        }
        (None, Some(_)) => {
            return Err(invalid(
                "budget_daily_mean: needs budget_daily_peak's partner".to_owned(),
            ));
        }
    }
    if let Some(compiled) = compiled {
        options = options.compiled(compiled);
    }
    if let Some(text) = now {
        let instant = text
            .parse::<Timestamp>()
            .map_err(|_| invalid(format!("now: {text} is not an RFC 3339 instant")))?;
        options = options.now(instant);
    }
    Ok(options)
}

/// How *rule* (a rule document, YAML text) would be measured on *platform*,
/// offline: no tenant, no credential, no network. The plan's document as
/// JSON text. A platform with no backtest raises `operation_unsupported`; a
/// part of the backtest that is not filled in yet raises `not_modelled`.
#[pyfunction(name = "backtest_plan")]
#[pyo3(signature = (rule_yaml, platform, *, window=None, from_date=None, to_date=None, max_queries_per_rule=200, phases=1, now=None, path=None))]
#[expect(
    clippy::too_many_arguments,
    reason = "the options' fields, one keyword each, as the facade has them"
)]
pub fn plan(
    py: Python<'_>,
    rule_yaml: &str,
    platform: &str,
    window: Option<&str>,
    from_date: Option<&str>,
    to_date: Option<&str>,
    max_queries_per_rule: i64,
    phases: i64,
    now: Option<&str>,
    path: Option<&str>,
) -> PyResult<String> {
    let rule = rule(rule_yaml, path)?;
    let options = options(
        window,
        from_date,
        to_date,
        max_queries_per_rule,
        phases,
        None,
        None,
        None,
        None,
        now,
    )?;
    let platform = platform.to_owned();
    let planned = py
        .detach(|| backtest::plan(&rule, &platform, &options))
        .map_err(|error| from_facade(&error))?;
    Ok(planned.as_json().to_text())
}
