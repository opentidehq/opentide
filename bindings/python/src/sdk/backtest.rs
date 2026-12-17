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

/// A whole number in `low..=high` from a Python int of any size: one out of
/// range, however large, is `usage_invalid_value`, never an `OverflowError`.
fn whole(
    name: &str,
    value: Option<&Bound<'_, PyAny>>,
    default: u64,
    low: u64,
    high: u64,
) -> PyResult<u64> {
    let Some(value) = value else {
        return Ok(default);
    };
    let range = || invalid(format!("{name}: not a whole number from {low} to {high}"));
    match value.extract::<i128>() {
        Ok(number) => u64::try_from(number)
            .ok()
            .filter(|n| (low..=high).contains(n))
            .ok_or_else(range),
        Err(error) if error.is_instance_of::<pyo3::exceptions::PyOverflowError>(value.py()) => {
            Err(range())
        }
        Err(error) => Err(error),
    }
}

/// A number from a Python int or float of any size: one too large for an
/// `f64` is `usage_invalid_value`, never an `OverflowError`.
fn real(name: &str, value: &Bound<'_, PyAny>) -> PyResult<f64> {
    match value.extract::<f64>() {
        Ok(number) => Ok(number),
        Err(error) if error.is_instance_of::<pyo3::exceptions::PyOverflowError>(value.py()) => {
            Err(invalid(format!("{name}: is too large a number")))
        }
        Err(error) => Err(error),
    }
}

/// A count already range-checked to `u32`.
fn narrow(value: u64) -> u32 {
    u32::try_from(value).unwrap_or(u32::MAX)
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
    max_queries_per_rule: Option<&Bound<'_, PyAny>>,
    phases: Option<&Bound<'_, PyAny>>,
    timeout: Option<&Bound<'_, PyAny>>,
    budget_daily_mean: Option<&Bound<'_, PyAny>>,
    budget_daily_peak: Option<&Bound<'_, PyAny>>,
    compiled: Option<String>,
    now: Option<&str>,
) -> PyResult<BacktestOptions> {
    let mut options = BacktestOptions::default()
        .max_queries_per_rule(narrow(whole(
            "max_queries_per_rule",
            max_queries_per_rule,
            200,
            1,
            u64::from(u32::MAX),
        )?))
        .phases(narrow(whole("phases", phases, 1, 1, u64::from(u32::MAX))?));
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
        let seconds = real("timeout", seconds)?;
        let duration = std::time::Duration::try_from_secs_f64(seconds)
            .map_err(|_| invalid(format!("timeout: {seconds} is not a number of seconds")))?;
        options = options.timeout(duration);
    }
    match (budget_daily_mean, budget_daily_peak) {
        (None, None) => {}
        (Some(mean), Some(peak)) => {
            let mean = real("budget_daily_mean", mean)?;
            let peak = whole("budget_daily_peak", Some(peak), 0, 0, u64::MAX)?;
            options = options.budget(BacktestBudget::new(mean, peak));
        }
        (Some(_), None) => {
            return Err(invalid(
                "budget_daily_mean: needs budget_daily_peak".to_owned(),
            ));
        }
        (None, Some(_)) => {
            return Err(invalid(
                "budget_daily_peak: needs budget_daily_mean".to_owned(),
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
#[pyo3(signature = (rule_yaml, platform, *, window=None, from_date=None, to_date=None, max_queries_per_rule=None, phases=None, now=None, path=None))]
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
    max_queries_per_rule: Option<&Bound<'_, PyAny>>,
    phases: Option<&Bound<'_, PyAny>>,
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

/// The names of the Datadog historical jobs this process created and has not
/// confirmed deleted, and of those that may remain on a tenant: what a
/// backtest dropped mid-cleanup (its task cancelled twice) tells its user.
#[pyfunction(name = "backtest_pending_jobs")]
pub fn pending_jobs() -> Vec<String> {
    backtest::pending_jobs()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The code and the message of the `SdkError` *error* is.
    fn code_and_message(py: Python<'_>, error: &PyErr) -> (String, String) {
        let args = error.value(py).getattr("args").unwrap();
        let item = |index: usize| -> String { args.get_item(index).unwrap().extract().unwrap() };
        (item(0), item(1))
    }

    /// A number from a Python int of any size is a count in its range, or
    /// `usage_invalid_value` naming the range: never the `OverflowError` of an
    /// int too big for the machine.
    #[test]
    fn a_whole_number_is_read_from_an_int_of_any_size_within_its_range() {
        Python::initialize();
        Python::attach(|py| {
            let int = |code: &std::ffi::CStr| py.eval(code, None, None).unwrap();
            let read = |value: Option<&Bound<'_, PyAny>>| whole("phases", value, 7, 2, 10);
            // Unset is the default, whatever the range.
            assert_eq!(read(None).unwrap(), 7);
            // The range's own ends are in it; one past each is not.
            assert_eq!(read(Some(&int(c"2"))).unwrap(), 2);
            assert_eq!(read(Some(&int(c"6"))).unwrap(), 6);
            assert_eq!(read(Some(&int(c"10"))).unwrap(), 10);
            for outside in [c"1", c"0", c"-1", c"11", c"2**63", c"2**64", c"-(2**63)"] {
                let error = read(Some(&int(outside))).unwrap_err();
                assert_eq!(
                    code_and_message(py, &error),
                    (
                        "usage_invalid_value".to_owned(),
                        "phases: not a whole number from 2 to 10".to_owned()
                    ),
                    "{outside:?}"
                );
            }
            // An int past i128 (and so past every machine integer) raises
            // `OverflowError` in Python's conversion: it is the same refusal.
            for huge in [c"2**200", c"-(2**200)", c"2**2000"] {
                let error = read(Some(&int(huge))).unwrap_err();
                assert!(
                    !error.is_instance_of::<pyo3::exceptions::PyOverflowError>(py),
                    "{huge:?}: {error}"
                );
                assert_eq!(
                    code_and_message(py, &error),
                    (
                        "usage_invalid_value".to_owned(),
                        "phases: not a whole number from 2 to 10".to_owned()
                    ),
                    "{huge:?}"
                );
            }
            // A value that is no number is Python's own error, not a range's.
            let text = py.eval(c"'x'", None, None).unwrap();
            let error = read(Some(&text)).unwrap_err();
            assert!(
                error.is_instance_of::<pyo3::exceptions::PyTypeError>(py),
                "{error}"
            );
        });
    }

    /// A number from a Python int or float is itself; an int too large for an
    /// `f64` is `usage_invalid_value` naming the option, never the
    /// `OverflowError` of the conversion; a value that is no number is
    /// Python's own error.
    #[test]
    fn a_real_number_too_large_for_a_float_is_a_usage_error() {
        Python::initialize();
        Python::attach(|py| {
            let value = |code: &std::ffi::CStr| py.eval(code, None, None).unwrap();
            assert_eq!(real("timeout", &value(c"1.5")).unwrap(), 1.5);
            assert_eq!(real("timeout", &value(c"7")).unwrap(), 7.0);
            assert_eq!(
                real("timeout", &value(c"2**1000")).unwrap(),
                2f64.powi(1000)
            );
            for huge in [c"2**1024", c"-(2**1024)", c"10**400"] {
                let error = real("budget_daily_mean", &value(huge)).unwrap_err();
                assert!(
                    !error.is_instance_of::<pyo3::exceptions::PyOverflowError>(py),
                    "{huge:?}: {error}"
                );
                assert_eq!(
                    code_and_message(py, &error),
                    (
                        "usage_invalid_value".to_owned(),
                        "budget_daily_mean: is too large a number".to_owned()
                    ),
                    "{huge:?}"
                );
            }
            let error = real("timeout", &value(c"'x'")).unwrap_err();
            assert!(
                error.is_instance_of::<pyo3::exceptions::PyTypeError>(py),
                "{error}"
            );
        });
    }

    /// `backtest_pending_jobs` is the facade's list: a Datadog historical
    /// job this process is creating is named from before its create is
    /// answered. The tenant here is a socket on loopback that takes every
    /// request and answers none, so the job stays pending for the test.
    #[test]
    fn the_pending_jobs_are_the_jobs_this_process_has_not_seen_deleted() {
        use opentide::connectors::{ConnectOptions, Connection, TenantConfig};
        use std::time::{Duration, Instant};

        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}/", listener.local_addr().unwrap());
        // Every connection is held open and never answered.
        std::thread::spawn(move || {
            let mut held = Vec::new();
            for stream in listener.incoming().flatten() {
                held.push(stream);
            }
        });
        assert_eq!(pending_jobs(), Vec::<String>::new());
        let tenant = TenantConfig::new(
            "datadog",
            "pending-jobs",
            [
                ("api_url", url),
                ("api_key", "$DD_API_KEY".to_owned()),
                ("app_key", "$DD_APP_KEY".to_owned()),
            ],
        )
        .with_native_jobs(true);
        let connection = Connection::open(
            &tenant,
            &ConnectOptions::default().environment([("DD_API_KEY", "api"), ("DD_APP_KEY", "app")]),
        )
        .unwrap();
        let rule = rule(
            "name: Impossible logins\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n  \
             schema: rule::1.1\nconfigurations:\n  datadog:\n    schema: platform::datadog::1.0\n    \
             status: PRODUCTION\n    queries:\n      - query: \"source:okta\"\n        \
             group_by: [\"@usr.name\"]\n    detection:\n      window: 5m\n    cases:\n      \
             - condition: \"a > 5\"\n        status: high\n",
            None,
        )
        .unwrap();
        let compiled = serde_json::json!({
            "name": "Impossible logins", "type": "log_detection", "isEnabled": true,
            "message": "alert", "tags": [],
            "queries": [{ "query": "source:okta", "name": "a", "aggregation": "count",
                          "groupByFields": ["@usr.name"] }],
            "cases": [{ "name": "c", "status": "high", "condition": "a > 5", "notifications": [] }],
            "options": { "evaluationWindow": 300, "keepAlive": 3600 },
            "groupSignalsBy": ["@usr.name"],
        });
        let options = BacktestOptions::default()
            .window(BacktestWindow::Days(3))
            .now("2026-12-04T01:00:00Z".parse().unwrap())
            .compiled(compiled.to_string());
        // Left running: it ends with the test's process.
        opentide::connectors::runtime()
            .unwrap()
            .spawn(async move { connection.backtest(&rule, &options).await });
        // The facade names the job once the create is sent; the binding's
        // list is then the facade's.
        let deadline = Instant::now() + Duration::from_secs(30);
        let pending = loop {
            let pending = backtest::pending_jobs();
            if !pending.is_empty() || Instant::now() > deadline {
                break pending;
            }
            std::thread::sleep(Duration::from_millis(10));
        };
        assert_eq!(pending.len(), 1, "{pending:?}");
        assert!(
            pending[0].starts_with("opentide backtest: Impossible logins ["),
            "{pending:?}"
        );
        assert_eq!(pending_jobs(), pending);
    }

    /// The count a range-checked `u64` narrows to is itself, up to `u32`'s
    /// largest, and that largest past it.
    #[test]
    fn a_count_narrows_to_itself_up_to_u32_max() {
        assert_eq!(narrow(0), 0);
        assert_eq!(narrow(7), 7);
        assert_eq!(narrow(u64::from(u32::MAX) - 1), u32::MAX - 1);
        assert_eq!(narrow(u64::from(u32::MAX)), u32::MAX);
        assert_eq!(narrow(u64::from(u32::MAX) + 1), u32::MAX);
        assert_eq!(narrow(u64::MAX), u32::MAX);
    }
}
