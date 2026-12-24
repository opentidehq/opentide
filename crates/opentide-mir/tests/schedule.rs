//! The times and the hours of a rule: what a schedule may hold, and what it
//! may not, beside the specification's fixtures.
//!
//! Verus: out of scope (rule 1): tests

use opentide_mir::{Checked, Days, MonthDay, Timing, read};
use opentide_semantics::words::Grammar;

/// A module whose alert level has this schedule and these hours.
fn module(schedule: &str, active: &str) -> String {
    format!(
        r#"{{"mir": "1.0", "language": "test", "profile": "test/1",
            "plans": {{"main": {{"node": "source", "name": "events"}}}},
            "alert": {{"schedule": {schedule}, "unit": "run"{active}}}}}"#
    )
}

fn checked(schedule: &str, active: &str) -> Option<Checked> {
    read(&module(schedule, active)).ok()
}

#[test]
fn a_calendar_keeps_its_text_and_its_start_is_a_time_on_a_clock() {
    let found = checked(
        r#"{"times": [{"in": "rrule", "text": "FREQ=DAILY", "zone": "Asia/Singapore",
            "start": "1970-01-02T00:00:00"}], "lookback": "1d"}"#,
        "",
    )
    .unwrap();
    let alert = found.module().alert.as_ref().unwrap();
    let Timing::Times(times) = &alert.schedule.timing else {
        panic!("the schedule is no calendar");
    };
    assert!(matches!(times[0].grammar, Grammar::Rrule));
    assert_eq!(times[0].text, "FREQ=DAILY");
    assert_eq!(times[0].start, Some(86_400_000_000_000));
}

#[test]
fn times_that_no_clock_shows_are_refused() {
    let start = |at: &str| {
        let calendar = format!(
            r#"{{"times": [{{"in": "rrule", "text": "x", "zone": "UTC", "start": "{at}"}}], "lookback": "1d"}}"#
        );
        checked(&calendar, "").is_some()
    };
    assert!(start("2024-02-29T23:59:59"));
    for at in [
        "2023-02-29T00:00:00",
        "2024-01-01T24:00:00",
        "2024-01-01T00:00:00Z",
        "2024-01-01 00:00:00",
        "2024-01-01T00:00",
    ] {
        assert!(!start(at), "{at}");
    }
    let begins = |at: &str| {
        let schedule = format!(r#"{{"every": "5m", "lookback": "5m", "begins": "{at}"}}"#);
        checked(&schedule, "").is_some()
    };
    assert!(begins("2024-01-01T00:00:00Z"));
    assert!(begins("2024-01-01T00:00:00.5Z"));
    for at in [
        "2024-01-01T00:00:00",
        "2024-01-01T00:00:00+01:00",
        "2024-13-01T00:00:00Z",
    ] {
        assert!(!begins(at), "{at}");
    }
}

#[test]
fn hours_start_on_days_of_the_week_or_of_the_month() {
    let hours = |days: &str| {
        let active =
            format!(r#", "active": [{{{days}, "from": "09:00", "to": "17:00", "zone": "UTC"}}]"#);
        checked(r#"{"every": "5m", "lookback": "5m"}"#, &active)
    };
    let found = hours(r#""dates": [1, 31, "last"]"#).unwrap();
    assert!(matches!(
        &found.module().alert.as_ref().unwrap().active.as_ref().unwrap()[0].days,
        Days::OfMonth(of) if matches!(of[..], [MonthDay::Nth(1), MonthDay::Nth(31), MonthDay::Last])
    ));
    assert!(hours(r#""days": [1, 7]"#).is_some());
    for days in [
        r#""days": [8]"#,
        r#""dates": [0]"#,
        r#""dates": [32]"#,
        r#""dates": []"#,
        r#""dates": ["first"]"#,
    ] {
        assert!(hours(days).is_none(), "{days}");
    }
}
