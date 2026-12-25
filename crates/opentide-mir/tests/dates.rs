//! Verus: out of scope (rule 1): tests.

#![expect(
    clippy::unwrap_used,
    reason = "a zone that does not load fails the test"
)]

use opentide_mir::{Clocks, clock_of, date_diff, date_part, fixed_zone};
use opentide_semantics::words::{DateCount, DatePart, DateUnit};

/// The clocks of a zone.
fn clocks(zone: &str) -> Clocks {
    clock_of(zone).unwrap()
}

const DAY: i64 = 86_400_000_000_000;

#[test]
fn units_passed_and_boundaries_crossed_differ() {
    // 1970-01-01T23:00 to 1970-01-02T01:00: two hours, one midnight.
    let (a, b) = (DAY / 24 * 23, DAY / 24 * 25);
    assert_eq!(
        date_diff(a, b, DateUnit::Day, DateCount::Elapsed, &clocks("UTC")),
        0
    );
    assert_eq!(
        date_diff(a, b, DateUnit::Day, DateCount::Boundaries, &clocks("UTC")),
        1
    );
    assert_eq!(
        date_diff(b, a, DateUnit::Day, DateCount::Boundaries, &clocks("UTC")),
        -1
    );
    assert_eq!(
        date_diff(b, a, DateUnit::Hour, DateCount::Elapsed, &clocks("UTC")),
        -2
    );
}

#[test]
fn a_week_starts_on_monday() {
    // 1970-01-04 was a Sunday.
    let (sunday, monday) = (3 * DAY, 4 * DAY);
    assert_eq!(
        date_diff(
            sunday,
            monday,
            DateUnit::Week,
            DateCount::Boundaries,
            &clocks("UTC")
        ),
        1
    );
    assert_eq!(
        date_diff(
            monday,
            10 * DAY,
            DateUnit::Week,
            DateCount::Boundaries,
            &clocks("UTC")
        ),
        0
    );
    assert_eq!(date_part(sunday, DatePart::Weekday, &clocks("UTC")), 7);
    assert_eq!(date_part(monday, DatePart::Weekday, &clocks("UTC")), 1);
}

#[test]
fn months_and_years_wait_for_the_day() {
    // 1970-01-31 to 1970-02-28 and to 1970-03-31.
    let from = 30 * DAY;
    assert_eq!(
        date_diff(
            from,
            58 * DAY,
            DateUnit::Month,
            DateCount::Elapsed,
            &clocks("UTC")
        ),
        0
    );
    assert_eq!(
        date_diff(
            from,
            58 * DAY,
            DateUnit::Month,
            DateCount::Boundaries,
            &clocks("UTC")
        ),
        1
    );
    assert_eq!(
        date_diff(
            from,
            89 * DAY,
            DateUnit::Month,
            DateCount::Elapsed,
            &clocks("UTC")
        ),
        2
    );
    // 1969-12-31 to 1970-01-01.
    assert_eq!(
        date_diff(
            -DAY,
            0,
            DateUnit::Year,
            DateCount::Boundaries,
            &clocks("UTC")
        ),
        1
    );
    assert_eq!(
        date_diff(-DAY, 0, DateUnit::Year, DateCount::Elapsed, &clocks("UTC")),
        0
    );
}

#[test]
fn the_parts_of_a_leap_day_and_of_the_ends() {
    // 2024-02-29T12:34:56Z.
    let at = 1_709_210_096_000_000_000;
    let of = |part| date_part(at, part, &clocks("UTC"));
    assert_eq!(
        [
            of(DatePart::Year),
            of(DatePart::Month),
            of(DatePart::Day),
            of(DatePart::Hour),
            of(DatePart::Minute),
            of(DatePart::Second),
            of(DatePart::Weekday),
            of(DatePart::Yearday),
        ],
        [2024, 2, 29, 12, 34, 56, 4, 60]
    );
    assert_eq!(date_part(i64::MIN, DatePart::Year, &clocks("UTC")), 1677);
    assert_eq!(date_part(i64::MAX, DatePart::Year, &clocks("UTC")), 2262);
    assert_eq!(
        date_diff(
            i64::MIN,
            i64::MAX,
            DateUnit::Second,
            DateCount::Elapsed,
            &clocks("UTC")
        ),
        18_446_744_073
    );
}

#[test]
fn a_fixed_offset_moves_the_clock() {
    let zones = [
        ("UTC", Some(0)),
        ("+00:00", Some(0)),
        ("+08:00", Some(8 * 3600)),
        ("-05:30", Some(-19_800)),
        ("+23:59", Some(86_340)),
        ("+24:00", None),
        ("+08:60", None),
        ("+0800", None),
        ("08:00", None),
        ("+8:00", None),
        ("Asia/Singapore", None),
    ];
    for (zone, ahead) in zones {
        assert_eq!(fixed_zone(zone), ahead, "{zone}");
    }
    let at = 20 * 3600 * 1_000_000_000;
    assert_eq!(date_part(at, DatePart::Day, &clocks("+08:00")), 2);
    assert_eq!(date_part(at, DatePart::Hour, &clocks("+08:00")), 4);
    assert_eq!(date_part(0, DatePart::Year, &clocks("-01:00")), 1969);
    let day = |zone: &str| date_diff(0, at, DateUnit::Day, DateCount::Boundaries, &clocks(zone));
    assert_eq!((day("UTC"), day("+08:00")), (0, 1));
}
