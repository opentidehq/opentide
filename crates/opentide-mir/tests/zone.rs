//! Zones and dates in a format, as another reader has them. The proof says that
//! the code is the definition; these say that the definition reads the time
//! zone database as jiff does.
//!
//! Verus: out of scope (rule 1): tests

#![expect(
    clippy::unwrap_used,
    reason = "a zone that does not load fails the test"
)]

use jiff::Timestamp;
use jiff::civil::DateTime;
use jiff::tz::{Disambiguation, TimeZone};
use opentide_mir::{Clocks, clock_of, format_time, is_format, is_read_format, parse_time};
use proptest::prelude::*;

const LETTERS: &str = "%Y %y %m %-m %d %-d %e %H %-H %I %-I %M %S %p %B %b %A %a %j %u %w %U %W \
                       %3f %6f %9f %z %F %T %R %D %%";

fn both(name: &str) -> (Clocks, TimeZone) {
    let (_, file) = jiff_tzdb::get(name).unwrap();
    (clock_of(name).unwrap(), TimeZone::tzif(name, file).unwrap())
}

/// What is wrong with how a zone shows a second, and with how its clocks are
/// read back.
fn wrong(name: &str, clocks: &Clocks, zone: &TimeZone, second: i64) -> Option<String> {
    let at = second * 1_000_000_000;
    let (offset, civil) = {
        let of = Timestamp::from_second(second).unwrap();
        (zone.to_offset(of).seconds(), zone.to_datetime(of))
    };
    let minutes = offset.abs() / 60;
    let sign = if offset < 0 { '-' } else { '+' };
    let want = format!(
        "{}{sign}{:02}{:02}",
        civil.strftime("%Y-%m-%dT%H:%M:%S"),
        minutes / 60,
        minutes % 60
    );
    let got = format_time("%Y-%m-%dT%H:%M:%S%z", clocks, at);
    if got != want {
        return Some(format!("{name} at {second}: {got}, not {want}"));
    }
    let shown = civil.strftime("%Y-%m-%dT%H:%M:%S").to_string();
    read_back(name, clocks, zone, civil, &shown)
}

/// "A clock time that a zone's clocks show twice is the first of the two, and
/// one that they skip is read with the offset from before the change."
fn read_back(
    name: &str,
    clocks: &Clocks,
    zone: &TimeZone,
    civil: DateTime,
    shown: &str,
) -> Option<String> {
    let of = zone.to_ambiguous_zoned_datetime(civil);
    // jiff takes the clocks for changed twice where a file's last change is
    // also one of its rule, and moves none. Two hours behind UTC is the only
    // offset at which these clocks show the hour at all.
    let greenland = name == "America/Godthab" || name == "America/Nuuk";
    let want = if greenland && shown.starts_with("2023-10-28T23") {
        let utc = TimeZone::UTC
            .to_ambiguous_zoned_datetime(civil)
            .disambiguate(Disambiguation::Compatible)
            .ok()?
            .timestamp();
        utc.as_nanosecond() + 2 * 3_600_000_000_000
    } else {
        let want = of.disambiguate(Disambiguation::Compatible).ok()?;
        want.timestamp().as_nanosecond()
    };
    let want = i64::try_from(want).ok();
    let got = parse_time("%FT%T", clocks, shown);
    (got != want).then(|| format!("{name} reads {shown} as {got:?}, not {want:?}"))
}

/// Every zone of the database, around each change its clocks make until 2262
/// and at a time of each month of some years.
#[test]
fn every_zone_shows_and_reads_what_jiff_does() {
    let last = Timestamp::from_nanosecond(i128::from(i64::MAX)).unwrap();
    let first = Timestamp::from_nanosecond(i128::from(i64::MIN)).unwrap();
    let mut said: Vec<String> = Vec::new();
    let (mut zones, mut many) = (0, 0);
    for name in jiff_tzdb::available() {
        let (clocks, zone) = both(name);
        zones += 1;
        let changes = zone
            .following(first)
            .take_while(|of| of.timestamp() < last)
            // The rule of the last years repeats: some of them are enough.
            .enumerate()
            .filter(|(nth, _)| *nth < 250 || nth % 37 == 0)
            .map(|(_, of)| of.timestamp().as_second());
        let some = (-22..22).map(|n| n * 415_000_017);
        for at in changes.chain(some) {
            for by in [-3601, -1800, -1, 0, 1800, 3600, 90_000] {
                many += 1;
                said.extend(wrong(name, &clocks, &zone, at + by));
                // The clock time a change skips.
                let civil = zone.to_datetime(Timestamp::from_second(at - 1).unwrap());
                let Ok(skipped) = civil.checked_add(jiff::SignedDuration::from_secs(1 + by.abs()))
                else {
                    continue;
                };
                let shown = skipped.strftime("%Y-%m-%dT%H:%M:%S").to_string();
                said.extend(read_back(name, &clocks, &zone, skipped, &shown));
            }
        }
    }
    said.truncate(20);
    assert!(said.is_empty(), "{}", said.join("\n"));
    assert!(zones > 590 && many > 400_000, "{zones} zones, {many} times");
}

#[test]
fn a_name_that_is_no_zone_has_no_clocks() {
    for name in [
        "",
        "utc",
        "europe/paris",
        "Mars/Olympus",
        "+25:00",
        "+0100",
        "UTC ",
    ] {
        assert!(clock_of(name).is_none(), "{name}");
    }
}

#[test]
fn an_offset_of_a_second_is_cut_off() {
    // Paris was 9 minutes and 21 seconds ahead until 1911.
    let (clocks, _) = both("Europe/Paris");
    assert_eq!(
        format_time("%z", &clocks, -2_000_000_000_000_000_000),
        "+0009"
    );
}

fn clocks() -> impl Strategy<Value = &'static str> {
    prop::sample::select(vec![
        "Europe/Paris",
        "America/New_York",
        "Asia/Kathmandu",
        "Australia/Lord_Howe",
        "Pacific/Apia",
        "America/St_Johns",
        "Etc/GMT+12",
    ])
}

proptest! {
    #[test]
    fn a_date_is_written_as_jiff_writes_it(at in any::<i64>(), name in clocks()) {
        let (clocks, zone) = both(name);
        let of = Timestamp::from_nanosecond(i128::from(at)).unwrap().to_zoned_datetime(zone);
        for letters in LETTERS.split(' ') {
            // jiff writes the seconds of an old offset too.
            if letters == "%z" && of.offset().seconds() % 60 != 0 {
                continue;
            }
            prop_assert!(is_format(letters));
            prop_assert_eq!(
                format_time(letters, &clocks, at),
                of.strftime(letters).to_string(),
                "{}", letters
            );
        }
    }

    /// Every way to write a whole date is read back.
    #[test]
    fn a_date_that_is_written_is_read(at in any::<i64>(), name in clocks()) {
        let (clocks, zone) = both(name);
        let of = Timestamp::from_nanosecond(i128::from(at)).unwrap();
        // The clocks may show it twice, and an old offset has seconds.
        let sure = zone.to_offset(of).seconds() % 60 == 0;
        for format in [
            "%Y-%m-%dT%H:%M:%S.%9f%z",
            "%F %T.%9f %z",
            "%-d %B %Y, %-I:%M:%S %p (%9f) %z",
            "%b %-d %Y %-H.%M.%S,%9f|%3f|%6f%z%%",
            "%z %9f%S%M%I%p%d%m%Y",
        ] {
            prop_assert!(is_read_format(format));
            let text = format_time(format, &clocks, at);
            if sure {
                prop_assert_eq!(parse_time(format, &clocks, &text), Some(at), "{}", text);
            }
            // One character more is no such date.
            prop_assert_eq!(parse_time(format, &clocks, &format!("{text}0")), None);
        }
    }
}

#[test]
fn a_date_that_there_is_not_is_not_read() {
    let clocks = clock_of("UTC").unwrap();
    for (format, text) in [
        ("%F", "2026-02-29"),
        ("%F", "2026-13-01"),
        ("%F", "2026-00-10"),
        ("%F", "2026-1-10"),
        ("%F", " 2026-01-10"),
        ("%T", "24:00:00"),
        ("%T", "23:59:60"),
        ("%I %p", "13 PM"),
        ("%I %p", "00 AM"),
        ("%H %I", "13 02"),
        ("%Y %y", "2026 25"),
        ("%b", "jan"),
        ("%B", "Jan"),
        ("%z", "+2400"),
        ("%z", "Z"),
        // A year whose nanoseconds 64 bits do not hold.
        ("%F", "2262-04-12"),
        ("%F", "1677-09-21"),
        ("%F", "9999-01-01"),
        ("%F", "0000-01-01"),
    ] {
        assert!(is_read_format(format));
        assert_eq!(parse_time(format, &clocks, text), None, "{format} {text}");
    }
    assert_eq!(
        parse_time("%F", &clocks, "2262-04-11"),
        Some(9_223_286_400_000_000_000)
    );
    assert_eq!(
        parse_time("%F", &clocks, "1677-09-22"),
        Some(-9_223_286_400_000_000_000)
    );
}

#[test]
fn a_format_has_its_own_letters_only() {
    for format in [
        "%", "a%", "%Q", "%-Y", "%3", "%4f", "%f", "%-", "%s", "%Z", "%:z",
    ] {
        assert!(!is_format(format), "{format}");
        assert!(!is_read_format(format), "{format}");
    }
    for format in [
        "%D", "%F %D", "%e", "%A", "%a", "%j", "%u", "%w", "%U", "%W",
    ] {
        assert!(is_format(format) && !is_read_format(format), "{format}");
    }
}
