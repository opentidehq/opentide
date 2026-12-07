//! `duration`: Elastic's and Sentinel's duration grammars, the counts, the
//! Defender schedules and EQL's `maxspan`. The input's text goes through
//! every reader; durations drawn from the bytes are written in each grammar
//! and read back as the number they stand for.

use arbitrary::{Result, Unstructured};
use opentide_core::duration::{
    DurationError, ELASTIC_MAX_SECONDS, Iso8601, Iso8601Error, SENTINEL, SENTINEL_MAX_SECONDS,
    Schedule, count, decimal_u64, duration_seconds, elastic_seconds, elastic_window,
    import_schedule, maxspan_factor, maxspan_millis, read_schedule, short_duration, write_schedule,
};

use crate::input::text;

pub fn run(u: &mut Unstructured<'_>) -> Result<()> {
    match u.arbitrary::<u8>()? % 4 {
        0 => {
            let profile = profile(u)?;
            readers(text(u), profile);
        }
        1 => written(u)?,
        2 => schedules(u)?,
        _ => maxspan(u)?,
    }
    Ok(())
}

/// A grammar: Sentinel's, or any combination of its options.
fn profile(u: &mut Unstructured<'_>) -> Result<Iso8601> {
    if u.arbitrary::<bool>()? {
        return Ok(SENTINEL);
    }
    Ok(Iso8601 {
        weeks: u.arbitrary()?,
        any_case: u.arbitrary()?,
        shorthand: u.arbitrary()?,
        max_seconds: match u.int_in_range(0..=3)? {
            0 => u64::MAX,
            1 => SENTINEL_MAX_SECONDS,
            2 => u64::from(u.arbitrary::<u8>()?),
            _ => u.arbitrary()?,
        },
    })
}

/// What any text says to the readers.
fn readers(text: &str, profile: Iso8601) {
    // Elastic's: zero only where it is allowed; the Elastic bound is the one
    // thing `elastic_seconds` adds.
    let zero = duration_seconds(text, true);
    let positive = duration_seconds(text, false);
    match (&zero, &positive) {
        (Ok(0), Err(DurationError::NotPositive)) => {}
        (Ok(seconds), Ok(same)) => assert!(*seconds > 0 && seconds == same, "{text:?}"),
        (Err(a), Err(b)) => assert!(a == b && *a == DurationError::Format, "{text:?}"),
        other => panic!("{text:?}: zero allowed and not: {other:?}"),
    }
    for allow_zero in [true, false] {
        let plain = duration_seconds(text, allow_zero);
        match (elastic_seconds(text, allow_zero), plain) {
            (Ok(bounded), Ok(seconds)) => {
                assert!(
                    bounded == seconds && bounded <= ELASTIC_MAX_SECONDS,
                    "{text:?}"
                );
            }
            (Err(DurationError::TooLong), Ok(seconds)) => {
                assert!(seconds > ELASTIC_MAX_SECONDS, "{text:?}");
            }
            (Err(a), Err(b)) => assert_eq!(a, b, "{text:?}"),
            other => panic!("{text:?}: {other:?}"),
        }
    }
    if let Ok(seconds) = elastic_seconds(text, true) {
        // A window is exact while both its parts are in the bound.
        assert_eq!(elastic_window(seconds, seconds), seconds * 2, "{text:?}");
    }

    // Sentinel's and the others: never past the grammar's bound.
    for grammar in [profile, SENTINEL] {
        match grammar.seconds(text) {
            Ok(seconds) => assert!(seconds <= grammar.max_seconds, "{text:?}: {seconds}"),
            Err(Iso8601Error::Format | Iso8601Error::TooLong) => {}
        }
    }

    // A count is a number as `str::parse` reads it.
    assert_eq!(decimal_u64(text), text.parse::<u64>().ok(), "{text:?}");
    match count(text) {
        Some(number) => {
            assert!(number > 0 && text == number.to_string(), "{text:?}");
            assert_eq!(decimal_u64(text), Some(number));
        }
        None => {
            let plain = text.parse::<u64>().ok().filter(|n| *n > 0);
            let written = plain.is_some_and(|n| text == n.to_string());
            assert!(!written, "{text:?} is a count and is refused");
        }
    }

    schedule_of(text);
}

/// The Defender schedules a text reads as and writes as.
fn schedule_of(text: &str) {
    let imported = import_schedule(text);
    assert_eq!(
        short_duration(text).is_some(),
        imported.is_some(),
        "{text:?}"
    );
    if let (Some(written), Some(schedule)) = (short_duration(text), imported) {
        // What it writes reads back as the same length of time.
        assert_eq!(
            read_schedule(&written),
            Some(schedule),
            "{text:?} written {written:?}"
        );
        assert_eq!(write_schedule(schedule), written);
    }
    if let Some(schedule) = read_schedule(text) {
        assert_eq!(write_schedule(schedule), text, "{text:?}");
    }
}

/// A duration from the bytes in each grammar: the number it stands for is
/// the number read back.
fn written(u: &mut Unstructured<'_>) -> Result<()> {
    let part = |u: &mut Unstructured<'_>| -> Result<Option<u32>> {
        Ok(if u.arbitrary::<bool>()? {
            Some(match u.int_in_range(0..=3)? {
                0 => u.int_in_range(0..=3)?,
                1 => u.int_in_range(0..=100)?,
                _ => u.arbitrary()?,
            })
        } else {
            None
        })
    };
    let [days, hours, minutes, seconds] = [part(u)?, part(u)?, part(u)?, part(u)?];
    let total = (u128::from(days.unwrap_or(0)) * 24 + u128::from(hours.unwrap_or(0))) * 60;
    let total = (total + u128::from(minutes.unwrap_or(0))) * 60 + u128::from(seconds.unwrap_or(0));
    let unit = |n: Option<u32>, letter: char| n.map(|n| format!("{n}{letter}")).unwrap_or_default();

    // `<n>d<n>h<n>m<n>s`, each part optional: Elastic's.
    let elastic = format!(
        "{}{}{}{}",
        unit(days, 'd'),
        unit(hours, 'h'),
        unit(minutes, 'm'),
        unit(seconds, 's')
    );
    if !elastic.is_empty() {
        let expected = if total == 0 {
            (Ok(0), Err(DurationError::NotPositive))
        } else {
            (Ok(total), Ok(total))
        };
        assert_eq!(
            (
                duration_seconds(&elastic, true),
                duration_seconds(&elastic, false)
            ),
            expected,
            "{elastic:?}"
        );
        assert_eq!(elastic_seconds(&elastic, true), Ok(total), "{elastic:?}");
    }

    // ISO 8601: `P<n>DT<n>H<n>M<n>S`, the time part only with a part.
    let time = format!(
        "{}{}{}",
        unit(hours, 'H'),
        unit(minutes, 'M'),
        unit(seconds, 'S')
    );
    let iso = format!(
        "P{}{}{time}",
        unit(days, 'D'),
        if time.is_empty() { "" } else { "T" }
    );
    let profile = profile(u)?;
    let expected = if iso == "P" || (iso == "PT") {
        None
    } else {
        Some(total)
    };
    for text in [&iso, &iso.to_ascii_lowercase()] {
        let cased = text != &iso;
        let read = profile.seconds(text);
        let allowed = !cased || profile.any_case;
        match (expected, read) {
            (Some(total), Ok(seconds)) => {
                assert!(
                    allowed && u128::from(seconds) == total,
                    "{text:?}: {seconds}"
                );
                assert!(seconds <= profile.max_seconds, "{text:?}");
            }
            (Some(total), Err(Iso8601Error::TooLong)) => {
                assert!(
                    allowed && total > u128::from(profile.max_seconds),
                    "{text:?}: {total} is within {}",
                    profile.max_seconds
                );
            }
            (Some(_), Err(Iso8601Error::Format)) => assert!(!allowed, "{text:?} is ISO 8601"),
            (None, Ok(_)) => panic!("{text:?} names no part, and reads"),
            (None, Err(_)) => {}
        }
    }
    // The shorthand, where taken.
    if profile.shorthand && !elastic.is_empty() {
        let read = profile.seconds(&elastic);
        match read {
            Ok(seconds) => assert_eq!(u128::from(seconds), total, "{elastic:?}"),
            Err(Iso8601Error::TooLong) => {
                assert!(total > u128::from(profile.max_seconds), "{elastic:?}");
            }
            Err(Iso8601Error::Format) => panic!("{elastic:?} is the shorthand, and is refused"),
        }
    }
    Ok(())
}

/// A schedule from the bytes is written and read back as it was.
fn schedules(u: &mut Unstructured<'_>) -> Result<()> {
    let number = match u.int_in_range(0..=2)? {
        0 => u.int_in_range(1..=24)?,
        _ => u.arbitrary::<u64>()?.max(1),
    };
    let schedule = match u.int_in_range(0..=2)? {
        0 => Schedule::NearRealTime,
        1 => Schedule::Hours(number),
        _ => Schedule::Days(number),
    };
    let written = write_schedule(schedule);
    assert_eq!(read_schedule(&written), Some(schedule), "{written:?}");

    // Graph's own spellings of it.
    let iso = match schedule {
        Schedule::NearRealTime => "PT0S".to_owned(),
        Schedule::Hours(n) => match u.int_in_range(0..=1)? {
            0 => format!("PT{n}H"),
            _ if n.checked_mul(60).is_none() => format!("PT{n}H"),
            _ => format!("PT{}M", u128::from(n) * 60),
        },
        Schedule::Days(n) => format!("P{n}D"),
    };
    assert_eq!(import_schedule(&iso), Some(schedule), "{iso:?}");
    assert_eq!(
        short_duration(&iso).as_deref(),
        Some(written.as_str()),
        "{iso:?}"
    );
    schedule_of(&iso);
    schedule_of(&written);
    Ok(())
}

/// `maxspan`'s value and unit: the milliseconds are the value times the
/// unit's, saturated.
fn maxspan(u: &mut Unstructured<'_>) -> Result<()> {
    let unit = match u.int_in_range(0..=7)? {
        0 => Some("ms".to_owned()),
        1 => Some("s".to_owned()),
        2 => Some("m".to_owned()),
        3 => Some("h".to_owned()),
        4 => Some("d".to_owned()),
        5 => None,
        _ => Some(u.arbitrary::<String>()?),
    };
    let value = match u.int_in_range(0..=3)? {
        0 => None,
        1 => Some(u.arbitrary::<u64>()?.to_string()),
        2 => Some(u.int_in_range(0..=99u8)?.to_string()),
        _ => Some(u.arbitrary::<String>()?),
    };
    let factor = unit.as_deref().and_then(maxspan_factor);
    assert_eq!(
        factor,
        match unit.as_deref() {
            Some("ms") => Some(1),
            Some("s") => Some(1_000),
            Some("m") => Some(60_000),
            Some("h") => Some(3_600_000),
            Some("d") => Some(86_400_000),
            _ => None,
        },
        "{unit:?}"
    );
    let number = value
        .as_deref()
        .and_then(|v| v.parse::<u64>().ok())
        .filter(|n| *n > 0);
    let millis = maxspan_millis(value.as_deref(), unit.as_deref());
    let expected = number
        .zip(factor)
        .map(|(n, f)| u64::try_from(u128::from(n) * u128::from(f)).unwrap_or(u64::MAX));
    assert_eq!(millis, expected, "{value:?} {unit:?}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Bytes a seed draws from.
    fn bytes_of(seed: u32, len: usize) -> Vec<u8> {
        let mut state = seed.wrapping_mul(2_654_435_761).wrapping_add(12345);
        (0..len)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 17;
                state ^= state << 5;
                state.to_le_bytes()[1]
            })
            .collect()
    }

    type Facet = fn(&mut Unstructured<'_>) -> Result<()>;

    fn left_by(run: Facet, bytes: &[u8]) -> (bool, usize) {
        let mut u = Unstructured::new(bytes);
        let outcome = run(&mut u).is_ok();
        (outcome, u.len())
    }

    #[test]
    fn the_first_byte_picks_the_facet_by_its_remainder_by_four() {
        let readers_of_text: Facet = |u| {
            let profile = profile(u)?;
            readers(text(u), profile);
            Ok(())
        };
        let facets: [Facet; 4] = [readers_of_text, written, schedules, maxspan];
        for seed in 0..12 {
            let tail = bytes_of(seed, 200);
            for (index, facet) in facets.iter().enumerate() {
                for lap in [0_u8, 4, 8, 252] {
                    let mut bytes = vec![index as u8 + lap];
                    bytes.extend_from_slice(&tail);
                    assert_eq!(
                        left_by(run, &bytes),
                        left_by(*facet, &tail),
                        "byte {} of seed {seed}: facet {index}",
                        bytes[0]
                    );
                }
            }
        }
    }

    /// Every facet's checks hold on a spread of inputs: an oracle whose
    /// arithmetic is changed disagrees with the product on some of them.
    #[test]
    fn the_checks_hold_over_a_spread_of_inputs() {
        for seed in 0..1500 {
            for first in 0_u8..4 {
                let mut bytes = vec![first];
                bytes.extend(bytes_of(seed, 160));
                assert!(run(&mut Unstructured::new(&bytes)).is_ok());
            }
        }
        for text in [
            "1d2h3m4s", "P1DT2H", "PT0S", "2h", "0", "0s", "30", "PT90M", "P2D",
        ] {
            readers(text, SENTINEL);
            schedule_of(text);
        }
    }

    #[test]
    fn the_readers_agree_on_the_grammars_edge_cases() {
        // A bound, the shorthand, a count, a window.
        for text in [
            "1d",
            "24h",
            "1440m",
            "86400s",
            "1s1s",
            "",
            " ",
            "1 d",
            "-1s",
            "+1s",
            "00",
            "007",
            "18446744073709551615",
            "18446744073709551616",
            "PT1H1M1S",
            "pt1h",
            "P1W",
            "P1.5D",
        ] {
            readers(text, SENTINEL);
            readers(
                text,
                Iso8601 {
                    weeks: true,
                    any_case: true,
                    shorthand: true,
                    max_seconds: u64::MAX,
                },
            );
        }
    }
}
