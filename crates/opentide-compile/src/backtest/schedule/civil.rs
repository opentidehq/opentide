//! Dates in UTC as whole numbers: the days since 1970-01-01 and back
//! (Howard Hinnant's algorithms, proleptic Gregorian), the weekday and the
//! length of a month. Integer arithmetic only, so no run list depends on a
//! time zone database.

/// Seconds in a day.
pub(super) const DAY: i64 = 86_400;

/// The days since 1970-01-01 of the civil date `year-month-day`.
pub(super) fn days_from_civil(year: i64, month: u32, day: u32) -> i64 {
    let year = if month <= 2 { year - 1 } else { year };
    let era = year.div_euclid(400);
    let year_of_era = year - era * 400;
    let month_from_march = i64::from((month + 9) % 12);
    let day_of_year = (153 * month_from_march + 2) / 5 + i64::from(day) - 1;
    let day_of_era = year_of_era * 365 + year_of_era / 4 - year_of_era / 100 + day_of_year;
    era * 146_097 + day_of_era - 719_468
}

/// The civil date `(year, month, day)` of `days` since 1970-01-01.
pub(super) fn civil_from_days(days: i64) -> (i64, u32, u32) {
    let shifted = days + 719_468;
    let era = shifted.div_euclid(146_097);
    let day_of_era = shifted - era * 146_097;
    let year_of_era =
        (day_of_era - day_of_era / 1_460 + day_of_era / 36_524 - day_of_era / 146_096) / 365;
    let day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
    let month_from_march = (5 * day_of_year + 2) / 153;
    let day = day_of_year - (153 * month_from_march + 2) / 5 + 1;
    let month = if month_from_march < 10 {
        month_from_march + 3
    } else {
        month_from_march - 9
    };
    let year = year_of_era + era * 400 + i64::from(month <= 2);
    (
        year,
        u32::try_from(month).unwrap_or(1),
        u32::try_from(day).unwrap_or(1),
    )
}

/// The weekday of `days` since 1970-01-01, Sunday as 0 (1970-01-01 was a
/// Thursday).
pub(super) fn weekday(days: i64) -> u32 {
    u32::try_from((days + 4).rem_euclid(7)).unwrap_or(0)
}

/// Whether `year` has a 29th of February.
pub(super) fn is_leap(year: i64) -> bool {
    year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
}

/// The days in `month` (1 to 12) of `year`.
pub(super) fn days_in_month(year: i64, month: u32) -> u32 {
    match month {
        2 if is_leap(year) => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_epoch_is_a_thursday_and_day_zero() {
        assert_eq!(days_from_civil(1970, 1, 1), 0);
        assert_eq!(civil_from_days(0), (1970, 1, 1));
        assert_eq!(weekday(0), 4);
    }

    #[test]
    fn dates_round_trip_across_leap_days_and_centuries() {
        for (year, month, day, days) in [
            (2026, 12, 1, 20_788),
            (2028, 2, 29, 21_243),
            (2028, 3, 1, 21_244),
            (2000, 2, 29, 11_016),
            (1900, 3, 1, -25_508),
            (1969, 12, 31, -1),
            (2100, 3, 1, 47_541),
        ] {
            assert_eq!(
                days_from_civil(year, month, day),
                days,
                "{year}-{month}-{day}"
            );
            assert_eq!(civil_from_days(days), (year, month, day), "{days}");
        }
        for days in -40_000..60_000 {
            let (year, month, day) = civil_from_days(days);
            assert_eq!(days_from_civil(year, month, day), days);
        }
    }

    #[test]
    fn weekdays_count_from_sunday_zero() {
        // 2026-12-14 is a Monday, 2026-12-13 a Sunday, 2026-12-19 a Saturday
        assert_eq!(weekday(days_from_civil(2026, 12, 14)), 1);
        assert_eq!(weekday(days_from_civil(2026, 12, 13)), 0);
        assert_eq!(weekday(days_from_civil(2026, 12, 19)), 6);
        // before the epoch
        assert_eq!(weekday(-1), 3);
    }

    #[test]
    fn a_leap_year_is_every_four_but_not_a_century_unless_by_four_hundred() {
        for (year, leap) in [
            (2024, true),
            (2028, true),
            (2026, false),
            (1900, false),
            (2000, true),
            (2100, false),
        ] {
            assert_eq!(is_leap(year), leap, "{year}");
        }
        assert_eq!(days_in_month(2028, 2), 29);
        assert_eq!(days_in_month(2026, 2), 28);
        for (month, days) in [
            (1, 31),
            (3, 31),
            (4, 30),
            (5, 31),
            (6, 30),
            (7, 31),
            (8, 31),
            (9, 30),
            (10, 31),
            (11, 30),
            (12, 31),
        ] {
            assert_eq!(days_in_month(2026, month), days, "{month}");
        }
    }
}
