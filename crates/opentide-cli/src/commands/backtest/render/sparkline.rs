//! A day-by-day count as Unicode blocks, for the Markdown report.

/// The eight bars, lowest first.
const BARS: [char; 8] = ['▁', '▂', '▃', '▄', '▅', '▆', '▇', '█'];

/// `days` as one bar each, first day first, every bar scaled by the busiest
/// day: that day is `█` and a day with `d` of its `max` alerts has bar
/// `round(d * 7 / max)`. No day gives an empty string; a window with no alert
/// is a flat run of `▁`, not an empty line; one day is one bar.
///
/// Pure: the same counts always give the same text.
pub fn sparkline(days: &[u32]) -> String {
    let max = u64::from(days.iter().copied().max().unwrap_or(0));
    days.iter()
        .map(|day| {
            if max == 0 {
                return BARS[0];
            }
            // Rounded half up, in integers: `day <= max`, so the index is at most 7.
            let index = (u64::from(*day) * 7 * 2 + max) / (max * 2);
            BARS[usize::try_from(index).map_or(7, |index| index.min(7))]
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::sparkline;

    #[test]
    fn no_day_is_no_bar() {
        assert_eq!(sparkline(&[]), "");
    }

    #[test]
    fn a_window_without_an_alert_is_a_flat_low_bar() {
        assert_eq!(sparkline(&[0, 0, 0]), "▁▁▁");
    }

    #[test]
    fn one_busy_day_is_one_full_bar() {
        assert_eq!(sparkline(&[41]), "█");
    }

    #[test]
    fn one_quiet_day_is_one_low_bar() {
        assert_eq!(sparkline(&[0]), "▁");
    }

    #[test]
    fn the_busiest_day_is_full_and_a_zero_day_is_low() {
        assert_eq!(sparkline(&[0, 7, 3, 7, 0]), "▁█▄█▁");
    }

    #[test]
    fn every_bar_is_the_day_over_the_busiest_scaled_to_eight() {
        let days: Vec<u32> = (0..=7).collect();
        assert_eq!(sparkline(&days), "▁▂▃▄▅▆▇█");
    }

    #[test]
    fn a_bar_rounds_half_up_and_stops_at_the_boundary() {
        // 1/4 of 7 is 1.75 -> 2 (▃); 1/8 of 7 is 0.875 -> 1 (▂); 1/16 is 0.4375 -> 0 (▁);
        // 2/16 is 0.875 -> 1; 9/16 * 7 = 3.9375 -> 4 (▅); 5/10 * 7 = 3.5 -> 4 (▅).
        assert_eq!(sparkline(&[1, 4]), "▃█");
        assert_eq!(sparkline(&[1, 8]), "▂█");
        assert_eq!(sparkline(&[1, 16]), "▁█");
        assert_eq!(sparkline(&[2, 16]), "▂█");
        assert_eq!(sparkline(&[9, 16]), "▅█");
        assert_eq!(sparkline(&[5, 10]), "▅█");
        // 7 * 3 / 6 = 3.5 rounds up too.
        assert_eq!(sparkline(&[3, 6]), "▅█");
    }

    #[test]
    fn the_specs_fourteen_days_read_as_one_spike() {
        let daily = [38, 41, 29, 44, 40, 39, 97, 42, 35, 37, 31, 36, 33, 35];
        assert_eq!(sparkline(&daily), "▄▄▃▄▄▄█▄▄▄▃▄▃▄");
    }

    #[test]
    fn ninety_days_are_ninety_bars_and_a_multibyte_run_counts_in_characters() {
        let days: Vec<u32> = (0..90).map(|day| day % 9).collect();
        let text = sparkline(&days);
        assert_eq!(text.chars().count(), 90);
        assert_eq!(text.len(), 90 * '▁'.len_utf8());
        assert!(text.starts_with("▁▂▃▄▅▅▆▇█▁"));
    }

    #[test]
    fn a_count_at_u32_max_does_not_overflow() {
        assert_eq!(sparkline(&[u32::MAX, u32::MAX, 0]), "██▁");
    }
}
