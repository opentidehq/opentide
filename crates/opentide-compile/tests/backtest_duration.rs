//! `backtest.toml`'s durations (`"30m"`, `"1h"`, `"14d"`) are read by a small
//! parser in `opentide-schema`, which sits below this crate and cannot use
//! [`opentide_compile::duration`]. Both read the single-unit shorthand
//! the same way: this table holds them to one answer, and pins where the
//! budget file is deliberately stricter than the Sentinel shorthand.

use std::time::Duration;

use opentide_compile::duration::sentinel_seconds;
use opentide_schema::configuration::backtest::parse_duration;

/// Texts both parsers accept, and the seconds both read.
const SHARED: [(&str, u64); 8] = [
    ("1m", 60),
    ("30m", 1800),
    ("59m", 3540),
    ("1h", 3600),
    ("24h", 86_400),
    ("1d", 86_400),
    ("14d", 1_209_600),
    ("90d", 7_776_000),
];

/// Texts the Sentinel shorthand takes and the budget file does not: it is
/// one positive whole number and one unit.
const ONLY_SENTINEL: [&str; 3] = ["1h10m", "PT1H", "P1D"];

/// Texts neither takes.
const NEITHER: [&str; 6] = ["", "abc", "m", "1x", "-1m", "1.5h"];

#[test]
fn the_budget_files_durations_read_as_the_shorthand_does() {
    for (text, seconds) in SHARED {
        assert_eq!(
            parse_duration(text),
            Some(Duration::from_secs(seconds)),
            "{text}"
        );
        assert_eq!(sentinel_seconds(text), Ok(seconds), "{text}");
    }
}

#[test]
fn the_budget_file_is_stricter_than_the_sentinel_shorthand() {
    for text in ONLY_SENTINEL {
        assert!(sentinel_seconds(text).is_ok(), "{text}");
        assert_eq!(parse_duration(text), None, "{text}");
    }
}

#[test]
fn neither_reads_what_is_not_a_duration() {
    for text in NEITHER {
        assert!(sentinel_seconds(text).is_err(), "{text:?}");
        assert_eq!(parse_duration(text), None, "{text:?}");
    }
}
