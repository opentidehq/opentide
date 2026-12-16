//! The numbers of a calibration (`specs/backtest.md`, Calibration).
//!
//! **The error of one rule** is `|backtest - real| / max(real, 1)`: the
//! backtest's miss as a share of the alerts the platform really raised, with
//! 1 in the denominator for a rule that raised none, so a rule with no real
//! alert and one backtest alert has the error 1 (100%), never a division by
//! zero. A rule whose real count is 0 is counted (denominator 1) and also
//! listed on its own ([`Summary::real_zero`]).
//!
//! **The median and the p90** of the errors interpolate linearly between the
//! two nearest ranks (the "R-7" definition most spreadsheets use): the value
//! of rank `r = p * (n - 1)` (counted from 0, over the sorted errors) is the
//! one at `floor(r)` plus the fraction of `r` of the step to the next. For
//! the errors `0, 1, ..., n - 1`: with 1 value both are 0; with 2 the median is
//! 0.5; with 19 the p90 is 16.2; with 20 it is 17.1; with 21 it is 18. The
//! ranks are computed in whole hundredths so no value depends on float
//! rounding.
//!
//! **The ratio** is the backtest's total over the real total (the backtest
//! over-counts when it is above 1); it is absent when the platform raised no
//! alert at all.

/// The error of one rule: `|backtest - real| / max(real, 1)`.
pub fn abs_error(backtest: u64, real: u64) -> f64 {
    #[expect(
        clippy::cast_precision_loss,
        reason = "alert counts stay far below 2^53"
    )]
    let (gap, base) = (backtest.abs_diff(real) as f64, real.max(1) as f64);
    gap / base
}

/// The value at `percent` (0 to 100) of `sorted` (ascending), interpolated
/// between the two nearest ranks; `None` for no value.
pub fn percentile(sorted: &[f64], percent: u64) -> Option<f64> {
    let last = sorted.len().checked_sub(1)?;
    // The rank in hundredths: percent * (n - 1) / 100.
    let hundredths = percent.checked_mul(u64::try_from(last).ok()?)?;
    let low = usize::try_from(hundredths / 100).ok()?.min(last);
    let high = (low + 1).min(last);
    #[expect(
        clippy::cast_precision_loss,
        reason = "a remainder below 100 is exact in a float"
    )]
    let fraction = (hundredths % 100) as f64 / 100.0;
    let (below, above) = (sorted[low], sorted[high]);
    Some(below + (above - below) * fraction)
}

/// One rule on one tenant, compared.
#[derive(Clone, Debug, PartialEq)]
pub struct Compared {
    /// What identifies it in a report: rule uuid and tenant.
    pub key: (String, String),
    /// The alerts the backtest counted over the window.
    pub backtest: u64,
    /// The alerts the platform really raised over the same window.
    pub real: u64,
}

impl Compared {
    /// Its error.
    pub fn error(&self) -> f64 {
        abs_error(self.backtest, self.real)
    }
}

/// What a calibration says about a group of rules (a platform at one fidelity).
#[derive(Clone, Debug, PartialEq)]
pub struct Summary {
    /// How many rules were compared.
    pub rules: usize,
    /// The backtest's total over the real total; `None` when the real total is 0.
    pub ratio: Option<f64>,
    /// The median error.
    pub median: f64,
    /// The p90 error.
    pub p90: f64,
    /// How many of the rules had no real alert.
    pub real_zero: usize,
    /// Those rules, listed apart (their error reads strangest: every backtest
    /// alert is a miss), by key.
    pub zero: Vec<Compared>,
    /// The rules furthest off, most first: at most [`FURTHEST`], ties by key.
    pub furthest: Vec<Compared>,
}

/// How many of the rules furthest off a report lists.
pub const FURTHEST: usize = 5;

/// The least number of rules a report can conclude from; below it the report
/// says "indicative only".
pub const ENOUGH_RULES: usize = 20;

/// The summary of `rules`; `None` for no rule.
pub fn summarise(rules: &[Compared]) -> Option<Summary> {
    if rules.is_empty() {
        return None;
    }
    let mut errors: Vec<f64> = rules.iter().map(Compared::error).collect();
    errors.sort_by(f64::total_cmp);
    let (backtest, real) = rules.iter().fold((0_u64, 0_u64), |(b, r), rule| {
        (b.saturating_add(rule.backtest), r.saturating_add(rule.real))
    });
    #[expect(
        clippy::cast_precision_loss,
        reason = "alert counts stay far below 2^53"
    )]
    let ratio = (real > 0).then(|| backtest as f64 / real as f64);
    let mut zero: Vec<Compared> = rules
        .iter()
        .filter(|rule| rule.real == 0)
        .cloned()
        .collect();
    zero.sort_by(|a, b| a.key.cmp(&b.key));
    let mut furthest = rules.to_vec();
    furthest.sort_by(|a, b| {
        b.error()
            .total_cmp(&a.error())
            .then_with(|| a.key.cmp(&b.key))
    });
    furthest.truncate(FURTHEST);
    Some(Summary {
        rules: rules.len(),
        ratio,
        median: percentile(&errors, 50)?,
        p90: percentile(&errors, 90)?,
        real_zero: rules.iter().filter(|rule| rule.real == 0).count(),
        zero,
        furthest,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn close(a: f64, b: f64) -> bool {
        (a - b).abs() < 1e-12
    }

    /// The error is the miss over the real count, and over 1 when it is 0.
    #[test]
    fn the_error_is_the_miss_over_the_real_count() {
        assert!(close(abs_error(12, 10), 0.2));
        assert!(close(abs_error(8, 10), 0.2));
        assert!(close(abs_error(10, 10), 0.0));
        // No real alert: the denominator is 1, not 0.
        assert!(close(abs_error(0, 0), 0.0));
        assert!(close(abs_error(3, 0), 3.0));
        // One real alert: the denominator is 1 as well, from either side.
        assert!(close(abs_error(0, 1), 1.0));
        assert!(close(abs_error(4, 1), 3.0));
        // Two: 2 is the denominator.
        assert!(close(abs_error(5, 2), 1.5));
    }

    fn ramp(n: usize) -> Vec<f64> {
        (0..u32::try_from(n).unwrap()).map(f64::from).collect()
    }

    /// One value is every percentile of itself.
    #[test]
    fn a_single_value_is_every_percentile() {
        assert_eq!(percentile(&[7.0], 50), Some(7.0));
        assert_eq!(percentile(&[7.0], 90), Some(7.0));
        assert_eq!(percentile(&[], 50), None);
    }

    /// Two values: the median is halfway between them, the p90 nine tenths.
    #[test]
    fn two_values_interpolate_between_them() {
        assert!(close(percentile(&ramp(2), 50).unwrap(), 0.5));
        assert!(close(percentile(&ramp(2), 90).unwrap(), 0.9));
        assert_eq!(percentile(&ramp(2), 0), Some(0.0));
        assert_eq!(percentile(&ramp(2), 100), Some(1.0));
    }

    /// 19, 20 and 21 values (the bar's threshold of 20 rules): the rank is
    /// `p * (n - 1)`, fractions included.
    #[test]
    fn nineteen_twenty_and_twenty_one_values() {
        assert!(close(percentile(&ramp(19), 50).unwrap(), 9.0));
        assert!(close(percentile(&ramp(19), 90).unwrap(), 16.2));
        assert!(close(percentile(&ramp(20), 50).unwrap(), 9.5));
        assert!(close(percentile(&ramp(20), 90).unwrap(), 17.1));
        assert!(close(percentile(&ramp(21), 50).unwrap(), 10.0));
        assert!(close(percentile(&ramp(21), 90).unwrap(), 18.0));
    }

    /// The step to the next rank is the real one, not 1: unevenly spaced values.
    #[test]
    fn the_interpolation_follows_the_values_not_their_rank() {
        // n = 3: the median is the middle value; the p90 is at rank 1.8,
        // 0.8 of the way from 10 to 110.
        assert!(close(percentile(&[0.0, 10.0, 110.0], 50).unwrap(), 10.0));
        assert!(close(percentile(&[0.0, 10.0, 110.0], 90).unwrap(), 90.0));
    }

    fn compared(name: &str, backtest: u64, real: u64) -> Compared {
        Compared {
            key: (name.to_owned(), "prod".to_owned()),
            backtest,
            real,
        }
    }

    /// Nothing is nothing; one rule is its own median and p90.
    #[test]
    fn a_summary_of_no_rule_is_none_and_of_one_is_itself() {
        assert_eq!(summarise(&[]), None);
        let one = summarise(&[compared("a", 12, 10)]).unwrap();
        assert_eq!(one.rules, 1);
        assert!(close(one.median, 0.2));
        assert!(close(one.p90, 0.2));
        assert!(close(one.ratio.unwrap(), 1.2));
        assert_eq!(one.real_zero, 0);
    }

    /// The ratio is the total over the total, absent when the real total is 0,
    /// and a store returning 0 for a rule is counted (and listed apart).
    #[test]
    fn the_ratio_is_the_totals_and_a_zero_real_count_is_counted() {
        let rules = [compared("a", 10, 10), compared("b", 30, 10)];
        assert!(close(summarise(&rules).unwrap().ratio.unwrap(), 2.0));
        let zero = summarise(&[compared("a", 0, 0), compared("b", 2, 0)]).unwrap();
        assert_eq!(zero.ratio, None);
        assert_eq!(zero.real_zero, 2);
        assert_eq!(
            zero.zero
                .iter()
                .map(|rule| rule.key.0.as_str())
                .collect::<Vec<_>>(),
            ["a", "b"]
        );
        // The errors 0 and 2 (the denominator is 1): median 1, p90 1.8.
        assert!(close(zero.median, 1.0));
        assert!(close(zero.p90, 1.8));
        let one_zero = summarise(&[compared("a", 5, 5), compared("b", 3, 0)]).unwrap();
        assert_eq!(one_zero.real_zero, 1);
        assert_eq!(one_zero.zero.len(), 1);
        assert_eq!(one_zero.zero[0].key.0, "b");
    }

    /// The furthest are the largest errors first, ties by rule, at most five.
    #[test]
    fn the_furthest_rules_are_the_largest_errors_at_most_five() {
        let rules: Vec<Compared> = (0..7_u64)
            .map(|n| compared(&format!("r{n}"), 10 + n, 10))
            .collect();
        let found = summarise(&rules).unwrap().furthest;
        let names: Vec<&str> = found.iter().map(|rule| rule.key.0.as_str()).collect();
        assert_eq!(names, ["r6", "r5", "r4", "r3", "r2"]);
        // Equal errors: the smaller key first.
        let tied = summarise(&[compared("b", 11, 10), compared("a", 9, 10)])
            .unwrap()
            .furthest;
        assert_eq!(tied[0].key.0, "a");
        assert_eq!(tied[1].key.0, "b");
    }
}
